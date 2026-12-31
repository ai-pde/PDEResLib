import PDEResLib.KineticTheory.Implosion.Spaces.FMComparable

/-!
# Top-order cross terms: calculus in `X` (BCGJVY (2.30), (7.8)–(7.10))

Part of the proof of `CrossAux.top_cross_ibp` (`CrossTerms/Main.lean`).

* `TopIBP.sum_tuples`: the identity (2.30) `Σ_{r ∈ [3]^k} F(cnt r) = Σ_{|α| = k} k!/α! F(α)`;
* `TopIBP.dXL_lapIter`: `∂^l Δⁿu = Σ_{s ∈ [3]^n} ∂^{s s l} u`;
* `TopIBP.ibp_w`: integration by parts in `X` when only `F G / φ₁` (not `F G`) is integrable
  (cutoff `ζ(φ₁/R)`, dominated convergence);
* `TopIBP.lap_pair`: `∫ ⟨X⟩^η φ₁^{4n} Δⁿu Δⁿv = Σ_{|α| = 2n} (2n)!/α! ∫ ⟨X⟩^η φ₁^{4n} ∂^αu ∂^αv`
  up to `O(∫ ⟨X⟩^η E_{2n}(u)^{1/2} E_{2n−1}(v)^{1/2})`, by repeated integration by parts moving
  single derivatives between the two factors.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow)

namespace Background

namespace TopIBP

open PhaseCalc

/-! ### The identity (2.30) -/

/-- The number of index tuples of length `k` with counts `α`. -/
def nTup (k : ℕ) (α : MI) : ℝ :=
  ∑ r : Fin k → Fin 3, if cnt (List.ofFn r) = α then 1 else 0

/-- `x + Pi.single c 1` equals `α` if and only if `1` is bounded above by `α c` and `x` equals `α
- Pi.single c 1`. -/
theorem add_single_eq_iff (x α : MI) (c : Fin 3) :
    x + Pi.single c 1 = α ↔ 1 ≤ α c ∧ x = α - Pi.single c 1 := by
  constructor
  · rintro rfl
    refine ⟨by simp, ?_⟩
    funext i
    simp
  · rintro ⟨h1, rfl⟩
    funext i
    by_cases hi : i = c
    · subst hi; simp; omega
    · simp [hi]

/-- `nTup (k + 1) α` expands as the sum `∑ c : Fin 3, if 1 ≤ α c then nTup k (α - Pi.single c 1)
else 0`. -/
theorem nTup_succ (k : ℕ) (α : MI) :
    nTup (k + 1) α = ∑ c : Fin 3, if 1 ≤ α c then nTup k (α - Pi.single c 1) else 0 := by
  unfold nTup
  rw [WEAux.sum_tuple_succ k (fun l ↦ if cnt l = α then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [cnt_cons, add_single_eq_iff]
  by_cases hc : 1 ≤ α c
  · simp [hc]
  · simp [hc]

/-- If `1 ≤ α c`, then `(α.fact : ℝ)` equals `(α - Pi.single c 1).fact * α c`. -/
theorem fact_eq_sub_single {α : MI} {c : Fin 3} (h : 1 ≤ α c) :
    (α.fact : ℝ) = (α - Pi.single c 1).fact * α c := by
  unfold MI.fact
  have key : ∀ i, ((α i).factorial : ℝ) = (((α - Pi.single c 1 : MI) i).factorial : ℝ) *
      (if i = c then (α c : ℝ) else 1) := by
    intro i
    by_cases hi : i = c
    · subst hi
      simp only [Pi.sub_apply, Pi.single_eq_same, ite_true]
      rw [← Nat.mul_factorial_pred (by omega : α i ≠ 0)]
      push_cast; ring
    · simp [hi]
  push_cast
  rw [Finset.prod_congr rfl fun i _ ↦ key i, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_eq']; simp

/-- For every `α : MI`, if `α.abs` equals `k`, then `nTup k α * α.fact` equals `k.factorial`. -/
theorem nTup_fact (k : ℕ) : ∀ α : MI, α.abs = k → nTup k α * α.fact = k.factorial := by
  induction k with
  | zero =>
    intro α hα
    rw [FMAux.MI_eq_zero hα]
    simp [nTup, cnt_nil, MI.fact]
  | succ k ih =>
    intro α hα
    rw [nTup_succ, Finset.sum_mul]
    have hterm : ∀ c : Fin 3, (if 1 ≤ α c then nTup k (α - Pi.single c 1) else 0) *
        (α.fact : ℝ) = k.factorial * α c := by
      intro c
      by_cases hc : 1 ≤ α c
      · rw [ite_eq_left hc, fact_eq_sub_single hc, ← mul_assoc,
          ih _ (by have := abs_sub_single hc; omega)]
      · rw [ite_eq_right hc, zero_mul]
        have : α c = 0 := by omega
        rw [this]; simp
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.mul_sum]
    have hs : (∑ c : Fin 3, (α c : ℝ)) = k + 1 := by
      have : (∑ c : Fin 3, α c) = k + 1 := hα
      exact_mod_cast this
    rw [hs, Nat.factorial_succ]
    push_cast; ring

/-- `α.fact` is positive. -/
theorem fact_pos (α : MI) : (0 : ℝ) < α.fact := by
  unfold MI.fact
  exact_mod_cast Finset.prod_pos fun i _ ↦ Nat.factorial_pos _

/-- **BCGJVY (2.30)**: `Σ_{r ∈ [3]^k} F(cnt r) = Σ_{|α| = k} k!/α! F(α)`. -/
theorem sum_tuples (k : ℕ) (F : MI → ℝ) :
    ∑ r : Fin k → Fin 3, F (cnt (List.ofFn r)) =
      ∑ p ∈ miPairs k, if p.1.abs = k ∧ p.2 = 0 then
        ((p.1.abs.factorial : ℝ) / p.1.fact) * F p.1 else 0 := by
  have hr : ∀ r : Fin k → Fin 3, F (cnt (List.ofFn r)) = ∑ p ∈ miPairs k,
      if p.1.abs = k ∧ p.2 = 0 then (if cnt (List.ofFn r) = p.1 then F p.1 else 0) else 0 := by
    intro r
    have hmem : (cnt (List.ofFn r), (0 : MI)) ∈ miPairs k := by
      rw [mem_miPairs, miabs_cnt]; simp [MI.abs]
    rw [Finset.sum_eq_single (cnt (List.ofFn r), (0 : MI))]
    · simp [miabs_cnt]
    · intro p _ hp
      split_ifs with h1 h2
      · exact absurd (Prod.ext h2.symm h1.2) hp
      · rfl
      · rfl
    · intro h; exact absurd hmem h
  rw [Finset.sum_congr rfl fun r _ ↦ hr r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · have e : ∑ r : Fin k → Fin 3, (if cnt (List.ofFn r) = p.1 then F p.1 else 0) =
        nTup k p.1 * F p.1 := by
      unfold nTup; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> simp
    rw [e]
    have h := nTup_fact k p.1 hp.1
    have hf := fact_pos p.1
    rw [hp.1, ← h]
    field_simp
  · simp

/-- Splitting index tuples: `Σ_{r ∈ [3]^{a+b}} F(r) = Σ_{s ∈ [3]^a} Σ_{t ∈ [3]^b} F(s t)`. -/
theorem sum_tuple_append {M : Type*} [AddCommMonoid M] (b : ℕ) :
    ∀ (a n : ℕ), n = a + b → ∀ F : List (Fin 3) → M,
      ∑ r : Fin n → Fin 3, F (List.ofFn r) =
        ∑ s : Fin a → Fin 3, ∑ t : Fin b → Fin 3, F (List.ofFn s ++ List.ofFn t) := by
  intro a
  induction a with
  | zero =>
    intro n hn F
    rw [zero_add] at hn
    subst hn
    simp
  | succ a ih =>
    intro n hn F
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨a + b, by omega⟩
    rw [WEAux.sum_tuple_succ m F, WEAux.sum_tuple_succ a
      (fun L ↦ ∑ t : Fin b → Fin 3, F (L ++ List.ofFn t))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ih m (by omega) (fun L ↦ F (c :: L))]
    rfl

/-! ### `Δⁿ` as a sum of coordinate derivatives -/

/-- For smooth `u`, differentiating its iterated Laplacian expands into a sum of coordinate
derivatives in which each Laplacian direction occurs twice. -/
theorem dXL_lapIter : ∀ (n : ℕ) {u : Vel 3 → ℝ}, ContDiff ℝ ∞ u → ∀ (l : List (Fin 3)) X,
    dXL l (lapIter n u) X =
      ∑ s : Fin n → Fin 3, dXL (List.ofFn s ++ List.ofFn s ++ l) u X := by
  intro n
  induction n with
  | zero => intro u hu l X; simp [lapIter]
  | succ n ih =>
    intro u hu l X
    have e : lapIter (n + 1) u = lapIter n (Δ u) := by
      simp only [lapIter, Function.iterate_succ_apply]
    rw [e, ih (LapAux.contDiff_laplacian hu)]
    have h2 := WEAux.sum_tuple_succ n (fun L ↦ dXL (L ++ L ++ l) u X)
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [WEAux.dXL_lap hu]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change dXL (c :: c :: (List.ofFn s ++ List.ofFn s ++ l)) u X = _
    refine dXL_perm hu ?_ X
    simp only [List.cons_append, List.append_assoc]
    exact (List.perm_middle).symm.cons c

/-- The iterated Laplacian of a smooth function is the sum of the coordinate derivatives indexed
by two copies of each direction tuple. -/
theorem lapIter_eq_sum (n : ℕ) {u : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u) (X : Vel 3) :
    lapIter n u X = ∑ s : Fin n → Fin 3, dXL (List.ofFn s ++ List.ofFn s) u X := by
  have h := dXL_lapIter n hu [] X
  simp only [List.append_nil] at h
  exact h

/-! ### Integration by parts with a weak decay hypothesis -/

variable (Wt : SpatialWeight)

/-- If `t < 1`, then the derivative of `WEAux.zeta` at `t` vanishes. -/
theorem deriv_zeta_eq_zero_of_lt {t : ℝ} (ht : t < 1) : deriv WEAux.zeta t = 0 := by
  have h1 : WEAux.zeta =ᶠ[nhds t] fun _ ↦ 1 := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact WEAux.zeta_of_le_one hx.le
  rw [h1.deriv_eq]; simp

/-- Eventually along `Filter.atTop` in the variable `n : ℕ`, `WEAux.cut Wt ((n : ℝ) + 1) X` equals
one and for every `v`, `dX v (WEAux.cut Wt ((n : ℝ) + 1)) X` vanishes. -/
theorem cut_eventually (X : Vel 3) : ∀ᶠ n : ℕ in Filter.atTop,
    WEAux.cut Wt ((n : ℝ) + 1) X = 1 ∧ ∀ v, dX v (WEAux.cut Wt ((n : ℝ) + 1)) X = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Wt.φ X)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hR : (0 : ℝ) < n + 1 := by positivity
  have hlt : Wt.φ X / (n + 1) < 1 := by
    rw [div_lt_one hR]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨WEAux.zeta_of_le_one hlt.le, fun v ↦ ?_⟩
  rw [WEAux.dX_cut, deriv_zeta_eq_zero_of_lt hlt, zero_mul]

/-- **Integration by parts in `X`** when `F ∂_vG`, `∂_vF G` and `F G / φ₁` are integrable (the
boundary terms are removed by the cutoff `ζ(φ₁/R)`, `|∇ζ(φ₁/R)| ≲ φ₁⁻¹`). -/
theorem ibp_w {F G : Vel 3 → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {v : Vel 3}
    (hv : ‖v‖ ≤ 1) (h1 : Integrable (fun X ↦ F X * dX v G X))
    (h2 : Integrable (fun X ↦ dX v F X * G X))
    (h3 : Integrable (fun X ↦ F X * G X / Wt.φ X)) :
    ∫ X, F X * dX v G X = -∫ X, dX v F X * G X := by
  obtain ⟨Cc, hCc0, hCc⟩ := WEAux.abs_dX_cut_le Wt
  have hR : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n ↦ by positivity
  have hχc : ∀ n : ℕ, ContDiff ℝ ∞ (WEAux.cut Wt ((n : ℝ) + 1)) := fun n ↦
    WEAux.contDiff_cut Wt _
  have hφ : ∀ X, 0 < Wt.φ X := WEAux.phi_pos Wt
  have hFc := hF.continuous
  have hGc := hG.continuous
  have hdF := (contDiff_dX hF v).continuous
  have hdG := (contDiff_dX hG v).continuous
  -- integrability at finite `R`
  have i1 : ∀ n : ℕ, Integrable fun X ↦ dX v (WEAux.cut Wt ((n : ℝ) + 1)) X * F X * G X := by
    intro n
    refine (h3.norm.const_mul Cc).mono' (((contDiff_dX (hχc n) v).continuous.mul hFc).mul
      hGc).aestronglyMeasurable (Filter.Eventually.of_forall fun X ↦ ?_)
    have h := hCc _ (hR n) X v hv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul,
      abs_of_pos (hφ X)]
    calc |dX v (WEAux.cut Wt ((n : ℝ) + 1)) X| * |F X| * |G X| ≤ Cc / Wt.φ X * |F X| * |G X| := by
          gcongr
      _ = Cc * (|F X| * |G X| / Wt.φ X) := by ring
  have i2 : ∀ n : ℕ, Integrable fun X ↦ WEAux.cut Wt ((n : ℝ) + 1) X * (dX v F X * G X) := by
    intro n
    refine h2.norm.mono' ((hχc n).continuous.mul (hdF.mul hGc)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (WEAux.cut_nonneg Wt _ X)]
    exact mul_le_of_le_one_left (abs_nonneg _) (WEAux.cut_le_one Wt _ X)
  -- the identity at finite `R`
  have hid : ∀ n : ℕ, ∫ X, WEAux.cut Wt ((n : ℝ) + 1) X * F X * dX v G X =
      -(∫ X, dX v (WEAux.cut Wt ((n : ℝ) + 1)) X * F X * G X) -
        ∫ X, WEAux.cut Wt ((n : ℝ) + 1) X * (dX v F X * G X) := by
    intro n
    have hc : HasCompactSupport (fun X ↦ WEAux.cut Wt ((n : ℝ) + 1) X * F X) :=
      (WEAux.hasCompactSupport_cut Wt (hR n)).mul_right
    have h := WEAux.ibp ((hχc n).mul hF) hG hc v
    have hd : ∀ X, dX v (fun X ↦ WEAux.cut Wt ((n : ℝ) + 1) X * F X) X * G X =
        dX v (WEAux.cut Wt ((n : ℝ) + 1)) X * F X * G X +
          WEAux.cut Wt ((n : ℝ) + 1) X * (dX v F X * G X) := fun X ↦ by
      rw [WEAux.dX_mul ((hχc n).differentiable (by simp)) (hF.differentiable (by simp)) v X]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hd), integral_add (i1 n) (i2 n)] at h
    rw [show (fun X ↦ WEAux.cut Wt ((n : ℝ) + 1) X * F X * dX v G X) =
      fun X ↦ (WEAux.cut Wt ((n : ℝ) + 1) X * F X) * dX v G X from rfl, h]
    ring
  -- the limits
  have L1 : Filter.Tendsto (fun n : ℕ ↦ ∫ X, WEAux.cut Wt ((n : ℝ) + 1) X * F X * dX v G X)
      Filter.atTop (nhds (∫ X, F X * dX v G X)) := by
    refine tendsto_integral_of_dominated_convergence (fun X ↦ ‖F X * dX v G X‖)
      (fun n ↦ (((hχc n).continuous.mul hFc).mul hdG).aestronglyMeasurable) h1.norm
      (fun n ↦ Filter.Eventually.of_forall fun X ↦ ?_)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul,
        abs_of_nonneg (WEAux.cut_nonneg Wt _ X)]
      exact mul_le_of_le_one_left (abs_nonneg _) (WEAux.cut_le_one Wt _ X)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_eventually Wt X] with n hn
      rw [hn.1, one_mul]
  have L2 : Filter.Tendsto (fun n : ℕ ↦ ∫ X, dX v (WEAux.cut Wt ((n : ℝ) + 1)) X * F X * G X)
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ X : Vel 3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun X ↦ Cc * ‖F X * G X / Wt.φ X‖)
      (fun n ↦ (i1 n).aestronglyMeasurable) (h3.norm.const_mul Cc)
      (fun n ↦ Filter.Eventually.of_forall fun X ↦ ?_)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    · have h := hCc _ (hR n) X v hv
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul,
        abs_of_pos (hφ X)]
      calc |dX v (WEAux.cut Wt ((n : ℝ) + 1)) X| * |F X| * |G X|
          ≤ Cc / Wt.φ X * |F X| * |G X| := by gcongr
        _ = Cc * (|F X| * |G X| / Wt.φ X) := by ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_eventually Wt X] with n hn
      rw [hn.2 v, zero_mul, zero_mul]
  have L3 : Filter.Tendsto (fun n : ℕ ↦ ∫ X, WEAux.cut Wt ((n : ℝ) + 1) X * (dX v F X * G X))
      Filter.atTop (nhds (∫ X, dX v F X * G X)) := by
    refine tendsto_integral_of_dominated_convergence (fun X ↦ ‖dX v F X * G X‖)
      (fun n ↦ (i2 n).aestronglyMeasurable) h2.norm
      (fun n ↦ Filter.Eventually.of_forall fun X ↦ ?_)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (WEAux.cut_nonneg Wt _ X)]
      exact mul_le_of_le_one_left (abs_nonneg _) (WEAux.cut_le_one Wt _ X)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_eventually Wt X] with n hn
      rw [hn.1, one_mul]
  have L4 := (L2.neg.sub L3)
  rw [neg_zero, zero_sub] at L4
  exact tendsto_nhds_unique L1 (L4.congr fun n ↦ (hid n).symm)

/-! ### The weights `⟨X⟩^η φ₁^N` -/

/-- Every spatial directional derivative in a direction of norm at most one of $\langle
X\rangle^\eta\phi^{M+1}$ is bounded by a constant times $\langle X\rangle^\eta\phi^M$. -/
theorem dX_wN_le (η : ℝ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X (v : Vel 3), ‖v‖ ≤ 1 →
    |dX v (fun X ↦ bracket X ^ η * Wt.φ X ^ (M + 1)) X| ≤ C * (bracket X ^ η * Wt.φ X ^ M) := by
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨|η| * max Cφ 0 + (M + 1) * C1, by positivity, fun X v hv ↦ ?_⟩
  have hJc := contDiff_bracket_rpow (E := Vel 3) η
  rw [WEAux.dX_mul (hJc.differentiable (by simp)) ((Wt.contDiff.pow _).differentiable (by simp)),
    WEAux.dX_pow (Wt.contDiff.differentiable (by simp))]
  have h1 := WEAux.abs_dX_bracket_rpow_le η X hv
  have h2 : |dX v Wt.φ X| ≤ C1 := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ Wt.φ X).le_opNorm v).trans
      ((mul_le_mul (hφ X).2.2 hv (norm_nonneg _) hC1).trans (by simp))
  have hJ := bracket_pos X
  have hφX := WEAux.phi_pos Wt X
  have hJη : 0 ≤ bracket X ^ η := Real.rpow_nonneg hJ.le _
  have hφC : Wt.φ X ≤ max Cφ 0 * bracket X :=
    (hφ X).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ.le)
  have hJ1 : bracket X ^ (η - 1) * bracket X = bracket X ^ η := by
    rw [Real.rpow_sub_one hJ.ne']; field_simp
  simp only [Nat.add_sub_cancel]
  have hφM : 0 ≤ Wt.φ X ^ M := pow_nonneg hφX.le _
  calc |dX v (fun X ↦ bracket X ^ η) X * Wt.φ X ^ (M + 1) +
        bracket X ^ η * ((↑(M + 1) : ℝ) * Wt.φ X ^ M * dX v Wt.φ X)|
      ≤ |η| * bracket X ^ (η - 1) * (max Cφ 0 * bracket X * Wt.φ X ^ M) +
          bracket X ^ η * ((M + 1) * Wt.φ X ^ M * C1) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hφX.le _), pow_succ]
          have : Wt.φ X ^ M * Wt.φ X ≤ max Cφ 0 * bracket X * Wt.φ X ^ M := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hφC hφM
          exact mul_le_mul h1 this (by positivity) (by positivity)
        · rw [abs_mul, abs_of_nonneg hJη, abs_mul, abs_mul, abs_of_nonneg hφM]
          push_cast
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ M + 1)]
          gcongr
    _ = (|η| * max Cφ 0 + (M + 1) * C1) * (bracket X ^ η * Wt.φ X ^ M) := by
        rw [← hJ1]; ring

/-! ### Weighted square-integrable functions of `X` -/

/-- `⟨X⟩^{η/2} φ₁^{|l|} ∂^l u ∈ L²` for every `l`. -/
def WReg (η : ℝ) (u : Vel 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ l : List (Fin 3),
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ l.length * dXL l u X) ^ 2) < ⊤

/-- Assume `f` is almost everywhere strongly measurable, `∀ X, 0 ≤ f X`, and
`∫⁻ X, ENNReal.ofReal (f X) < ⊤`. Then `f` is almost everywhere strongly measurable. -/
theorem integrable_of_lint {f : Vel 3 → ℝ} (hf : AEStronglyMeasurable f) (h0 : ∀ X, 0 ≤ f X)
    (h : ∫⁻ X, ENNReal.ofReal (f X) < ⊤) : Integrable f := by
  refine ⟨hf, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h0 _)]
  exact h

/-- If `WReg Wt η u`, then `fun X ↦ bracket X ^ η * (Wt.φ X ^ l.length * dXL l u X) ^ 2` is
integrable. -/
theorem WReg.integrable_sq {η : ℝ} {u : Vel 3 → ℝ} (hu : WReg Wt η u) (l : List (Fin 3)) :
    Integrable (fun X ↦ bracket X ^ η * (Wt.φ X ^ l.length * dXL l u X) ^ 2) :=
  integrable_of_lint ((contDiff_bracket_rpow η).continuous.mul
    (((Wt.contDiff.continuous.pow _).mul (contDiff_dXL hu.1 l).continuous).pow
    2)).aestronglyMeasurable
    (fun X ↦ mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (sq_nonneg _)) (hu.2 l)

/-- Products of two weighted derivatives are integrable. -/
theorem intP {η : ℝ} {u v : Vel 3 → ℝ} (hu : WReg Wt η u) (hv : WReg Wt η v)
    (p q : List (Fin 3)) {h : Vel 3 → ℝ} (hc : Continuous h) {M : ℝ} (hM : ∀ X, |h X| ≤ M) :
    Integrable (fun X ↦ bracket X ^ η * Wt.φ X ^ (p.length + q.length) * h X * dXL p u X *
      dXL q v X) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine (((hu.integrable_sq Wt p).add (hv.integrable_sq Wt q)).const_mul M).mono'
    (((((contDiff_bracket_rpow η).continuous.mul (Wt.contDiff.continuous.pow _)).mul hc).mul
      (contDiff_dXL hu.1 p).continuous).mul (contDiff_dXL hv.1 q).continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X ↦ ?_)
  have hJ := Real.rpow_nonneg (bracket_pos X).le η
  set a := Wt.φ X ^ p.length * dXL p u X
  set b := Wt.φ X ^ q.length * dXL q v X
  have e : bracket X ^ η * Wt.φ X ^ (p.length + q.length) * h X * dXL p u X * dXL q v X =
      bracket X ^ η * h X * (a * b) := by simp only [a, b]; rw [pow_add]; ring
  rw [Real.norm_eq_abs, e, abs_mul, abs_mul, abs_of_nonneg hJ]
  simp only [Pi.add_apply]
  have hab : |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  calc bracket X ^ η * |h X| * |a * b| ≤ bracket X ^ η * M * (a ^ 2 + b ^ 2) :=
      by gcongr; exact hM X
    _ = M * (bracket X ^ η * a ^ 2 + bracket X ^ η * b ^ 2) := by ring

/-- Assume `p.length + q.length = N`, `h` is continuous, `∀ X, |h X| ≤ M`, `WReg Wt η u`, and
`WReg Wt η v`. Then `fun X ↦ bracket X ^ η * Wt.φ X ^ N * h X * dXL p u X * dXL q v X` is
integrable. -/
theorem intP' {η : ℝ} {u v : Vel 3 → ℝ} (hu : WReg Wt η u) (hv : WReg Wt η v)
    (p q : List (Fin 3)) {N : ℕ} (hN : p.length + q.length = N) {h : Vel 3 → ℝ}
    (hc : Continuous h) {M : ℝ} (hM : ∀ X, |h X| ≤ M) :
    Integrable (fun X ↦ bracket X ^ η * Wt.φ X ^ N * h X * dXL p u X * dXL q v X) := by
  subst hN; exact intP Wt hu hv p q hc hM

/-- `dX (EuclideanSpace.single a 1) (dXL l u)` equals `dXL (a :: l) u`. -/
theorem dXL_cons' (a : Fin 3) (l : List (Fin 3)) (u : Vel 3 → ℝ) :
    dX (EuclideanSpace.single a 1) (dXL l u) = dXL (a :: l) u := rfl

/-- If `WReg Wt η u`, then `∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt m u X)` is finite.
-/
theorem WReg.lint_En {η : ℝ} {u : Vel 3 → ℝ} (hu : WReg Wt η u) (m : ℕ) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt m u X) < ⊤ := by
  have hpt : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt m u X) =
      ∑ j ∈ Finset.range (m + 1), ∑ r : Fin j → Fin 3,
        ENNReal.ofReal (bracket X ^ η *
          (Wt.φ X ^ (List.ofFn r).length * dXL (List.ofFn r) u X) ^ 2) := by
    intro X
    have hη := Real.rpow_nonneg (bracket_pos X).le η
    rw [FMAux.En, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun r _ ↦ by positivity]
    simp only [List.length_ofFn]
  simp_rw [hpt]
  have hm : ∀ j (r : Fin j → Fin 3), Measurable fun X ↦ ENNReal.ofReal (bracket X ^ η *
      (Wt.φ X ^ (List.ofFn r).length * dXL (List.ofFn r) u X) ^ 2) := fun j r ↦
    ENNReal.measurable_ofReal.comp (((contDiff_bracket_rpow η).continuous.mul
      (((Wt.contDiff.continuous.pow _).mul (contDiff_dXL hu.1 _).continuous).pow 2))).measurable
  rw [lintegral_finsetSum _ fun j _ ↦ Finset.measurable_sum _ fun r _ ↦ hm j r]
  refine ENNReal.sum_lt_top.2 fun j _ ↦ ?_
  rw [lintegral_finsetSum _ fun r _ ↦ hm j r]
  exact ENNReal.sum_lt_top.2 fun r _ ↦ hu.2 _

/-- The error density `⟨X⟩^η E_{m₁}(u)^{1/2} E_{m₂}(v)^{1/2}`. -/
def Jf (η : ℝ) (m₁ m₂ : ℕ) (u v : Vel 3 → ℝ) (X : Vel 3) : ℝ :=
  bracket X ^ η * (√(FMAux.En Wt m₁ u X) * √(FMAux.En Wt m₂ v X))

/-- `Jf Wt η m₁ m₂ u v X` is nonnegative. -/
theorem Jf_nonneg (η : ℝ) (m₁ m₂ : ℕ) (u v : Vel 3 → ℝ) (X : Vel 3) : 0 ≤ Jf Wt η m₁ m₂ u v X :=
  mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (by positivity)

/-- If `WReg Wt η u` and `WReg Wt η v`, then `Jf Wt η m₁ m₂ u v` is integrable. -/
theorem integrable_Jf {η : ℝ} {u v : Vel 3 → ℝ} (hu : WReg Wt η u) (hv : WReg Wt η v)
    (m₁ m₂ : ℕ) : Integrable (Jf Wt η m₁ m₂ u v) := by
  have hE : ∀ {w : Vel 3 → ℝ}, WReg Wt η w → ∀ m, Integrable (fun X ↦
      bracket X ^ η * FMAux.En Wt m w X) := fun {w} hw m ↦
    integrable_of_lint ((contDiff_bracket_rpow η).continuous.mul
      (FMAux.continuous_En Wt m hw.1)).aestronglyMeasurable (fun X ↦ mul_nonneg
        (Real.rpow_nonneg (bracket_pos X).le _) (FMAux.En_nonneg _ _ _ _)) (hw.lint_En Wt m)
  refine ((hE hu m₁).add (hE hv m₂)).mono' ((contDiff_bracket_rpow η).continuous.mul
    (((FMAux.continuous_En Wt m₁ hu.1).sqrt).mul
      (FMAux.continuous_En Wt m₂ hv.1).sqrt)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X ↦ ?_)
  have hJ := Real.rpow_nonneg (bracket_pos X).le η
  have h1 := FMAux.En_nonneg Wt m₁ u X
  have h2 := FMAux.En_nonneg Wt m₂ v X
  rw [Real.norm_eq_abs, abs_of_nonneg (Jf_nonneg Wt η m₁ m₂ u v X)]
  simp only [Jf, Pi.add_apply]
  have := Real.sq_sqrt h1; have := Real.sq_sqrt h2
  have hs : √(FMAux.En Wt m₁ u X) * √(FMAux.En Wt m₂ v X) ≤
      FMAux.En Wt m₁ u X + FMAux.En Wt m₂ v X := by
    nlinarith [sq_nonneg (√(FMAux.En Wt m₁ u X) - √(FMAux.En Wt m₂ v X)),
      Real.sqrt_nonneg (FMAux.En Wt m₁ u X), Real.sqrt_nonneg (FMAux.En Wt m₂ v X)]
  nlinarith [mul_le_mul_of_nonneg_left hs hJ]

/-- If `g` is integrable and `∀ X, |f X| ≤ g X`, then the absolute value of `∫ X, f X` is bounded
above by `∫ X, g X`. -/
theorem abs_int_le {f g : Vel 3 → ℝ} (hg : Integrable g) (h : ∀ X, |f X| ≤ g X) :
    |∫ X, f X| ≤ ∫ X, g X :=
  norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun X ↦ by
    rw [Real.norm_eq_abs]; exact h X)

/-- If `l.length ≤ m`, then the absolute value of `Wt.φ X ^ l.length * dXL l u X` is bounded above
by `√(FMAux.En Wt m u X)`. -/
theorem abs_phi_dXL_le_sqrt_En (u : Vel 3 → ℝ) (X : Vel 3) {l : List (Fin 3)} {m : ℕ}
    (hl : l.length ≤ m) : |Wt.φ X ^ l.length * dXL l u X| ≤ √(FMAux.En Wt m u X) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (FMAux.le_En Wt u X hl)

/-! ### Moving single derivatives between the two factors -/

/-- The integrand `⟨X⟩^η φ₁^N ∂^p u ∂^q v`. -/
def Qf (η : ℝ) (N : ℕ) (u v : Vel 3 → ℝ) (p q : List (Fin 3)) (X : Vel 3) : ℝ :=
  bracket X ^ η * Wt.φ X ^ N * dXL p u X * dXL q v X

/-- If `u` is smooth and `v` is smooth, then `∫ X, Qf Wt η N u v p q X` is the integral `∫ X, Qf
Wt η N u v p' q' X`. -/
theorem integral_Qf_perm {η : ℝ} (N : ℕ) {u v : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) {p p' q q' : List (Fin 3)} (hp : p.Perm p') (hq : q.Perm q') :
    ∫ X, Qf Wt η N u v p q X = ∫ X, Qf Wt η N u v p' q' X :=
  integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
    simp only [Qf]; rw [dXL_perm hu hp X, dXL_perm hv hq X])

local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-- The norm of `ê i` is bounded above by `1`. -/
theorem norm_single_le (i : Fin 3) : ‖(ê i)‖ ≤ 1 := by simp


/-- **One exchange** (two integrations by parts): moving `∂ᵢ` to `v` and `∂ⱼ` to `u` costs two
terms with a derivative on the weight. -/
theorem swap {η : ℝ} {u v : Vel 3 → ℝ} (hu : WReg Wt η u) (hv : WReg Wt η v) {M : ℕ} {Cw : ℝ}
    (hCw : ∀ X (e : Vel 3), ‖e‖ ≤ 1 →
      |dX e (fun X ↦ bracket X ^ η * Wt.φ X ^ (M + 1)) X| ≤ Cw * (bracket X ^ η * Wt.φ X ^ M))
    (p q : List (Fin 3)) (hM : p.length + q.length + 1 = M) (i j : Fin 3) :
    |(∫ X : Vel 3, Qf Wt η (M + 1) u v (i :: p) (j :: q) X) -
        ∫ X : Vel 3, Qf Wt η (M + 1) u v (j :: p) (i :: q) X| ≤
      2 * Cw * ∫ X : Vel 3, Jf Wt η (p.length + 1) q.length u v X := by
  set w : Vel 3 → ℝ := fun X ↦ bracket X ^ η * Wt.φ X ^ (M + 1) with hw
  have hwc : ContDiff ℝ ∞ w := (contDiff_bracket_rpow η).mul (Wt.contDiff.pow _)
  have hφ : ∀ X, 0 < Wt.φ X := WEAux.phi_pos Wt
  have hJ : ∀ X : Vel 3, 0 < bracket X ^ η := fun X ↦ Real.rpow_pos_of_pos (bracket_pos X) η
  have hden : ∀ X : Vel 3, 0 < bracket X ^ η * Wt.φ X ^ M := fun X ↦
      mul_pos (hJ X) (pow_pos (hφ X) _)
  have hdenc : Continuous fun X ↦ bracket X ^ η * Wt.φ X ^ M :=
    (contDiff_bracket_rpow η).continuous.mul (Wt.contDiff.continuous.pow _)
  -- the derivative of the weight
  set hd : Fin 3 → Vel 3 → ℝ := fun c X ↦ dX (ê c) w X / (bracket X ^ η * Wt.φ X ^ M) with hhd
  have hdc : ∀ c, Continuous (hd c) := fun c ↦
    (contDiff_dX hwc _).continuous.div hdenc fun X ↦ (hden X).ne'
  have hdb : ∀ c X, |hd c X| ≤ Cw := fun c X ↦ by
    simp only [hd]
    rw [abs_div, abs_of_pos (hden X), div_le_iff₀ (hden X)]
    exact hCw X _ (norm_single_le c)
  have hdw : ∀ c (X : Vel 3), dX (ê c) w X = bracket X ^ η * Wt.φ X ^ M * hd c X := fun c X ↦ by
    simp only [hd]; rw [mul_div_assoc']; exact (mul_div_cancel_left₀ _ (hden X).ne').symm
  have hAi : ContDiff ℝ ∞ (dXL (i :: p) u) := contDiff_dXL hu.1 _
  have hAj : ContDiff ℝ ∞ (dXL (j :: p) u) := contDiff_dXL hu.1 _
  have hBc : ContDiff ℝ ∞ (dXL q v) := contDiff_dXL hv.1 q
  have hpow : ∀ X, Wt.φ X ^ (M + 1) = Wt.φ X ^ M * Wt.φ X := fun X ↦ pow_succ _ _
  have one_c : Continuous fun _ : Vel 3 ↦ (1 : ℝ) := continuous_const
  have one_b : ∀ X : Vel 3, |(fun _ : Vel 3 ↦ (1 : ℝ)) X| ≤ 1 := fun X ↦ by simp
  have hcomm : ∀ X, dX (ê j) (dXL (i :: p) u) X = dX (ê i) (dXL (j :: p) u) X := fun X ↦
    dXL_perm hu.1 (List.Perm.swap i j p) X
  -- the integrable pieces
  have iA := intP' Wt hu hv (i :: p) (j :: q) (N := M + 1) (by simp; omega) one_c one_b
  have iB := intP' Wt hu hv (i :: j :: p) q (N := M + 1) (by simp; omega) one_c one_b
  have iC := intP' Wt hu hv (j :: p) (i :: q) (N := M + 1) (by simp; omega) one_c one_b
  have iDi := intP' Wt hu hv (i :: p) q (N := M) (by simp; omega) one_c one_b
  have iDj := intP' Wt hu hv (j :: p) q (N := M) (by simp; omega) one_c one_b
  have iE : ∀ (a c : Fin 3), Integrable fun X ↦
      bracket X ^ η * Wt.φ X ^ M * hd c X * dXL (a :: p) u X * dXL q v X := fun a c ↦
    intP' Wt hu hv (a :: p) q (by simp; omega) (hdc c) (hdb c)
  have hjb : ∀ X : Vel 3, bracket X ^ η * Wt.φ X ^ (M + 1) * 1 = w X := fun X ↦ by simp [w]
  have iW1 : Integrable fun X ↦ w X * dXL (j :: i :: p) u X * dXL q v X :=
    iB.congr (Filter.Eventually.of_forall fun X ↦ by
      simp only [w]; rw [dXL_perm hu.1 (List.Perm.swap j i p) X]; ring)
  have iW2 : Integrable fun X ↦ w X * dXL (i :: q) v X * dXL (j :: p) u X :=
    iC.congr (Filter.Eventually.of_forall fun X ↦ by simp only [w]; ring)
  -- first integration by parts (direction `j`)
  have I1 := ibp_w Wt (F := fun X ↦ w X * dXL (i :: p) u X) (G := dXL q v) (hwc.mul hAi) hBc
    (norm_single_le j)
    (iA.congr (Filter.Eventually.of_forall fun X ↦ by
      simp only [w, dXL_cons']; ring))
    (((iE i j).add iW1).congr
      (Filter.Eventually.of_forall fun X ↦ by
        simp only [Pi.add_apply]
        rw [WEAux.dX_mul (hwc.differentiable (by simp)) (hAi.differentiable (by simp)), hdw]
        simp only [w, dXL_cons']; ring))
    (iDi.congr (Filter.Eventually.of_forall fun X ↦ by
      simp only [w]; rw [hpow]; field_simp [(hφ X).ne']))
  -- second integration by parts (direction `i`)
  have I2 := ibp_w Wt (F := fun X ↦ w X * dXL q v X) (G := dXL (j :: p) u) (hwc.mul hBc) hAj
    (norm_single_le i)
    (iB.congr (Filter.Eventually.of_forall fun X ↦ by
      simp only [w, dXL_cons']
      rw [dXL_perm hu.1 (List.Perm.swap j i p) X]; ring))
    (((iE j i).add iC).congr
      (Filter.Eventually.of_forall fun X ↦ by
        simp only [Pi.add_apply]
        rw [WEAux.dX_mul (hwc.differentiable (by simp)) (hBc.differentiable (by simp)), hdw]
        simp only [w, dXL_cons']; ring))
    (iDj.congr (Filter.Eventually.of_forall fun X ↦ by
      simp only [w]; rw [hpow]; field_simp [(hφ X).ne']))
  -- assembling
  have hL : ∫ X : Vel 3, Qf Wt η (M + 1) u v (i :: p) (j :: q) X =
      -(∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ M * hd j X * dXL (i :: p) u X * dXL q v X) -
        ∫ X : Vel 3, w X * dXL (j :: i :: p) u X * dXL q v X := by
    have e1 : ∫ X : Vel 3, Qf Wt η (M + 1) u v (i :: p) (j :: q) X =
        ∫ X : Vel 3, (w X * dXL (i :: p) u X) * dX (ê j) (dXL q v) X :=
      integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
        simp only [Qf, w, dXL_cons'])
    have h' : ∫ X : Vel 3, dX (ê j) (fun X ↦ w X * dXL (i :: p) u X) X * dXL q v X =
        (∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ M * hd j X * dXL (i :: p) u X * dXL q v X) +
          ∫ X : Vel 3, w X * dXL (j :: i :: p) u X * dXL q v X := by
      rw [← integral_add (iE i j) iW1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      simp only
      rw [WEAux.dX_mul (hwc.differentiable (by simp)) (hAi.differentiable (by simp)), hdw]
      simp only [dXL_cons']; ring
    rw [e1, I1, h']; ring
  have hR : ∫ X : Vel 3, w X * dXL (j :: i :: p) u X * dXL q v X =
      -(∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ M * hd i X * dXL (j :: p) u X * dXL q v X) -
        ∫ X : Vel 3, w X * dXL (i :: q) v X * dXL (j :: p) u X := by
    have e1 : ∫ X : Vel 3, w X * dXL (j :: i :: p) u X * dXL q v X =
        ∫ X : Vel 3, (w X * dXL q v X) * dX (ê i) (dXL (j :: p) u) X :=
      integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
        simp only [dXL_cons']
        rw [dXL_perm hu.1 (List.Perm.swap j i p) X]; ring)
    have h' : ∫ X : Vel 3, dX (ê i) (fun X ↦ w X * dXL q v X) X * dXL (j :: p) u X =
        (∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ M * hd i X * dXL (j :: p) u X * dXL q v X) +
          ∫ X : Vel 3, w X * dXL (i :: q) v X * dXL (j :: p) u X := by
      rw [← integral_add (iE j i) iW2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      simp only
      rw [WEAux.dX_mul (hwc.differentiable (by simp)) (hBc.differentiable (by simp)), hdw]
      simp only [dXL_cons']; ring
    rw [e1, I2, h']; ring
  have hQ2 : ∫ X : Vel 3, Qf Wt η (M + 1) u v (j :: p) (i :: q) X =
      ∫ X : Vel 3, w X * dXL (i :: q) v X * dXL (j :: p) u X :=
    integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by simp only [Qf, w]; ring)
  have hJi := integrable_Jf Wt hu hv (p.length + 1) q.length
  have hb : ∀ (a c : Fin 3), |∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ M * hd c X * dXL (a :: p) u X *
      dXL q v X| ≤ Cw * ∫ X : Vel 3, Jf Wt η (p.length + 1) q.length u v X := by
    intro a c
    rw [← integral_const_mul]
    refine abs_int_le (hJi.const_mul Cw) fun X ↦ ?_
    have h1 := abs_phi_dXL_le_sqrt_En Wt u X (l := a :: p) (m := p.length + 1) (by simp)
    have h2 := abs_phi_dXL_le_sqrt_En Wt v X (l := q) (m := q.length) le_rfl
    simp only [List.length_cons] at h1
    have e : bracket X ^ η * Wt.φ X ^ M * hd c X * dXL (a :: p) u X * dXL q v X =
        bracket X ^ η * hd c X * ((Wt.φ X ^ (p.length + 1) * dXL (a :: p) u X) *
          (Wt.φ X ^ q.length * dXL q v X)) := by
      rw [← hM, pow_add, pow_add]; ring
    rw [e, abs_mul, abs_mul, abs_of_pos (hJ X), abs_mul]
    simp only [Jf]
    calc bracket X ^ η * |hd c X| * (|Wt.φ X ^ (p.length + 1) * dXL (a :: p) u X| *
          |Wt.φ X ^ q.length * dXL q v X|)
        ≤ bracket X ^ η * Cw * (√(FMAux.En Wt (p.length + 1) u X) *
          √(FMAux.En Wt q.length v X)) := by
          have hc := hdb c X
          have hJ0 := (hJ X).le
          have h12 := mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hc hJ0) h12 (by positivity)
            (mul_nonneg hJ0 ((abs_nonneg _).trans hc))
      _ = _ := by ring
  have b1 := hb i j
  have b2 := hb j i
  have e : (∫ X : Vel 3, Qf Wt η (M + 1) u v (i :: p) (j :: q) X) -
      ∫ X : Vel 3, Qf Wt η (M + 1) u v (j :: p) (i :: q) X =
      (∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ M * hd i X * dXL (j :: p) u X * dXL q v X) -
          ∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ M * hd j X * dXL (i :: p) u X * dXL q v X := by
    rw [hL, hR, hQ2]; ring
  refine (le_of_eq (congrArg abs e)).trans ((abs_sub _ _).trans ?_)
  linarith


/-- **Exchanging two index blocks** by `m` single exchanges. -/
theorem chain {η : ℝ} {u v : Vel 3 → ℝ} (hu : WReg Wt η u) (hv : WReg Wt η v) {M L : ℕ}
    (hML : M + 1 = 2 * L) {Cw : ℝ}
    (hCw : ∀ X (e : Vel 3), ‖e‖ ≤ 1 →
      |dX e (fun X ↦ bracket X ^ η * Wt.φ X ^ (M + 1)) X| ≤ Cw * (bracket X ^ η * Wt.φ X ^ M)) :
    ∀ (m : ℕ) (s t : List (Fin 3)), s.length = m → t.length = m → ∀ p q : List (Fin 3),
      p.length + m = L → q.length + m = L →
      |(∫ X : Vel 3, Qf Wt η (M + 1) u v (p ++ s) (q ++ t) X) -
          ∫ X : Vel 3, Qf Wt η (M + 1) u v (p ++ t) (q ++ s) X| ≤
        m * (2 * Cw * ∫ X : Vel 3, Jf Wt η L (L - 1) u v X) := by
  intro m
  induction m with
  | zero =>
    intro s t hs ht p q _ _
    rw [List.length_eq_zero_iff.1 hs, List.length_eq_zero_iff.1 ht]
    simp
  | succ m ih =>
    intro s t hs ht p q hp hq
    obtain ⟨i, s', rfl⟩ := List.exists_cons_of_length_eq_add_one hs
    obtain ⟨j, t', rfl⟩ := List.exists_cons_of_length_eq_add_one ht
    simp only [List.length_cons, add_left_inj] at hs ht
    have h1 := swap Wt hu hv hCw (p ++ s') (q ++ t') (by simp; omega) i j
    rw [show (p ++ s').length + 1 = L by simp; omega,
      show (q ++ t').length = L - 1 by simp; omega] at h1
    have h2 := ih s' t' hs ht (p ++ [j]) (q ++ [i]) (by simp; omega) (by simp; omega)
    have e1 : ∫ X : Vel 3, Qf Wt η (M + 1) u v (p ++ i :: s') (q ++ j :: t') X =
        ∫ X : Vel 3, Qf Wt η (M + 1) u v (i :: (p ++ s')) (j :: (q ++ t')) X :=
      integral_Qf_perm Wt _ hu.1 hv.1 List.perm_middle List.perm_middle
    have e2 : ∫ X : Vel 3, Qf Wt η (M + 1) u v (j :: (p ++ s')) (i :: (q ++ t')) X =
        ∫ X : Vel 3, Qf Wt η (M + 1) u v (p ++ [j] ++ s') (q ++ [i] ++ t') X :=
      integral_Qf_perm Wt _ hu.1 hv.1 (by simp [List.perm_middle.symm])
        (by simp [List.perm_middle.symm])
    have e3 : ∫ X : Vel 3, Qf Wt η (M + 1) u v (p ++ [j] ++ t') (q ++ [i] ++ s') X =
        ∫ X : Vel 3, Qf Wt η (M + 1) u v (p ++ j :: t') (q ++ i :: s') X := by simp
    rw [e1]
    rw [e2] at h1
    rw [e3] at h2
    have hJ0 : 0 ≤ ∫ X : Vel 3, Jf Wt η L (L - 1) u v X :=
      integral_nonneg fun X ↦ Jf_nonneg Wt η _ _ u v X
    have hCw0 : 0 ≤ Cw := by
      have h := hCw 0 0 (by simp)
      have hP : 0 < bracket (0 : Vel 3) ^ η * Wt.φ 0 ^ M :=
        mul_pos (Real.rpow_pos_of_pos (bracket_pos _) _) (pow_pos (WEAux.phi_pos Wt 0) _)
      by_contra hc
      push Not at hc
      nlinarith [mul_neg_of_neg_of_pos hc hP,
        abs_nonneg (dX (0 : Vel 3) (fun X ↦ bracket X ^ η * Wt.φ X ^ (M + 1)) 0)]
    calc _ ≤ |(∫ X : Vel 3, Qf Wt η (M + 1) u v (i :: (p ++ s')) (j :: (q ++ t')) X) -
            ∫ X : Vel 3, Qf Wt η (M + 1) u v (p ++ [j] ++ s') (q ++ [i] ++ t') X| +
          |(∫ X : Vel 3, Qf Wt η (M + 1) u v (p ++ [j] ++ s') (q ++ [i] ++ t') X) -
            ∫ X : Vel 3, Qf Wt η (M + 1) u v (p ++ j :: t') (q ++ i :: s') X| := abs_sub_le _ _ _
      _ ≤ 2 * Cw * (∫ X : Vel 3, Jf Wt η L (L - 1) u v X) +
          m * (2 * Cw * ∫ X : Vel 3, Jf Wt η L (L - 1) u v X) := add_le_add h1 h2
      _ = _ := by push_cast; ring


/-- **(7.8) for functions of `X`**: `∫ ⟨X⟩^η φ₁^{4n} Δⁿu Δⁿv` equals
`Σ_{|α| = 2n} (2n)!/α! ∫ ⟨X⟩^η φ₁^{4n} ∂^αu ∂^αv` up to
`C ∫ ⟨X⟩^η E_{2n}(u)^{1/2} E_{2n−1}(v)^{1/2}` (`(2.30)` and `n` exchanges per pair of index
tuples). -/
theorem lap_pair (η : ℝ) (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Vel 3 → ℝ,
    WReg Wt η u → WReg Wt η v →
    |(∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ (4 * n) * lapIter n u X * lapIter n v X) -
      ∑ p ∈ miPairs (2 * n), (if p.1.abs = 2 * n ∧ p.2 = 0 then
        ((p.1.abs.factorial : ℝ) / p.1.fact) * ∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ (4 * n) *
          dXL (lX p.1) u X * dXL (lX p.1) v X else 0)| ≤
      C * ∫ X : Vel 3, Jf Wt η (2 * n) (2 * n - 1) u v X := by
  obtain ⟨Cw, hCw0, hCw⟩ := dX_wN_le Wt η (4 * n - 1)
  have hM : 4 * n - 1 + 1 = 4 * n := by omega
  rw [hM] at hCw
  refine ⟨(3 : ℝ) ^ n * 3 ^ n * (n * (2 * Cw)), by positivity, fun u v hu hv ↦ ?_⟩
  have one_c : Continuous fun _ : Vel 3 ↦ (1 : ℝ) := continuous_const
  have one_b : ∀ X : Vel 3, |(fun _ : Vel 3 ↦ (1 : ℝ)) X| ≤ 1 := fun X ↦ by simp
  have iQ : ∀ a b : List (Fin 3), a.length + b.length = 4 * n →
      Integrable (Qf Wt η (4 * n) u v a b) := fun a b hab ↦
    (intP' Wt hu hv a b hab one_c one_b).congr (Filter.Eventually.of_forall fun X ↦ by
      simp only [Qf, mul_one])
  -- the left side as a double sum
  have hA : (∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ (4 * n) * lapIter n u X * lapIter n v X) =
      ∑ S : Fin n → Fin 3, ∑ T : Fin n → Fin 3, ∫ X : Vel 3, Qf Wt η (4 * n) u v
        (List.ofFn S ++ List.ofFn S) (List.ofFn T ++ List.ofFn T) X := by
    have hpt : ∀ X : Vel 3, bracket X ^ η * Wt.φ X ^ (4 * n) * lapIter n u X * lapIter n v X =
        ∑ S : Fin n → Fin 3, ∑ T : Fin n → Fin 3, Qf Wt η (4 * n) u v
          (List.ofFn S ++ List.ofFn S) (List.ofFn T ++ List.ofFn T) X := by
      intro X
      rw [lapIter_eq_sum n hu.1, lapIter_eq_sum n hv.1, mul_assoc, Finset.sum_mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp only [Qf]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum _ fun S _ ↦ integrable_finsetSum _ fun T _ ↦ iQ _ _ (by simp; ring)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    exact integral_finsetSum _ fun T _ ↦ iQ _ _ (by simp; ring)
  -- the right side as a double sum
  have hB : (∑ p ∈ miPairs (2 * n), (if p.1.abs = 2 * n ∧ p.2 = 0 then
        ((p.1.abs.factorial : ℝ) / p.1.fact) * ∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ (4 * n) *
          dXL (lX p.1) u X * dXL (lX p.1) v X else 0)) =
      ∑ S : Fin n → Fin 3, ∑ T : Fin n → Fin 3, ∫ X : Vel 3, Qf Wt η (4 * n) u v
        (List.ofFn S ++ List.ofFn T) (List.ofFn S ++ List.ofFn T) X := by
    rw [← sum_tuples (2 * n) (fun α ↦ ∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ (4 * n) *
      dXL (lX α) u X * dXL (lX α) v X)]
    have e : ∀ r : Fin (2 * n) → Fin 3, (∫ X : Vel 3, bracket X ^ η * Wt.φ X ^ (4 * n) *
        dXL (lX (cnt (List.ofFn r))) u X * dXL (lX (cnt (List.ofFn r))) v X) =
        ∫ X : Vel 3, Qf Wt η (4 * n) u v (List.ofFn r) (List.ofFn r) X := fun r ↦
      integral_Qf_perm Wt _ hu.1 hv.1 (perm_lX_cnt _).symm (perm_lX_cnt _).symm
    simp_rw [e]
    exact sum_tuple_append n n (2 * n) (by ring)
      (fun l ↦ ∫ X : Vel 3, Qf Wt η (4 * n) u v l l X)
  rw [hA, hB, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hJ0 : 0 ≤ ∫ X : Vel 3, Jf Wt η (2 * n) (2 * n - 1) u v X :=
    integral_nonneg fun X ↦ Jf_nonneg Wt η _ _ u v X
  have hterm : ∀ S T : Fin n → Fin 3,
      |(∑ T' : Fin n → Fin 3, ∫ X : Vel 3, Qf Wt η (4 * n) u v
        (List.ofFn S ++ List.ofFn S) (List.ofFn T' ++ List.ofFn T') X) -
        ∑ T' : Fin n → Fin 3, ∫ X : Vel 3, Qf Wt η (4 * n) u v
          (List.ofFn S ++ List.ofFn T') (List.ofFn S ++ List.ofFn T') X| ≤
        ∑ _T' : Fin n → Fin 3, n * (2 * Cw * ∫ X : Vel 3, Jf Wt η (2 * n) (2 * n - 1) u v X) := by
    intro S _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
    have h := chain Wt hu hv (M := 4 * n - 1) (L := 2 * n) (by omega) (by rw [hM]; exact hCw)
      n (List.ofFn S) (List.ofFn T) (by simp) (by simp) (List.ofFn S) (List.ofFn T)
      (by simp; ring) (by simp; ring)
    rw [hM] at h
    rwa [integral_Qf_perm Wt _ hu.1 hv.1 (List.Perm.refl (List.ofFn S ++ List.ofFn T))
      (List.perm_append_comm : (List.ofFn T ++ List.ofFn S).Perm _)] at h
  calc ∑ S : Fin n → Fin 3, |(∑ T : Fin n → Fin 3, ∫ X : Vel 3, Qf Wt η (4 * n) u v
        (List.ofFn S ++ List.ofFn S) (List.ofFn T ++ List.ofFn T) X) -
        ∑ T : Fin n → Fin 3, ∫ X : Vel 3, Qf Wt η (4 * n) u v
          (List.ofFn S ++ List.ofFn T) (List.ofFn S ++ List.ofFn T) X|
      ≤ ∑ _S : Fin n → Fin 3, ∑ _T : Fin n → Fin 3,
          n * (2 * Cw * ∫ X : Vel 3, Jf Wt η (2 * n) (2 * n - 1) u v X) :=
        Finset.sum_le_sum fun S _ ↦ hterm S S
    _ = _ := by simp; ring

end TopIBP

end Background

end KineticTheory.Implosion
