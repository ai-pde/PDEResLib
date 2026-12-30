import PDEResLib.KineticTheory.Implosion.SelfSimilar.ErrorsClosedForm

/-!
# Weighted Leibniz bounds and the error bounds (BCGJVY App. A.1, (A.4)–(A.5))

Part of `KineticTheory/Implosion/SelfSimilar/All.lean`. Weighted Leibniz bounds, derivatives of
`1/g`, the cut-off error, uniformization of bounds, iterated derivatives of compositions and
gradients, and (A.4)–(A.5) (`errorC_errorU_deriv_le`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

open PDEResLib (bracket bracket_le_of_norm_le bracket_pos bracket_rpow_sub_nat norm_lt_bracket)

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion

/-! ### Weighted Leibniz bounds -/

section Leibniz

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Summing the binomial Leibniz bound with geometric weights. -/
theorem sum_choose_bound (n : ℕ) {a b : ℕ → ℝ} {A B t : ℝ}
    (ha : ∀ i ≤ n, 0 ≤ a i ∧ a i ≤ A * t ^ i) (hb : ∀ i ≤ n, 0 ≤ b i ∧ b i ≤ B * t ^ i) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ 2 ^ n * A * B * t ^ n := by
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B * t ^ n) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hin : i ≤ n := by simp at hi; omega
        obtain ⟨ha0, ha1⟩ := ha i hin
        obtain ⟨hb0, hb1⟩ := hb (n - i) (by omega)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc a i * b (n - i) ≤ (A * t ^ i) * (B * t ^ (n - i)) :=
              mul_le_mul ha1 hb1 hb0 (ha0.trans ha1)
          _ = A * B * t ^ n := by
              rw [show A * t ^ i * (B * t ^ (n - i)) = A * B * (t ^ i * t ^ (n - i)) by ring,
                ← pow_add, Nat.add_sub_cancel' hin]
    _ = 2 ^ n * A * B * t ^ n := by
        rw [← Finset.sum_mul]
        have h2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [h2]; ring

/-- Leibniz bound for a product of scalar functions with geometric derivative bounds. -/
theorem norm_iteratedFDeriv_mul_le_geom {f g : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (X : Vel 3) (n : ℕ) {A B t : ℝ}
    (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f X‖ ≤ A * t ^ i)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g X‖ ≤ B * t ^ i) :
    ‖iteratedFDeriv ℝ n (fun Y ↦ f Y * g Y) X‖ ≤ 2 ^ n * A * B * t ^ n :=
  (norm_iteratedFDeriv_mul_le hf hg X (by exact_mod_cast le_top)).trans
    (sum_choose_bound n (fun i hi ↦ ⟨norm_nonneg _, hA i hi⟩)
      (fun i hi ↦ ⟨norm_nonneg _, hB i hi⟩))

/-- Leibniz bound for `f • g`. -/
theorem norm_iteratedFDeriv_smul_le_geom {f : Vel 3 → ℝ} {g : Vel 3 → F} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (X : Vel 3) (n : ℕ) {A B t : ℝ}
    (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f X‖ ≤ A * t ^ i)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g X‖ ≤ B * t ^ i) :
    ‖iteratedFDeriv ℝ n (fun Y ↦ f Y • g Y) X‖ ≤ 2 ^ n * A * B * t ^ n :=
  (norm_iteratedFDeriv_smul_le hf hg X (by exact_mod_cast le_top)).trans
    (sum_choose_bound n (fun i hi ↦ ⟨norm_nonneg _, hA i hi⟩)
      (fun i hi ↦ ⟨norm_nonneg _, hB i hi⟩))

/-- Leibniz bound for the evaluation `L(Y) (v(Y))`. -/
theorem norm_iteratedFDeriv_apply_le_geom {L : Vel 3 → F →L[ℝ] G} {v : Vel 3 → F}
    (hL : ContDiff ℝ ∞ L) (hv : ContDiff ℝ ∞ v) (X : Vel 3) (n : ℕ) {A B t : ℝ}
    (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i L X‖ ≤ A * t ^ i)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i v X‖ ≤ B * t ^ i) :
    ‖iteratedFDeriv ℝ n (fun Y ↦ L Y (v Y)) X‖ ≤ 2 ^ n * A * B * t ^ n :=
  ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).norm_iteratedFDeriv_le_of_bilinear_of_le_one hL hv X
    (by exact_mod_cast le_top) ContinuousLinearMap.norm_id_le).trans
    (sum_choose_bound n (fun i hi ↦ ⟨norm_nonneg _, hA i hi⟩)
      (fun i hi ↦ ⟨norm_nonneg _, hB i hi⟩))

end Leibniz

/-- `fderiv (g⁻¹) = −g⁻² ∇g`. -/
theorem fderiv_inv_fun {g : Vel 3 → ℝ} (hg : Differentiable ℝ g) (hg0 : ∀ Y, g Y ≠ 0) :
    fderiv ℝ (fun Y ↦ (g Y)⁻¹) = fun Y ↦ (-((g Y)⁻¹ * (g Y)⁻¹)) • fderiv ℝ g Y := by
  funext Y
  refine (((hasFDerivAt_inv (hg0 Y)).comp Y (hg Y).hasFDerivAt).congr_fderiv ?_).fderiv
  ext v
  simp [mul_comm, pow_two]

/-- **Derivatives of `1/g`**: if `|∇ʲg(X)| ≤ G g(X) tʲ` for `1 ≤ j ≤ n`, then
`|∇ʲ(1/g)(X)| ≤ K g(X)⁻¹ tʲ` for `j ≤ n`, with `K` depending only on `n, G`. -/
theorem norm_iteratedFDeriv_inv_le (n : ℕ) (G : ℝ) (hG : 0 ≤ G) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (g : Vel 3 → ℝ), ContDiff ℝ ∞ g → (∀ Y, 0 < g Y) → ∀ (X : Vel 3) (t : ℝ), 0 ≤ t →
      (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j g X‖ ≤ G * g X * t ^ j) →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun Y ↦ (g Y)⁻¹) X‖ ≤ K * (g X)⁻¹ * t ^ j := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun g _ hpos X t _ _ j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos X))]
    simp
  | succ n ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    refine ⟨K + 4 ^ n * K * K * G, by positivity, fun g hg hpos X t ht hgb j hj ↦ ?_⟩
    have hgb' : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j g X‖ ≤ G * g X * t ^ j :=
      fun j h1 h2 ↦ hgb j h1 (by omega)
    have hgX := hpos X
    have hw : 0 ≤ (g X)⁻¹ * t ^ j := by positivity
    rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
    · calc _ ≤ K * (g X)⁻¹ * t ^ j := hK g hg hpos X t ht hgb' j (by omega)
        _ ≤ (K + 4 ^ n * K * K * G) * (g X)⁻¹ * t ^ j := by
            rw [mul_assoc, mul_assoc]; gcongr; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n,
              mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n) hK0)
              hK0) hG]
    obtain rfl : j = n + 1 := by omega
    have hg0 : ∀ Y, g Y ≠ 0 := fun Y ↦ (hpos Y).ne'
    have hh : ContDiff ℝ ∞ (fun Y ↦ (g Y)⁻¹) := hg.inv hg0
    rw [← norm_iteratedFDeriv_fderiv, fderiv_inv_fun (hg.differentiable (by simp)) hg0]
    have hhh : ContDiff ℝ ∞ (fun Y ↦ -((g Y)⁻¹ * (g Y)⁻¹)) := (hh.mul hh).neg
    have hdg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by exact_mod_cast le_top)
    -- bounds on `−g⁻²` and `∇g`
    have h1 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun Y ↦ -((g Y)⁻¹ * (g Y)⁻¹)) X‖ ≤
        (2 ^ n * K * K * (g X)⁻¹ * (g X)⁻¹) * t ^ i := by
      intro i hi
      change ‖iteratedFDeriv ℝ i (-(fun Y ↦ (g Y)⁻¹ * (g Y)⁻¹)) X‖ ≤ _
      rw [iteratedFDeriv_neg_apply, norm_neg]
      have := norm_iteratedFDeriv_mul_le_geom hh hh X i
        (fun a ha ↦ hK g hg hpos X t ht hgb' a (by omega))
        (fun a ha ↦ hK g hg hpos X t ht hgb' a (by omega))
      refine this.trans ?_
      have : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
      have h0 : 0 ≤ K * (g X)⁻¹ * (K * (g X)⁻¹) * t ^ i := by positivity
      nlinarith
    have h2 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fderiv ℝ g) X‖ ≤ (G * g X * t) * t ^ i := by
      intro i hi
      rw [norm_iteratedFDeriv_fderiv]
      calc _ ≤ G * g X * t ^ (i + 1) := hgb (i + 1) (by omega) (by omega)
        _ = _ := by ring
    have := norm_iteratedFDeriv_smul_le_geom hhh hdg X n h1 h2
    refine this.trans ?_
    have e : 2 ^ n * (2 ^ n * K * K * (g X)⁻¹ * (g X)⁻¹) * (G * g X * t) * t ^ n =
        4 ^ n * K * K * G * (g X)⁻¹ * t ^ (n + 1) := by
      rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num, pow_succ]
      field_simp
    rw [e]
    have : 0 ≤ K * (g X)⁻¹ * t ^ (n + 1) := by positivity
    nlinarith

namespace Background

variable (B : Background)

/-- `∂_s R_s^{−r+1} = c̄_v R_s^{−r+1}`. -/
theorem hasDerivAt_Rs_rpow (s : ℝ) :
    HasDerivAt (fun t ↦ B.Rs (s + t) ^ (-B.r + 1)) (B.cv * B.Rs s ^ (-B.r + 1)) 0 := by
  have hR0 : 0 < B.R0 := by linarith [B.one_le_R0]
  have hr : B.r ≠ 0 := by have := B.P.one_lt_r; simp only [Background.r]; linarith
  have e : ∀ t, B.Rs (s + t) ^ (-B.r + 1) =
      B.R0 ^ (-B.r + 1) * Real.exp ((s + t) / B.r * (-B.r + 1)) := by
    intro t
    rw [Rs, Real.mul_rpow hR0.le (Real.exp_pos _).le, ← Real.exp_mul]
  simp_rw [e]
  have h := ((((hasDerivAt_shift s).div_const B.r).mul_const (-B.r + 1)).exp).const_mul
    (B.R0 ^ (-B.r + 1))
  refine h.congr_deriv ?_
  rw [show B.Rs s = B.Rs (s + 0) by simp, e 0]
  simp only [cv, add_zero]
  field_simp
  ring

/-- `t ↦ R_{s+t}⁻¹ (X + t a)` has derivative `R_s⁻¹ (a − c̄_x X)` at `0`. -/
theorem hasDerivAt_cutoffArg (s : ℝ) (X a : Vel 3) :
    HasDerivAt (fun t ↦ (B.Rs (s + t))⁻¹ • (X + t • a)) ((B.Rs s)⁻¹ • (a - B.cx • X)) 0 := by
  have e : ∀ t, (B.Rs (s + t))⁻¹ = B.R0⁻¹ * Real.exp (-((s + t) / B.r)) := by
    intro t; rw [Rs, mul_inv, Real.exp_neg]
  simp_rw [e]
  have h1 : HasDerivAt (fun t ↦ B.R0⁻¹ * Real.exp (-((s + t) / B.r)))
      (B.R0⁻¹ * (Real.exp (-((s + 0) / B.r)) * -(1 / B.r))) 0 :=
    (((hasDerivAt_shift s).div_const B.r).neg.exp).const_mul _
  refine (h1.smul (hasDerivAt_line X a)).congr_deriv ?_
  rw [show (B.Rs s)⁻¹ = (B.Rs (s + 0))⁻¹ by simp, e 0]
  simp only [add_zero, zero_smul, cx]
  module

/-- **The cut-off error** (BCGJVY, proof of Lemma A.1): with `R = R_s`, `b = R^{−r+1}`,
`C̄_s E_C = ⅓ b (1 − χ_R) ∇·Ū + (C̄ − b) R⁻¹ ∇χ(X/R)·Ū`. -/
theorem Cs_mul_errorC (s : ℝ) (X : Vel 3) :
    B.Cs s X * B.errorC s X =
      1 / 3 * B.Rs s ^ (-B.r + 1) * (1 - B.χ ((B.Rs s)⁻¹ • X)) * div3 B.Ubar X +
        (soundField B.P.C X - B.Rs s ^ (-B.r + 1)) *
          ((B.Rs s)⁻¹ * fderiv ℝ B.χ ((B.Rs s)⁻¹ • X) (B.Ubar X)) := by
  have hC := (B.Cs_pos s X).ne'
  set a := B.cx • X + B.Ubar X with ha
  set R := B.Rs s
  set b := R ^ (-B.r + 1)
  -- the derivative along the line, computed in two ways
  have hl : HasDerivAt (fun t : ℝ ↦ (s + t, X + t • a)) (1, a) 0 :=
    (hasDerivAt_shift s).prodMk (hasDerivAt_line X a)
  have hpt : ((s, X) : ℝ × Vel 3) = (s + 0, X + (0 : ℝ) • a) := by simp
  have h1' := (B.hasFDerivAt_Cs s X).comp_hasDerivAt_of_eq 0 hl hpt
  have h1 : HasDerivAt (fun t : ℝ ↦ B.Cs (s + t) (X + t • a)) (B.cdot0 s X) 0 := h1'
  have hCb : HasFDerivAt (soundField B.P.C) (fderiv ℝ (soundField B.P.C) X) X :=
    ((B.P.contDiff_sound.differentiable (by simp)) X).hasFDerivAt
  have hχd : ∀ Y, HasFDerivAt B.χ (fderiv ℝ B.χ Y) Y := fun Y ↦
    ((B.contDiff_χ.differentiable (by simp)) Y).hasFDerivAt
  have hz := B.hasDerivAt_cutoffArg s X a
  have hz0 : (B.Rs (s + 0))⁻¹ • (X + (0 : ℝ) • a) = R⁻¹ • X := by simp [R]
  have hχt : HasDerivAt (fun t ↦ B.χ ((B.Rs (s + t))⁻¹ • (X + t • a)))
      (fderiv ℝ B.χ (R⁻¹ • X) (R⁻¹ • (a - B.cx • X))) 0 :=
    (hχd _).comp_hasDerivAt_of_eq 0 hz hz0.symm
  have hCt : HasDerivAt (fun t : ℝ ↦ soundField B.P.C (X + t • a))
      (fderiv ℝ (soundField B.P.C) X a) 0 := by
    have h := hCb.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line X a) (by simp)
    exact h
  have h2 := (hCt.mul hχt).add ((B.hasDerivAt_Rs_rpow s).mul
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hχt))
  have e2 : (fun t ↦ B.Cs (s + t) (X + t • a)) = fun t ↦
      soundField B.P.C (X + t • a) * B.χ ((B.Rs (s + t))⁻¹ • (X + t • a)) +
        B.Rs (s + t) ^ (-B.r + 1) * (1 - B.χ ((B.Rs (s + t))⁻¹ • (X + t • a))) := rfl
  rw [e2] at h1
  have hc0 := h1.unique h2
  simp only [Pi.sub_apply, zero_smul, add_zero] at hc0
  -- the Euler equation for the sound speed
  have hsound := B.P.euler_sound X
  have hUb : B.Ubar = velField B.P.U := rfl
  have hax : a - B.cx • X = B.Ubar X := by rw [ha]; abel
  rw [hax] at hc0
  have hCs : B.Cs s X = soundField B.P.C X * B.χ (R⁻¹ • X) + b * (1 - B.χ (R⁻¹ • X)) := rfl
  have e3 : B.Cs s X * ((B.Cs s X)⁻¹ * B.cdot0 s X + 1 / 3 * div3 B.Ubar X - B.cv) =
      B.cdot0 s X + B.Cs s X * (1 / 3 * div3 B.Ubar X - B.cv) := by field_simp; ring
  rw [errorC_formula, e3, hc0, hCs, map_smul, smul_eq_mul]
  simp only [ha, hUb, cx, cv, r] at hsound ⊢
  linear_combination B.χ (R⁻¹ • X) * hsound

/-- Uniform-in-`R₀` bounds on finitely many derivatives of `C̄_s`. -/
theorem Cs_deriv_le_uniform (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, 1 ≤ j → j ≤ n →
    ∀ (R0 : ℝ) (h : 1 ≤ R0) (s : ℝ), 0 ≤ s → ∀ X,
      ‖iteratedFDeriv ℝ j ((B.withR0 R0 h).Cs s) X‖ ≤ C * bracket X ^ (-B.r + 1 - j) := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun j h1 h2 ↦ by omega⟩
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC'⟩ := B.Cs_deriv_le (n + 1) (by omega)
    refine ⟨max C C', le_max_of_le_left hC0, fun j h1 h2 R0 h s hs X ↦ ?_⟩
    have hw : 0 ≤ bracket X ^ (-B.r + 1 - j) := (Real.rpow_pos_of_pos (bracket_pos X) _).le
    rcases Nat.lt_or_ge j (n + 1) with hj | hj
    · exact (hC j h1 (by omega) R0 h s hs X).trans (by gcongr; exact le_max_left _ _)
    · obtain rfl : j = n + 1 := by omega
      exact (hC' R0 h s hs X).trans (by gcongr; exact le_max_right _ _)

end Background

/-- Uniformization of finitely many bounds. -/
theorem exists_uniform_bound {α : Type*} (P w : ℕ → α → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (h : ∀ i, ∃ K : ℝ, ∀ a, P i a ≤ K * w i a) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ n, ∀ a, P i a ≤ K * w i a := by
  induction n with
  | zero =>
    obtain ⟨K, hK⟩ := h 0
    refine ⟨max K 0, le_max_right _ _, fun i hi a ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hK a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _ _))
  | succ n ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    obtain ⟨K', hK'⟩ := h (n + 1)
    refine ⟨max K K', le_max_of_le_left hK0, fun i hi a ↦ ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · exact (hK i (by omega) a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _ _))
    · obtain rfl : i = n + 1 := by omega
      exact (hK' a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw _ _))

/-- Derivatives of `f(Y/R)`. -/
theorem norm_iteratedFDeriv_comp_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vel 3 → F} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 < R) (j : ℕ) (X : Vel 3) :
    ‖iteratedFDeriv ℝ j (fun Y ↦ f (R⁻¹ • Y)) X‖ ≤ ‖iteratedFDeriv ℝ j f (R⁻¹ • X)‖ * R⁻¹ ^ j := by
  have h := (R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)).iteratedFDeriv_comp_right hf X
    (i := j) (by exact_mod_cast le_top)
  have e : iteratedFDeriv ℝ j (fun Y ↦ f (R⁻¹ • Y)) X =
      (iteratedFDeriv ℝ j f (R⁻¹ • X)).compContinuousLinearMap
        (fun _ ↦ R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)) := h
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  calc ‖R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)‖ ≤ ‖R⁻¹‖ * ‖ContinuousLinearMap.id ℝ (Vel 3)‖ :=
        (norm_smul _ _).le
    _ ≤ R⁻¹ * 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        gcongr; exact ContinuousLinearMap.norm_id_le
    _ = R⁻¹ := mul_one _

/-- The trace functional `L ↦ Σᵢ (L eᵢ)ᵢ`. -/
def traceCLM : (Vel 3 →L[ℝ] Vel 3) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : Vel 3 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (Vel 3) (EuclideanSpace.single i (1 : ℝ)))

/-- The divergence as the trace of the Jacobian. -/
theorem div3_eq_traceCLM (U : Vel 3 → Vel 3) (X : Vel 3) :
    div3 U X = traceCLM (fderiv ℝ U X) := by
  simp [div3, traceCLM]

/-- Derivatives of a constant. -/
theorem norm_iteratedFDeriv_const_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (a : ℕ) (X : Vel 3) {t : ℝ} (ht : 0 ≤ t) :
    ‖iteratedFDeriv ℝ a (fun _ : Vel 3 ↦ c) X‖ ≤ ‖c‖ * t ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [iteratedFDeriv_const_of_ne ha.ne']; simp only [Pi.zero_apply, norm_zero]; positivity

/-- Derivatives of a difference. -/
theorem norm_iteratedFDeriv_sub_le' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℕ) (X : Vel 3) :
    ‖iteratedFDeriv ℝ a (fun Y ↦ f Y - g Y) X‖ ≤
      ‖iteratedFDeriv ℝ a f X‖ + ‖iteratedFDeriv ℝ a g X‖ := by
  rw [fun_iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact norm_sub_le _ _

/-- Derivatives of a sum. -/
theorem norm_iteratedFDeriv_add_le' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℕ) (X : Vel 3) :
    ‖iteratedFDeriv ℝ a (fun Y ↦ f Y + g Y) X‖ ≤
      ‖iteratedFDeriv ℝ a f X‖ + ‖iteratedFDeriv ℝ a g X‖ := by
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact norm_add_le _ _

/-- `∇f = J⁻¹ ∘ Df`. -/
theorem gradient_eq_comp (f : Vel 3 → ℝ) :
    (fun Y ↦ gradient f Y) = (InnerProductSpace.toDual ℝ (Vel 3)).symm ∘ fderiv ℝ f := rfl

/-- `|∇ᵃ(∇f)| = |∇^{a+1} f|`. -/
theorem norm_iteratedFDeriv_gradient (f : Vel 3 → ℝ) (a : ℕ) (X : Vel 3) :
    ‖iteratedFDeriv ℝ a (fun Y ↦ gradient f Y) X‖ = ‖iteratedFDeriv ℝ (a + 1) f X‖ := by
  rw [gradient_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
    norm_iteratedFDeriv_fderiv]

/-- The gradient of a smooth function is smooth. -/
theorem contDiff_gradient {f : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun Y ↦ gradient f Y) := by
  rw [gradient_eq_comp]
  exact (InnerProductSpace.toDual ℝ (Vel 3)).symm.contDiff.comp
    (hf.fderiv_right (by exact_mod_cast le_top))

namespace Background

variable (B : Background)

/-- Derivatives of `1 − χ(·/R)` at a point with `|X| ≥ R`. -/
theorem bound_one_sub_chiR (k : ℕ) {R t Kχ : ℝ} {X : Vel 3} (hR0 : 0 < R) (ht : 0 ≤ t)
    (hKχ0 : 0 ≤ Kχ) (hKχ : ∀ i ≤ k + 2, ∀ Y, ‖iteratedFDeriv ℝ i B.χ Y‖ ≤ Kχ * 1)
    (hRt : ‖X‖ ≤ 2 * R → R⁻¹ ≤ √5 * t)
    (hχz : ∀ a, 1 ≤ a → 2 * R < ‖X‖ → iteratedFDeriv ℝ a B.χ (R⁻¹ • X) = 0) :
    ∀ a ≤ k, ‖iteratedFDeriv ℝ a (fun Y ↦ 1 - B.χ (R⁻¹ • Y)) X‖ ≤
      (1 + Kχ * √5 ^ (k + 1)) * t ^ a := by
  have hs5 : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.mpr (by norm_num)
  have hχs := B.contDiff_χ
  have hχR : ContDiff ℝ ∞ (fun Y ↦ B.χ (R⁻¹ • Y)) := hχs.comp (contDiff_const_smul _)
  intro a ha
  refine (norm_iteratedFDeriv_sub_le' contDiff_const hχR a X).trans ?_
  have h1 := norm_iteratedFDeriv_const_le (1 : ℝ) a X ht
  have h2 := norm_iteratedFDeriv_comp_smul_le hχs hR0 a X
  have h5 : (1 : ℝ) ≤ √5 ^ (k + 1) := one_le_pow₀ hs5
  have h3 : ‖iteratedFDeriv ℝ a B.χ (R⁻¹ • X)‖ * R⁻¹ ^ a ≤ Kχ * √5 ^ (k + 1) * t ^ a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      have := hKχ 0 (by omega) (R⁻¹ • X)
      simp only [pow_zero, mul_one] at this ⊢
      calc _ ≤ Kχ := this
        _ = Kχ * 1 := (mul_one _).symm
        _ ≤ Kχ * √5 ^ (k + 1) := by gcongr
    · by_cases h2R : ‖X‖ ≤ 2 * R
      · calc ‖iteratedFDeriv ℝ a B.χ (R⁻¹ • X)‖ * R⁻¹ ^ a ≤ (Kχ * 1) * (√5 * t) ^ a := by
              gcongr
              · exact hKχ a (by omega) _
              · exact hRt h2R
          _ = Kχ * √5 ^ a * t ^ a := by rw [mul_pow]; ring
          _ ≤ Kχ * √5 ^ (k + 1) * t ^ a := by
              gcongr
              · omega
      · rw [hχz a hpos (not_le.mp h2R), norm_zero, zero_mul]; positivity
  rw [norm_one, one_mul] at h1
  calc _ ≤ t ^ a + Kχ * √5 ^ (k + 1) * t ^ a := add_le_add h1 (h2.trans h3)
    _ = (1 + Kχ * √5 ^ (k + 1)) * t ^ a := by ring

/-- Derivatives of `R⁻¹ ∇χ(·/R)·Ū` at a point with `|X| ≥ R`. -/
theorem bound_cutoff_flux (k : ℕ) {R t W Av Kχ : ℝ} {X : Vel 3} (hR0 : 0 < R) (ht : 0 ≤ t)
    (hW : 0 ≤ W) (hAv0 : 0 ≤ Av) (hKχ0 : 0 ≤ Kχ)
    (hKχ : ∀ i ≤ k + 2, ∀ Y, ‖iteratedFDeriv ℝ i B.χ Y‖ ≤ Kχ * 1)
    (hAv' : ∀ i ≤ k + 2, ‖iteratedFDeriv ℝ i B.Ubar X‖ ≤ Av * W * t ^ i)
    (hRt : ‖X‖ ≤ 2 * R → R⁻¹ ≤ √5 * t)
    (hχz : ∀ a, 1 ≤ a → 2 * R < ‖X‖ → iteratedFDeriv ℝ a B.χ (R⁻¹ • X) = 0) :
    ∀ a ≤ k, ‖iteratedFDeriv ℝ a (fun Y ↦ R⁻¹ * fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y)) X‖
      ≤ (√5 ^ (k + 1) * 4 ^ k * Kχ * Av * W * t) * t ^ a := by
  have hs5 : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.mpr (by norm_num)
  have hχs := B.contDiff_χ
  have hUs : ContDiff ℝ ∞ B.Ubar := B.contDiff_Ubar
  have hφ : ContDiff ℝ ∞ (fun Y ↦ fderiv ℝ B.χ (R⁻¹ • Y)) :=
    (hχs.fderiv_right (by exact_mod_cast le_top)).comp (contDiff_const_smul _)
  have hψ0 : ContDiff ℝ ∞ (fun Y ↦ fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y)) := hφ.clm_apply hUs
  intro a ha
  have hcb : ∀ i ≤ a, ‖iteratedFDeriv ℝ i (fun _ : Vel 3 ↦ R⁻¹) X‖ ≤ R⁻¹ * t ^ i := by
    intro i hi
    have := norm_iteratedFDeriv_const_le R⁻¹ i X ht
    rwa [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0)] at this
  by_cases h2R : ‖X‖ ≤ 2 * R
  · have hφb : ∀ i ≤ a, ‖iteratedFDeriv ℝ i (fun Y ↦ fderiv ℝ B.χ (R⁻¹ • Y)) X‖ ≤
        (Kχ * √5 ^ k) * t ^ i := by
      intro i hi
      refine (norm_iteratedFDeriv_comp_smul_le (hχs.fderiv_right (by exact_mod_cast le_top))
        hR0 i X).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      calc ‖iteratedFDeriv ℝ (i + 1) B.χ (R⁻¹ • X)‖ * R⁻¹ ^ i ≤ (Kχ * 1) * (√5 * t) ^ i := by
            gcongr
            · exact hKχ (i + 1) (by omega) _
            · exact hRt h2R
        _ = Kχ * √5 ^ i * t ^ i := by rw [mul_pow]; ring
        _ ≤ Kχ * √5 ^ k * t ^ i := by
            gcongr
            · omega
    have hψb : ∀ i ≤ a, ‖iteratedFDeriv ℝ i (fun Y ↦ fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y)) X‖ ≤
        (2 ^ k * Kχ * √5 ^ k * Av * W) * t ^ i := by
      intro i hi
      refine (norm_iteratedFDeriv_apply_le_geom hφ hUs X i (fun j hj ↦ hφb j (by omega))
        (fun j hj ↦ hAv' j (by omega))).trans ?_
      have h2 : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      calc 2 ^ i * (Kχ * √5 ^ k) * (Av * W) * t ^ i
          ≤ 2 ^ k * (Kχ * √5 ^ k) * (Av * W) * t ^ i := by gcongr
        _ = _ := by ring
    refine (norm_iteratedFDeriv_mul_le_geom contDiff_const hψ0 X a hcb hψb).trans ?_
    have hRt' := hRt h2R
    have h2 : (2 : ℝ) ^ a ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) ha
    have e4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    calc 2 ^ a * R⁻¹ * (2 ^ k * Kχ * √5 ^ k * Av * W) * t ^ a
        ≤ 2 ^ k * (√5 * t) * (2 ^ k * Kχ * √5 ^ k * Av * W) * t ^ a := by gcongr
      _ = (√5 ^ (k + 1) * 4 ^ k * Kχ * Av * W * t) * t ^ a := by rw [e4, pow_succ]; ring
  · have hφb : ∀ i ≤ a, ‖iteratedFDeriv ℝ i (fun Y ↦ fderiv ℝ B.χ (R⁻¹ • Y)) X‖ ≤
        0 * t ^ i := by
      intro i hi
      refine (norm_iteratedFDeriv_comp_smul_le (hχs.fderiv_right (by exact_mod_cast le_top))
        hR0 i X).trans ?_
      rw [norm_iteratedFDeriv_fderiv, hχz (i + 1) (by omega) (not_le.mp h2R)]
      simp
    have hψb : ∀ i ≤ a, ‖iteratedFDeriv ℝ i (fun Y ↦ fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y)) X‖ ≤
        0 * t ^ i := fun i hi ↦
      (norm_iteratedFDeriv_apply_le_geom hφ hUs X i (fun j hj ↦ hφb j (by omega))
        (fun j hj ↦ hAv' j (by omega))).trans (le_of_eq (by ring))
    refine (norm_iteratedFDeriv_mul_le_geom contDiff_const hψ0 X a hcb hψb).trans ?_
    simp only [mul_zero, zero_mul]
    positivity

/-- The derivatives of `errorC` and `errorU` together, bounded outside the ball of radius `R` (step
in the proof of `errorC_errorU_deriv_le`). -/
private theorem errorC_errorU_deriv_le_step (k : ℕ) (A Av Kχ c Cd Kinv : ℝ) {Ld : ℝ}
    (hLd_def : Ld = ‖traceCLM‖) {E1 : ℝ} (hE1_def : E1 = 1 + Kχ * √5 ^ (k + 1)) {Eψ : ℝ}
    (hEψ_def : Eψ = √5 ^ (k + 1) * 4 ^ k * Kχ * Av) {Nc : ℝ}
    (hNc_def : Nc = 4 ^ k * (E1 * Ld * Av + (A + 1) * Eψ)) {CU : ℝ}
    (hCU_def : CU = 3 * Cd + 3 * 2 ^ k * (2 ^ k * Kinv * A / c) * A) {CC : ℝ}
    (hCC_def : CC = 2 ^ k * Kinv * (Nc / c)) {R0 : ℝ} (h : 1 ≤ R0) (s : ℝ) {X : Vel 3}
    {B' : Background} (hB'_def : B' = B.withR0 R0 h) {R : ℝ} (hR_def : R = B'.Rs s) (hXR : ¬R ≤ ‖X‖)
    : ‖iteratedFDeriv ℝ k (B'.errorC s) X‖ + ‖iteratedFDeriv ℝ k (B'.errorU s) X‖ ≤ (CC + CU) *
    bracket X ^ (-B.r - (↑k : ℝ)) * {Y | R ≤ ‖Y‖}.indicator 1 X := by
  subst hR_def hB'_def hCC_def hCU_def hNc_def hEψ_def hE1_def hLd_def
  set Ld : ℝ := ‖traceCLM‖ with hLd_def
  set E1 : ℝ := 1 + Kχ * √5 ^ (k + 1) with hE1_def
  set Eψ : ℝ := √5 ^ (k + 1) * 4 ^ k * Kχ * Av with hEψ_def
  set Nc : ℝ := 4 ^ k * (E1 * Ld * Av + (A + 1) * Eψ) with hNc_def
  set CU : ℝ := 3 * Cd + 3 * 2 ^ k * (2 ^ k * Kinv * A / c) * A with hCU_def
  set CC : ℝ := 2 ^ k * Kinv * (Nc / c) with hCC_def
  set B' : Background := B.withR0 R0 h with hB'_def
  set R : ℝ := B'.Rs s with hR_def
  -- inside the ball the errors vanish identically near `X`
  have hU : IsOpen {Y : Vel 3 | ‖Y‖ < R} := isOpen_lt continuous_norm continuous_const
  have hEC : B'.errorC s =ᶠ[𝓝 X] fun _ ↦ 0 := by
    filter_upwards [hU.mem_nhds (not_le.mp hXR)] with Y hY
    exact (B'.errorC_eq_zero hY).1
  have hEU : B'.errorU s =ᶠ[𝓝 X] fun _ ↦ 0 := by
    filter_upwards [hU.mem_nhds (not_le.mp hXR)] with Y hY
    exact (B'.errorC_eq_zero hY).2
  rw [(hEC.iteratedFDeriv ℝ k).self_of_nhds, (hEU.iteratedFDeriv ℝ k).self_of_nhds,
    iteratedFDeriv_fun_zero, iteratedFDeriv_fun_zero,
    Set.indicator_of_notMem (show X ∉ {Y : Vel 3 | R ≤ ‖Y‖} from hXR)]
  simp

/-- Formula for `errorU` as a difference of two gradient terms (step in the proof of
`errorC_errorU_deriv_le`). -/
private theorem errorC_errorU_deriv_le_hEUfun {R0 : ℝ} (h : 1 ≤ R0) (s : ℝ) {B' : Background}
    (hB'_def : B' = B.withR0 R0 h) : B'.errorU s = fun Y ↦ (3 : ℝ) • gradient (B'.Cs s) Y - (3 : ℝ)
    • (((B'.Cs s Y)⁻¹ * soundField B.P.C Y) • gradient (soundField B.P.C) Y) := by
  subst hB'_def
  set B' : Background := B.withR0 R0 h with hB'_def
  funext Y
  rw [errorU_formula]
  have hvel := B.P.euler_vel Y
  have he : B'.eVec Y = (3 * soundField B.P.C Y) • gradient (soundField B.P.C) Y := by
    have hUb : B'.Ubar = velField B.P.U := rfl
    rw [eVec, hUb]
    simp only [cx, cv, r, B', withR0] at hvel ⊢
    rw [← hvel]; abel
  rw [he, smul_smul, smul_smul]
  congr 2; ring

/-- Bound of the derivatives of `errorU` by `W * t ^ (k + 1)` (step in the proof of
`errorC_errorU_deriv_le`). -/
private theorem errorC_errorU_deriv_le_hU_bd {k : ℕ} {A : ℝ} (hA0 : 0 ≤ A) {c Cd Kinv : ℝ}
    (hKinv0 : 0 ≤ Kinv) {CU : ℝ} (hCU : CU = 3 * Cd + 3 * 2 ^ k * (2 ^ k * Kinv * A / c) * A)
    {R0 : ℝ} (h : 1 ≤ R0) {s : ℝ} {X : Vel 3} {B' : Background} (hB'_def : B' = B.withR0 R0 h)
    {J : ℝ} (hJ_def : J = bracket X) (hJ : 0 < J) {t : ℝ} (ht_def : t = J⁻¹) {W : ℝ}
    (hW_def : W = J ^ (-B.r + 1)) {Cs : ℝ} (hCs_def : Cs = B'.Cs s X) (hCs0 : 0 < Cs)
    (hCsd : ContDiff ℝ ∞ (B'.Cs s)) (hCbs : ContDiff ℝ ∞ (soundField B.P.C))
    (hCsb : ∀ j, 1 ≤ j → j ≤ k + 1 → ‖iteratedFDeriv ℝ j (B'.Cs s) X‖ ≤ Cd * W * t ^ j)
    (hinv : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun Y ↦ (B'.Cs s Y)⁻¹) X‖ ≤ Kinv * Cs⁻¹ * t ^ j)
    (hA' : ∀ i ≤ k + 2, ‖iteratedFDeriv ℝ i (soundField B.P.C) X‖ ≤ A * W * t ^ i)
    (hCsW : Cs⁻¹ * W ≤ 1 / c)
    (hEUfun : B'.errorU s = fun Y ↦ (3 : ℝ) • gradient (B'.Cs s) Y - (3 : ℝ) • (((B'.Cs s Y)⁻¹ *
    soundField B.P.C Y) • gradient (soundField B.P.C) Y))
    (hG1 : ContDiff ℝ ∞ (fun Y ↦ gradient (B'.Cs s) Y))
    (hf2 : ContDiff ℝ ∞ (fun Y ↦ (B'.Cs s Y)⁻¹ * soundField B.P.C Y))
    (hG2 : ContDiff ℝ ∞ (fun Y ↦ ((B'.Cs s Y)⁻¹ * soundField B.P.C Y) • gradient (soundField B.P.C)
    Y)) : ‖iteratedFDeriv ℝ k (B'.errorU s) X‖ ≤ CU * (W * t ^ (k + 1)) := by
  subst hCs_def hW_def ht_def hJ_def hB'_def hCU
  set CU : ℝ := 3 * Cd + 3 * 2 ^ k * (2 ^ k * Kinv * A / c) * A with hCU
  set B' : Background := B.withR0 R0 h with hB'_def
  set J : ℝ := bracket X with hJ_def
  set t : ℝ := J⁻¹ with ht_def
  set W : ℝ := J ^ (-B.r + 1) with hW_def
  set Cs : ℝ := B'.Cs s X with hCs_def
  rw [hEUfun]
  refine (norm_iteratedFDeriv_sub_le' (hG1.const_smul (3 : ℝ)) (hG2.const_smul (3 : ℝ))
    k X).trans ?_
  rw [iteratedFDeriv_const_smul_apply' (hG1.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' (hG2.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    norm_iteratedFDeriv_gradient]
  have h1 : ‖iteratedFDeriv ℝ (k + 1) (B'.Cs s) X‖ ≤ Cd * W * t ^ (k + 1) :=
    hCsb (k + 1) (by omega) le_rfl
  have hf2b : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun Y ↦ (B'.Cs s Y)⁻¹ * soundField B.P.C Y) X‖
      ≤ (2 ^ k * Kinv * A / c) * t ^ i := by
    intro i hi
    refine (norm_iteratedFDeriv_mul_le_geom (hCsd.inv fun Y ↦ (B'.Cs_pos s Y).ne') hCbs X i
      (fun a ha ↦ hinv a (by omega)) (fun a ha ↦ hA' a (by omega))).trans ?_
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hi
    calc 2 ^ i * (Kinv * Cs⁻¹) * (A * W) * t ^ i
        = 2 ^ i * Kinv * A * (Cs⁻¹ * W) * t ^ i := by ring
      _ ≤ 2 ^ k * Kinv * A * (1 / c) * t ^ i := by gcongr
      _ = _ := by ring
  have hg2b : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun Y ↦ gradient (soundField B.P.C) Y) X‖ ≤
      (A * W * t) * t ^ i := by
    intro i hi
    rw [norm_iteratedFDeriv_gradient]
    calc _ ≤ A * W * t ^ (i + 1) := hA' (i + 1) (by omega)
      _ = _ := by ring
  have h2 := norm_iteratedFDeriv_smul_le_geom hf2 (contDiff_gradient hCbs) X k hf2b hg2b
  calc 3 * ‖iteratedFDeriv ℝ (k + 1) (B'.Cs s) X‖ + 3 * ‖iteratedFDeriv ℝ k (fun Y ↦
        ((B'.Cs s Y)⁻¹ * soundField B.P.C Y) • gradient (soundField B.P.C) Y) X‖
      ≤ 3 * (Cd * W * t ^ (k + 1)) +
        3 * (2 ^ k * (2 ^ k * Kinv * A / c) * (A * W * t) * t ^ k) := by gcongr
    _ = CU * (W * t ^ (k + 1)) := by rw [hCU, pow_succ]; ring

/-- Bound of the derivatives of the cut-off divergence term of `errorC` (step in the proof of
`errorC_errorU_deriv_le`). -/
private theorem errorC_errorU_deriv_le_bT1 {k : ℕ} {Av : ℝ} (hAv0 : 0 ≤ Av) {Kχ : ℝ} (hKχ0 : 0 ≤ Kχ)
    {R0 : ℝ} (h : 1 ≤ R0) (s : ℝ) {X : Vel 3} (hR : 1 ≤ (B.withR0 R0 h).Rs s) (hJ : 0 < bracket X)
    (ht : 0 ≤ (bracket X)⁻¹) (hb : 0 < (B.withR0 R0 h).Rs s ^ (-B.r + 1))
    (hF1a : ContDiff ℝ ∞ fun Y ↦ 1 - B.χ (((B.withR0 R0 h).Rs s)⁻¹ • Y))
    (htr : ContDiff ℝ ∞ fun Y ↦ (traceCLM : (Vel 3 →L[ℝ] Vel 3) → ℝ) (fderiv ℝ B.Ubar Y))
    (hF1 : ContDiff ℝ ∞ fun Y ↦ (1 - B.χ (((B.withR0 R0 h).Rs s)⁻¹ • Y)) * (traceCLM : (Vel 3 →L[ℝ]
    Vel 3) → ℝ) (fderiv ℝ B.Ubar Y))
    (bχ : ∀ a ≤ k, ‖iteratedFDeriv ℝ a (fun Y ↦ 1 - B.χ (((B.withR0 R0 h).Rs s)⁻¹ • Y)) X‖ ≤ (1 + Kχ
    * √5 ^ (k + 1)) * (bracket X)⁻¹ ^ a)
    (btr : ∀ a ≤ k, ‖iteratedFDeriv ℝ a (fun Y ↦ (traceCLM : (Vel 3 →L[ℝ] Vel 3) → ℝ) (fderiv ℝ
    B.Ubar Y)) X‖ ≤ ‖traceCLM‖ * Av * bracket X ^ (-B.r + 1) * (bracket X)⁻¹ * (bracket X)⁻¹ ^ a) :
    ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun Y ↦ 1 / 3 * (B.withR0 R0 h).Rs s ^ (-B.r + 1) * ((1 - B.χ
    (((B.withR0 R0 h).Rs s)⁻¹ • Y)) * (traceCLM : (Vel 3 →L[ℝ] Vel 3) → ℝ) (fderiv ℝ B.Ubar Y))) X‖
    ≤ 4 ^ k * (1 + Kχ * √5 ^ (k + 1)) * ‖traceCLM‖ * Av * (B.withR0 R0 h).Rs s ^ (-B.r + 1) *
    bracket X ^ (-B.r + 1) * (bracket X)⁻¹ * (bracket X)⁻¹ ^ j := by
  set Ld : ℝ := ‖traceCLM‖ with hLd_def
  set E1 : ℝ := 1 + Kχ * √5 ^ (k + 1) with hE1_def
  set B' : Background := B.withR0 R0 h with hB'_def
  set R : ℝ := B'.Rs s with hR_def
  set J : ℝ := bracket X with hJ_def
  set t : ℝ := J⁻¹ with ht_def
  set W : ℝ := J ^ (-B.r + 1) with hW_def
  set b : ℝ := R ^ (-B.r + 1) with hb_def
  intro j hj
  have hF1b : ∀ a ≤ j, ‖iteratedFDeriv ℝ a (fun Y ↦ (1 - B.χ (R⁻¹ • Y)) *
      traceCLM (fderiv ℝ B.Ubar Y)) X‖ ≤ (2 ^ k * E1 * (Ld * Av * W * t)) * t ^ a := by
    intro a ha
    refine (norm_iteratedFDeriv_mul_le_geom hF1a htr X a (fun i hi ↦ bχ i (by omega))
      (fun i hi ↦ btr i (by omega))).trans ?_
    have h2 : (2 : ℝ) ^ a ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
  have hcb : ∀ a ≤ j, ‖iteratedFDeriv ℝ a (fun _ : Vel 3 ↦ 1 / 3 * b) X‖ ≤
      (1 / 3 * b) * t ^ a := by
    intro a ha
    have := norm_iteratedFDeriv_const_le (1 / 3 * b) a X ht
    rwa [Real.norm_eq_abs, abs_of_pos (by positivity)] at this
  refine (norm_iteratedFDeriv_mul_le_geom contDiff_const hF1 X j hcb hF1b).trans ?_
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
  have e4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hb3 : 1 / 3 * b ≤ b := by linarith
  calc 2 ^ j * (1 / 3 * b) * (2 ^ k * E1 * (Ld * Av * W * t)) * t ^ j
      ≤ 2 ^ k * b * (2 ^ k * E1 * (Ld * Av * W * t)) * t ^ j := by gcongr
    _ = 4 ^ k * E1 * Ld * Av * b * W * t * t ^ j := by rw [e4]; ring

/-- Bound of the derivatives of the numerator of `errorC`, with a factor `Cs` (step in the proof of
`errorC_errorU_deriv_le`). -/
private theorem errorC_errorU_deriv_le_bN {k : ℕ} {A : ℝ} (hA0 : 0 ≤ A) {Av : ℝ} (hAv0 : 0 ≤ Av)
    {Kχ : ℝ} (hKχ0 : 0 ≤ Kχ) {c R0 : ℝ} (h : 1 ≤ R0) (s : ℝ) {X : Vel 3}
    (hR : 1 ≤ (B.withR0 R0 h).Rs s) (hJ : 0 < bracket X) (hW : 0 < bracket X ^ (-B.r + 1))
    (hb : 0 < (B.withR0 R0 h).Rs s ^ (-B.r + 1))
    (hWb : bracket X ^ (-B.r + 1) + (B.withR0 R0 h).Rs s ^ (-B.r + 1) ≤ (B.withR0 R0 h).Cs s X / c)
    (hψ : ContDiff ℝ ∞ fun Y ↦ ((B.withR0 R0 h).Rs s)⁻¹ * (fderiv ℝ B.χ (((B.withR0 R0 h).Rs s)⁻¹ •
    Y) : Vel 3 → ℝ) (B.Ubar Y))
    (hc2 : ContDiff ℝ ∞ fun Y ↦ soundField B.P.C Y - (B.withR0 R0 h).Rs s ^ (-B.r + 1))
    (hT1 : ContDiff ℝ ∞ fun Y ↦ 1 / 3 * (B.withR0 R0 h).Rs s ^ (-B.r + 1) * ((1 - B.χ (((B.withR0 R0
    h).Rs s)⁻¹ • Y)) * (traceCLM : (Vel 3 →L[ℝ] Vel 3) → ℝ) (fderiv ℝ B.Ubar Y)))
    (hT2 : ContDiff ℝ ∞ fun Y ↦ (soundField B.P.C Y - (B.withR0 R0 h).Rs s ^ (-B.r + 1)) *
    (((B.withR0 R0 h).Rs s)⁻¹ * (fderiv ℝ B.χ (((B.withR0 R0 h).Rs s)⁻¹ • Y) : Vel 3 → ℝ) (B.Ubar
    Y)))
    (bT1 : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun Y ↦ 1 / 3 * (B.withR0 R0 h).Rs s ^ (-B.r + 1) * ((1 -
    B.χ (((B.withR0 R0 h).Rs s)⁻¹ • Y)) * (traceCLM : (Vel 3 →L[ℝ] Vel 3) → ℝ) (fderiv ℝ B.Ubar Y)))
    X‖ ≤ 4 ^ k * (1 + Kχ * √5 ^ (k + 1)) * ‖traceCLM‖ * Av * (B.withR0 R0 h).Rs s ^ (-B.r + 1) *
    bracket X ^ (-B.r + 1) * (bracket X)⁻¹ * (bracket X)⁻¹ ^ j)
    (bψ : ∀ a ≤ k, ‖iteratedFDeriv ℝ a (fun Y ↦ ((B.withR0 R0 h).Rs s)⁻¹ * (fderiv ℝ B.χ (((B.withR0
    R0 h).Rs s)⁻¹ • Y) : Vel 3 → ℝ) (B.Ubar Y)) X‖ ≤ √5 ^ (k + 1) * 4 ^ k * Kχ * Av * bracket X ^
    (-B.r + 1) * (bracket X)⁻¹ * (bracket X)⁻¹ ^ a)
    (bc2 : ∀ a ≤ k, ‖iteratedFDeriv ℝ a (fun Y ↦ soundField B.P.C Y - (B.withR0 R0 h).Rs s ^ (-B.r +
    1)) X‖ ≤ (A * bracket X ^ (-B.r + 1) + (B.withR0 R0 h).Rs s ^ (-B.r + 1)) * (bracket X)⁻¹ ^ a) :
    ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun Y ↦ 1 / 3 * (B.withR0 R0 h).Rs s ^ (-B.r + 1) * ((1 - B.χ
    (((B.withR0 R0 h).Rs s)⁻¹ • Y)) * (traceCLM : (Vel 3 →L[ℝ] Vel 3) → ℝ) (fderiv ℝ B.Ubar Y)) +
    (soundField B.P.C Y - (B.withR0 R0 h).Rs s ^ (-B.r + 1)) * (((B.withR0 R0 h).Rs s)⁻¹ * (fderiv ℝ
    B.χ (((B.withR0 R0 h).Rs s)⁻¹ • Y) : Vel 3 → ℝ) (B.Ubar Y))) X‖ ≤ 4 ^ k * ((1 + Kχ * √5 ^ (k +
    1)) * ‖traceCLM‖ * Av + (A + 1) * (√5 ^ (k + 1) * 4 ^ k * Kχ * Av)) / c * (B.withR0 R0 h).Cs s X
    * bracket X ^ (-B.r + 1) * (bracket X)⁻¹ * (bracket X)⁻¹ ^ j := by
  set Ld : ℝ := ‖traceCLM‖ with hLd_def
  set E1 : ℝ := 1 + Kχ * √5 ^ (k + 1) with hE1_def
  set Eψ : ℝ := √5 ^ (k + 1) * 4 ^ k * Kχ * Av with hEψ_def
  set Nc : ℝ := 4 ^ k * (E1 * Ld * Av + (A + 1) * Eψ) with hNc
  set B' : Background := B.withR0 R0 h with hB'_def
  set R : ℝ := B'.Rs s with hR_def
  set J : ℝ := bracket X with hJ_def
  set t : ℝ := J⁻¹ with ht_def
  set W : ℝ := J ^ (-B.r + 1) with hW_def
  set b : ℝ := R ^ (-B.r + 1) with hb_def
  set Cs : ℝ := B'.Cs s X with hCs_def
  set N : Vel 3 → ℝ := fun Y ↦ (1 / 3 * b) * ((1 - B.χ (R⁻¹ • Y)) * traceCLM (fderiv ℝ B.Ubar Y)) +
      (soundField B.P.C Y - b) * (R⁻¹ * fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y)) with hN_def
  intro j hj
  refine (norm_iteratedFDeriv_add_le' hT1 hT2 j X).trans ?_
  have h1 := bT1 j hj
  have h2 := (norm_iteratedFDeriv_mul_le_geom hc2 hψ X j (fun a ha ↦ bc2 a (by omega))
    (fun a ha ↦ bψ a (by omega)))
  have hpow : (2 : ℝ) ^ j ≤ 4 ^ k := by
    calc (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
      _ ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hAWb : A * W + b ≤ (A + 1) * (W + b) := by
    have := mul_nonneg hA0 hb.le; linarith only [this, hW]
  have hb3 : b ≤ W + b := by linarith
  have hpos1 : 0 ≤ E1 * Ld * Av * W * t * t ^ j := by positivity
  have hpos2 : 0 ≤ Eψ * W * t * t ^ j := by positivity
  calc _ ≤ 4 ^ k * E1 * Ld * Av * b * W * t * t ^ j +
        2 ^ j * (A * W + b) * (Eψ * W * t) * t ^ j := add_le_add h1 h2
    _ ≤ 4 ^ k * E1 * Ld * Av * (W + b) * W * t * t ^ j +
        4 ^ k * ((A + 1) * (W + b)) * (Eψ * W * t) * t ^ j := by
        gcongr
    _ = Nc * (W + b) * W * t * t ^ j := by rw [hNc]; ring
    _ ≤ Nc * (Cs / c) * W * t * t ^ j := by gcongr
    _ = _ := by ring

/-- `|∇ᵏE_C| + |∇ᵏE_U| ≲ₖ ⟨X⟩^{−r−k} 1_{|X| ≥ R_s}`, uniformly in `s ≥ 0` and `R₀ ≥ 1`
(BCGJVY Lemma A.1, (A.4)–(A.5)). -/
theorem errorC_errorU_deriv_le (k : ℕ) : ∃ C : ℝ, ∀ (R0 : ℝ) (h : 1 ≤ R0) (s : ℝ), 0 ≤ s →
    ∀ X, ‖iteratedFDeriv ℝ k ((B.withR0 R0 h).errorC s) X‖ +
      ‖iteratedFDeriv ℝ k ((B.withR0 R0 h).errorU s) X‖ ≤
        C * bracket X ^ (-B.r - k) * Set.indicator {Y : Vel 3 | (B.withR0 R0 h).Rs s ≤ ‖Y‖} 1 X :=
            by
  have hr := B.P.one_lt_r
  have hwpos : ∀ (i : ℕ) (Y : Vel 3), 0 ≤ bracket Y ^ (-B.r + 1 - i) := fun i Y ↦
    (Real.rpow_pos_of_pos (bracket_pos Y) _).le
  -- uniform constants
  obtain ⟨A, hA0, hA⟩ := exists_uniform_bound
    (fun i Y ↦ ‖iteratedFDeriv ℝ i (soundField B.P.C) Y‖) (fun i Y ↦ bracket Y ^ (-B.r + 1 - i))
    hwpos (fun i ↦ B.P.sound_decay i) (k + 2)
  obtain ⟨Av, hAv0, hAv⟩ := exists_uniform_bound
    (fun i Y ↦ ‖iteratedFDeriv ℝ i B.Ubar Y‖) (fun i Y ↦ bracket Y ^ (-B.r + 1 - i))
    hwpos (fun i ↦ B.P.vel_decay i) (k + 2)
  obtain ⟨Kχ, hKχ0, hKχ⟩ := exists_uniform_bound
    (fun i Y ↦ ‖iteratedFDeriv ℝ i B.χ Y‖) (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun i ↦ by obtain ⟨K, -, hK⟩ := B.chi_deriv_bound i; exact ⟨K, fun Y ↦ by simpa using hK Y⟩)
    (k + 2)
  obtain ⟨c, C', hc, hcomp⟩ := B.Cs_comparable
  obtain ⟨Cd, hCd0, hCd⟩ := B.Cs_deriv_le_uniform (k + 1)
  obtain ⟨Kinv, hKinv0, hKinv⟩ := norm_iteratedFDeriv_inv_le k (Cd / c) (by positivity)
  set Ld := ‖traceCLM‖ with hLd
  have hLd0 : 0 ≤ Ld := norm_nonneg (traceCLM : (Vel 3 →L[ℝ] Vel 3) →L[ℝ] ℝ)
  set E1 := 1 + Kχ * √5 ^ (k + 1) with hE1
  set Eψ := √5 ^ (k + 1) * 4 ^ k * Kχ * Av with hEψ
  set Nc := 4 ^ k * (E1 * Ld * Av + (A + 1) * Eψ) with hNc
  set CU := 3 * Cd + 3 * 2 ^ k * (2 ^ k * Kinv * A / c) * A with hCU
  set CC := 2 ^ k * Kinv * (Nc / c) with hCC
  have hs5 : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.mpr (by norm_num)
  have hE10 : 0 ≤ E1 := by positivity
  have hEψ0 : 0 ≤ Eψ := by positivity
  have hNc0 : 0 ≤ Nc := by positivity
  have hCU0 : 0 ≤ CU := by positivity
  have hCC0 : 0 ≤ CC := by positivity
  refine ⟨CC + CU, fun R0 h s hs X ↦ ?_⟩
  set B' := B.withR0 R0 h with hB'
  set R := B'.Rs s with hRdef
  have hR : 1 ≤ R := by
    simp only [R, B', Rs, withR0]
    have : 1 ≤ Real.exp (s / B.P.r) := Real.one_le_exp (div_nonneg hs (by linarith))
    nlinarith
  have hR0 : 0 < R := by linarith
  by_cases hXR : R ≤ ‖X‖
  swap
  · exact errorC_errorU_deriv_le_step B k A Av Kχ c Cd Kinv rfl rfl rfl rfl rfl rfl h s rfl rfl hXR
  rw [Set.indicator_of_mem (show X ∈ {Y : Vel 3 | R ≤ ‖Y‖} from hXR), Pi.one_apply, mul_one]
  -- notation at the point `X`
  set J := bracket X with hJdef
  have hJ : 0 < J := bracket_pos X
  set t := J⁻¹ with htdef
  have ht : 0 ≤ t := (inv_pos.mpr hJ).le
  set W := J ^ (-B.r + 1) with hWdef
  have hW : 0 < W := Real.rpow_pos_of_pos hJ _
  have hwi : ∀ i : ℕ, J ^ (-B.r + 1 - i) = W * t ^ i := fun i ↦ bracket_rpow_sub_nat X _ i
  have hfin : J ^ (-B.r - k) = W * t ^ (k + 1) := by
    rw [← hwi (k + 1)]; congr 1; push_cast; ring
  rw [hfin]
  set b := R ^ (-B.r + 1) with hbdef
  have hb : 0 < b := Real.rpow_pos_of_pos hR0 _
  set Cs := B'.Cs s X with hCsdef
  have hCs0 : 0 < Cs := B'.Cs_pos s X
  have hcomp' := (hcomp R0 h s hs X).1
  have hWb : W + b ≤ Cs / c := by
    rw [le_div_iff₀ hc]; linarith only [hcomp', mul_comm c (W + b)]
  have hWc : W ≤ Cs / c := le_trans (by linarith) hWb
  -- the annulus
  have hRJ : R ≤ J := hXR.trans (norm_lt_bracket X).le
  have hRt : ‖X‖ ≤ 2 * R → R⁻¹ ≤ √5 * t := by
    intro h2
    have hJR : J ≤ √5 * R := by
      have := bracket_le_of_norm_le hR (by norm_num : (1 : ℝ) ≤ 2) h2
      norm_num at this; exact this
    rw [htdef, inv_le_comm₀ hR0 (by positivity), mul_inv, inv_inv]
    calc (√5)⁻¹ * J ≤ (√5)⁻¹ * (√5 * R) := by gcongr
      _ = R := by field_simp
  have hχz : ∀ a, 1 ≤ a → 2 * R < ‖X‖ → iteratedFDeriv ℝ a B.χ (R⁻¹ • X) = 0 := by
    intro a ha h2
    refine B.chi_deriv_eq_zero (by omega) (Or.inr ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0), ← div_eq_inv_mul,
      lt_div_iff₀ hR0]
    linarith
  -- smoothness
  have hCsd : ContDiff ℝ ∞ (B'.Cs s) := by
    have := B'.contDiff_Cs.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    exact this
  have hCbs : ContDiff ℝ ∞ (soundField B.P.C) := B.P.contDiff_sound
  have hUs : ContDiff ℝ ∞ B.Ubar := B.contDiff_Ubar
  have hχs : ContDiff ℝ ∞ B.χ := B.contDiff_χ
  -- derivatives of `C̄_s` and of `1/C̄_s`
  have hCsb : ∀ j, 1 ≤ j → j ≤ k + 1 → ‖iteratedFDeriv ℝ j (B'.Cs s) X‖ ≤ Cd * W * t ^ j := by
    intro j h1 h2
    have := hCd j h1 h2 R0 h s hs X
    rwa [hwi j, ← mul_assoc] at this
  have hinv : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun Y ↦ (B'.Cs s Y)⁻¹) X‖ ≤
      Kinv * Cs⁻¹ * t ^ j := by
    refine hKinv (B'.Cs s) hCsd (fun Y ↦ B'.Cs_pos s Y) X t ht (fun j h1 h2 ↦ ?_)
    refine (hCsb j h1 (by omega)).trans ?_
    have : Cd * W ≤ Cd / c * Cs := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      have := mul_le_mul_of_nonneg_left hWc hCd0
      rw [mul_div_assoc'] at this
      rwa [le_div_iff₀ hc] at this
    gcongr
  have hA' : ∀ i ≤ k + 2, ‖iteratedFDeriv ℝ i (soundField B.P.C) X‖ ≤ A * W * t ^ i := by
    intro i hi; rw [mul_assoc, ← hwi]; exact hA i hi X
  have hAv' : ∀ i ≤ k + 2, ‖iteratedFDeriv ℝ i B.Ubar X‖ ≤ Av * W * t ^ i := by
    intro i hi; rw [mul_assoc, ← hwi]; exact hAv i hi X
  have hCsW : Cs⁻¹ * W ≤ 1 / c := by
    rw [inv_mul_le_iff₀ hCs0, mul_one_div]; exact hWc
  -- the velocity error
  have hEUfun : B'.errorU s = fun Y ↦ (3 : ℝ) • gradient (B'.Cs s) Y - (3 : ℝ) • (((B'.Cs s Y)⁻¹ *
      soundField B.P.C Y) • gradient (soundField B.P.C) Y) := errorC_errorU_deriv_le_hEUfun B h s
      rfl
  have hG1 : ContDiff ℝ ∞ (fun Y ↦ gradient (B'.Cs s) Y) := contDiff_gradient hCsd
  have hf2 : ContDiff ℝ ∞ (fun Y ↦ (B'.Cs s Y)⁻¹ * soundField B.P.C Y) :=
    (hCsd.inv fun Y ↦ (B'.Cs_pos s Y).ne').mul hCbs
  have hG2 : ContDiff ℝ ∞ (fun Y ↦
      ((B'.Cs s Y)⁻¹ * soundField B.P.C Y) • gradient (soundField B.P.C) Y) :=
    hf2.smul (contDiff_gradient hCbs)
  have hU_bd : ‖iteratedFDeriv ℝ k (B'.errorU s) X‖ ≤ CU * (W * t ^ (k + 1)) :=
      errorC_errorU_deriv_le_hU_bd B hA0 hKinv0 hCU h rfl rfl hJ rfl rfl rfl hCs0 hCsd hCbs hCsb
      hinv hA' hCsW hEUfun hG1 hf2 hG2
  -- the sound-speed error: `E_C = C̄_s⁻¹ N` with the cut-off numerator `N`
  set N : Vel 3 → ℝ := fun Y ↦ (1 / 3 * b) * ((1 - B.χ (R⁻¹ • Y)) *
      traceCLM (fderiv ℝ B.Ubar Y)) +
    (soundField B.P.C Y - b) * (R⁻¹ * fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y)) with hNdef
  have hECfun : B'.errorC s = fun Y ↦ (B'.Cs s Y)⁻¹ * N Y := by
    funext Y
    have h : B'.Cs s Y * B'.errorC s Y = 1 / 3 * R ^ (-B.r + 1) * (1 - B.χ (R⁻¹ • Y)) *
        div3 B.Ubar Y + (soundField B.P.C Y - R ^ (-B.r + 1)) *
          (R⁻¹ * fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y)) := B'.Cs_mul_errorC s Y
    rw [div3_eq_traceCLM, ← hbdef] at h
    rw [eq_inv_mul_iff_mul_eq₀ (B'.Cs_pos s Y).ne', h, hNdef]
    ring
  have hχR : ContDiff ℝ ∞ (fun Y ↦ B.χ (R⁻¹ • Y)) := hχs.comp (contDiff_const_smul _)
  have hF1a : ContDiff ℝ ∞ (fun Y ↦ 1 - B.χ (R⁻¹ • Y)) := contDiff_const.sub hχR
  have hdU : ContDiff ℝ ∞ (fderiv ℝ B.Ubar) := hUs.fderiv_right (by exact_mod_cast le_top)
  have htr : ContDiff ℝ ∞ (fun Y ↦ traceCLM (fderiv ℝ B.Ubar Y)) := traceCLM.contDiff.comp hdU
  have hF1 : ContDiff ℝ ∞ (fun Y ↦ (1 - B.χ (R⁻¹ • Y)) * traceCLM (fderiv ℝ B.Ubar Y)) :=
    hF1a.mul htr
  have hφ : ContDiff ℝ ∞ (fun Y ↦ fderiv ℝ B.χ (R⁻¹ • Y)) :=
    (hχs.fderiv_right (by exact_mod_cast le_top)).comp (contDiff_const_smul _)
  have hψ0 : ContDiff ℝ ∞ (fun Y ↦ fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y)) := hφ.clm_apply hUs
  have hψ : ContDiff ℝ ∞ (fun Y ↦ R⁻¹ * fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y)) :=
    contDiff_const.mul hψ0
  have hc2 : ContDiff ℝ ∞ (fun Y ↦ soundField B.P.C Y - b) := hCbs.sub contDiff_const
  have hT1 : ContDiff ℝ ∞ (fun Y ↦ (1 / 3 * b) * ((1 - B.χ (R⁻¹ • Y)) *
      traceCLM (fderiv ℝ B.Ubar Y))) := contDiff_const.mul hF1
  have hT2 : ContDiff ℝ ∞ (fun Y ↦ (soundField B.P.C Y - b) *
      (R⁻¹ * fderiv ℝ B.χ (R⁻¹ • Y) (B.Ubar Y))) := hc2.mul hψ
  have hNs : ContDiff ℝ ∞ N := hT1.add hT2
  -- bounds on the pieces
  have hp5 : ∀ a ≤ k + 1, √5 ^ a ≤ √5 ^ (k + 1) := fun a ha ↦ pow_le_pow_right₀ hs5 ha
  have bχ := B.bound_one_sub_chiR k hR0 ht hKχ0 hKχ hRt hχz
  have btr : ∀ a ≤ k, ‖iteratedFDeriv ℝ a (fun Y ↦ traceCLM (fderiv ℝ B.Ubar Y)) X‖ ≤
      (Ld * Av * W * t) * t ^ a := by
    intro a ha
    have h1 := traceCLM.norm_iteratedFDeriv_comp_left (hdU.contDiffAt (x := X))
      (n := a) (by exact_mod_cast le_top)
    have e : (traceCLM ∘ fderiv ℝ B.Ubar) = fun Y ↦ traceCLM (fderiv ℝ B.Ubar Y) := rfl
    rw [e, norm_iteratedFDeriv_fderiv] at h1
    calc _ ≤ Ld * ‖iteratedFDeriv ℝ (a + 1) B.Ubar X‖ := h1
      _ ≤ Ld * (Av * W * t ^ (a + 1)) := by gcongr; exact hAv' (a + 1) (by omega)
      _ = _ := by ring
  have bT1 : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun Y ↦ (1 / 3 * b) * ((1 - B.χ (R⁻¹ • Y)) * traceCLM
      (fderiv ℝ B.Ubar Y))) X‖ ≤ 4 ^ k * E1 * Ld * Av * b * W * t * t ^ j :=
      errorC_errorU_deriv_le_bT1 B hAv0 hKχ0 h s hR hJ ht hb hF1a htr hF1 bχ btr
  have bψ := B.bound_cutoff_flux k hR0 ht hW.le hAv0 hKχ0 hKχ hAv' hRt hχz
  have bc2 : ∀ a ≤ k, ‖iteratedFDeriv ℝ a (fun Y ↦ soundField B.P.C Y - b) X‖ ≤
      (A * W + b) * t ^ a := by
    intro a ha
    refine (norm_iteratedFDeriv_sub_le' hCbs contDiff_const a X).trans ?_
    have h1 := norm_iteratedFDeriv_const_le b a X ht
    rw [Real.norm_eq_abs, abs_of_pos hb] at h1
    have h2 := hA' a (by omega)
    linarith only [h1, h2, add_mul (A * W) b (t ^ a)]
  have bN : ∀ j ≤ k, ‖iteratedFDeriv ℝ j N X‖ ≤ (Nc / c * Cs * W * t) * t ^ j :=
      errorC_errorU_deriv_le_bN B hA0 hAv0 hKχ0 h s hR hJ hW hb hWb hψ hc2 hT1 hT2 bT1 bψ bc2
  have hC_bd : ‖iteratedFDeriv ℝ k (B'.errorC s) X‖ ≤ CC * (W * t ^ (k + 1)) := by
    rw [hECfun]
    refine (norm_iteratedFDeriv_mul_le_geom (hCsd.inv fun Y ↦ (B'.Cs_pos s Y).ne') hNs X k
      hinv bN).trans (le_of_eq ?_)
    rw [hCC, pow_succ]
    field_simp
  linarith only [hC_bd, hU_bd]

end Background

end KineticTheory.Implosion

end
