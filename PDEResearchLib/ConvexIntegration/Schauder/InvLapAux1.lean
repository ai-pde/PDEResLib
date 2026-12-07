import PDEResearchLib.ConvexIntegration.Schauder.Basic
import PDEResearchLib.ConvexIntegration.Transport.SpaceTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Auxiliary material for the inverse Laplacian, I: trigonometric coefficients

Real Fourier coefficients `cC g k = ∫ g cos(2π k·x)`, `sC g k = ∫ g sin(2π k·x)` of periodic
functions on `Fin (n + 1) → ℝ`, their behaviour under the Laplacian (Green's identity), and the
resulting rapid decay for smooth periodic functions.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ContDiff

namespace Schauder.InvLapAux

variable {n : ℕ}

/-- The pairing `k · x`. -/
noncomputable def dotL (k : Fin (n + 1) → ℤ) : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin (n + 1), (k i : ℝ) • ContinuousLinearMap.proj i

/-- `dotL k x` expands as the sum `∑ i, (k i : ℝ) * x i`. -/
lemma dotL_apply (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) :
    dotL k x = ∑ i, (k i : ℝ) * x i := by
  simp [dotL]

/-- `|k|² = Σ kᵢ²`. -/
noncomputable def qn (k : Fin (n + 1) → ℤ) : ℝ := ∑ i, ((k i : ℝ)) ^ 2

/-- `qn k` is nonnegative. -/
lemma qn_nonneg (k : Fin (n + 1) → ℤ) : 0 ≤ qn k := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- If `k ≠ 0`, then `1` is bounded above by `qn k`. -/
lemma one_le_qn {k : Fin (n + 1) → ℤ} (hk : k ≠ 0) : 1 ≤ qn k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k i ^ 2 := by
      nlinarith [Int.one_le_abs hi, sq_abs (k i)]
    exact_mod_cast this
  calc (1 : ℝ) ≤ (k i : ℝ) ^ 2 := h1
    _ ≤ qn k := Finset.single_le_sum (f := fun i => ((k i : ℝ)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- If `k ≠ 0`, then `qn k` is positive. -/
lemma qn_pos {k : Fin (n + 1) → ℤ} (hk : k ≠ 0) : 0 < qn k := lt_of_lt_of_le one_pos (one_le_qn hk)

/-- `∑ i, |(k i : ℝ)|` is bounded above by `qn k`. -/
lemma abs_le_qn (k : Fin (n + 1) → ℤ) : ∑ i, |(k i : ℝ)| ≤ qn k := by
  refine Finset.sum_le_sum fun i _ => ?_
  have : (|k i| : ℤ) ≤ k i ^ 2 := by
    rcases eq_or_ne (k i) 0 with h | h
    · simp [h]
    · have h1 : 1 ≤ |k i| := Int.one_le_abs h
      calc |k i| ≤ |k i| * |k i| := le_mul_of_one_le_left (abs_nonneg _) h1
        _ = k i ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
  have := (Int.cast_le (R := ℝ)).2 this
  simpa using this

/-- The norm of `dotL k` is bounded above by `qn k`. -/
lemma norm_dotL_le (k : Fin (n + 1) → ℤ) : ‖dotL k‖ ≤ qn k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (qn_nonneg k) fun x => ?_
  rw [dotL_apply, Real.norm_eq_abs]
  calc |∑ i, (k i : ℝ) * x i| ≤ ∑ i, |(k i : ℝ) * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |(k i : ℝ)| * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
    _ = (∑ i, |(k i : ℝ)|) * ‖x‖ := by rw [Finset.sum_mul]
    _ ≤ qn k * ‖x‖ := mul_le_mul_of_nonneg_right (abs_le_qn k) (norm_nonneg _)

/-- `dotL k (latticePt m)` equals `((∑ i, k i * m i : ℤ) : ℝ)`. -/
lemma dotL_latticePt (k : Fin (n + 1) → ℤ) (m : Fin (n + 1) → ℤ) :
    dotL k (latticePt m) = ((∑ i, k i * m i : ℤ) : ℝ) := by
  rw [dotL_apply]; push_cast; rfl

/-- `cos(2π k·x)`. -/
noncomputable def ccos (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Real.cos (2 * Real.pi * dotL k x)

/-- `sin(2π k·x)`. -/
noncomputable def csin (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Real.sin (2 * Real.pi * dotL k x)

/-- `ccos k` is periodic. -/
lemma isPeriodic_ccos (k : Fin (n + 1) → ℤ) : IsPeriodic (ccos k) := fun m x => by
  simp only [ccos, map_add, dotL_latticePt, mul_add]
  rw [show 2 * Real.pi * ((∑ i, k i * m i : ℤ) : ℝ) = ((∑ i, k i * m i : ℤ) : ℝ) * (2 * Real.pi)
    by ring]
  exact Real.cos_add_int_mul_two_pi _ _

/-- `csin k` is periodic. -/
lemma isPeriodic_csin (k : Fin (n + 1) → ℤ) : IsPeriodic (csin k) := fun m x => by
  simp only [csin, map_add, dotL_latticePt, mul_add]
  rw [show 2 * Real.pi * ((∑ i, k i * m i : ℤ) : ℝ) = ((∑ i, k i * m i : ℤ) : ℝ) * (2 * Real.pi)
    by ring]
  exact Real.sin_add_int_mul_two_pi _ _

/-- `ccos k` is smooth. -/
lemma contDiff_ccos (k : Fin (n + 1) → ℤ) : ContDiff ℝ ∞ (ccos k) :=
  Real.contDiff_cos.comp (contDiff_const.mul (dotL k).contDiff)

/-- `csin k` is smooth. -/
lemma contDiff_csin (k : Fin (n + 1) → ℤ) : ContDiff ℝ ∞ (csin k) :=
  Real.contDiff_sin.comp (contDiff_const.mul (dotL k).contDiff)

/-- `dotL k (Pi.single j 1)` equals `k j`. -/
lemma dotL_single (k : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    dotL k (Pi.single j 1) = k j := by
  rw [dotL_apply]
  simp [Pi.single_apply]

/-- The partial derivative of `fun x => c * ccos k x` in direction `j` is given pointwise by `fun
x => -(c * (2 * Real.pi * k j)) * csin k x`. -/
lemma pd_mul_ccos (k : Fin (n + 1) → ℤ) (c : ℝ) (j : Fin (n + 1)) :
    pd j (fun x => c * ccos k x) = fun x => -(c * (2 * Real.pi * k j)) * csin k x := by
  funext x
  have h : HasFDerivAt (fun x => c * ccos k x)
      (c • (-Real.sin (2 * Real.pi * dotL k x) • ((2 * Real.pi) • dotL k))) x :=
    (((dotL k).hasFDerivAt.const_mul (2 * Real.pi)).cos).const_mul c
  rw [pd_apply, h.fderiv]
  simp [dotL_single, csin]
  ring

/-- The partial derivative of `fun x => c * csin k x` in direction `j` is given pointwise by `fun
x => (c * (2 * Real.pi * k j)) * ccos k x`. -/
lemma pd_mul_csin (k : Fin (n + 1) → ℤ) (c : ℝ) (j : Fin (n + 1)) :
    pd j (fun x => c * csin k x) = fun x => (c * (2 * Real.pi * k j)) * ccos k x := by
  funext x
  have h : HasFDerivAt (fun x => c * csin k x)
      (c • (Real.cos (2 * Real.pi * dotL k x) • ((2 * Real.pi) • dotL k))) x :=
    (((dotL k).hasFDerivAt.const_mul (2 * Real.pi)).sin).const_mul c
  rw [pd_apply, h.fderiv]
  simp [dotL_single, ccos]
  ring


/-- `(2 : WithTop ℕ∞)` is bounded above by `∞`. -/
lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

/-- The Laplacian of `ccos k` is given pointwise by `fun x => -(4 * Real.pi ^ 2 * qn k) * ccos k
x`. -/
lemma lap_ccos (k : Fin (n + 1) → ℤ) :
    lap (ccos k) = fun x => -(4 * Real.pi ^ 2 * qn k) * ccos k x := by
  have h1 : ccos k = fun x => 1 * ccos k x := by funext x; simp
  funext x
  unfold Schauder.lap
  rw [h1]
  simp only [pd_mul_ccos, pd_mul_csin, qn, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Laplacian of `csin k` is given pointwise by `fun x => -(4 * Real.pi ^ 2 * qn k) * csin k
x`. -/
lemma lap_csin (k : Fin (n + 1) → ℤ) :
    lap (csin k) = fun x => -(4 * Real.pi ^ 2 * qn k) * csin k x := by
  have h1 : csin k = fun x => 1 * csin k x := by funext x; simp
  funext x
  unfold Schauder.lap
  rw [h1]
  simp only [pd_mul_ccos, pd_mul_csin, qn, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Green's identity `∫ g Δf = ∫ f Δg` on the torus. -/
lemma integral_mul_lap_symm {f g : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) :
    ∫ x, g x * lap f x ∂(vol (Fin (n + 1))) = ∫ x, f x * lap g x ∂(vol (Fin (n + 1))) := by
  have h1 : ∫ x, g x * lap f x ∂(vol (Fin (n + 1)))
      = - ∫ x, ∑ i, pd i g x * pd i f x ∂(vol (Fin (n + 1))) :=
    Torus.integral_mul_lap hf (hg.of_le (by norm_num)) hfp hgp
  have h2 : ∫ x, f x * lap g x ∂(vol (Fin (n + 1)))
      = - ∫ x, ∑ i, pd i f x * pd i g x ∂(vol (Fin (n + 1))) :=
    Torus.integral_mul_lap hg (hf.of_le (by norm_num)) hgp hfp
  rw [h1, h2]
  simp_rw [mul_comm (pd _ g _)]

/-- The cosine coefficient. -/
noncomputable def cC (g : (Fin (n + 1) → ℝ) → ℝ) (k : Fin (n + 1) → ℤ) : ℝ :=
  ∫ x, g x * ccos k x ∂(vol (Fin (n + 1)))

/-- The sine coefficient. -/
noncomputable def sC (g : (Fin (n + 1) → ℝ) → ℝ) (k : Fin (n + 1) → ℤ) : ℝ :=
  ∫ x, g x * csin k x ∂(vol (Fin (n + 1)))

variable {g : (Fin (n + 1) → ℝ) → ℝ}

/-- If `g` is twice continuously differentiable and `g` is periodic, then `cC (lap g) k` equals
`-(4 * Real.pi ^ 2 * qn k) * cC g k`. -/
lemma cC_lap (hg : ContDiff ℝ 2 g) (hp : IsPeriodic g) (k : Fin (n + 1) → ℤ) :
    cC (lap g) k = -(4 * Real.pi ^ 2 * qn k) * cC g k := by
  unfold cC
  simp_rw [mul_comm (lap g _)]
  rw [integral_mul_lap_symm hg ((contDiff_ccos k).of_le two_le_infty) hp (isPeriodic_ccos k),
    lap_ccos, ← integral_const_mul]
  congr 1; funext x; ring

/-- If `g` is twice continuously differentiable and `g` is periodic, then `sC (lap g) k` equals
`-(4 * Real.pi ^ 2 * qn k) * sC g k`. -/
lemma sC_lap (hg : ContDiff ℝ 2 g) (hp : IsPeriodic g) (k : Fin (n + 1) → ℤ) :
    sC (lap g) k = -(4 * Real.pi ^ 2 * qn k) * sC g k := by
  unfold sC
  simp_rw [mul_comm (lap g _)]
  rw [integral_mul_lap_symm hg ((contDiff_csin k).of_le two_le_infty) hp (isPeriodic_csin k),
    lap_csin, ← integral_const_mul]
  congr 1; funext x; ring

/-- If `g` is smooth, then `lap^[M] g` is smooth. -/
lemma contDiff_lap_iter (hg : ContDiff ℝ ∞ g) (M : ℕ) : ContDiff ℝ ∞ (lap^[M] g) := by
  induction M with
  | zero => simpa using hg
  | succ M ih => rw [Function.iterate_succ_apply']; exact contDiff_lap ih

/-- If `g` is periodic, then `lap^[M] g` is periodic. -/
lemma isPeriodic_lap_iter (hp : IsPeriodic g) (M : ℕ) : IsPeriodic (lap^[M] g) := by
  induction M with
  | zero => simpa using hp
  | succ M ih => rw [Function.iterate_succ_apply']; exact ih.lap

/-- If `g` is smooth and `g` is periodic, then `cC (lap^[M] g) k` equals `(-(4 * Real.pi ^ 2 * qn
k)) ^ M * cC g k`. -/
lemma cC_lap_iter (hg : ContDiff ℝ ∞ g) (hp : IsPeriodic g) (k : Fin (n + 1) → ℤ) (M : ℕ) :
    cC (lap^[M] g) k = (-(4 * Real.pi ^ 2 * qn k)) ^ M * cC g k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Function.iterate_succ_apply', cC_lap ((contDiff_lap_iter hg M).of_le two_le_infty)
      (isPeriodic_lap_iter hp M), ih, pow_succ]
    ring

/-- If `g` is smooth and `g` is periodic, then `sC (lap^[M] g) k` equals `(-(4 * Real.pi ^ 2 * qn
k)) ^ M * sC g k`. -/
lemma sC_lap_iter (hg : ContDiff ℝ ∞ g) (hp : IsPeriodic g) (k : Fin (n + 1) → ℤ) (M : ℕ) :
    sC (lap^[M] g) k = (-(4 * Real.pi ^ 2 * qn k)) ^ M * sC g k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Function.iterate_succ_apply', sC_lap ((contDiff_lap_iter hg M).of_le two_le_infty)
      (isPeriodic_lap_iter hp M), ih, pow_succ]
    ring

/-- If `∀ x, |g x| ≤ B`, then the absolute value of `cC g k` is bounded above by `B`. -/
lemma abs_cC_le {B : ℝ} (hB : ∀ x, |g x| ≤ B) (k : Fin (n + 1) → ℤ) : |cC g k| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := vol (Fin (n + 1)))
    (f := fun x => g x * ccos k x) (C := B) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hB x))
  simpa [cC] using h

/-- If `∀ x, |g x| ≤ B`, then the absolute value of `sC g k` is bounded above by `B`. -/
lemma abs_sC_le {B : ℝ} (hB : ∀ x, |g x| ≤ B) (k : Fin (n + 1) → ℤ) : |sC g k| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := vol (Fin (n + 1)))
    (f := fun x => g x * csin k x) (C := B) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hB x))
  simpa [sC] using h

/-- Decay of the coefficients: `|cC g k| (4π²|k|²)^M ≤ sup |Δ^M g|`. -/
lemma abs_cC_mul_le (hg : ContDiff ℝ ∞ g) (hp : IsPeriodic g) {M : ℕ} {B : ℝ}
    (hB : ∀ x, |(lap^[M] g) x| ≤ B) (k : Fin (n + 1) → ℤ) :
    |cC g k| * (4 * Real.pi ^ 2 * qn k) ^ M ≤ B := by
  have h := abs_cC_le hB k
  rw [cC_lap_iter hg hp, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg (by have := qn_nonneg k; positivity)] at h
  linarith

/-- Assume `g` is smooth, `g` is periodic, and `∀ x, |(lap^[M] g) x| ≤ B`. Then `|sC g k| * (4 *
Real.pi ^ 2 * qn k) ^ M` is bounded above by `B`. -/
lemma abs_sC_mul_le (hg : ContDiff ℝ ∞ g) (hp : IsPeriodic g) {M : ℕ} {B : ℝ}
    (hB : ∀ x, |(lap^[M] g) x| ≤ B) (k : Fin (n + 1) → ℤ) :
    |sC g k| * (4 * Real.pi ^ 2 * qn k) ^ M ≤ B := by
  have h := abs_sC_le hB k
  rw [sC_lap_iter hg hp, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg (by have := qn_nonneg k; positivity)] at h
  linarith

/-! ### Families -/

open ConvexIntegration

/-- If `F` is smooth and periodic, then the map `fun t => lap (F t)` is smooth and periodic. -/
lemma isSmoothPeriodic_lap {F : ℝ → (Fin (n + 1) → ℝ) → ℝ} (hF : IsSmoothPeriodic F) :
    IsSmoothPeriodic fun t => lap (F t) :=
  IsSmoothPeriodic.sum Finset.univ fun i _ => (hF.pd i).pd i

/-- If `F` is smooth and periodic, then the map `fun t => lap^[M] (F t)` is smooth and periodic.
-/
lemma isSmoothPeriodic_lap_iter {F : ℝ → (Fin (n + 1) → ℝ) → ℝ} (hF : IsSmoothPeriodic F)
    (M : ℕ) : IsSmoothPeriodic fun t => lap^[M] (F t) := by
  induction M with
  | zero => simpa using hF
  | succ M ih =>
    simp_rw [Function.iterate_succ_apply']
    exact isSmoothPeriodic_lap ih

/-- If `F` is smooth and periodic, then `dt^[i] F` is smooth and periodic. -/
lemma isSmoothPeriodic_dt_iter {F : ℝ → (Fin (n + 1) → ℝ) → ℝ} (hF : IsSmoothPeriodic F)
    (i : ℕ) : IsSmoothPeriodic (dt^[i] F) := by
  induction i with
  | zero => simpa using hF
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.dt

/-- If `∀ t, t ∉ Icc a b → F t = 0`, then for every `t`, if `t` lies outside `Icc a b`, then
`(dt^[i] F) t` vanishes. -/
lemma dt_iter_eq_zero {F : ℝ → (Fin (n + 1) → ℝ) → ℝ} {a b : ℝ}
    (hsupp : ∀ t, t ∉ Icc a b → F t = 0) (i : ℕ) : ∀ t, t ∉ Icc a b → (dt^[i] F) t = 0 := by
  induction i with
  | zero => simpa using hsupp
  | succ i ih =>
    intro t ht
    rw [Function.iterate_succ_apply']
    funext x
    exact IsSmoothPeriodic.dt_eq_zero_of_notMem_Icc ih ht x

/-- The Laplacian of `(0 : (Fin (n + 1) → ℝ) → ℝ)` vanishes. -/
lemma lap_zero : lap (0 : (Fin (n + 1) → ℝ) → ℝ) = 0 := by
  have h : ∀ i, pd i (0 : (Fin (n + 1) → ℝ) → ℝ) = 0 := fun i => pd_const (0 : ℝ) i
  funext x
  simp [Schauder.lap, h]

/-- `lap^[M] (0 : (Fin (n + 1) → ℝ) → ℝ)` vanishes. -/
lemma lap_iter_zero (M : ℕ) : lap^[M] (0 : (Fin (n + 1) → ℝ) → ℝ) = 0 := by
  induction M with
  | zero => rfl
  | succ M ih => rw [Function.iterate_succ_apply', ih, lap_zero]

end Schauder.InvLapAux
