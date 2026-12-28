import PDEResLib.ConvexIntegration.Schauder.InvLapAux1
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries

/-!
# Auxiliary material for the inverse Laplacian, II: complex Fourier series

The exponentials `ek k x = exp(2πi k·x)`, the complex coefficients `ghat g k = cC g k - i sC g k`,
Fourier inversion for continuous periodic functions with summable coefficients (from Mathlib's
`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`), summability of `(1 + |k|²)^{-(n+1)}`
over `ℤ^{n+1}`, and rapid decay of the coefficients of smooth periodic functions.
-/

open MeasureTheory Set Filter Topology Torus Complex
open scoped ContDiff

namespace Schauder.InvLapAux

variable {n : ℕ}

/-- `e_k(x) = exp(2πi k·x)`. -/
noncomputable def ek (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * dotL k x : ℝ) : ℂ) * I)

/-- `ek k x` equals `(ccos k x : ℂ) + (csin k x : ℂ) * I`. -/
lemma ek_eq (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) :
    ek k x = (ccos k x : ℂ) + (csin k x : ℂ) * I := by
  rw [ek, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; rfl

/-- The norm of `ek k x` equals one. -/
lemma norm_ek (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) : ‖ek k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- `ek (-k) x` equals `(ccos k x : ℂ) - (csin k x : ℂ) * I`. -/
lemma ek_neg_eq (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) :
    ek (-k) x = (ccos k x : ℂ) - (csin k x : ℂ) * I := by
  have h : dotL (-k) x = -dotL k x := by simp [dotL_apply, ← Finset.sum_neg_distrib]
  rw [ek, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [ccos, csin, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- `ek k` is periodic. -/
lemma isPeriodic_ek (k : Fin (n + 1) → ℤ) : IsPeriodic (ek k) := fun m x => by
  rw [ek_eq, ek_eq, isPeriodic_ccos k m x, isPeriodic_csin k m x]

/-- The complex Fourier coefficient. -/
noncomputable def ghat (g : (Fin (n + 1) → ℝ) → ℝ) (k : Fin (n + 1) → ℤ) : ℂ :=
  (cC g k : ℂ) - (sC g k : ℂ) * I

/-- The norm of `ghat g k` is bounded above by `|cC g k| + |sC g k|`. -/
lemma norm_ghat_le (g : (Fin (n + 1) → ℝ) → ℝ) (k : Fin (n + 1) → ℤ) :
    ‖ghat g k‖ ≤ |cC g k| + |sC g k| := by
  refine (norm_sub_le _ _).trans ?_
  simp [Complex.norm_real]

/-- `(ghat g k * ek k x).re` equals `cC g k * ccos k x + sC g k * csin k x`. -/
lemma re_ghat_mul_ek (g : (Fin (n + 1) → ℝ) → ℝ) (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) :
    (ghat g k * ek k x).re = cC g k * ccos k x + sC g k * csin k x := by
  simp [ghat, ek_eq]

/-! ### Fourier inversion -/

section inversion

open UnitAddTorus

/-- The projection `ℝ^{n+1} → 𝕋^{n+1}`. -/
noncomputable def torusProj : (Fin (n + 1) → ℝ) → UnitAddTorus (Fin (n + 1)) :=
  Pi.map fun _ => (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))

/-- `torusProj (n := n)` is a quotient map. -/
lemma isQuotientMap_torusProj : Topology.IsQuotientMap (torusProj (n := n)) :=
  (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

/-- `mFourier k (torusProj x)` equals `ek k x`. -/
lemma mFourier_torusProj (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) :
    mFourier k (torusProj x) = ek k x := by
  simp only [mFourier, ContinuousMap.coe_mk, torusProj, Pi.map_apply]
  rw [ek, dotL_apply]
  have : ∀ i, AddCircle.fourier (T := 1) (k i) ((x i : ℝ) : AddCircle (1 : ℝ))
      = Complex.exp (((2 * Real.pi * ((k i : ℝ) * x i) : ℝ) : ℂ) * I) := fun i => by
    rw [AddCircle.fourier_coe_apply]; push_cast; ring_nf
  simp_rw [this, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]

/-- `∫ x in {x : Fin (n + 1) → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin (n + 1) → ℝ) i) ((0 : Fin (n + 1) → ℝ)
i + 1)}, f x` is the integral `∫ x, f x ∂(vol (Fin (n + 1)))`. -/
lemma integral_box_eq_cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin (n + 1) → ℝ) → E) :
    ∫ x in {x : Fin (n + 1) → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin (n + 1) → ℝ) i)
      ((0 : Fin (n + 1) → ℝ) i + 1)}, f x = ∫ x, f x ∂(vol (Fin (n + 1))) := by
  have h1 : {x : Fin (n + 1) → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin (n + 1) → ℝ) i)
      ((0 : Fin (n + 1) → ℝ) i + 1)}
      = Set.pi univ fun i => Ioc ((0 : Fin (n + 1) → ℝ) i) ((1 : Fin (n + 1) → ℝ) i) := by
    ext x; simp
  have h2 : ∫ x in Set.pi univ (fun i => Ioc ((0 : Fin (n + 1) → ℝ) i) ((1 : Fin (n + 1) → ℝ) i)),
      f x = ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, f x :=
    setIntegral_congr_set (μ := volume) Measure.univ_pi_Ioc_ae_eq_Icc
  rw [h1, h2, vol, setIntegral_cube_eq_Icc]

/-- If `g` is continuous and `∀ x, G (torusProj x) = g x`, then `mFourierCoeff G k` equals `ghat g
k`. -/
lemma mFourierCoeff_lift {g : (Fin (n + 1) → ℝ) → ℝ} (hc : Continuous g)
    (G : C(UnitAddTorus (Fin (n + 1)), ℂ)) (hG : ∀ x, G (torusProj x) = g x)
    (k : Fin (n + 1) → ℤ) : mFourierCoeff G k = ghat g k := by
  rw [mFourierCoeff_eq_integral G k 0]
  have h : ∀ x : Fin (n + 1) → ℝ, mFourier (-k) (fun i => (x i : UnitAddCircle)) •
      G (fun i => (x i : UnitAddCircle))
      = ((g x * ccos k x : ℝ) : ℂ) - ((g x * csin k x : ℝ) : ℂ) * I := fun x => by
    change mFourier (-k) (torusProj x) • G (torusProj x) = _
    rw [mFourier_torusProj, hG, ek_neg_eq, smul_eq_mul]
    push_cast; ring
  simp_rw [h]
  rw [integral_box_eq_cube]
  have hi1 : Integrable (fun x => ((g x * ccos k x : ℝ) : ℂ)) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (Complex.continuous_ofReal.comp
      (hc.mul (contDiff_ccos k).continuous))
  have hi2 : Integrable (fun x => ((g x * csin k x : ℝ) : ℂ) * I) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous ((Complex.continuous_ofReal.comp
      (hc.mul (contDiff_csin k).continuous)).mul continuous_const)
  rw [integral_sub hi1 hi2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  rfl

/-- **Fourier inversion** for continuous periodic functions with summable coefficients. -/
theorem hasSum_ghat {g : (Fin (n + 1) → ℝ) → ℝ} (hc : Continuous g) (hp : IsPeriodic g)
    (hs : Summable fun k => ‖ghat g k‖) (x : Fin (n + 1) → ℝ) :
    HasSum (fun k => ghat g k * ek k x) (g x : ℂ) := by
  set g' : C(Fin (n + 1) → ℝ, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hc⟩
  set π' : C(Fin (n + 1) → ℝ, UnitAddTorus (Fin (n + 1))) :=
    ⟨torusProj, isQuotientMap_torusProj.continuous⟩
  have hπ' : Topology.IsQuotientMap π' := isQuotientMap_torusProj
  have hfac : Function.FactorsThrough g' π' := by
    intro a b hab
    have : ∀ i, ∃ m : ℤ, b i = a i + m := fun i => by
      have hi := congrFun hab i
      simp only [π', ContinuousMap.coe_mk, torusProj, Pi.map_apply] at hi
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hi)
      exact ⟨m, by simp at hm; linarith⟩
    choose m hm using this
    have hb : b = a + latticePt m := by funext i; simp [hm i, latticePt]
    simp only [g', ContinuousMap.coe_mk, hb, hp m a]
  set G := hπ'.lift g' hfac
  have hG : ∀ x, G (torusProj x) = g x := fun x =>
    DFunLike.congr_fun (hπ'.lift_comp g' hfac) x
  have hcoef : mFourierCoeff G = ghat g := funext (mFourierCoeff_lift hc G hG)
  have h := hasSum_mFourier_series_apply_of_summable (f := G)
    (by rw [hcoef]; exact hs.of_norm) (torusProj x)
  rw [hG, hcoef] at h
  simpa only [mFourier_torusProj, smul_eq_mul] using h

end inversion

/-! ### Summability over `ℤ^{n+1}` -/

/-- `fun m : ℤ => ((1 + (m : ℝ) ^ 2))⁻¹` is summable. -/
lemma summable_int_weight : Summable fun m : ℤ => ((1 + (m : ℝ) ^ 2))⁻¹ := by
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.2 one_lt_two) ?_
  filter_upwards [eventually_cofinite_ne 0] with m hm
  have hm' : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
  exact inv_anti₀ hm' (by linarith)

/-- `fun k : Fin d → ℤ => ∏ i, ((1 + ((k i : ℤ) : ℝ) ^ 2))⁻¹` is summable. -/
lemma summable_prod_weight (d : ℕ) :
    Summable fun k : Fin d → ℤ => ∏ i, ((1 + ((k i : ℤ) : ℝ) ^ 2))⁻¹ := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).summable_iff]
    have h := Summable.mul_of_nonneg summable_int_weight ih (fun m => by positivity)
      (fun k => Finset.prod_nonneg fun i _ => by positivity)
    refine h.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ, mul_comm]

/-- `fun k : Fin (n + 1) → ℤ => ((1 + qn k) ^ (n + 1))⁻¹` is summable. -/
lemma summable_weight : Summable fun k : Fin (n + 1) → ℤ => ((1 + qn k) ^ (n + 1))⁻¹ := by
  refine Summable.of_nonneg_of_le (fun k => by have := qn_nonneg k; positivity) (fun k => ?_)
    (summable_prod_weight (n + 1))
  rw [show ((1 + qn k) ^ (n + 1))⁻¹ = ∏ _i : Fin (n + 1), (1 + qn k)⁻¹ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]]
  refine Finset.prod_le_prod₀ (fun i _ => by have := qn_nonneg k; positivity) fun i _ => ?_
  refine inv_anti₀ (by positivity) ?_
  have : ((k i : ℤ) : ℝ) ^ 2 ≤ qn k := Finset.single_le_sum (f := fun i => ((k i : ℝ)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

/-! ### Rapidly decreasing sequences -/

/-- Rapid decay of a coefficient sequence. -/
def RD (a : (Fin (n + 1) → ℤ) → ℂ) : Prop := ∀ N : ℕ, ∃ C, ∀ k, ‖a k‖ * (1 + qn k) ^ N ≤ C

/-- If `a` is a rapidly decreasing coefficient sequence, then the map `fun k => ‖a k‖ * (1 + qn k)
^ N` is summable. -/
lemma RD.summable_mul {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) (N : ℕ) :
    Summable fun k => ‖a k‖ * (1 + qn k) ^ N := by
  obtain ⟨C, hC⟩ := ha (N + (n + 1))
  refine Summable.of_nonneg_of_le (fun k => by have := qn_nonneg k; positivity) (fun k => ?_)
    (summable_weight.mul_left C)
  have hq : 0 < 1 + qn k := by have := qn_nonneg k; linarith
  have h := hC k
  rw [pow_add, ← mul_assoc] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

/-- If `a` is a rapidly decreasing coefficient sequence, then the map `fun k => ‖a k‖` is
summable. -/
lemma RD.summable_norm {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) : Summable fun k => ‖a k‖ := by
  simpa using ha.summable_mul 0

/-- If `a` is a rapidly decreasing coefficient sequence and `∀ k, ‖b k‖ ≤ D * (1 + qn k) ^ p`,
then the map `fun k => a k * b k` is a rapidly decreasing coefficient sequence. -/
lemma RD.mul {a b : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) {D : ℝ} {p : ℕ}
    (hb : ∀ k, ‖b k‖ ≤ D * (1 + qn k) ^ p) : RD fun k => a k * b k := by
  intro N
  obtain ⟨C, hC⟩ := ha (N + p)
  refine ⟨|D| * C, fun k => ?_⟩
  have hq : 0 ≤ 1 + qn k := by have := qn_nonneg k; linarith
  rw [norm_mul]
  calc ‖a k‖ * ‖b k‖ * (1 + qn k) ^ N ≤ ‖a k‖ * (|D| * (1 + qn k) ^ p) * (1 + qn k) ^ N := by
        gcongr; exact (hb k).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))
    _ = |D| * (‖a k‖ * (1 + qn k) ^ (N + p)) := by ring
    _ ≤ |D| * C := mul_le_mul_of_nonneg_left (hC k) (abs_nonneg D)

/-! ### Rapid decay of the coefficients of smooth periodic functions -/

/-- `(1 : ℝ)` is bounded above by `4 * Real.pi ^ 2`. -/
lemma one_le_four_pi_sq : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
  nlinarith [Real.two_le_pi]

/-- Assume `g` is smooth, `g` is periodic, `∀ x, |g x| ≤ B₀`, and `∀ x, |(lap^[M] g) x| ≤ B`. Then
`‖ghat g k‖ * (1 + qn k) ^ M` is bounded above by `2 ^ (M + 1) * (B₀ + B)`. -/
lemma norm_ghat_mul_le {g : (Fin (n + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hp : IsPeriodic g)
    {M : ℕ} {B₀ B : ℝ} (hB₀ : ∀ x, |g x| ≤ B₀) (hB : ∀ x, |(lap^[M] g) x| ≤ B)
    (k : Fin (n + 1) → ℤ) : ‖ghat g k‖ * (1 + qn k) ^ M ≤ 2 ^ (M + 1) * (B₀ + B) := by
  have hB₀0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h2 : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
  rcases eq_or_ne k 0 with rfl | hk
  · have hq : qn (0 : Fin (n + 1) → ℤ) = 0 := by simp [qn]
    rw [hq, add_zero, one_pow, mul_one]
    refine (norm_ghat_le g 0).trans ?_
    have := abs_cC_le hB₀ 0
    have := abs_sC_le hB₀ 0
    rw [pow_succ]
    nlinarith
  · have hq := one_le_qn hk
    have hpi := one_le_four_pi_sq
    have hc := abs_cC_mul_le hg hp hB k
    have hs := abs_sC_mul_le hg hp hB k
    have hle : (1 + qn k) ^ M ≤ 2 ^ M * (4 * Real.pi ^ 2 * qn k) ^ M := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith) M
    have hX : 0 ≤ (4 * Real.pi ^ 2 * qn k) ^ M := by positivity
    calc ‖ghat g k‖ * (1 + qn k) ^ M
        ≤ (|cC g k| + |sC g k|) * (2 ^ M * (4 * Real.pi ^ 2 * qn k) ^ M) :=
          mul_le_mul (norm_ghat_le g k) hle (by positivity) (by positivity)
      _ = 2 ^ M * (|cC g k| * (4 * Real.pi ^ 2 * qn k) ^ M
            + |sC g k| * (4 * Real.pi ^ 2 * qn k) ^ M) := by ring
      _ ≤ 2 ^ M * (B + B) := by gcongr
      _ ≤ 2 ^ (M + 1) * (B₀ + B) := by rw [pow_succ]; nlinarith

/-- If `g` is smooth and `g` is periodic, then there exists `B` such that for every `x`, the
absolute value of `(lap^[M] g) x` is bounded above by `B`. -/
lemma exists_abs_le_lap_iter {g : (Fin (n + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : IsPeriodic g) (M : ℕ) : ∃ B, ∀ x, |(lap^[M] g) x| ≤ B := by
  obtain ⟨B, hB⟩ := (isPeriodic_lap_iter hp M).exists_bound (contDiff_lap_iter hg M).continuous
  exact ⟨B, fun x => by simpa [Real.norm_eq_abs] using hB x⟩

/-- If `g` is smooth and `g` is periodic, then `ghat g` is a rapidly decreasing coefficient
sequence. -/
lemma RD_ghat {g : (Fin (n + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hp : IsPeriodic g) :
    RD (ghat g) := by
  intro N
  obtain ⟨B₀, hB₀⟩ := exists_abs_le_lap_iter hg hp 0
  obtain ⟨B, hB⟩ := exists_abs_le_lap_iter hg hp N
  exact ⟨_, norm_ghat_mul_le hg hp (fun x => by simpa using hB₀ x) hB⟩

/-- The multiplier `-1/(4π²|k|²)` (and `0` at `k = 0`). -/
noncomputable def cfac (k : Fin (n + 1) → ℤ) : ℂ :=
  if k = 0 then 0 else ((-(4 * Real.pi ^ 2 * qn k))⁻¹ : ℝ)

/-- The norm of `cfac k` is bounded above by `1`. -/
lemma norm_cfac_le (k : Fin (n + 1) → ℤ) : ‖cfac k‖ ≤ 1 := by
  unfold cfac
  split_ifs with hk
  · simp
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_neg,
      abs_of_pos (by have := qn_pos hk; positivity)]
    have := one_le_qn hk
    have := one_le_four_pi_sq
    exact inv_le_one_of_one_le₀ (by nlinarith)

/-- If `k ≠ 0`, then `cfac k * ((-(4 * Real.pi ^ 2 * qn k) : ℝ) : ℂ)` equals one. -/
lemma cfac_mul {k : Fin (n + 1) → ℤ} (hk : k ≠ 0) :
    cfac k * ((-(4 * Real.pi ^ 2 * qn k) : ℝ) : ℂ) = 1 := by
  rw [cfac, if_neg hk, ← Complex.ofReal_mul, inv_mul_cancel₀, Complex.ofReal_one]
  have := qn_pos hk
  have := Real.pi_pos
  have : 0 < 4 * Real.pi ^ 2 * qn k := by positivity
  linarith

end Schauder.InvLapAux
