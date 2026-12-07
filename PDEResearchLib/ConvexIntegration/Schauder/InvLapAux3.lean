import PDEResearchLib.ConvexIntegration.Schauder.InvLapAux2
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Auxiliary material for the inverse Laplacian, III: smooth Fourier series

Joint smoothness of `(t, x) ↦ Σ_k A_k(t) e_k(x)` for rapidly decreasing smooth coefficients
(termwise differentiation, `contDiff_tsum`), termwise partial derivatives of such series, and the
construction of a smooth periodic family solving `Δ U(t) = G(t)`.
-/

open MeasureTheory Set Filter Topology Torus Complex
open scoped ContDiff

namespace Schauder.InvLapAux

variable {n : ℕ}

/-- `((m : ℕ∞) : WithTop ℕ∞)` is bounded above by `∞`. -/
lemma infty_le (m : ℕ) : ((m : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

/-- `s ↦ exp(i s)`. -/
noncomputable def Eexp (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * I)

/-- The derivative of `Eexp` at `s` is `Eexp s * I`. -/
lemma hasDerivAt_Eexp (s : ℝ) : HasDerivAt Eexp (Eexp s * I) s := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ) * I) (1 * I) s :=
    (hasDerivAt_id s).ofReal_comp.mul_const I
  have h2 := h.cexp
  rw [one_mul] at h2
  exact h2

/-- `Eexp` is smooth. -/
lemma contDiff_Eexp : ContDiff ℝ ∞ Eexp :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- The derivative of order `i` of `Eexp` is given pointwise by `fun s => I ^ i * Eexp s`. -/
lemma iteratedDeriv_Eexp (i : ℕ) : iteratedDeriv i Eexp = fun s => I ^ i * Eexp s := by
  induction i with
  | zero => funext s; simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [((hasDerivAt_Eexp s).const_mul (I ^ i)).deriv, pow_succ]
    ring

/-- The norm of `iteratedFDeriv ℝ i Eexp s` equals one. -/
lemma norm_iteratedFDeriv_Eexp (i : ℕ) (s : ℝ) : ‖iteratedFDeriv ℝ i Eexp s‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_Eexp]
  simp [Eexp, Complex.norm_exp_ofReal_mul_I]

/-- If `g` is smooth, then the norm of `iteratedFDeriv ℝ i (g ∘ L) x` is bounded above by
`‖iteratedFDeriv ℝ i g (L x)‖ * ‖L‖ ^ i`. -/
lemma norm_iteratedFDeriv_comp_clm_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} (hg : ContDiff ℝ ∞ g) (L : E →L[ℝ] F) (x : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i g (L x)‖ * ‖L‖ ^ i := by
  rw [L.iteratedFDeriv_comp_right hg x (infty_le i)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp [Finset.prod_const]

/-- `2π k·`, so that `ek k = Eexp ∘ Rk k`. -/
noncomputable def Rk (k : Fin (n + 1) → ℤ) : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := (2 * Real.pi) • dotL k

/-- `ek k x` equals `Eexp (Rk k x)`. -/
lemma ek_eq_Eexp (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) : ek k x = Eexp (Rk k x) := by
  simp [ek, Eexp, Rk]

/-- The norm of `Rk k` is bounded above by `2 * Real.pi * (1 + qn k)`. -/
lemma norm_Rk_le (k : Fin (n + 1) → ℤ) : ‖Rk k‖ ≤ 2 * Real.pi * (1 + qn k) := by
  unfold Rk
  refine (norm_smul_le (2 * Real.pi) (dotL k)).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have := norm_dotL_le k
  gcongr
  linarith

/-- **Joint smoothness** of a Fourier series with rapidly decreasing smooth coefficients. -/
theorem contDiff_series_family (A : (Fin (n + 1) → ℤ) → ℝ → ℂ) (hA : ∀ k, ContDiff ℝ ∞ (A k))
    (hb : ∀ i N : ℕ, ∃ C, ∀ k t, ‖iteratedDeriv i (A k) t‖ * (1 + qn k) ^ N ≤ C) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin (n + 1) → ℝ) => ∑' k, A k p.1 * ek k p.2 := by
  choose C hC using hb
  have hC0 : ∀ i N, 0 ≤ C i N := fun i N =>
    le_trans (by have := qn_nonneg (0 : Fin (n + 1) → ℤ); positivity) (hC i N 0 0)
  set R : (Fin (n + 1) → ℤ) → ℝ × (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun k =>
    (Rk k).comp (ContinuousLinearMap.snd ℝ ℝ (Fin (n + 1) → ℝ))
  have hterm : ∀ k, (fun p : ℝ × (Fin (n + 1) → ℝ) => A k p.1 * ek k p.2)
      = fun p => (A k ∘ ContinuousLinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ)) p * (Eexp ∘ R k) p := by
    intro k; funext p; simp [R, ek_eq_Eexp]
  have hf1 : ∀ k, ContDiff ℝ ∞ (A k ∘ ContinuousLinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ)) :=
    fun k => (hA k).comp (ContinuousLinearMap.contDiff _)
  have hf2 : ∀ k, ContDiff ℝ ∞ (Eexp ∘ R k) :=
    fun k => contDiff_Eexp.comp (ContinuousLinearMap.contDiff _)
  set K : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * C i (m + (n + 1)) * (2 * Real.pi) ^ (m - i)
  refine contDiff_tsum (N := ⊤) (v := fun m k => K m * ((1 + qn k) ^ (n + 1))⁻¹)
    (fun k => by rw [hterm k]; exact (hf1 k).mul (hf2 k))
    (fun m _ => summable_weight.mul_left (K m)) (fun m k p _ => ?_)
  rw [hterm k]
  have hq1 : 1 ≤ 1 + qn k := by have := qn_nonneg k; linarith
  have hq0 : 0 < 1 + qn k := by linarith
  refine (norm_iteratedFDeriv_mul_le (hf1 k) (hf2 k) p (infty_le m)).trans ?_
  simp only [K, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  -- the coefficient factor
  have h1 : ‖iteratedFDeriv ℝ i (A k ∘ ContinuousLinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ)) p‖
      ≤ ‖iteratedDeriv i (A k) p.1‖ := by
    refine (norm_iteratedFDeriv_comp_clm_le (hA k) _ p i).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have : ‖ContinuousLinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ)‖ ^ i ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)
    calc _ ≤ ‖iteratedDeriv i (A k) p.1‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := mul_one _
  -- the exponential factor
  have h2 : ‖iteratedFDeriv ℝ (m - i) (Eexp ∘ R k) p‖
      ≤ (2 * Real.pi) ^ (m - i) * (1 + qn k) ^ m := by
    refine (norm_iteratedFDeriv_comp_clm_le contDiff_Eexp _ p (m - i)).trans ?_
    rw [norm_iteratedFDeriv_Eexp, one_mul]
    have hR : ‖R k‖ ≤ 2 * Real.pi * (1 + qn k) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖Rk k‖ * ‖ContinuousLinearMap.snd ℝ ℝ (Fin (n + 1) → ℝ)‖ ≤ ‖Rk k‖ * 1 := by
            gcongr; exact ContinuousLinearMap.norm_snd_le _ _ _
        _ ≤ _ := by rw [mul_one]; exact norm_Rk_le k
    calc ‖R k‖ ^ (m - i) ≤ (2 * Real.pi * (1 + qn k)) ^ (m - i) := by gcongr
      _ = (2 * Real.pi) ^ (m - i) * (1 + qn k) ^ (m - i) := mul_pow _ _ _
      _ ≤ (2 * Real.pi) ^ (m - i) * (1 + qn k) ^ m := by
          gcongr
          first | exact hq1 | omega
  have h3 : ‖iteratedDeriv i (A k) p.1‖ * (1 + qn k) ^ (m + (n + 1)) ≤ C i (m + (n + 1)) :=
    hC i _ k p.1
  have hX : 0 ≤ ‖iteratedDeriv i (A k) p.1‖ := norm_nonneg _
  calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (A k ∘ ContinuousLinearMap.fst ℝ ℝ _) p‖
        * ‖iteratedFDeriv ℝ (m - i) (Eexp ∘ R k) p‖
      ≤ (m.choose i : ℝ) * ‖iteratedDeriv i (A k) p.1‖
        * ((2 * Real.pi) ^ (m - i) * (1 + qn k) ^ m) := by gcongr
    _ = (m.choose i : ℝ) * (2 * Real.pi) ^ (m - i)
        * (‖iteratedDeriv i (A k) p.1‖ * (1 + qn k) ^ (m + (n + 1)))
        * ((1 + qn k) ^ (n + 1))⁻¹ := by
          rw [pow_add]; field_simp
    _ ≤ (m.choose i : ℝ) * (2 * Real.pi) ^ (m - i) * C i (m + (n + 1))
        * ((1 + qn k) ^ (n + 1))⁻¹ := by gcongr
    _ = _ := by ring

/-! ### Series with fixed coefficients -/

/-- The Fourier series with coefficients `a`. -/
noncomputable def S (a : (Fin (n + 1) → ℤ) → ℂ) (x : Fin (n + 1) → ℝ) : ℂ := ∑' k, a k * ek k x

/-- If `a` is a rapidly decreasing coefficient sequence, then the map `fun k => a k * ek k x` is
summable. -/
lemma summable_S {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) (x : Fin (n + 1) → ℝ) :
    Summable fun k => a k * ek k x :=
  Summable.of_norm (ha.summable_norm.congr fun k => by rw [norm_mul, norm_ek, mul_one])

/-- `S a` is periodic. -/
lemma isPeriodic_S (a : (Fin (n + 1) → ℤ) → ℂ) : IsPeriodic (S a) := fun m x => by
  simp only [S, isPeriodic_ek _ m x]

/-- If `a` is a rapidly decreasing coefficient sequence, then `S a` is smooth. -/
lemma contDiff_S {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) : ContDiff ℝ ∞ (S a) := by
  have hb : ∀ i N : ℕ, ∃ C, ∀ k t,
      ‖iteratedDeriv i (fun _ : ℝ => a k) t‖ * (1 + qn k) ^ N ≤ C := by
    intro i N
    obtain ⟨C, hC⟩ := ha N
    refine ⟨max C 0, fun k t => ?_⟩
    rw [iteratedDeriv_const]
    split_ifs
    · exact (hC k).trans (le_max_left _ _)
    · simp
  have h := contDiff_series_family (n := n) (fun k _ => a k) (fun k => contDiff_const) hb
  have he : S a = (fun p : ℝ × (Fin (n + 1) → ℝ) => ∑' k, (fun _ : ℝ => a k) p.1 * ek k p.2) ∘
      (fun x => ((0 : ℝ), x)) := by
    funext x; rfl
  rw [he]
  exact h.comp (contDiff_const.prodMk contDiff_id)

/-- The derivative of `ek k`. -/
noncomputable def ekD (k : Fin (n + 1) → ℤ) : (Fin (n + 1) → ℝ) →L[ℝ] ℂ :=
  ((2 * Real.pi) • dotL k).smulRight I

/-- `ek k x` equals `Complex.exp (ekD k x)`. -/
lemma ek_eq_exp_ekD (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) :
    ek k x = Complex.exp (ekD k x) := by
  simp [ek, ekD, Complex.real_smul]

/-- The Fréchet derivative of `ek k` at `x` is `ek k x • ekD k`. -/
lemma hasFDerivAt_ek (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) :
    HasFDerivAt (ek k) (ek k x • ekD k) x := by
  have h := (ekD k).hasFDerivAt.cexp (x := x)
  have he : ek k = fun x => Complex.exp (ekD k x) := funext (ek_eq_exp_ekD k)
  rw [he]
  exact h

/-- The norm of `ekD k` is bounded above by `2 * Real.pi * (1 + qn k)`. -/
lemma norm_ekD_le (k : Fin (n + 1) → ℤ) : ‖ekD k‖ ≤ 2 * Real.pi * (1 + qn k) := by
  unfold ekD
  rw [ContinuousLinearMap.norm_smulRight_apply, Complex.norm_I, mul_one]
  exact norm_Rk_le k

/-- `ekD k (Pi.single j 1)` equals `2 * Real.pi * I * k j`. -/
lemma ekD_single (k : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    ekD k (Pi.single j 1) = 2 * Real.pi * I * k j := by
  simp [ekD, dotL_single, Complex.real_smul]
  ring

/-- If `a` is a rapidly decreasing coefficient sequence, then the map `fun k => a k * (2 * Real.pi
* I * k j)` is a rapidly decreasing coefficient sequence. -/
lemma RD.mul_ekD {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) (j : Fin (n + 1)) :
    RD fun k => a k * (2 * Real.pi * I * k j) := by
  refine ha.mul (D := 2 * Real.pi) (p := 1) fun k => ?_
  rw [← ekD_single, pow_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have : ‖(Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ)‖ = 1 := by simp [Pi.norm_single]
  rw [this, mul_one]
  exact norm_ekD_le k

/-- If `a` is a rapidly decreasing coefficient sequence, then the Fréchet derivative of `S a` at
`x` is `(∑' k, a k • (ek k x • ekD k))`. -/
lemma hasFDerivAt_S {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) (x : Fin (n + 1) → ℝ) :
    HasFDerivAt (S a) (∑' k, a k • (ek k x • ekD k)) x := by
  have hu : Summable fun k => ‖a k‖ * (2 * Real.pi * (1 + qn k)) := by
    have := (ha.summable_mul 1).mul_left (2 * Real.pi)
    refine this.congr fun k => ?_
    ring
  refine hasFDerivAt_tsum hu (fun k y => (hasFDerivAt_ek k y).const_mul (a k)) (fun k y => ?_)
    (summable_S ha 0) x
  rw [norm_smul, norm_smul, norm_ek, one_mul]
  gcongr
  exact norm_ekD_le k

/-- If `a` is a rapidly decreasing coefficient sequence, then the map `fun k => a k • (ek k x •
ekD k)` is summable. -/
lemma summable_derivS {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) (x : Fin (n + 1) → ℝ) :
    Summable fun k => a k • (ek k x • ekD k) := by
  refine Summable.of_norm_bounded ((ha.summable_mul 1).mul_left (2 * Real.pi)) fun k => ?_
  rw [norm_smul, norm_smul, norm_ek, one_mul, pow_one]
  calc ‖a k‖ * ‖ekD k‖ ≤ ‖a k‖ * (2 * Real.pi * (1 + qn k)) := by
        gcongr; exact norm_ekD_le k
    _ = _ := by ring

/-- If `a` is a rapidly decreasing coefficient sequence, then the partial derivative of `S a` in
direction `j` equals `S fun k => a k * (2 * Real.pi * I * k j)`. -/
lemma pd_S {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) (j : Fin (n + 1)) :
    pd j (S a) = S fun k => a k * (2 * Real.pi * I * k j) := by
  funext x
  rw [pd_apply, (hasFDerivAt_S ha x).fderiv]
  have h := ((summable_derivS ha x).hasSum).mapL
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ))
  rw [ContinuousLinearMap.apply_apply] at h
  rw [h.tsum_eq.symm]
  simp only [ContinuousLinearMap.apply_apply, smul_apply, ekD_single,
    smul_eq_mul, S]
  congr 1; funext k; ring

/-- If `f` is differentiable, then the partial derivative of `fun x => (f x).re` in direction `j`
is given pointwise by `fun x => (pd j f x).re`. -/
lemma pd_re {f : (Fin (n + 1) → ℝ) → ℂ} (hf : Differentiable ℝ f) (j : Fin (n + 1)) :
    pd j (fun x => (f x).re) = fun x => (pd j f x).re := by
  funext x
  have h := Complex.reCLM.hasFDerivAt.comp x (hf x).hasFDerivAt
  rw [pd_apply, pd_apply]
  have : (fun x => (f x).re) = Complex.reCLM ∘ f := by funext y; simp
  rw [this, h.fderiv]
  simp

/-- If `a` is a rapidly decreasing coefficient sequence, then the partial derivative of `fun x =>
(S a x).re` in direction `j` is given pointwise by `fun x => (S (fun k => a k * (2 * Real.pi * I *
k j)) x).re`. -/
lemma pd_re_S {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) (j : Fin (n + 1)) :
    pd j (fun x => (S a x).re) = fun x => (S (fun k => a k * (2 * Real.pi * I * k j)) x).re := by
  rw [pd_re ((contDiff_S ha).differentiable (by simp)), pd_S ha]

/-- If `a` is a rapidly decreasing coefficient sequence, then the Laplacian of `fun x => (S a
x).re` is given pointwise by `fun x => (S (fun k => a k * ((-(4 * Real.pi ^ 2 * qn k) : ℝ) : ℂ))
x).re`. -/
lemma lap_re_S {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) :
    lap (fun x => (S a x).re)
      = fun x => (S (fun k => a k * ((-(4 * Real.pi ^ 2 * qn k) : ℝ) : ℂ)) x).re := by
  funext x
  unfold Schauder.lap
  simp_rw [pd_re_S ha, pd_re_S (ha.mul_ekD _)]
  rw [← Complex.re_sum]
  congr 1
  simp only [S]
  rw [← Summable.tsum_finsetSum fun j _ => summable_S ((ha.mul_ekD j).mul_ekD j) x]
  congr 1; funext k
  simp only [qn, ← Finset.sum_mul]
  push_cast
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring_nf
  rw [Complex.I_sq]
  ring

/-- If `a` is a rapidly decreasing coefficient sequence, then the map `fun k => a k * cfac k` is a
rapidly decreasing coefficient sequence. -/
lemma RD.mul_cfac {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) : RD fun k => a k * cfac k :=
  ha.mul (D := 1) (p := 0) fun k => by simpa using norm_cfac_le k

/-- If `a` is a rapidly decreasing coefficient sequence and `a 0 = 0`, then `∫ x, (S a x).re ∂(vol
(Fin (n + 1)))` vanishes. -/
lemma integral_re_S {a : (Fin (n + 1) → ℤ) → ℂ} (ha : RD a) (h0 : a 0 = 0) :
    ∫ x, (S a x).re ∂(vol (Fin (n + 1))) = 0 := by
  have hb := ha.mul_cfac
  have he : (fun x => (S a x).re) = lap (fun x => (S (fun k => a k * cfac k) x).re) := by
    rw [lap_re_S hb]
    funext x
    congr 2
    funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [h0]
    · rw [mul_assoc, cfac_mul hk, mul_one]
  have h := Schauder.integral_lap_eq_zero (Complex.reCLM.contDiff.comp (contDiff_S hb))
    ((isPeriodic_S _).comp' Complex.re)
  rw [he]
  exact h

/-- `ccos 0 x` equals one. -/
lemma ccos_zero (x : Fin (n + 1) → ℝ) : ccos 0 x = 1 := by simp [ccos, dotL_apply]

/-- `csin 0 x` vanishes. -/
lemma csin_zero (x : Fin (n + 1) → ℝ) : csin 0 x = 0 := by simp [csin, dotL_apply]

/-- If `∫ x, g x ∂(vol (Fin (n + 1))) = 0`, then `ghat g 0` vanishes. -/
lemma ghat_zero {g : (Fin (n + 1) → ℝ) → ℝ} (h0 : ∫ x, g x ∂(vol (Fin (n + 1))) = 0) :
    ghat g 0 = 0 := by
  simp [ghat, cC, sC, ccos_zero, csin_zero, h0]

/-- Uniqueness: a smooth periodic harmonic function with zero mean vanishes. -/
theorem eq_zero_of_lap_eq_zero {w : (Fin (n + 1) → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w)
    (hp : IsPeriodic w) (h0 : ∫ x, w x ∂(vol (Fin (n + 1))) = 0) (hl : lap w = 0) : w = 0 := by
  have hz : ∀ k, ghat w k = 0 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · exact ghat_zero h0
    · have hq : -(4 * Real.pi ^ 2 * qn k) ≠ 0 := by
        have := qn_pos hk; have := Real.pi_pos
        have : 0 < 4 * Real.pi ^ 2 * qn k := by positivity
        linarith
      have hc := cC_lap (hw.of_le two_le_infty) hp k
      have hs := sC_lap (hw.of_le two_le_infty) hp k
      rw [hl] at hc hs
      have hc0 : cC (0 : (Fin (n + 1) → ℝ) → ℝ) k = 0 := by simp [cC]
      have hs0 : sC (0 : (Fin (n + 1) → ℝ) → ℝ) k = 0 := by simp [sC]
      rw [hc0, eq_comm, mul_eq_zero] at hc
      rw [hs0, eq_comm, mul_eq_zero] at hs
      simp [ghat, hc.resolve_left hq, hs.resolve_left hq]
  funext x
  have h := hasSum_ghat hw.continuous hp (by simp [hz]) x
  simp only [hz, zero_mul] at h
  exact_mod_cast h.unique hasSum_zero

/-! ### Smooth dependence on a parameter -/

open ConvexIntegration

variable {G : ℝ → (Fin (n + 1) → ℝ) → ℝ}

/-- If `G` is smooth and periodic, then the derivative of `fun s => cC (G s) k` at `t` is `cC (dt
G t) k`. -/
lemma hasDerivAt_cC (hG : IsSmoothPeriodic G) (k : Fin (n + 1) → ℤ) (t : ℝ) :
    HasDerivAt (fun s => cC (G s) k) (cC (dt G t) k) t := by
  have hH : IsSmoothPeriodic fun t x => G t x * ccos k x :=
    hG.mul (IsSmoothPeriodic.ofSpace (contDiff_ccos k) (isPeriodic_ccos k))
  have h := hH.hasDerivAt_integral t
  have hdt : ∀ x, dt (fun t x => G t x * ccos k x) t x = dt G t x * ccos k x := fun x =>
    ((hG.hasDerivAt_dt t x).mul_const (ccos k x)).deriv
  simp only [hdt] at h
  exact h

/-- If `G` is smooth and periodic, then the derivative of `fun s => sC (G s) k` at `t` is `sC (dt
G t) k`. -/
lemma hasDerivAt_sC (hG : IsSmoothPeriodic G) (k : Fin (n + 1) → ℤ) (t : ℝ) :
    HasDerivAt (fun s => sC (G s) k) (sC (dt G t) k) t := by
  have hH : IsSmoothPeriodic fun t x => G t x * csin k x :=
    hG.mul (IsSmoothPeriodic.ofSpace (contDiff_csin k) (isPeriodic_csin k))
  have h := hH.hasDerivAt_integral t
  have hdt : ∀ x, dt (fun t x => G t x * csin k x) t x = dt G t x * csin k x := fun x =>
    ((hG.hasDerivAt_dt t x).mul_const (csin k x)).deriv
  simp only [hdt] at h
  exact h

/-- The coefficients of the solution. -/
noncomputable def Acoef (G : ℝ → (Fin (n + 1) → ℝ) → ℝ) (k : Fin (n + 1) → ℤ) (t : ℝ) : ℂ :=
  ghat (G t) k * cfac k

/-- If `G` is smooth and periodic, then the derivative of `Acoef G k` at `t` is `Acoef (dt G) k
t`. -/
lemma hasDerivAt_Acoef (hG : IsSmoothPeriodic G) (k : Fin (n + 1) → ℤ) (t : ℝ) :
    HasDerivAt (Acoef G k) (Acoef (dt G) k t) t := by
  have h := ((hasDerivAt_cC hG k t).ofReal_comp.sub
    ((hasDerivAt_sC hG k t).ofReal_comp.mul_const I)).mul_const (cfac k)
  exact h

/-- If `G` is smooth and periodic, then the derivative of order `i` of `Acoef G k` equals `Acoef
(dt^[i] G) k`. -/
lemma iteratedDeriv_Acoef (hG : IsSmoothPeriodic G) (k : Fin (n + 1) → ℤ) (i : ℕ) :
    iteratedDeriv i (Acoef G k) = Acoef (dt^[i] G) k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext t
    exact (hasDerivAt_Acoef (isSmoothPeriodic_dt_iter hG i) k t).deriv

/-- If `G` is smooth and periodic, then `Acoef G k` is smooth. -/
lemma contDiff_Acoef (hG : IsSmoothPeriodic G) (k : Fin (n + 1) → ℤ) :
    ContDiff ℝ ∞ (Acoef G k) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
  rw [iteratedDeriv_Acoef hG]
  exact fun t => (hasDerivAt_Acoef (isSmoothPeriodic_dt_iter hG m) k t).differentiableAt

/-- If `G` is smooth and periodic, then the map `fun k => Acoef G k t` is a rapidly decreasing
coefficient sequence. -/
lemma RD_Acoef (hG : IsSmoothPeriodic G) (t : ℝ) : RD fun k => Acoef G k t :=
  (RD_ghat (hG.contDiff_slice t) (hG.periodic t)).mul_cfac

/-- If `G` is smooth and periodic and `∀ t, t ∉ Icc a b → G t = 0`, then there exists `C` such
that for every `k t`, `‖iteratedDeriv i (Acoef G k) t‖ * (1 + qn k) ^ N` is bounded above by `C`.
-/
lemma bound_Acoef (hG : IsSmoothPeriodic G) {a b : ℝ} (hsupp : ∀ t, t ∉ Icc a b → G t = 0)
    (i N : ℕ) : ∃ C, ∀ k t, ‖iteratedDeriv i (Acoef G k) t‖ * (1 + qn k) ^ N ≤ C := by
  have hGi := isSmoothPeriodic_dt_iter hG i
  have hsi := dt_iter_eq_zero hsupp i
  have hfam : ∀ M, ∃ B, ∀ t x, |(lap^[M] ((dt^[i] G) t)) x| ≤ B := by
    intro M
    obtain ⟨B, -, hB⟩ := (isSmoothPeriodic_lap_iter hGi M).exists_bound_of_support
      (a := a) (b := b) fun t ht => by simp only [hsi t ht, lap_iter_zero]
    exact ⟨B, fun t x => by simpa [Real.norm_eq_abs] using hB t x⟩
  obtain ⟨B₀, hB₀⟩ := hfam 0
  obtain ⟨B, hB⟩ := hfam N
  refine ⟨2 ^ (N + 1) * (B₀ + B), fun k t => ?_⟩
  rw [iteratedDeriv_Acoef hG, Acoef, norm_mul]
  have h := norm_ghat_mul_le (hGi.contDiff_slice t) (hGi.periodic t)
    (fun x => by simpa using hB₀ t x) (hB t) k
  have hc := norm_cfac_le k
  calc ‖ghat ((dt^[i] G) t) k‖ * ‖cfac k‖ * (1 + qn k) ^ N
      ≤ ‖ghat ((dt^[i] G) t) k‖ * 1 * (1 + qn k) ^ N := by
        have := qn_nonneg k
        gcongr
    _ ≤ _ := by rw [mul_one]; exact h

/-- **Existence** for a smooth periodic family of zero-mean data: there is a smooth periodic
family `U` of zero-mean functions with `Δ U(t) = G(t)`. -/
theorem exists_solution_family (hG : IsSmoothPeriodic G)
    (h0 : ∀ t, ∫ x, G t x ∂(vol (Fin (n + 1))) = 0) :
    ∃ U : ℝ → (Fin (n + 1) → ℝ) → ℝ, IsSmoothPeriodic U ∧
      ∀ t, ContDiff ℝ ∞ (U t) ∧ IsPeriodic (U t) ∧ ∫ x, U t x ∂(vol (Fin (n + 1))) = 0 ∧
        lap (U t) = G t := by
  set U : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x => (S (fun k => Acoef G k t) x).re with hU
  have hslice_lap : ∀ t, lap (U t) = G t := by
    intro t
    show lap (fun x => (S (fun k => Acoef G k t) x).re) = G t
    rw [lap_re_S (RD_Acoef hG t)]
    funext x
    have hcoef : (fun k => Acoef G k t * ((-(4 * Real.pi ^ 2 * qn k) : ℝ) : ℂ)) = ghat (G t) := by
      funext k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [Acoef, cfac, ghat_zero (h0 t)]
      · rw [Acoef, mul_assoc, cfac_mul hk, mul_one]
    rw [hcoef]
    have h := (hasSum_ghat (hG.continuous_slice t) (hG.periodic t)
      (RD_ghat (hG.contDiff_slice t) (hG.periodic t)).summable_norm x).tsum_eq
    simp only [S, h, Complex.ofReal_re]
  have hsmooth : IsSmoothPeriodic U := by
    refine ⟨?_, fun t => (isPeriodic_S _).comp' Complex.re⟩
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t₀, x₀⟩
    let χ : ContDiffBump t₀ := ⟨1, 2, one_pos, one_lt_two⟩
    set G' : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x => χ t * G t x with hG'def
    have hG' : IsSmoothPeriodic G' := (IsSmoothPeriodic.ofTime χ.contDiff).mul hG
    have hsupp : ∀ t, t ∉ Icc (t₀ - 2) (t₀ + 2) → G' t = 0 := by
      intro t ht
      funext x
      have : χ t = 0 := by
        refine χ.zero_of_le_dist ?_
        show (2 : ℝ) ≤ dist t t₀
        rw [Real.dist_eq]
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [G', this]
    have hU' : ContDiff ℝ ∞ fun p : ℝ × (Fin (n + 1) → ℝ) =>
        (∑' k, Acoef G' k p.1 * ek k p.2).re :=
      Complex.reCLM.contDiff.comp
        (contDiff_series_family _ (contDiff_Acoef hG') (bound_Acoef hG' hsupp))
    refine hU'.contDiffAt.congr_of_eventuallyEq ?_
    have hmem : {p : ℝ × (Fin (n + 1) → ℝ) | dist p.1 t₀ < 1} ∈ 𝓝 (t₀, x₀) :=
      (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).mem_nhds (by simp)
    filter_upwards [hmem] with p hp
    have h1 : χ p.1 = 1 := χ.one_of_mem_closedBall (by
      show dist p.1 t₀ ≤ 1
      exact hp.le)
    have hG'G : G' p.1 = G p.1 := by funext x; simp [G', h1]
    simp only [Function.uncurry, U, S, Acoef, hG'G]
  refine ⟨U, hsmooth, fun t => ⟨hsmooth.contDiff_slice t, hsmooth.periodic t, ?_, hslice_lap t⟩⟩
  exact integral_re_S (RD_Acoef hG t) (by simp [Acoef, cfac])

end Schauder.InvLapAux
