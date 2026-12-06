import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.EstimatesTools
import PDEResearchLib.ConvexIntegration.Library.Operators.ImprovedHolder

/-!
# `L^p` estimates of the perturbations (Lemmas 4.3–4.6 of Modena–Székelyhidi)

For a `Setup S` and `t ∈ [0, 1]`, with `d = n + 1`:

* `Setup.eLpNorm_ϑ_le` (Lemma 4.3):
  `‖ϑ(t)‖_{L^p} ≤ η d c_p ‖R₀(t)‖_{L¹}^{1/p} + η d c_p (2 p K^p / λ)^{1/p}`;
* `Setup.abs_ϑc_le` (Lemma 4.4): `|ϑ_c(t)| ≤ η d (2K/λ) c₁`;
* `Setup.eLpNorm_w_le` (Lemma 4.5):
  `‖w(t)‖_{L^{p'}} ≤ η⁻¹ d c_{p'} ‖R₀(t)‖_{L¹}^{1/p'} + η⁻¹ d c_{p'} (2 p' K^{p'} / λ)^{1/p'}`;
* `Setup.eLpNorm_wc_le` (Lemma 4.6): `‖w_c(t)‖_{L^{p'}} ≤ η⁻¹ d² (4K) c_{p'} / λ`,

where `K` is any uniform bound (on `[0,1] × 𝕋^d`) of the slow coefficients `cΘⱼ, cWⱼ` and their
spatial derivatives (`Setup.exists_bound_cΘ`, `Setup.exists_bound_cW`,
`Setup.exists_bound_c1Norm_pd_cW`). The file also records the trivial case: all perturbations
vanish at times `t` where `|R₀(t)| ≤ ε` everywhere (`Setup.ϑ_eq_zero_of_small`, …).

Throughout, `d` is written as the real cast `((n + 1 : ℕ) : ℝ)`.
-/

open MeasureTheory Set Torus Filter Topology
open scoped ContDiff ENNReal

namespace ConvexIntegration

namespace ModenaSzekelyhidi.Setup

variable {n : ℕ} (S : Setup n)

/-! ### The trivial case `|R₀(t)| ≤ ε` -/

theorem cΘ_eq_zero_of_small {t : ℝ} (h : ∀ x j, |S.R₀ t x j| ≤ S.ε) (j : Fin (n + 1)) :
    S.cΘ j t = 0 := by
  funext x
  simp only [cΘ, Pi.zero_apply]
  rw [spow_eq_zero_of_abs_le S.ε_pos _ (h x j), mul_zero]

theorem cW_eq_zero_of_small {t : ℝ} (h : ∀ x j, |S.R₀ t x j| ≤ S.ε) (j : Fin (n + 1)) :
    S.cW j t = 0 := by
  funext x
  simp only [cW, Pi.zero_apply]
  rw [apow_eq_zero_of_abs_le S.ε_pos _ (h x j), mul_zero]

theorem ϑ_eq_zero_of_small {t : ℝ} (h : ∀ x j, |S.R₀ t x j| ≤ S.ε) : S.ϑ t = 0 := by
  funext x
  simp only [ϑ, Pi.zero_apply]
  rw [Finset.sum_eq_zero fun j _ => by rw [S.cΘ_eq_zero_of_small h j]; simp, mul_zero]

theorem ϑc_eq_zero_of_small {t : ℝ} (h : ∀ x j, |S.R₀ t x j| ≤ S.ε) : S.ϑc t = 0 := by
  simp [ϑc, S.ϑ_eq_zero_of_small h]

theorem w_eq_zero_of_small {t : ℝ} (h : ∀ x j, |S.R₀ t x j| ≤ S.ε) : S.w t = 0 := by
  funext x
  simp only [w, Pi.zero_apply]
  rw [Finset.sum_eq_zero fun j _ => by rw [S.cW_eq_zero_of_small h j]; simp, smul_zero]

theorem wc_eq_zero_of_small {t : ℝ} (h : ∀ x j, |S.R₀ t x j| ≤ S.ε) : S.wc t = 0 := by
  funext x
  have h1 : ∀ j, pd j (S.cW j t) = fun _ => (0 : ℝ) := fun j => by
    rw [S.cW_eq_zero_of_small h j]; exact pd_const 0 j
  simp only [wc, h1, bilinearAntidiv_zero_fun]
  simp

/-! ### Uniform bounds on the slow coefficients -/

theorem exists_bound_cΘ : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x,
    |S.cΘ j t x| ≤ K ∧ ‖fderiv ℝ (S.cΘ j t) x‖ ≤ K := by
  choose K hK using fun j => (S.cΘ_smooth j).exists_bound_nonneg 0 1
  choose D hD using fun j => (S.cΘ_smooth j).exists_bound_fderiv 0 1
  refine ⟨∑ j, (K j + D j), Finset.sum_nonneg fun j _ => add_nonneg (hK j).1 (hD j).1,
    fun t ht j x => ?_⟩
  have hle : K j + D j ≤ ∑ j, (K j + D j) :=
    Finset.single_le_sum (f := fun j => K j + D j)
      (fun j _ => add_nonneg (hK j).1 (hD j).1) (Finset.mem_univ j)
  constructor
  · have := (hK j).2 t ht x
    rw [Real.norm_eq_abs] at this
    linarith [(hD j).1]
  · linarith [(hD j).2 t ht x, (hK j).1]

theorem exists_bound_cW : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x,
    |S.cW j t x| ≤ K ∧ ‖fderiv ℝ (S.cW j t) x‖ ≤ K := by
  choose K hK using fun j => (S.cW_smooth j).exists_bound_nonneg 0 1
  choose D hD using fun j => (S.cW_smooth j).exists_bound_fderiv 0 1
  refine ⟨∑ j, (K j + D j), Finset.sum_nonneg fun j _ => add_nonneg (hK j).1 (hD j).1,
    fun t ht j x => ?_⟩
  have hle : K j + D j ≤ ∑ j, (K j + D j) :=
    Finset.single_le_sum (f := fun j => K j + D j)
      (fun j _ => add_nonneg (hK j).1 (hD j).1) (Finset.mem_univ j)
  constructor
  · have := (hK j).2 t ht x
    rw [Real.norm_eq_abs] at this
    linarith [(hD j).1]
  · linarith [(hD j).2 t ht x, (hK j).1]

theorem exists_bound_c1Norm_pd_cW : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j,
    c1Norm (pd j (S.cW j t)) ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_finset Finset.univ
    fun j => exists_bound_c1Norm (S.pd_cW_smooth j) 0 1
  exact ⟨K, hK0, fun t ht j => hK j (Finset.mem_univ j) t ht⟩

/-! ### Bounds on the slow coefficients in `L^p` -/

theorem continuous_R₀_apply (t : ℝ) (j : Fin (n + 1)) : Continuous fun x => S.R₀ t x j :=
  (continuous_apply j).comp (S.sol.R_smooth.continuous_slice t)

/-- `‖cΘⱼ(t)‖_{L^p} ≤ ‖R₀(t)‖_{L¹}^{1/p}`. -/
theorem eLpNorm_cΘ_le (j : Fin (n + 1)) (t : ℝ) :
    eLpNorm (S.cΘ j t) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))
      ≤ eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p) := by
  have h1 : eLpNorm (S.cΘ j t) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))
      ≤ eLpNorm (fun x => spow (1 / S.p) S.ε_pos (S.R₀ t x j)) (ENNReal.ofReal S.p)
        (vol (Fin (n + 1))) := by
    refine eLpNorm_mono fun x => ?_
    simp only [cΘ, Real.norm_eq_abs, abs_mul]
    calc |S.ψ.ψ t| * |spow (1 / S.p) S.ε_pos (S.R₀ t x j)|
        ≤ 1 * |spow (1 / S.p) S.ε_pos (S.R₀ t x j)| := by
          gcongr
          rw [abs_of_nonneg (S.ψ.nonneg t)]
          exact S.ψ.le_one t
      _ = _ := one_mul _
  refine h1.trans ((Torus.eLpNorm_spow_le (S.continuous_R₀_apply t j) S.one_lt_p.le
    S.ε_pos).trans ?_)
  have hp := S.p_pos
  exact ENNReal.rpow_le_rpow (Torus.eLpNorm_apply_le _ j 1) (by positivity)

/-- `‖cWⱼ(t)‖_{L^{p'}} ≤ ‖R₀(t)‖_{L¹}^{1/p'}`. -/
theorem eLpNorm_cW_le (j : Fin (n + 1)) (t : ℝ) :
    eLpNorm (S.cW j t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p') := by
  have h1 : eLpNorm (S.cW j t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ eLpNorm (fun x => apow (1 / S.p') S.ε_pos (S.R₀ t x j)) (ENNReal.ofReal S.p')
        (vol (Fin (n + 1))) := by
    refine eLpNorm_mono fun x => ?_
    simp only [cW, Real.norm_eq_abs, abs_mul]
    calc |S.ψ.ψ t| * |apow (1 / S.p') S.ε_pos (S.R₀ t x j)|
        ≤ 1 * |apow (1 / S.p') S.ε_pos (S.R₀ t x j)| := by
          gcongr
          rw [abs_of_nonneg (S.ψ.nonneg t)]
          exact S.ψ.le_one t
      _ = _ := one_mul _
  refine h1.trans ((Torus.eLpNorm_apow_le (S.continuous_R₀_apply t j) S.one_lt_p'.le
    S.ε_pos).trans ?_)
  have hp := S.p'_pos
  exact ENNReal.rpow_le_rpow (Torus.eLpNorm_apply_le _ j 1) (by positivity)

/-! ### Improved Hölder with explicit constants -/

/-- One oscillating term: for periodic `C¹` `f` with `|f| ≤ K`, `‖Df‖ ≤ K`, and continuous
periodic `g`, `‖f · g(λ·)‖_{L^r} ≤ (‖f‖_{L^r} + (2 r K^r/λ)^{1/r}) ‖g‖_{L^r}`. -/
theorem eLpNorm_mul_lam_le {f g : (Fin (n + 1) → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ 1 f) (hg : IsPeriodic g) (hgc : Continuous g) {r : ℝ} (hr : 1 ≤ r)
    {K : ℝ} (hK0 : 0 ≤ K) (hfK : ∀ x, |f x| ≤ K) (hDK : ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    eLpNorm (fun x => f x * g ((S.lam : ℝ) • x)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ (eLpNorm f (ENNReal.ofReal r) (vol (Fin (n + 1)))
          + ENNReal.ofReal ((2 * (r * K ^ (r - 1) * K) / S.lam) ^ (1 / r)))
        * eLpNorm g (ENNReal.ofReal r) (vol (Fin (n + 1))) := by
  have h := Torus.eLpNorm_mul_nsmul_le hf hfc hg hgc hr S.lam_ne
  refine h.trans ?_
  rw [add_mul]
  gcongr
  have hM : supNorm f ≤ K := supNorm_le hK0 fun x => by rw [Real.norm_eq_abs]; exact hfK x
  have hD : supNorm (fderiv ℝ f) ≤ K := supNorm_le hK0 hDK
  have hM0 : 0 ≤ supNorm f := supNorm_nonneg f
  have hD0 : 0 ≤ supNorm (fderiv ℝ f) := supNorm_nonneg _
  have hlam : (0 : ℝ) < S.lam := S.lam_pos
  have hr0 : 0 < r := by linarith
  rw [Torus.ofReal_rpow_one_div (by positivity) hr0]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  gcongr

/-- `‖Θ^j_μ‖_{L^p} = c_p` for the undilated block. -/
theorem eLpNorm_density_p (j : Fin (n + 1)) :
    eLpNorm (mikadoDensity S.P S.a S.μ j) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))
      = ENNReal.ofReal S.cp := by
  rw [← eLpNorm_nsmul (IsPeriodic.mikadoDensity S.P S.a S.μ j) S.lam_ne ENNReal.ofReal_ne_top]
  exact S.eLpNorm_Θlam_p j

/-- The `ENNReal` bookkeeping of the sums over `j`. -/
theorem sum_const_fin (c : ℝ≥0∞) : ∑ _j : Fin (n + 1), c = ((n + 1 : ℕ) : ℝ≥0∞) * c := by
  simp [Finset.sum_const, nsmul_eq_mul]

theorem ofReal_mul_ofReal {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b) :=
  (ENNReal.ofReal_mul ha).symm

theorem natCast_eq_ofReal (k : ℕ) : ((k : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k : ℕ) : ℝ) :=
  (ENNReal.ofReal_natCast k).symm

theorem inv_lam_eq_ofReal : ((S.lam : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((S.lam : ℝ)⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos S.lam_pos, ENNReal.ofReal_natCast]

/-! ### (E1) Lemma 4.3 -/

theorem eLpNorm_ϑ_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x, |S.cΘ j t x| ≤ K ∧ ‖fderiv ℝ (S.cΘ j t) x‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (S.ϑ t) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η * ((n + 1 : ℕ) : ℝ) * S.cp)
          * eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p)
        + ENNReal.ofReal (S.η * ((n + 1 : ℕ) : ℝ) * S.cp
          * (2 * (S.p * K ^ (S.p - 1) * K) / S.lam) ^ (1 / S.p)) := by
  have hp1 : 1 ≤ S.p := S.one_lt_p.le
  have hp1' : 1 ≤ ENNReal.ofReal S.p := ENNReal.one_le_ofReal.2 hp1
  have hη := S.η_pos
  have hcp := S.cp_nonneg
  have hlam := S.lam_pos
  have hp := S.p_pos
  set R := eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p) with hR
  set e := (2 * (S.p * K ^ (S.p - 1) * K) / S.lam) ^ (1 / S.p) with he
  have he0 : 0 ≤ e := by positivity
  have hϑ : S.ϑ t = S.η • ∑ j, fun x => S.cΘ j t x
      * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x) := by
    funext x; simp [ϑ, Θlam, Finset.sum_apply]
  have hcont : ∀ j, Continuous fun x => S.cΘ j t x
      * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x) := fun j =>
    ((S.cΘ_smooth j).continuous_slice t).mul
      ((contDiff_mikadoDensity S.P S.two_le_μ S.a j).continuous.comp (continuous_const_smul _))
  have hterm : ∀ j, eLpNorm (fun x => S.cΘ j t x * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x))
      (ENNReal.ofReal S.p) (vol (Fin (n + 1))) ≤ (R + ENNReal.ofReal e) * ENNReal.ofReal S.cp := by
    intro j
    refine (S.eLpNorm_mul_lam_le ((S.cΘ_smooth j).periodic t)
      (((S.cΘ_smooth j).contDiff_slice t).of_le (by exact_mod_cast le_top))
      (IsPeriodic.mikadoDensity S.P S.a S.μ j)
      (contDiff_mikadoDensity S.P S.two_le_μ S.a j).continuous hp1 hK0
      (fun x => (hK t ht j x).1) (fun x => (hK t ht j x).2)).trans ?_
    rw [S.eLpNorm_density_p j]
    gcongr
    exact S.eLpNorm_cΘ_le j t
  rw [hϑ, eLpNorm_const_smul, Real.enorm_eq_ofReal S.η_pos.le]
  calc ENNReal.ofReal S.η * eLpNorm (∑ j, fun x => S.cΘ j t x
        * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x)) (ENNReal.ofReal S.p) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal S.η * ∑ j, eLpNorm (fun x => S.cΘ j t x
        * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x)) (ENNReal.ofReal S.p)
          (vol (Fin (n + 1))) := by
        gcongr
        exact eLpNorm_sum_le (fun j _ => (hcont j).aestronglyMeasurable) hp1'
    _ ≤ ENNReal.ofReal S.η * ∑ _j : Fin (n + 1), (R + ENNReal.ofReal e) * ENNReal.ofReal S.cp := by
        gcongr with j _
        exact hterm j
    _ = ENNReal.ofReal (S.η * ((n + 1 : ℕ) : ℝ) * S.cp) * R
        + ENNReal.ofReal (S.η * ((n + 1 : ℕ) : ℝ) * S.cp * e) := by
        rw [sum_const_fin, natCast_eq_ofReal]
        simp (disch := positivity) only [ENNReal.ofReal_mul]
        ring

/-! ### (E2) Lemma 4.4 -/

theorem abs_ϑc_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x, ‖fderiv ℝ (S.cΘ j t) x‖ ≤ K) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |S.ϑc t| ≤ S.η * ((n + 1 : ℕ) : ℝ) * (2 * K / S.lam) * S.c1 := by
  have hint : ∀ j, Integrable (fun x => S.cΘ j t x
      * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x)) (vol (Fin (n + 1))) := fun j =>
    integrable_vol_of_continuous (((S.cΘ_smooth j).continuous_slice t).mul
      ((contDiff_mikadoDensity S.P S.two_le_μ S.a j).continuous.comp (continuous_const_smul _)))
  have hϑ : ∫ x, S.ϑ t x ∂(vol (Fin (n + 1))) = S.η * ∑ j, ∫ x, S.cΘ j t x
      * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x) ∂(vol (Fin (n + 1))) := by
    simp only [ϑ, Θlam]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hint j]
  have hterm : ∀ j, |∫ x, S.cΘ j t x * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x)
      ∂(vol (Fin (n + 1)))| ≤ 2 * K / S.lam * S.c1 := by
    intro j
    have hper := (S.cΘ_smooth j).periodic t
    have hc1 : ContDiff ℝ 1 (S.cΘ j t) :=
      ((S.cΘ_smooth j).contDiff_slice t).of_le (by exact_mod_cast le_top)
    have hL : ∀ x y, |S.cΘ j t x - S.cΘ j t y| ≤ K * ‖x - y‖ := fun x y =>
      (Torus.IsPeriodic.abs_sub_le_supNorm_fderiv_mul hper hc1 x y).trans
        (mul_le_mul_of_nonneg_right (supNorm_le hK0 fun z => hK t ht j z) (norm_nonneg _))
    refine (Torus.abs_integral_mul_nsmul_le_of_integral_eq_zero hc1.continuous hK0 hL
      (IsPeriodic.mikadoDensity S.P S.a S.μ j)
      (contDiff_mikadoDensity S.P S.two_le_μ S.a j).continuous
      (integral_density S.P S.two_le_d S.two_le_μ j) S.lam_ne).trans ?_
    exact mul_le_mul_of_nonneg_left (S.integral_abs_density_le j) (by positivity)
  rw [ϑc, abs_neg, hϑ, abs_mul, abs_of_pos S.η_pos]
  calc S.η * |∑ j, ∫ x, S.cΘ j t x * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x)
        ∂(vol (Fin (n + 1)))|
      ≤ S.η * ∑ j, |∫ x, S.cΘ j t x * mikadoDensity S.P S.a S.μ j ((S.lam : ℝ) • x)
        ∂(vol (Fin (n + 1)))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) S.η_pos.le
    _ ≤ S.η * ∑ _j : Fin (n + 1), (2 * K / S.lam * S.c1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) S.η_pos.le
    _ = S.η * ((n + 1 : ℕ) : ℝ) * (2 * K / S.lam) * S.c1 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-! ### (E3) Lemma 4.5 -/

/-- The components of `w`. -/
theorem w_apply (t : ℝ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    S.w t x k = S.η⁻¹ * (S.cW k t x * S.gW k ((S.lam : ℝ) • x)) := by
  simp only [w, Wlam_eq, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, unitVec_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem eLpNorm_w_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x, |S.cW j t x| ≤ K ∧ ‖fderiv ℝ (S.cW j t) x‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (S.w t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S.cp')
          * eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p')
        + ENNReal.ofReal (S.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S.cp'
          * (2 * (S.p' * K ^ (S.p' - 1) * K) / S.lam) ^ (1 / S.p')) := by
  have hp1 : 1 ≤ S.p' := S.one_lt_p'.le
  have hp1' : 1 ≤ ENNReal.ofReal S.p' := ENNReal.one_le_ofReal.2 hp1
  have hη : 0 ≤ S.η⁻¹ := inv_nonneg.2 S.η_pos.le
  have hη' := S.η_pos
  have hcp := S.cp'_nonneg
  have hlam := S.lam_pos
  have hp := S.p'_pos
  set R := eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / S.p') with hR
  set e := (2 * (S.p' * K ^ (S.p' - 1) * K) / S.lam) ^ (1 / S.p') with he
  have he0 : 0 ≤ e := by positivity
  have hcomp : ∀ k, (fun x => S.w t x k)
      = S.η⁻¹ • fun x => S.cW k t x * S.gW k ((S.lam : ℝ) • x) := by
    intro k; funext x; simp [w_apply]
  have hterm : ∀ k, eLpNorm (fun x => S.w t x k) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal S.η⁻¹ * ((R + ENNReal.ofReal e) * ENNReal.ofReal S.cp') := by
    intro k
    rw [hcomp k, eLpNorm_const_smul, Real.enorm_eq_ofReal hη]
    gcongr
    refine (S.eLpNorm_mul_lam_le ((S.cW_smooth k).periodic t)
      (((S.cW_smooth k).contDiff_slice t).of_le (by exact_mod_cast le_top))
      (S.gW_periodic k) (S.gW_contDiff k).continuous hp1 hK0
      (fun x => (hK t ht k x).1) (fun x => (hK t ht k x).2)).trans ?_
    rw [S.eLpNorm_gW_p' k]
    gcongr
    exact S.eLpNorm_cW_le k t
  calc eLpNorm (S.w t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ∑ k, eLpNorm (fun x => S.w t x k) (ENNReal.ofReal S.p') (vol (Fin (n + 1))) :=
        Torus.eLpNorm_le_sum_eLpNorm_apply (S.w_smooth.continuous_slice t) hp1'
    _ ≤ ∑ _k : Fin (n + 1), ENNReal.ofReal S.η⁻¹
        * ((R + ENNReal.ofReal e) * ENNReal.ofReal S.cp') := by
        gcongr with k _
        exact hterm k
    _ = ENNReal.ofReal (S.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S.cp') * R
        + ENNReal.ofReal (S.η⁻¹ * ((n + 1 : ℕ) : ℝ) * S.cp' * e) := by
        rw [sum_const_fin, natCast_eq_ofReal]
        simp (disch := positivity) only [ENNReal.ofReal_mul]
        ring

/-! ### (E4) Lemma 4.6 -/

/-- The components of `w_c`. -/
theorem wc_apply (t : ℝ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    S.wc t x k = -(S.η⁻¹) * ∑ j, bilinearAntidiv (pd j (S.cW j t))
      (fun y => S.gW j ((S.lam : ℝ) • y)) x k := by
  simp [wc, Finset.sum_apply]

theorem pd_cW_contDiff_one (j : Fin (n + 1)) (t : ℝ) : ContDiff ℝ 1 (pd j (S.cW j t)) :=
  (contDiff_pd_smooth ((S.cW_smooth j).contDiff_slice t) j).of_le (by exact_mod_cast le_top)

theorem eLpNorm_wc_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, c1Norm (pd j (S.cW j t)) ≤ K) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (S.wc t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n + 1 : ℕ) : ℝ) ^ 2 * (4 * K) * S.cp' / S.lam) := by
  have hp1 : 1 ≤ S.p' := S.one_lt_p'.le
  have hp1' : 1 ≤ ENNReal.ofReal S.p' := ENNReal.one_le_ofReal.2 hp1
  have hη : 0 ≤ S.η⁻¹ := inv_nonneg.2 S.η_pos.le
  have hη' := S.η_pos
  have hcp := S.cp'_nonneg
  have hlam := S.lam_pos
  have hcont : ∀ j k, Continuous fun x => bilinearAntidiv (pd j (S.cW j t))
      (fun y => S.gW j ((S.lam : ℝ) • y)) x k := fun j k =>
    (continuous_apply k).comp (continuous_bilinearAntidiv (S.pd_cW_contDiff_one j t)
      (S.gWlam_contDiff j).continuous)
  have hcomp : ∀ k, (fun x => S.wc t x k) = (-(S.η⁻¹)) • ∑ j, fun x =>
      bilinearAntidiv (pd j (S.cW j t)) (fun y => S.gW j ((S.lam : ℝ) • y)) x k := by
    intro k; funext x; simp [wc_apply, Finset.sum_apply]
  set B := ENNReal.ofReal (4 * K) * (((S.lam : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal S.cp') with hB
  have hterm : ∀ j k, eLpNorm (fun x => bilinearAntidiv (pd j (S.cW j t))
      (fun y => S.gW j ((S.lam : ℝ) • y)) x k) (ENNReal.ofReal S.p') (vol (Fin (n + 1))) ≤ B := by
    intro j k
    refine (Torus.eLpNorm_bilinearAntidiv_nsmul_le ((S.pd_cW_smooth j).periodic t)
      (S.pd_cW_contDiff_one j t) (S.gW_periodic j) (S.gW_contDiff j).continuous hp1'
      ENNReal.ofReal_ne_top S.lam_ne k).trans ?_
    rw [S.eLpNorm_gW_p' j, hB]
    gcongr
    linarith [hK t ht j]
  have hcompbound : ∀ k, eLpNorm (fun x => S.wc t x k) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal S.η⁻¹ * (((n + 1 : ℕ) : ℝ≥0∞) * B) := by
    intro k
    rw [hcomp k, eLpNorm_const_smul, enorm_neg, Real.enorm_eq_ofReal hη]
    gcongr
    refine (eLpNorm_sum_le (fun j _ => (hcont j k).aestronglyMeasurable) hp1').trans ?_
    calc ∑ j, eLpNorm (fun x => bilinearAntidiv (pd j (S.cW j t))
          (fun y => S.gW j ((S.lam : ℝ) • y)) x k) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
        ≤ ∑ _j : Fin (n + 1), B := by
          gcongr with j _
          exact hterm j k
      _ = _ := sum_const_fin B
  calc eLpNorm (S.wc t) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ∑ k, eLpNorm (fun x => S.wc t x k) (ENNReal.ofReal S.p') (vol (Fin (n + 1))) :=
        Torus.eLpNorm_le_sum_eLpNorm_apply (S.wc_smooth.continuous_slice t) hp1'
    _ ≤ ∑ _k : Fin (n + 1), ENNReal.ofReal S.η⁻¹ * (((n + 1 : ℕ) : ℝ≥0∞) * B) := by
        gcongr with k _
        exact hcompbound k
    _ = ENNReal.ofReal (S.η⁻¹ * ((n + 1 : ℕ) : ℝ) ^ 2 * (4 * K) * S.cp' / S.lam) := by
        rw [sum_const_fin, hB, natCast_eq_ofReal, inv_lam_eq_ofReal, div_eq_mul_inv, sq]
        simp (disch := positivity) only [ENNReal.ofReal_mul]
        ring

end ModenaSzekelyhidi.Setup

end ConvexIntegration
