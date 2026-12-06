import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.EstimatesTools
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies

/-!
# `L¹` estimates of the new defect field (Section 5 of Modena–Székelyhidi)

The new defect field is `R₁ = −(R_quadr + R_χ + R_ψ + R_linear + R_corr)` (`Defect.lean`). This
file proves the `L¹(𝕋^d)` bounds of the five pieces (Lemmas 5.1–5.5 of the paper), with all
constants explicit and independent of the parameters `λ, μ` except where they appear explicitly:

* `Setup.eLpNorm_Rquadr_le`: `‖R_quadr(t)‖_{L¹} ≤ d² · 8K / λ`;
* `Setup.eLpNorm_Rχ_le`: `‖R_χ(t)‖_{L¹} ≤ 2ε` (pointwise);
* `Setup.eLpNorm_Rψ_le`, `Setup.Rψ_eq_zero`: `‖R_ψ(t)‖_{L¹} ≤ ‖R₀(t)‖_{L¹}`, and `R_ψ(t) = 0` for
  `t ∈ [σ, 1−σ]`;
* `Setup.eLpNorm_Rlinear_le`: `‖R_linear(t)‖_{L¹} ≤ C₁ μ^{a−(d−1)} + C₂ μ^{b−(d−1)}`;
* `Setup.eLpNorm_Rcorr_le`: `‖R_corr(t)‖_{L¹}` in terms of bounds on the perturbations;
* `Setup.eLpNorm_R₁_le`: the triangle inequality for the five pieces.

The uniform constants `K` are supplied as hypotheses (they only involve the "slow" data
`cΘ, cW, q, ρ₀, u₀`, which do not depend on `λ, μ`); their existence is
`Setup.exists_bound_c1Norm_pd_q` and `Setup.exists_bound_slow`.
-/

open MeasureTheory Set Torus Filter Topology
open scoped ContDiff ENNReal

namespace ConvexIntegration

/-! ### Generic helpers -/

namespace IsSmoothPeriodic

variable {ι : Type*} [Fintype ι]

end IsSmoothPeriodic

namespace ModenaSzekelyhidi.Setup

variable {n : ℕ} (S : Setup n)

theorem cr_one : S.cr 1 = S.c1 := by
  simp [cr, c1, Real.rpow_natCast]

/-! ### The triangle inequality for `R₁` -/

theorem eLpNorm_R₁_le (t : ℝ) :
    eLpNorm (S.R₁ t) 1 (vol (Fin (n + 1)))
      ≤ eLpNorm (S.Rquadr t) 1 (vol (Fin (n + 1))) + eLpNorm (S.Rχ t) 1 (vol (Fin (n + 1)))
        + eLpNorm (S.Rψ t) 1 (vol (Fin (n + 1))) + eLpNorm (S.Rlinear t) 1 (vol (Fin (n + 1)))
        + eLpNorm (S.Rcorr t) 1 (vol (Fin (n + 1))) := by
  have h1 := (S.Rquadr_smooth.continuous_slice t).aestronglyMeasurable (μ := vol (Fin (n + 1)))
  have h2 := (S.Rχ_smooth.continuous_slice t).aestronglyMeasurable (μ := vol (Fin (n + 1)))
  have h3 := (S.Rψ_smooth.continuous_slice t).aestronglyMeasurable (μ := vol (Fin (n + 1)))
  have h4 := (S.Rlinear_smooth.continuous_slice t).aestronglyMeasurable (μ := vol (Fin (n + 1)))
  have h5 := (S.Rcorr_smooth.continuous_slice t).aestronglyMeasurable (μ := vol (Fin (n + 1)))
  have h12 : AEStronglyMeasurable (S.Rquadr t + S.Rχ t) (vol (Fin (n + 1))) := h1.add h2
  have h123 : AEStronglyMeasurable (S.Rquadr t + S.Rχ t + S.Rψ t) (vol (Fin (n + 1))) :=
    h12.add h3
  have h1234 : AEStronglyMeasurable (S.Rquadr t + S.Rχ t + S.Rψ t + S.Rlinear t)
      (vol (Fin (n + 1))) := h123.add h4
  show eLpNorm (-(S.Rquadr t + S.Rχ t + S.Rψ t + S.Rlinear t + S.Rcorr t)) 1 _ ≤ _
  rw [eLpNorm_neg]
  calc eLpNorm (S.Rquadr t + S.Rχ t + S.Rψ t + S.Rlinear t + S.Rcorr t) 1 (vol (Fin (n + 1)))
      ≤ eLpNorm (S.Rquadr t + S.Rχ t + S.Rψ t + S.Rlinear t) 1 (vol (Fin (n + 1)))
        + eLpNorm (S.Rcorr t) 1 (vol (Fin (n + 1))) := eLpNorm_add_le h1234 h5 le_rfl
    _ ≤ eLpNorm (S.Rquadr t + S.Rχ t + S.Rψ t) 1 (vol (Fin (n + 1)))
        + eLpNorm (S.Rlinear t) 1 (vol (Fin (n + 1)))
        + eLpNorm (S.Rcorr t) 1 (vol (Fin (n + 1))) := by
        gcongr; exact eLpNorm_add_le h123 h4 le_rfl
    _ ≤ eLpNorm (S.Rquadr t + S.Rχ t) 1 (vol (Fin (n + 1))) + eLpNorm (S.Rψ t) 1 (vol (Fin (n + 1)))
        + eLpNorm (S.Rlinear t) 1 (vol (Fin (n + 1)))
        + eLpNorm (S.Rcorr t) 1 (vol (Fin (n + 1))) := by
        gcongr; exact eLpNorm_add_le h12 h3 le_rfl
    _ ≤ _ := by gcongr; exact eLpNorm_add_le h1 h2 le_rfl

/-! ### The uniform constants -/

theorem exists_bound_c1Norm_pd_q :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, c1Norm (pd j (S.q j t)) ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_finset Finset.univ
    fun j => exists_bound_c1Norm ((S.q_smooth j).pd j) 0 1
  exact ⟨K, hK0, fun t ht j => hK j (Finset.mem_univ j) t ht⟩

theorem exists_bound_slow : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x,
    |S.cΘ j t x| ≤ K ∧ |dt (S.cΘ j) t x| ≤ K ∧ |S.cW j t x| ≤ K ∧ ‖S.u₀ t x‖ ≤ K
      ∧ |S.ρ₀ t x| ≤ K := by
  have h1 : ∀ j : Fin (n + 1), ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |S.cΘ j t x| ≤ K :=
      fun j => by
    obtain ⟨K, hK0, hK⟩ := (S.cΘ_smooth j).exists_bound_nonneg 0 1
    exact ⟨K, hK0, fun t ht x => by simpa [Real.norm_eq_abs] using hK t ht x⟩
  have h2 : ∀ j : Fin (n + 1), ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |dt (S.cΘ j) t x| ≤ K :=
    fun j => by
    obtain ⟨K, hK0, hK⟩ := (S.cΘ_smooth j).dt.exists_bound_nonneg 0 1
    exact ⟨K, hK0, fun t ht x => by simpa [Real.norm_eq_abs] using hK t ht x⟩
  have h3 : ∀ j : Fin (n + 1), ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |S.cW j t x| ≤ K :=
      fun j => by
    obtain ⟨K, hK0, hK⟩ := (S.cW_smooth j).exists_bound_nonneg 0 1
    exact ⟨K, hK0, fun t ht x => by simpa [Real.norm_eq_abs] using hK t ht x⟩
  choose K1 hK1 using h1
  choose K2 hK2 using h2
  choose K3 hK3 using h3
  obtain ⟨K4, hK40, hK4⟩ := S.sol.u_smooth.exists_bound_nonneg 0 1
  obtain ⟨K5, hK50, hK5⟩ := S.sol.ρ_smooth.exists_bound_nonneg 0 1
  have hs0 : ∀ j, 0 ≤ K1 j + K2 j + K3 j := fun j =>
    add_nonneg (add_nonneg (hK1 j).1 (hK2 j).1) (hK3 j).1
  refine ⟨∑ j, (K1 j + K2 j + K3 j) + K4 + K5,
    add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => hs0 j) hK40) hK50, fun t ht j x => ?_⟩
  have hs : K1 j + K2 j + K3 j ≤ ∑ j, (K1 j + K2 j + K3 j) :=
    Finset.single_le_sum (f := fun j => K1 j + K2 j + K3 j) (fun j _ => hs0 j) (Finset.mem_univ j)
  have hS0 : 0 ≤ ∑ j, (K1 j + K2 j + K3 j) := Finset.sum_nonneg fun j _ => hs0 j
  have e1 := (hK1 j).2 t ht x
  have e2 := (hK2 j).2 t ht x
  have e3 := (hK3 j).2 t ht x
  have e4 := hK4 t ht x
  have e5 := hK5 t ht x
  rw [Real.norm_eq_abs] at e5
  have := (hK1 j).1; have := (hK2 j).1; have := (hK3 j).1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Lemma 5.1: the quadratic term -/

theorem θw_nonneg (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : 0 ≤ S.θw j x := by
  unfold θw
  have := S.μ_pos
  positivity

theorem θw_sub_one_periodic (j : Fin (n + 1)) : IsPeriodic fun y => S.θw j y - 1 := fun m x => by
  show S.θw j (x + latticePt m) - 1 = S.θw j x - 1
  rw [S.θw_periodic j m x]

theorem θw_sub_one_continuous (j : Fin (n + 1)) : Continuous fun y => S.θw j y - 1 :=
  (S.θw_contDiff j).continuous.sub continuous_const

/-- `‖θwⱼ − 1‖_{L¹} ≤ 2`. -/
theorem eLpNorm_θw_sub_one_le (j : Fin (n + 1)) :
    eLpNorm (fun y => S.θw j y - 1) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal 2 := by
  rw [Torus.eLpNorm_one_eq (S.θw_sub_one_continuous j)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint : Integrable (S.θw j) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (S.θw_contDiff j).continuous
  calc ∫ y, |S.θw j y - 1| ∂(vol (Fin (n + 1)))
      ≤ ∫ y, (S.θw j y + 1) ∂(vol (Fin (n + 1))) := by
        refine integral_mono (integrable_vol_of_continuous (S.θw_sub_one_continuous j).abs)
          (hint.add (integrable_const _)) fun y => ?_
        have := S.θw_nonneg j y
        rw [abs_le]; constructor <;> linarith
    _ = 2 := by
        rw [integral_add hint (integrable_const _), S.integral_θw j, integral_const]
        simp [measureReal_def, vol]
        norm_num

theorem Rquadr_apply (t : ℝ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    S.Rquadr t x k
      = ∑ j, bilinearAntidiv (pd j (S.q j t)) (fun y => S.θw j ((S.lam : ℝ) • y) - 1) x k := by
  simp [Rquadr, Finset.sum_apply]

/-- **Lemma 5.1**: `‖R_quadr(t)‖_{L¹} ≤ d² · 8K / λ`. -/
theorem eLpNorm_Rquadr_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, c1Norm (pd j (S.q j t)) ≤ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (S.Rquadr t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * (8 * K) / S.lam) := by
  have hlam : (S.lam : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((S.lam : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos S.lam_pos, ENNReal.ofReal_natCast]
  have hlam0 : 0 ≤ (S.lam : ℝ)⁻¹ := inv_nonneg.2 S.lam_pos.le
  -- the bound for one term of one component
  have hterm : ∀ j k : Fin (n + 1),
      eLpNorm (fun x => bilinearAntidiv (pd j (S.q j t))
        (fun y => S.θw j ((S.lam : ℝ) • y) - 1) x k) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (4 * K * ((S.lam : ℝ)⁻¹ * 2)) := by
    intro j k
    have hf : IsPeriodic (pd j (S.q j t)) := ((S.q_smooth j).periodic t).pd j
    have hfc : ContDiff ℝ 1 (pd j (S.q j t)) :=
      (contDiff_pd_smooth ((S.q_smooth j).contDiff_slice t) j).of_le (by exact_mod_cast le_top)
    have h := Torus.eLpNorm_bilinearAntidiv_nsmul_le hf hfc (S.θw_sub_one_periodic j)
      (S.θw_sub_one_continuous j) (p := 1) le_rfl ENNReal.one_ne_top S.lam_ne k
    refine h.trans ?_
    have hR : ENNReal.ofReal (4 * K * ((S.lam : ℝ)⁻¹ * 2))
        = ENNReal.ofReal (4 * K) * (ENNReal.ofReal (S.lam : ℝ)⁻¹ * ENNReal.ofReal 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hlam0]
    rw [hR, hlam]
    have h1 : ENNReal.ofReal (4 * c1Norm (pd j (S.q j t))) ≤ ENNReal.ofReal (4 * K) :=
      ENNReal.ofReal_le_ofReal (by linarith [hK t ht j])
    exact mul_le_mul' h1 (mul_le_mul' le_rfl (S.eLpNorm_θw_sub_one_le j))
  -- components
  have hcomp : ∀ k : Fin (n + 1), eLpNorm (fun x => S.Rquadr t x k) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * K * ((S.lam : ℝ)⁻¹ * 2))) := by
    intro k
    have e : (fun x => S.Rquadr t x k) = ∑ j, fun x => bilinearAntidiv (pd j (S.q j t))
        (fun y => S.θw j ((S.lam : ℝ) • y) - 1) x k := by
      funext x
      rw [S.Rquadr_apply t x k, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le (fun j _ => ?_) le_rfl).trans
      (sum_fin_le_ofReal (by positivity) (hterm · k))
    exact ((continuous_apply k).comp (continuous_bilinearAntidiv
      ((contDiff_pd_smooth ((S.q_smooth j).contDiff_slice t) j).of_le (by exact_mod_cast le_top))
      ((S.θwlam_sub_one_contDiff j).continuous))).aestronglyMeasurable
  calc eLpNorm (S.Rquadr t) 1 (vol (Fin (n + 1)))
      ≤ ∑ k, eLpNorm (fun x => S.Rquadr t x k) 1 (vol (Fin (n + 1))) :=
        Torus.eLpNorm_le_sum_eLpNorm_apply (S.Rquadr_smooth.continuous_slice t) le_rfl
    _ ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (4 * K * ((S.lam : ℝ)⁻¹ * 2)))) :=
        sum_fin_le_ofReal (by positivity) hcomp
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        push_cast
        ring

/-! ### Lemma 5.2: the cutoff error -/

theorem Rχ_apply (t : ℝ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    S.Rχ t x i = S.ψ.ψ t ^ 2 * ((coeffCutoff S.ε_pos (S.R₀ t x i) ^ 2 - 1) * S.R₀ t x i) := by
  simp [Rχ, Finset.sum_apply, unitVec_apply]

theorem norm_Rχ_le (t : ℝ) (x : Fin (n + 1) → ℝ) : ‖S.Rχ t x‖ ≤ 2 * S.ε := by
  have hε := S.ε_pos
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  rw [S.Rχ_apply, Real.norm_eq_abs, abs_mul, abs_mul]
  have hψ : |S.ψ.ψ t ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (S.ψ.nonneg t) 2)]
    exact pow_le_one₀ (S.ψ.nonneg t) (S.ψ.le_one t)
  set r := S.R₀ t x i
  by_cases hr : 2 * S.ε ≤ |r|
  · rw [coeffCutoff.eq_one_of_abs_ge S.ε_pos hr]
    simp
    linarith
  · push Not at hr
    have hζ : |coeffCutoff S.ε_pos r ^ 2 - 1| ≤ 1 := by
      have h0 := coeffCutoff.nonneg S.ε_pos r
      have h1 := coeffCutoff.le_one S.ε_pos r
      rw [abs_le]; constructor <;> nlinarith
    calc |S.ψ.ψ t ^ 2| * (|coeffCutoff S.ε_pos r ^ 2 - 1| * |r|) ≤ 1 * (1 * |r|) := by
          gcongr
      _ ≤ 2 * S.ε := by linarith

/-- **Lemma 5.2**: `‖R_χ(t)‖_{L¹} ≤ 2ε`. -/
theorem eLpNorm_Rχ_le (t : ℝ) :
    eLpNorm (S.Rχ t) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal (2 * S.ε) :=
  eLpNorm_le_of_forall_le (S.norm_Rχ_le t)

/-! ### Lemma 5.3: the time cutoff error -/

/-- **Lemma 5.3**: `‖R_ψ(t)‖_{L¹} ≤ ‖R₀(t)‖_{L¹}`. -/
theorem eLpNorm_Rψ_le (t : ℝ) :
    eLpNorm (S.Rψ t) 1 (vol (Fin (n + 1))) ≤ eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) := by
  have e : S.Rψ t = (S.ψ.ψ t ^ 2 - 1) • S.R₀ t := by funext x; simp [Rψ]
  rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
  have h : |S.ψ.ψ t ^ 2 - 1| ≤ 1 := by
    have h0 := S.ψ.nonneg t
    have h1 := S.ψ.le_one t
    rw [abs_le]; constructor <;> nlinarith
  calc ENNReal.ofReal |S.ψ.ψ t ^ 2 - 1| * eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))
      ≤ 1 * eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1))) := by
        gcongr; exact ENNReal.ofReal_le_one.2 h
    _ = _ := one_mul _

theorem Rψ_eq_zero {t : ℝ} (ht : t ∈ Icc S.σ (1 - S.σ)) : S.Rψ t = 0 := by
  funext x; simp [Rψ, S.ψ.eq_one t ht]

/-! ### Lemma 5.4: the linear term -/

/-- `∂ₜ ϑ = η Σⱼ ∂ₜ cΘⱼ · Θ^j_μ(λ·)`. -/
theorem dt_ϑ_eq (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt S.ϑ t x = S.η * ∑ j, dt (S.cΘ j) t x * S.Θlam j x := by
  have hsum : IsSmoothPeriodic fun t x => ∑ j, S.cΘ j t x * S.Θlam j x :=
    IsSmoothPeriodic.sum Finset.univ fun j _ => (S.cΘ_smooth j).mul (S.Θlam_smooth j)
  have e1 := IsSmoothPeriodic.dt_const_smul S.η hsum t x
  have e2 := IsSmoothPeriodic.dt_sum Finset.univ
    (F := fun j t x => S.cΘ j t x * S.Θlam j x)
    (fun j _ => (S.cΘ_smooth j).mul (S.Θlam_smooth j)) t x
  show dt (fun t x => S.η • ∑ j, S.cΘ j t x * S.Θlam j x) t x = _
  rw [e1, e2, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsSmoothPeriodic.dt_mul (S.cΘ_smooth j) (S.Θlam_smooth j), IsSmoothPeriodic.dt_ofSpace,
    mul_zero, add_zero]

/-- The `L¹` norm of `η Σⱼ cⱼ · Θ^j_μ(λ·)` for bounded periodic coefficients `cⱼ`. -/
theorem eLpNorm_sum_mul_Θlam_le {K : ℝ} (hK0 : 0 ≤ K) {c : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hper : ∀ j, IsPeriodic (c j)) (hcont : ∀ j, Continuous (c j)) (hK : ∀ j x, |c j x| ≤ K) :
    eLpNorm (fun x => S.η * ∑ j, c j x * S.Θlam j x) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η * (((n + 1 : ℕ) : ℝ) * (K * (S.μ ^ (S.a - n) * S.c1)))) := by
  have hΘ : ∀ j, eLpNorm (S.Θlam j) 1 (vol (Fin (n + 1)))
      = ENNReal.ofReal (S.μ ^ (S.a - n) * S.c1) := by
    intro j
    have h := S.eLpNorm_Θlam_eq_rpow le_rfl j
    rw [ENNReal.ofReal_one, div_one, cr_one] at h
    exact h
  have hc0 : 0 ≤ S.μ ^ (S.a - n) * S.c1 := mul_nonneg (Real.rpow_nonneg S.μ_pos.le _) S.c1_nonneg
  have hterm : ∀ j, eLpNorm (fun x => c j x * S.Θlam j x) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (K * (S.μ ^ (S.a - n) * S.c1)) := by
    intro j
    refine ((hper j).eLpNorm_mul_le_supNorm_mul (hcont j) 1).trans ?_
    rw [hΘ j, ← ENNReal.ofReal_mul (supNorm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (supNorm_le hK0 fun x => by rw [Real.norm_eq_abs]; exact hK j x) hc0)
  have e : (fun x => S.η * ∑ j, c j x * S.Θlam j x) = S.η • ∑ j, fun x => c j x * S.Θlam j x := by
    funext x; simp [Finset.sum_apply]
  rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal S.η_pos.le, ← ofReal_mul_ofReal S.η_pos.le]
  refine mul_le_mul' le_rfl ?_
  refine (eLpNorm_sum_le
    (fun j _ => ((hcont j).mul (S.Θlam_contDiff j).continuous).aestronglyMeasurable)
    le_rfl).trans ?_
  exact sum_fin_le_ofReal (mul_nonneg hK0 hc0) hterm

/-- `‖∂ₜϑ(t)‖_{L¹} ≤ η d K μ^{a−(d−1)} c₁`. -/
theorem eLpNorm_dt_ϑ_le {K : ℝ} (hK0 : 0 ≤ K) {t : ℝ} (hK : ∀ j x, |dt (S.cΘ j) t x| ≤ K) :
    eLpNorm (dt S.ϑ t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η * (((n + 1 : ℕ) : ℝ) * (K * (S.μ ^ (S.a - n) * S.c1)))) := by
  have e : dt S.ϑ t = fun x => S.η * ∑ j, dt (S.cΘ j) t x * S.Θlam j x := funext (S.dt_ϑ_eq t)
  rw [e]
  exact S.eLpNorm_sum_mul_Θlam_le hK0 (fun j => ((S.cΘ_smooth j).dt).periodic t)
    (fun j => ((S.cΘ_smooth j).dt).continuous_slice t) hK

/-- `‖ϑ(t)‖_{L¹} ≤ η d K μ^{a−(d−1)} c₁`. -/
theorem eLpNorm_ϑ_one_le {K : ℝ} (hK0 : 0 ≤ K) {t : ℝ} (hK : ∀ j x, |S.cΘ j t x| ≤ K) :
    eLpNorm (S.ϑ t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η * (((n + 1 : ℕ) : ℝ) * (K * (S.μ ^ (S.a - n) * S.c1)))) :=
  S.eLpNorm_sum_mul_Θlam_le hK0 (fun j => (S.cΘ_smooth j).periodic t)
    (fun j => (S.cΘ_smooth j).continuous_slice t) hK

/-- `|ϑ_c'(t)| ≤ ‖∂ₜϑ(t)‖_{L¹}`. -/
theorem ofReal_abs_deriv_ϑc_le (t : ℝ) :
    ENNReal.ofReal |deriv S.ϑc t| ≤ eLpNorm (dt S.ϑ t) 1 (vol (Fin (n + 1))) := by
  have h : deriv S.ϑc t = -∫ y, dt S.ϑ t y ∂(vol (Fin (n + 1))) :=
    (S.ϑ_smooth.hasDerivAt_integral t).neg.deriv
  rw [h, abs_neg, Torus.eLpNorm_one_eq (S.ϑ_smooth.dt.continuous_slice t)]
  exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs

/-- `‖∂ₜϑ(t) + ϑ_c'(t)‖_{L¹} ≤ 2 ‖∂ₜϑ(t)‖_{L¹}`. -/
theorem eLpNorm_dt_ϑ_add_deriv_ϑc_le (t : ℝ) :
    eLpNorm (fun y => dt S.ϑ t y + deriv S.ϑc t) 1 (vol (Fin (n + 1)))
      ≤ 2 * eLpNorm (dt S.ϑ t) 1 (vol (Fin (n + 1))) := by
  calc eLpNorm (fun y => dt S.ϑ t y + deriv S.ϑc t) 1 (vol (Fin (n + 1)))
      ≤ eLpNorm (dt S.ϑ t) 1 (vol (Fin (n + 1)))
        + eLpNorm (fun _ : Fin (n + 1) → ℝ => deriv S.ϑc t) 1 (vol (Fin (n + 1))) :=
        eLpNorm_add_le (S.ϑ_smooth.dt.continuous_slice t).aestronglyMeasurable
          aestronglyMeasurable_const le_rfl
    _ ≤ eLpNorm (dt S.ϑ t) 1 (vol (Fin (n + 1))) + eLpNorm (dt S.ϑ t) 1 (vol (Fin (n + 1))) := by
        gcongr
        refine (eLpNorm_le_of_forall_le (f := fun _ : Fin (n + 1) → ℝ => deriv S.ϑc t)
          fun _ => le_rfl).trans ?_
        rw [Real.norm_eq_abs]
        exact S.ofReal_abs_deriv_ϑc_le t
    _ = 2 * eLpNorm (dt S.ϑ t) 1 (vol (Fin (n + 1))) := (two_mul _).symm

theorem w_apply_defect (t : ℝ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    S.w t x k = S.η⁻¹ * (S.cW k t x * S.gW k ((S.lam : ℝ) • x)) := by
  simp [w, Wlam_eq, Finset.sum_apply, unitVec_apply]

/-- **Lemma 5.4**: `‖R_linear(t)‖_{L¹} ≤ C₁ μ^{a−(d−1)} + C₂ μ^{b−(d−1)}`. -/
theorem eLpNorm_Rlinear_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x, |S.cΘ j t x| ≤ K ∧ |dt (S.cΘ j) t x| ≤ K ∧ |S.cW j t x| ≤ K
      ∧ ‖S.u₀ t x‖ ≤ K ∧ |S.ρ₀ t x| ≤ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (S.Rlinear t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal ((4 * S.η * ((n : ℝ) + 1) ^ 2 * K * S.c1
          + S.η * ((n : ℝ) + 1) ^ 2 * K ^ 2 * S.c1) * S.μ ^ (S.a - n)
          + S.η⁻¹ * ((n : ℝ) + 1) * K ^ 2 * S.c1 * S.μ ^ (S.b - n)) := by
  set H : (Fin (n + 1) → ℝ) → ℝ := fun y => dt S.ϑ t y + deriv S.ϑc t with hHdef
  have hH : IsPeriodic H := S.dt_ϑ_add_deriv_ϑc_smooth.periodic t
  have hHc : Continuous H := S.dt_ϑ_add_deriv_ϑc_smooth.continuous_slice t
  set Θ₀ : ℝ := S.η * (((n + 1 : ℕ) : ℝ) * (K * (S.μ ^ (S.a - n) * S.c1))) with hΘ₀
  have hΘ₀0 : 0 ≤ Θ₀ := by
    have := S.η_pos; have := S.c1_nonneg; have := Real.rpow_nonneg S.μ_pos.le (S.a - n)
    positivity
  have hD : eLpNorm (dt S.ϑ t) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal Θ₀ :=
    S.eLpNorm_dt_ϑ_le hK0 fun j x => (hK t ht j x).2.1
  have hϑ : eLpNorm (S.ϑ t) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal Θ₀ :=
    S.eLpNorm_ϑ_one_le hK0 fun j x => (hK t ht j x).1
  clear_value Θ₀
  set G₀ : ℝ := S.μ ^ (S.b - n) * S.c1 with hG₀
  have hG₀0 : 0 ≤ G₀ := mul_nonneg (Real.rpow_nonneg S.μ_pos.le _) S.c1_nonneg
  have hG : ∀ k, eLpNorm (fun x => S.gW k ((S.lam : ℝ) • x)) 1 (vol (Fin (n + 1)))
      = ENNReal.ofReal G₀ := by
    intro k
    have h := S.eLpNorm_gWlam_eq_rpow le_rfl k
    rw [ENNReal.ofReal_one, div_one, cr_one] at h
    exact h
  clear_value G₀
  -- the three pieces
  have hA : eLpNorm (antidiv H) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * Θ₀)) := by
    refine (Torus.eLpNorm_le_sum_eLpNorm_apply (continuous_antidiv hHc) le_rfl).trans
      (sum_fin_le_ofReal (by positivity) fun k => ?_)
    calc eLpNorm (fun x => antidiv H x k) 1 (vol (Fin (n + 1)))
        ≤ 2 * eLpNorm H 1 (vol (Fin (n + 1))) :=
          eLpNorm_antidiv_apply_le hH hHc le_rfl ENNReal.one_ne_top k
      _ ≤ 2 * (2 * ENNReal.ofReal Θ₀) := by
          gcongr
          exact (S.eLpNorm_dt_ϑ_add_deriv_ϑc_le t).trans (mul_le_mul' le_rfl hD)
      _ = ENNReal.ofReal (4 * Θ₀) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
          ring
  have hB : eLpNorm (fun x => S.ϑ t x • S.u₀ t x) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (K * Θ₀)) := by
    have hcont : Continuous fun x => S.ϑ t x • S.u₀ t x :=
      (S.ϑ_smooth.continuous_slice t).smul (S.sol.u_smooth.continuous_slice t)
    refine (Torus.eLpNorm_le_sum_eLpNorm_apply hcont le_rfl).trans
      (sum_fin_le_ofReal (by positivity) fun k => ?_)
    have e : (fun x => (S.ϑ t x • S.u₀ t x) k) = fun x => S.u₀ t x k * S.ϑ t x := by
      funext x; simp [mul_comm]
    rw [e]
    refine (((S.sol.u_smooth.periodic t).apply k).eLpNorm_mul_le_supNorm_mul
      ((continuous_apply k).comp (S.sol.u_smooth.continuous_slice t)) 1).trans ?_
    rw [← ofReal_mul_ofReal hK0]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (supNorm_le hK0 fun x => ?_)) hϑ
    exact (norm_le_pi_norm (S.u₀ t x) k).trans (hK t ht k x).2.2.2.1
  have hC : eLpNorm (fun x => S.ρ₀ t x • S.w t x) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (K * (S.η⁻¹ * K) * G₀)) := by
    have hcont : Continuous fun x => S.ρ₀ t x • S.w t x :=
      (S.sol.ρ_smooth.continuous_slice t).smul (S.w_smooth.continuous_slice t)
    have hη := S.η_pos
    refine (Torus.eLpNorm_le_sum_eLpNorm_apply hcont le_rfl).trans
      (sum_fin_le_ofReal (by positivity) fun k => ?_)
    have e : (fun x => (S.ρ₀ t x • S.w t x) k)
        = fun x => (S.ρ₀ t x * (S.η⁻¹ * S.cW k t x)) * S.gW k ((S.lam : ℝ) • x) := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul, S.w_apply_defect]; ring
    rw [e]
    have hper : IsPeriodic fun x => S.ρ₀ t x * (S.η⁻¹ * S.cW k t x) := fun m x => by
      show S.ρ₀ t (x + latticePt m) * (S.η⁻¹ * S.cW k t (x + latticePt m)) = _
      rw [S.sol.ρ_smooth.periodic t m x, (S.cW_smooth k).periodic t m x]
    have hcont' : Continuous fun x => S.ρ₀ t x * (S.η⁻¹ * S.cW k t x) :=
      (S.sol.ρ_smooth.continuous_slice t).mul
        (continuous_const.mul ((S.cW_smooth k).continuous_slice t))
    refine (hper.eLpNorm_mul_le_supNorm_mul hcont' 1).trans ?_
    rw [hG k, ← ofReal_mul_ofReal (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (supNorm_le (by positivity) fun x => ?_)) le_rfl
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hη)]
    have h1 := (hK t ht k x).2.2.2.2
    have h2 := (hK t ht k x).2.2.1
    gcongr
  -- assemble
  have e : S.Rlinear t
      = (antidiv H + fun x => S.ϑ t x • S.u₀ t x) + fun x => S.ρ₀ t x • S.w t x := by
    funext x; rfl
  have hAm := (continuous_antidiv hHc).aestronglyMeasurable (μ := vol (Fin (n + 1)))
  have hBm := ((S.ϑ_smooth.continuous_slice t).smul
    (S.sol.u_smooth.continuous_slice t)).aestronglyMeasurable (μ := vol (Fin (n + 1)))
  have hCm := ((S.sol.ρ_smooth.continuous_slice t).smul
    (S.w_smooth.continuous_slice t)).aestronglyMeasurable (μ := vol (Fin (n + 1)))
  rw [e]
  calc eLpNorm ((antidiv H + fun x => S.ϑ t x • S.u₀ t x) + fun x => S.ρ₀ t x • S.w t x) 1
        (vol (Fin (n + 1)))
      ≤ eLpNorm (antidiv H + fun x => S.ϑ t x • S.u₀ t x) 1 (vol (Fin (n + 1)))
        + eLpNorm (fun x => S.ρ₀ t x • S.w t x) 1 (vol (Fin (n + 1))) :=
        eLpNorm_add_le (hAm.add hBm) hCm le_rfl
    _ ≤ eLpNorm (antidiv H) 1 (vol (Fin (n + 1)))
        + eLpNorm (fun x => S.ϑ t x • S.u₀ t x) 1 (vol (Fin (n + 1)))
        + eLpNorm (fun x => S.ρ₀ t x • S.w t x) 1 (vol (Fin (n + 1))) := by
        gcongr; exact eLpNorm_add_le hAm hBm le_rfl
    _ ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * Θ₀))
        + ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (K * Θ₀))
        + ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (K * (S.η⁻¹ * K) * G₀)) := by gcongr
    _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * Θ₀) + ((n + 1 : ℕ) : ℝ) * (K * Θ₀)
        + ((n + 1 : ℕ) : ℝ) * (K * (S.η⁻¹ * K) * G₀)) := by
        have := S.η_pos
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [hΘ₀, hG₀]
        push_cast
        ring

/-! ### Lemma 5.5: the corrector term -/

/-- Adding two `L¹` bounds. -/
theorem eLpNorm_add_le_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h1 : eLpNorm f 1 μ ≤ ENNReal.ofReal a) (h2 : eLpNorm g 1 μ ≤ ENNReal.ofReal b) :
    eLpNorm (f + g) 1 μ ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le hf hg le_rfl).trans (add_le_add h1 h2)

/-- **Lemma 5.5**: `‖R_corr(t)‖_{L¹}` in terms of bounds on the perturbations. -/
theorem eLpNorm_Rcorr_le {K Bϑ Bw Bc Bwc : ℝ} (hK0 : 0 ≤ K) (hBϑ : 0 ≤ Bϑ) (hBw : 0 ≤ Bw)
    (hBc : 0 ≤ Bc) (hBwc : 0 ≤ Bwc)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |S.ρ₀ t x| ≤ K ∧ ‖S.u₀ t x‖ ≤ K) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hϑ : eLpNorm (S.ϑ t) (ENNReal.ofReal S.p) (vol (Fin (n + 1))) ≤ ENNReal.ofReal Bϑ)
    (hw : eLpNorm (S.w t) (ENNReal.ofReal S.p') (vol (Fin (n + 1))) ≤ ENNReal.ofReal Bw)
    (hc : |S.ϑc t| ≤ Bc)
    (hwc : eLpNorm (S.wc t) (ENNReal.ofReal S.p') (vol (Fin (n + 1))) ≤ ENNReal.ofReal Bwc) :
    eLpNorm (S.Rcorr t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n : ℝ) + 1) * (K * Bwc + Bc * K + Bϑ * Bwc + Bc * Bw + Bc * Bwc)) := by
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal S.p) (ENNReal.ofReal S.p') :=
    Real.HolderConjugate.ennrealOfReal
      ⟨by rw [inv_one]; simpa [one_div] using S.conj, S.p_pos, S.p'_pos⟩
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal S.p' := ENNReal.one_le_ofReal.2 S.one_lt_p'.le
  have hwcC : ∀ k, Continuous fun x => S.wc t x k := fun k =>
    (continuous_apply k).comp (S.wc_smooth.continuous_slice t)
  have hwC : ∀ k, Continuous fun x => S.w t x k := fun k =>
    (continuous_apply k).comp (S.w_smooth.continuous_slice t)
  have huC : ∀ k, Continuous fun x => S.u₀ t x k := fun k =>
    (continuous_apply k).comp (S.sol.u_smooth.continuous_slice t)
  have hρC : Continuous (S.ρ₀ t) := S.sol.ρ_smooth.continuous_slice t
  have hϑC : Continuous (S.ϑ t) := S.ϑ_smooth.continuous_slice t
  have hwc1 : ∀ k, eLpNorm (fun x => S.wc t x k) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal Bwc :=
    fun k => (Torus.eLpNorm_le_eLpNorm_of_le hp' (hwcC k).aestronglyMeasurable).trans
      ((Torus.eLpNorm_apply_le _ k _).trans hwc)
  have hwcp : ∀ k, eLpNorm (fun x => S.wc t x k) (ENNReal.ofReal S.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal Bwc := fun k => (Torus.eLpNorm_apply_le _ k _).trans hwc
  have hw1 : ∀ k, eLpNorm (fun x => S.w t x k) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal Bw :=
    fun k => (Torus.eLpNorm_le_eLpNorm_of_le hp' (hwC k).aestronglyMeasurable).trans
      ((Torus.eLpNorm_apply_le _ k _).trans hw)
  have n1 : 0 ≤ K * Bwc := mul_nonneg hK0 hBwc
  have n2 : 0 ≤ Bc * K := mul_nonneg hBc hK0
  have n3 : 0 ≤ Bϑ * Bwc := mul_nonneg hBϑ hBwc
  have n4 : 0 ≤ Bc * Bw := mul_nonneg hBc hBw
  have n5 : 0 ≤ Bc * Bwc := mul_nonneg hBc hBwc
  refine (Torus.eLpNorm_le_sum_eLpNorm_apply (S.Rcorr_smooth.continuous_slice t) le_rfl).trans ?_
  refine (sum_fin_le_ofReal (c := K * Bwc + Bc * K + Bϑ * Bwc + Bc * Bw + Bc * Bwc) (by linarith)
    fun k => ?_).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring)))
  -- the five pieces of one component
  have e : (fun x => S.Rcorr t x k)
      = (fun x => S.ρ₀ t x * S.wc t x k) + (fun x => S.ϑc t * S.u₀ t x k)
        + (fun x => S.ϑ t x * S.wc t x k) + (fun x => S.ϑc t * S.w t x k)
        + fun x => S.ϑc t * S.wc t x k := by
    funext x; simp [Rcorr]
  rw [e]
  have h1 : eLpNorm (fun x => S.ρ₀ t x * S.wc t x k) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (K * Bwc) := by
    refine ((S.sol.ρ_smooth.periodic t).eLpNorm_mul_le_supNorm_mul hρC 1).trans ?_
    rw [← ofReal_mul_ofReal hK0]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (supNorm_le hK0 fun x => ?_)) (hwc1 k)
    rw [Real.norm_eq_abs]; exact (hK t ht x).1
  have h2 : eLpNorm (fun x => S.ϑc t * S.u₀ t x k) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (Bc * K) := by
    refine eLpNorm_le_of_forall_le fun x => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hc ((norm_le_pi_norm (S.u₀ t x) k).trans (hK t ht x).2) (norm_nonneg _) hBc
  have h3 : eLpNorm (fun x => S.ϑ t x * S.wc t x k) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (Bϑ * Bwc) := by
    refine (Torus.eLpNorm_mul_le_one (p := ENNReal.ofReal S.p) (q := ENNReal.ofReal S.p')
      hϑC.aestronglyMeasurable (hwcC k).aestronglyMeasurable).trans ?_
    rw [← ofReal_mul_ofReal hBϑ]
    exact mul_le_mul' hϑ (hwcp k)
  have h4 : eLpNorm (fun x => S.ϑc t * S.w t x k) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (Bc * Bw) := by
    have e4 : (fun x => S.ϑc t * S.w t x k) = S.ϑc t • fun x => S.w t x k := rfl
    rw [e4, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, ← ofReal_mul_ofReal hBc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc) (hw1 k)
  have h5 : eLpNorm (fun x => S.ϑc t * S.wc t x k) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (Bc * Bwc) := by
    have e5 : (fun x => S.ϑc t * S.wc t x k) = S.ϑc t • fun x => S.wc t x k := rfl
    rw [e5, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, ← ofReal_mul_ofReal hBc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc) (hwc1 k)
  have m1 : AEStronglyMeasurable (fun x => S.ρ₀ t x * S.wc t x k) (vol (Fin (n + 1))) :=
    (hρC.mul (hwcC k)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun x => S.ϑc t * S.u₀ t x k) (vol (Fin (n + 1))) :=
    (continuous_const.mul (huC k)).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun x => S.ϑ t x * S.wc t x k) (vol (Fin (n + 1))) :=
    (hϑC.mul (hwcC k)).aestronglyMeasurable
  have m4 : AEStronglyMeasurable (fun x => S.ϑc t * S.w t x k) (vol (Fin (n + 1))) :=
    (continuous_const.mul (hwC k)).aestronglyMeasurable
  have m5 : AEStronglyMeasurable (fun x => S.ϑc t * S.wc t x k) (vol (Fin (n + 1))) :=
    (continuous_const.mul (hwcC k)).aestronglyMeasurable
  refine eLpNorm_add_le_ofReal (((m1.add m2).add m3).add m4) m5 (by linarith) n5
    (eLpNorm_add_le_ofReal ((m1.add m2).add m3) m4 (by linarith) n4
      (eLpNorm_add_le_ofReal (m1.add m2) m3 (by linarith) n3
        (eLpNorm_add_le_ofReal m1 m2 n1 n2 h1 h2) h3) h4) h5

end ModenaSzekelyhidi.Setup

end ConvexIntegration
