import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDuhamelDeriv

/-!
# Appendix B, Duhamel formula: identification of the derivative

For `t₁ < σ < t`, `τ = t − σ`, the right derivative `D(σ)` of the pairing `H` (`AppBDuhamelDeriv`)
equals `−∫ ψ(x) Q(σ, x) dx`, where `Q(σ, x)` is the integrand of `duhamelTerm`:

  `Q(σ, x) = ∫ ⟨∇P_τ(x − τc − x₁), G(σ, x₁) − G(σ, x − τc)⟩ dx₁`,  `G = (g − a)(w − c)`.

Steps (`Dfun_eq_neg_integral_Qfun`):
1. Fubini, then the kernel identities `∂_τP ∗ ψ = −P ∗ Λψ` and `P ∗ ∂ψ = ∂P ∗ ψ` collapse the
   bracket to `∫ ⟨∇P_τ(z), w − c⟩ ψ(y + τc − z) dz` (`bracket_eq`);
2. the constant `a` is subtracted using `div w(σ) = 0` and `∫ ∇ψ = 0` (`integral_R_eq_zero`);
3. Fubini once more, `∇P_τ` odd, and `∫ ∇P_τ = 0` (subtraction at the kernel centre).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

open PDEResLib.Laplace (halfSpacePoissonKernel)
noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

local notation "PK" => halfSpacePoissonKernel E

/-- `G = (g − a)(w − c)`. -/
def Gfun (g : ℝ × E → ℝ) (w : ℝ × E → E) (a : ℝ) (c : E) (q : ℝ × E) : E :=
  (g q - a) • (w q - c)

/-- The integrand in time of `duhamelTerm`. -/
def Qfun (G : ℝ × E → E) (t : ℝ) (c : E) (s : ℝ) (x : E) : ℝ :=
  ∫ x₁, ⟪gradP (t - s) (x - (t - s) • c - x₁), G (s, x₁) - G (s, x - (t - s) • c)⟫

/-! ### Generic helpers -/

/-- `∂_τP_τ` is integrable. -/
theorem integrable_dtP {τ : ℝ} (hτ : 0 < τ) : Integrable (dtP (N := N) τ) := by
  refine Integrable.mono' ((integrable_one_add_sq_rpow N).const_mul
    (((N : ℝ) + 2) * lapConst N * (2 + (1 + 2 * τ ^ 2 * ‖(0 : E)‖ ^ 2) / τ ^ 2) ^
      (((N : ℝ) + 1) / 2))) (measurable_dtP.comp (measurable_const.prodMk
        measurable_id)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h := rpow_shift_le hτ le_rfl le_rfl (s := ((N : ℝ) + 1) / 2) (by positivity) 0 z
  simp only [smul_zero, add_zero] at h
  rw [← neg_div] at h
  rw [Real.norm_eq_abs]
  refine (abs_dtP_le hτ z).trans ?_
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at h ⊢
  rw [mul_assoc _ _ ((1 + ‖z‖ ^ 2) ^ _)]
  exact mul_le_mul_of_nonneg_left h (by have := lapConst_pos N; positivity)

/-- `∂_σκ` is integrable. -/
theorem integrable_kapD {t σ : ℝ} (hσ : σ < t) (c : E) : Integrable (kapD t c σ) := by
  have hτ : 0 < t - σ := sub_pos.2 hσ
  refine Integrable.mono' ((integrable_one_add_sq_rpow N).const_mul
    (((N : ℝ) + 2) * lapConst N * (1 + ‖c‖) *
      (2 + (1 + 2 * (t - σ) ^ 2 * ‖c‖ ^ 2) / (t - σ) ^ 2) ^ (((N : ℝ) + 1) / 2)))
    (measurable_kapD t c σ).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, kapD, abs_neg]
  exact abs_dtP_add_inner_le hτ le_rfl le_rfl c z

/-- Integrability on `ℝᴺ × ℝᴺ` of functions dominated by a convolution integrand
`|k(z)| |Φ(y − z)|` (variables ordered `(z, y)`). -/
theorem integrable_prod_of_le_conv {k Φ : E → ℝ} (hk : Integrable k) (hΦ : Integrable Φ)
    {F : E × E → ℝ} (hF : AEStronglyMeasurable F (volume.prod volume))
    (hb : ∀ p : E × E, |F p| ≤ |k p.1| * |Φ (p.2 - p.1)|) : Integrable F (volume.prod volume) := by
  have h := (hk.abs.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hΦ.abs
    (μ := volume)).swap
  refine h.mono' hF (ae_of_all _ fun p => ?_)
  simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, ContinuousLinearMap.mul_apply']
  rw [Real.norm_eq_abs]; exact hb p

/-- Shifting the kernel: `∫ K(z + v) Φ(y − z) dz = ∫ K(z) Φ(y + v − z) dz`. -/
theorem integral_shift (K Φ : E → ℝ) (v y : E) :
    ∫ z, K (z + v) * Φ (y - z) = ∫ z, K z * Φ (y + v - z) := by
  rw [← integral_add_right_eq_self (fun z => K z * Φ (y + v - z)) v]
  simp only [add_sub_add_right_eq_sub]

/-- `∫ ∂_vψ = 0` for a test function `ψ`. -/
theorem integral_fderiv_apply_eq_zero {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (v : E) : ∫ y, fderiv ℝ ψ y v = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun _ : E => (1 : ℝ)) (g := ψ) (by simp) (by
      simpa using (testFn_integrable_fderiv hψ hψc).apply_continuousLinearMap v)
    (by simpa using testFn_integrable hψ hψc) (fun _ _ => differentiableAt_const _)
    (fun x _ => (hψ.differentiable (by simp)) x)
  simpa using h

/-- `⟨∇P_τ, V⟩ F` is integrable for bounded measurable `F`. -/
theorem integrable_inner_gradP_mul {τ : ℝ} (hτ : 0 < τ) (V : E) {F : E → ℝ}
    (hF : AEStronglyMeasurable F volume) {B : ℝ} (hB : ∀ z, |F z| ≤ B) :
    Integrable fun z => ⟪gradP (N := N) τ z, V⟫ * F z := by
  have hi : Integrable fun z => ⟪gradP (N := N) τ z, V⟫ :=
    Integrable.mono' ((integrable_gradP hτ).norm.mul_const ‖V‖)
      (by unfold gradP; fun_prop : Measurable fun z => ⟪gradP (N := N) τ z, V⟫).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  exact hi.mul_bdd hF (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)

section Ident

variable {g : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
  {w : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {t₁ α C t : ℝ} {c : EuclideanSpace ℝ (Fin N)}

/-- `∫ κ(σ, z) ∂_Vψ(y − z) dz = ∫ ⟨∇P_τ(z), V⟩ ψ(y + τc − z) dz`. -/
theorem integral_kap_mul_fderiv (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {σ : ℝ}
    (hσ : σ < t) (y V : E) :
    ∫ z, kap t c σ z * fderiv ℝ ψ (y - z) V =
      ∫ z, ⟪gradP (t - σ) z, V⟫ * ψ (y + (t - σ) • c - z) := by
  calc ∫ z, kap t c σ z * fderiv ℝ ψ (y - z) V
      = ∫ z, PK (t - σ) z * fderiv ℝ ψ (y + (t - σ) • c - z) V :=
        integral_shift (PK (t - σ)) (fun u => fderiv ℝ ψ u V) ((t - σ) • c) y
    _ = _ := integral_poissonKernel_mul_fderiv hψ hψc (sub_pos.2 hσ) _ V

/-- **The bracket**: `∫ κ (∂_Wψ − Λψ)(y − ·) + ∫ ∂_σκ ψ(y − ·) = ∫ ⟨∇P_τ, W − c⟩ ψ(y + τc − ·)`. -/
theorem bracket_eq (hN : 1 ≤ N) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {σ : ℝ}
    (hσ : σ < t) (y W : E) :
    (∫ z, kap t c σ z * (fderiv ℝ ψ (y - z) W - fracLap ψ (y - z))) +
        ∫ z, kapD t c σ z * ψ (y - z) =
      ∫ z, ⟪gradP (t - σ) z, W - c⟫ * ψ (y + (t - σ) • c - z) := by
  set τ := t - σ
  have hτ : 0 < τ := sub_pos.2 hσ
  set y' := y + τ • c
  obtain ⟨M, hM0, hM⟩ := testFn_bound hψ hψc
  obtain ⟨MD, hMD0, hMD⟩ := testFn_fderiv_bound hψ hψc
  obtain ⟨BΛ, -, -, -, -, -, -, hBΛ⟩ := exists_fracLap_bound hN hψ hψc
  have hc := hψ.continuous
  have hDc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hΛm := measurable_fracLap hψ
  have i1 : Integrable fun z => kap t c σ z * fderiv ℝ ψ (y - z) W :=
    integrable_kap_mul hσ c ((hDc.comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const).aestronglyMeasurable (B := MD * ‖W‖) (fun z => by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ ψ _).le_opNorm W).trans (mul_le_mul_of_nonneg_right (hMD _)
          (norm_nonneg _)))
  have i2 : Integrable fun z => kap t c σ z * fracLap ψ (y - z) :=
    integrable_kap_mul hσ c (hΛm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (fun z => hBΛ _)
  have j1 : ∀ V : E, Integrable fun z => ⟪gradP τ z, V⟫ * ψ (y' - z) := fun V =>
    integrable_inner_gradP_mul hτ V (by fun_prop) (fun z => hM _)
  have j2 : Integrable fun z => dtP τ z * ψ (y' - z) :=
    (integrable_dtP hτ).mul_bdd (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hM _)
  have h1 : ∫ z, kap t c σ z * fderiv ℝ ψ (y - z) W = ∫ z, ⟪gradP τ z, W⟫ * ψ (y' - z) :=
    integral_kap_mul_fderiv hψ hψc hσ y W
  have h2 : ∫ z, kap t c σ z * fracLap ψ (y - z) = -∫ z, dtP τ z * ψ (y' - z) := by
    calc ∫ z, kap t c σ z * fracLap ψ (y - z) = ∫ z, PK τ z * fracLap ψ (y' - z) :=
          integral_shift (PK τ) (fracLap ψ) (τ • c) y
      _ = _ := by rw [integral_dtP_mul hN hψ hψc hτ y', neg_neg]
  have h3 : ∫ z, kapD t c σ z * ψ (y - z) =
      -(∫ z, dtP τ z * ψ (y' - z)) - ∫ z, ⟪gradP τ z, c⟫ * ψ (y' - z) := by
    calc ∫ z, kapD t c σ z * ψ (y - z)
        = ∫ z, (-(dtP τ z + ⟪gradP τ z, c⟫)) * ψ (y' - z) :=
          integral_shift (fun x => -(dtP τ x + ⟪gradP τ x, c⟫)) ψ (τ • c) y
      _ = _ := by
          simp only [neg_add, add_mul, neg_mul]
          rw [integral_add (f := fun z => -(dtP τ z * ψ (y' - z)))
            (g := fun z => -(⟪gradP τ z, c⟫ * ψ (y' - z))) j2.neg (j1 c).neg, integral_neg,
            integral_neg]; ring
  have h4 : ∫ z, ⟪gradP τ z, W - c⟫ * ψ (y' - z) =
      (∫ z, ⟪gradP τ z, W⟫ * ψ (y' - z)) - ∫ z, ⟪gradP τ z, c⟫ * ψ (y' - z) := by
    simp only [inner_sub_right, sub_mul]
    exact integral_sub (j1 W) (j1 c)
  simp only [mul_sub]
  rw [integral_sub i1 i2, h1, h2, h3, h4]
  ring

/-- **Fubini**: `D(σ) = ∫ g(σ, y) ∫ ⟨∇P_τ(z), w(σ, y) − c⟩ ψ(y + τc − z) dz dy`. -/
theorem Dfun_eq (hN : 1 ≤ N) (hgc : Continuous g) (hwc : Continuous w)
    (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C) (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {σ : ℝ} (hσ1 : t₁ ≤ σ) (hσ : σ < t) :
    Dfun g w ψ t c σ = ∫ y, g (σ, y) *
      ∫ z, ⟪gradP (t - σ) z, w (σ, y) - c⟫ * ψ (y + (t - σ) • c - z) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (holder_bound hg hσ1 0)
  have hc := hψ.continuous
  have hDc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hΛm := measurable_fracLap hψ
  have hgσ : Continuous fun y => g (σ, y) := hgc.comp (continuous_const.prodMk continuous_id)
  have hwσ : Continuous fun y => w (σ, y) := hwc.comp (continuous_const.prodMk continuous_id)
  set F1 : E × E → ℝ := fun p => kap t c σ p.1 *
    (g (σ, p.2) * (fderiv ℝ ψ (p.2 - p.1) (w (σ, p.2)) - fracLap ψ (p.2 - p.1)))
  set F2 : E × E → ℝ := fun p => kapD t c σ p.1 * (g (σ, p.2) * ψ (p.2 - p.1))
  have hF1 : Integrable F1 (volume.prod volume) := by
    refine integrable_prod_of_le_conv (integrable_kap hσ c)
      (Φ := fun u => C * (C * ‖fderiv ℝ ψ u‖ + |fracLap ψ u|))
      ((((testFn_integrable_fderiv hψ hψc).norm.const_mul C).add
        (integrable_fracLap hN hψ hψc).abs).const_mul C) ?_ (fun p => ?_)
    · exact ((measurable_kap t c σ).comp measurable_fst).mul ((hgσ.measurable.comp measurable_snd).mul
        (((hDc.comp (continuous_snd.sub continuous_fst)).clm_apply
          (hwσ.comp continuous_snd)).measurable.sub (hΛm.comp (measurable_snd.sub
            measurable_fst)))) |>.aestronglyMeasurable
    · show |kap t c σ p.1 * (g (σ, p.2) * (fderiv ℝ ψ (p.2 - p.1) (w (σ, p.2)) -
        fracLap ψ (p.2 - p.1)))| ≤ |kap t c σ p.1| *
          |C * (C * ‖fderiv ℝ ψ (p.2 - p.1)‖ + |fracLap ψ (p.2 - p.1)|)|
      rw [abs_mul (kap t c σ p.1), abs_of_nonneg (by positivity : (0 : ℝ) ≤ C *
        (C * ‖fderiv ℝ ψ (p.2 - p.1)‖ + |fracLap ψ (p.2 - p.1)|))]
      exact mul_le_mul_of_nonneg_left (abs_mul_apply_sub_le
        (by rw [← Real.norm_eq_abs]; exact holder_bound hg hσ1 _) (holder_bound hw hσ1 _))
        (abs_nonneg _)
  have hF2 : Integrable F2 (volume.prod volume) := by
    refine integrable_prod_of_le_conv (integrable_kapD hσ c) (Φ := fun u => C * |ψ u|)
      ((testFn_integrable hψ hψc).abs.const_mul C) ?_ (fun p => ?_)
    · exact ((measurable_kapD t c σ).comp measurable_fst).mul ((hgσ.measurable.comp
        measurable_snd).mul (hc.measurable.comp (measurable_snd.sub measurable_fst)))
        |>.aestronglyMeasurable
    · show |kapD t c σ p.1 * (g (σ, p.2) * ψ (p.2 - p.1))| ≤ |kapD t c σ p.1| *
        abs (C * |ψ (p.2 - p.1)|)
      rw [abs_mul (kapD t c σ p.1), abs_of_nonneg (mul_nonneg hC0 (abs_nonneg _)), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by rw [← Real.norm_eq_abs]; exact holder_bound hg hσ1 _) (abs_nonneg _)) (abs_nonneg _)
  have e1 : ∫ z, kap t c σ z * aPair g w ψ σ z = ∫ y, ∫ z, F1 (z, y) := by
    rw [← integral_integral_swap (f := fun z y => F1 (z, y)) hF1]
    simp only [aPair, F1, integral_const_mul]
  have e2 : ∫ z, kapD t c σ z * mPair g ψ σ z = ∫ y, ∫ z, F2 (z, y) := by
    rw [← integral_integral_swap (f := fun z y => F2 (z, y)) hF2]
    simp only [mPair, F2, integral_const_mul]
  rw [Dfun, e1, e2, ← integral_add hF1.integral_prod_right hF2.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [F1, F2]
  rw [← bracket_eq hN hψ hψc hσ y (w (σ, y)), mul_add, ← integral_const_mul,
    ← integral_const_mul]
  congr 1 <;> congr 1 <;> funext z <;> ring

/-- **Removing `a`**: `∫_y ∫_z ⟨∇P_τ(z), w(σ, y) − c⟩ ψ(y + τc − z) = 0` (`div w(σ) = 0`,
`∫ ∇ψ = 0`); the inner integral is integrable in `y`. -/
theorem integral_R_eq_zero {θ : ℝ → E → ℝ} {u : ℝ → E → E} (hN : 1 ≤ N)
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (ht₁ : 0 < t₁) (hgc : Continuous g)
    (hwc : Continuous w) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {σ : ℝ} (hσ1 : t₁ < σ) (hσ : σ < t) :
    Integrable (fun y => ∫ z, ⟪gradP (t - σ) z, w (σ, y) - c⟫ * ψ (y + (t - σ) • c - z)) ∧
      ∫ y, ∫ z, ⟪gradP (t - σ) z, w (σ, y) - c⟫ * ψ (y + (t - σ) • c - z) = 0 := by
  have hDc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hwσ : Continuous fun y => w (σ, y) := hwc.comp (continuous_const.prodMk continuous_id)
  have hR : ∀ y, ∫ z, ⟪gradP (t - σ) z, w (σ, y) - c⟫ * ψ (y + (t - σ) • c - z) =
      ∫ z, kap t c σ z * fderiv ℝ ψ (y - z) (w (σ, y) - c) := fun y =>
    (integral_kap_mul_fderiv hψ hψc hσ y _).symm
  simp_rw [hR]
  set F : E × E → ℝ := fun p => kap t c σ p.1 * fderiv ℝ ψ (p.2 - p.1) (w (σ, p.2) - c)
  have hF : Integrable F (volume.prod volume) := by
    refine integrable_prod_of_le_conv (integrable_kap hσ c) (Φ := fun u => ‖fderiv ℝ ψ u‖ * (C + ‖c‖))
      ((testFn_integrable_fderiv hψ hψc).norm.mul_const _) ?_ (fun p => ?_)
    · exact (((measurable_kap t c σ).comp measurable_fst).mul ((hDc.comp
        (continuous_snd.sub continuous_fst)).clm_apply ((hwσ.comp continuous_snd).sub
          continuous_const)).measurable).aestronglyMeasurable
    · show |kap t c σ p.1 * fderiv ℝ ψ (p.2 - p.1) (w (σ, p.2) - c)| ≤ |kap t c σ p.1| *
        abs (‖fderiv ℝ ψ (p.2 - p.1)‖ * (C + ‖c‖))
      rw [abs_mul (kap t c σ p.1), abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (add_nonneg ((norm_nonneg _).trans (holder_bound hw hσ1.le 0)) (norm_nonneg _)))]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ ψ _).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (holder_bound hw hσ1.le _) le_rfl)) (norm_nonneg _))
  refine ⟨hF.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun z y => F (z, y)) hF]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  simp only [F, Pi.zero_apply]
  rw [integral_const_mul]
  have hf : ContDiff ℝ ∞ (fun y => ψ (y - z)) := hψ.comp (contDiff_id.sub contDiff_const)
  have hfc : HasCompactSupport (fun y => ψ (y - z)) := hψc.comp_homeomorph (Homeomorph.subRight z)
  have hdiv := divFree_slice hN hsol ht₁ hgc hwc hg.1 hw.1 hθg huw hf hfc hσ1
  simp only [fderiv_comp_sub] at hdiv
  have hc0 : ∫ y, fderiv ℝ ψ (y - z) c = 0 := by
    rw [integral_sub_right_eq_self (fun y => fderiv ℝ ψ y c) z]
    exact integral_fderiv_apply_eq_zero hψ hψc c
  have i1 : Integrable fun y => fderiv ℝ ψ (y - z) (w (σ, y)) :=
    Integrable.mono' (((testFn_integrable_fderiv hψ hψc).comp_sub_right z).norm.mul_const C)
      ((hDc.comp (continuous_id.sub continuous_const)).clm_apply hwσ).aestronglyMeasurable
      (ae_of_all _ fun y => ((fderiv ℝ ψ _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (holder_bound hw hσ1.le _) (norm_nonneg _)))
  have i2 : Integrable fun y => fderiv ℝ ψ (y - z) c :=
    ((testFn_integrable_fderiv hψ hψc).comp_sub_right z).apply_continuousLinearMap c
  simp only [map_sub]
  rw [integral_sub i1 i2, hdiv, hc0, sub_zero, mul_zero]

/-- **Centre subtraction**: `∫ ⟨∇P_τ(y − x'), G(y)⟩ dy = −∫ ⟨∇P_τ(x' − y), G(y) − G(x')⟩ dy`. -/
theorem integral_inner_gradP_sub {τ : ℝ} (hτ : 0 < τ) (x' : E) {G' : E → E}
    (hG' : Continuous G') {B : ℝ} (hB : ∀ y, ‖G' y‖ ≤ B) :
    ∫ y, ⟪gradP τ (y - x'), G' y⟫ = -∫ y, ⟪gradP τ (x' - y), G' y - G' x'⟫ := by
  have hgi : Integrable fun y => gradP (N := N) τ (x' - y) :=
    (integrable_gradP hτ).comp_sub_left x'
  have i1 : Integrable fun y => ⟪gradP (N := N) τ (x' - y), G' y⟫ :=
    Integrable.mono' (hgi.norm.mul_const B) ((hgi.1.inner hG'.aestronglyMeasurable))
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)))
  have h0 : ∫ y, ⟪gradP (N := N) τ (x' - y), G' x'⟫ = 0 := by
    rw [show (fun y => ⟪gradP (N := N) τ (x' - y), G' x'⟫) =
      fun y => ⟪G' x', gradP (N := N) τ (x' - y)⟫ from funext fun y => real_inner_comm _ _]
    rw [integral_inner hgi, integral_sub_left_eq_self (gradP (N := N) τ) volume x', integral_gradP,
      inner_zero_right]
  have hneg : ∀ y, gradP (N := N) τ (y - x') = -gradP τ (x' - y) := fun y => by
    rw [← gradP_neg, neg_sub]
  simp_rw [hneg, inner_neg_left, integral_neg, inner_sub_right]
  rw [integral_sub i1 (hgi.inner_const (G' x')), h0, sub_zero]

/-- Bound for `G = (g − a)(w − c)` on `[t₁, ∞) × ℝᴺ`. -/
theorem norm_Gfun_le (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C) (a : ℝ) (c : E) {s : ℝ} (hs : t₁ ≤ s) (y : E) :
    ‖Gfun g w a c (s, y)‖ ≤ (C + |a|) * (C + ‖c‖) := by
  have h1 : |g (s, y) - a| ≤ C + |a| := (abs_sub _ _).trans (add_le_add
    (by rw [← Real.norm_eq_abs]; exact holder_bound hg hs y) le_rfl)
  have h2 : ‖w (s, y) - c‖ ≤ C + ‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add (holder_bound hw hs y) le_rfl)
  have hC : 0 ≤ C := (norm_nonneg _).trans (holder_bound hg hs y)
  rw [Gfun, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

/-- **The derivative of the pairing**: `D(σ) = −∫ ψ(x) Q(σ, x) dx` for `t₁ < σ < t`. -/
theorem Dfun_eq_neg_integral_Qfun {θ : ℝ → E → ℝ} {u : ℝ → E → E} (hN : 1 ≤ N)
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (ht₁ : 0 < t₁) (hgc : Continuous g)
    (hwc : Continuous w) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (a : ℝ) {σ : ℝ} (hσ1 : t₁ < σ)
    (hσ : σ < t) :
    Dfun g w ψ t c σ = -∫ x, ψ x * Qfun (Gfun g w a c) t c σ x := by
  set τ := t - σ
  have hτ : 0 < τ := sub_pos.2 hσ
  have hc := hψ.continuous
  set R : E → E → ℝ := fun y V => ∫ z, ⟪gradP τ z, V⟫ * ψ (y + τ • c - z) with hRdef
  have hD := Dfun_eq (c := c) hN hgc hwc hg hw hψ hψc hσ1.le hσ
  obtain ⟨hRi, hR0⟩ := integral_R_eq_zero (c := c) hN hsol ht₁ hgc hwc hg hw hθg huw hψ hψc hσ1 hσ
  have hgσ : Continuous fun y => g (σ, y) := hgc.comp (continuous_const.prodMk continuous_id)
  have hgR : Integrable fun y => g (σ, y) * R y (w (σ, y) - c) :=
    hRi.bdd_mul hgσ.aestronglyMeasurable (ae_of_all _ fun y => holder_bound hg hσ1.le y)
  have hlin : ∀ y V (s : ℝ), s * R y V = R y (s • V) := by
    intro y V s
    simp only [R, inner_smul_right, ← integral_const_mul]
    congr 1; funext z; ring
  have hGc : Continuous fun y => Gfun g w a c (σ, y) := by
    unfold Gfun
    exact ((hgσ.sub continuous_const).smul ((hwc.comp (continuous_const.prodMk
      continuous_id)).sub continuous_const))
  set BG := (C + |a|) * (C + ‖c‖)
  have hGb : ∀ y, ‖Gfun g w a c (σ, y)‖ ≤ BG := norm_Gfun_le hg hw a c hσ1.le
  have e1 : Dfun g w ψ t c σ = ∫ y, R y (Gfun g w a c (σ, y)) := by
    rw [hD]
    calc ∫ y, g (σ, y) * R y (w (σ, y) - c)
        = ∫ y, ((g (σ, y) - a) * R y (w (σ, y) - c) + a * R y (w (σ, y) - c)) := by
          congr 1; funext y; ring
      _ = (∫ y, (g (σ, y) - a) * R y (w (σ, y) - c)) + ∫ y, a * R y (w (σ, y) - c) :=
          integral_add ((hgR.sub (hRi.const_mul a)).congr (ae_of_all _ fun y => by
            simp only [Pi.sub_apply]; ring)) (hRi.const_mul a)
      _ = ∫ y, (g (σ, y) - a) * R y (w (σ, y) - c) := by
          rw [integral_const_mul, hR0, mul_zero, add_zero]
      _ = _ := by congr 1; funext y; rw [hlin]; rfl
  have hRx : ∀ y G', R y G' = ∫ x, ψ x * ⟪gradP τ (y + τ • c - x), G'⟫ := by
    intro y G'
    simp only [R]
    rw [← integral_sub_left_eq_self (fun z => ⟪gradP τ z, G'⟫ * ψ (y + τ • c - z)) volume
      (y + τ • c)]
    simp only [sub_sub_cancel]
    congr 1; funext x; ring
  set F : E × E → ℝ := fun p => ψ p.1 * ⟪gradP τ (p.2 + τ • c - p.1), Gfun g w a c (σ, p.2)⟫
  have hF : Integrable F (volume.prod volume) := by
    refine integrable_prod_of_le_conv (testFn_integrable hψ hψc)
      (Φ := fun u => ‖gradP τ (u + τ • c)‖ * BG)
      (((integrable_gradP hτ).comp_add_right (τ • c)).norm.mul_const BG) ?_ (fun p => ?_)
    · have hG2 : Continuous fun p : E × E => Gfun g w a c (σ, p.2) := hGc.comp continuous_snd
      have hm : Measurable fun p : E × E =>
          ⟪gradP τ (p.2 + τ • c - p.1), Gfun g w a c (σ, p.2)⟫ := by
        have := hG2.measurable; unfold gradP; fun_prop
      exact ((hc.comp continuous_fst).measurable.mul hm).aestronglyMeasurable
    · show |ψ p.1 * ⟪gradP τ (p.2 + τ • c - p.1), Gfun g w a c (σ, p.2)⟫| ≤
        |ψ p.1| * abs (‖gradP τ (p.2 - p.1 + τ • c)‖ * BG)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hGb 0))),
        show p.2 - p.1 + τ • c = p.2 + τ • c - p.1 by abel]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _))) (abs_nonneg _)
  rw [e1]
  simp_rw [hRx]
  rw [show (∫ y, ∫ x, ψ x * ⟪gradP τ (y + τ • c - x), Gfun g w a c (σ, y)⟫) =
    ∫ y, ∫ x, F (x, y) from rfl, ← integral_integral_swap (f := fun x y => F (x, y)) hF,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [F]
  rw [integral_const_mul, ← mul_neg]
  congr 1
  have h := integral_inner_gradP_sub hτ (x - τ • c) hGc hGb
  simp only [sub_sub_eq_add_sub] at h
  rw [h, Qfun]

end Ident

end CaffarelliVasseur2010
