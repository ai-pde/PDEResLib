import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDuhamelWeak

/-!
# Appendix B, Duhamel formula: the moving kernel and the pairings with translates

Fix `t`, the frame `c`, and a test function `ψ`. We use

* `kap t c σ z = P_{t−σ}(z + (t−σ)c)` and its `σ`-derivative `kapD t c σ z`
  (`hasDerivAt_kap`: differentiation under the integral against bounded functions);
* `mPair g ψ s z = ∫ g(s, y) ψ(y − z) dy` and
  `aPair g w ψ s z = ∫ g(s, y) (∇ψ(y − z) · w(s, y) − Λψ(y − z)) dy`; by the weak formulation
  (`mPair_sub`) `mPair s₂ z − mPair s₁ z = ∫_{s₁}^{s₂} aPair r z dr`;
* their bounds, continuity in `z` and Hölder continuity in time.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

open PDEResLib.Laplace (halfSpacePoissonKernel halfSpacePoissonKernel_nonneg
  measurable_halfSpacePoissonKernel_uncurry)
noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

local notation "PK" => halfSpacePoissonKernel E

/-! ### Hölder bounds -/

section Holder

variable {F : Type*} [NormedAddCommGroup F] {h : ℝ × EuclideanSpace ℝ (Fin N) → F} {t₁ α C : ℝ}

/-- Hölder continuity in time and space separately: `|h(r, y) − h(s, y')| ≤ C(|r − s|^α + |y − y'|^α)`. -/
theorem holder_le (hh : BddHolderOn h (Ici t₁ ×ˢ univ) α C) {r s : ℝ} (hr : t₁ ≤ r)
    (hs : t₁ ≤ s) (y y' : E) :
    ‖h (r, y) - h (s, y')‖ ≤ C * (|r - s| ^ α + ‖y - y'‖ ^ α) := by
  have h1 := hh.2 (r, y) ⟨hr, trivial⟩ (s, y') ⟨hs, trivial⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hh.1 (r, y) ⟨hr, trivial⟩)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  rcases le_total |r - s| ‖y - y'‖ with hm | hm
  · rw [max_eq_right hm]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hm]; exact le_add_of_nonneg_right (by positivity)

/-- The bound `|h| ≤ C` on `[t₁, ∞) × ℝᴺ`. -/
theorem holder_bound (hh : BddHolderOn h (Ici t₁ ×ˢ univ) α C) {r : ℝ} (hr : t₁ ≤ r) (y : E) :
    ‖h (r, y)‖ ≤ C := hh.1 (r, y) ⟨hr, trivial⟩

end Holder

/-! ### The moving Poisson kernel -/

/-- `κ(σ, z) = P_{t−σ}(z + (t−σ)c)`. -/
def kap (t : ℝ) (c : E) (σ : ℝ) (z : E) : ℝ := PK (t - σ) (z + (t - σ) • c)

/-- `∂_σ κ(σ, z) = −(∂_τP + ⟨∇P, c⟩)(t−σ, z + (t−σ)c)`. -/
def kapD (t : ℝ) (c : E) (σ : ℝ) (z : E) : ℝ :=
  -(dtP (t - σ) (z + (t - σ) • c) + ⟪gradP (t - σ) (z + (t - σ) • c), c⟫)

/-- `κ ≥ 0`. -/
theorem kap_nonneg {t σ : ℝ} (hσ : σ < t) (c z : E) : 0 ≤ kap t c σ z :=
  halfSpacePoissonKernel_nonneg (sub_pos.2 hσ).le _

/-- `κ(σ, ·)` is integrable. -/
theorem integrable_kap {t σ : ℝ} (hσ : σ < t) (c : E) : Integrable (kap t c σ) :=
  integrable_poissonKernel_add (sub_pos.2 hσ) _

/-- `∫ κ(σ, ·) = 1`. -/
theorem integral_kap {t σ : ℝ} (hσ : σ < t) (c : E) : ∫ z, kap t c σ z = 1 :=
  integral_poissonKernel_add (sub_pos.2 hσ) _

/-- `κ(σ, ·)` is measurable. -/
theorem measurable_kap (t : ℝ) (c : E) (σ : ℝ) : Measurable (kap t c σ) :=
  measurable_halfSpacePoissonKernel_uncurry.comp (measurable_const.prodMk (measurable_id.add_const
      _))

/-- `∂_σκ(σ, ·)` is measurable. -/
theorem measurable_kapD (t : ℝ) (c : E) (σ : ℝ) : Measurable (kapD t c σ) := by
  unfold kapD dtP gradP; fun_prop

/-- `κ(σ, ·) F` is integrable for bounded measurable `F`. -/
theorem integrable_kap_mul {t σ : ℝ} (hσ : σ < t) (c : E) {F : E → ℝ}
    (hF : AEStronglyMeasurable F volume) {B : ℝ} (hB : ∀ z, |F z| ≤ B) :
    Integrable (fun z => kap t c σ z * F z) :=
  (integrable_kap hσ c).mul_bdd hF (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)

/-- `|∫ κ(σ, ·) F| ≤ B` for `|F| ≤ B`. -/
theorem abs_integral_kap_mul_le {t σ : ℝ} (hσ : σ < t) (c : E) {F : E → ℝ} {B : ℝ}
    (hB : ∀ z, |F z| ≤ B) : |∫ z, kap t c σ z * F z| ≤ B := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ z, kap t c σ z * F z‖ ≤ ∫ z, kap t c σ z * B :=
        norm_integral_le_of_norm_le ((integrable_kap hσ c).mul_const B) (ae_of_all _ fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (kap_nonneg hσ c z)]
          exact mul_le_mul_of_nonneg_left (hB z) (kap_nonneg hσ c z))
    _ = B := by rw [integral_mul_const, integral_kap hσ c, one_mul]

/-- **Differentiation in `σ`** of `∫ κ(σ, z) F(z) dz` for bounded measurable `F`. -/
theorem hasDerivAt_kap (t : ℝ) (c : E) {F : E → ℝ} (hF : AEStronglyMeasurable F volume) {B : ℝ}
    (hB : ∀ z, |F z| ≤ B) {σ : ℝ} (hσ : σ < t) :
    HasDerivAt (fun σ => ∫ z, kap t c σ z * F z) (∫ z, kapD t c σ z * F z) σ := by
  have h := hasDerivAt_integral_poissonKernel_shift c hF hB (sub_pos.2 hσ)
  have h2 := h.comp σ ((hasDerivAt_id σ).const_sub t)
  refine h2.congr_deriv ?_
  simp only [kapD, neg_mul, integral_neg, mul_neg, mul_one]

/-- Continuity in `σ` of `∫ κ(σ) F` for bounded measurable `F`. -/
theorem continuousAt_kap (t : ℝ) (c : E) {F : E → ℝ} (hF : AEStronglyMeasurable F volume) {B : ℝ}
    (hB : ∀ z, |F z| ≤ B) {σ : ℝ} (hσ : σ < t) :
    ContinuousAt (fun σ => ∫ z, kap t c σ z * F z) σ :=
  (hasDerivAt_kap t c hF hB hσ).continuousAt

/-- Right difference quotients of `σ ↦ ∫ κ(σ) F`. -/
theorem tendsto_slope_kap (t : ℝ) (c : E) {F : E → ℝ} (hF : AEStronglyMeasurable F volume) {B : ℝ}
    (hB : ∀ z, |F z| ≤ B) {σ : ℝ} (hσ : σ < t) :
    Tendsto (fun r => (r - σ)⁻¹ * ((∫ z, kap t c r z * F z) - ∫ z, kap t c σ z * F z))
      (𝓝[>] σ) (𝓝 (∫ z, kapD t c σ z * F z)) := by
  have h := (hasDerivAt_kap t c hF hB hσ).hasDerivWithinAt (s := Ioi σ)
  rw [hasDerivWithinAt_iff_tendsto_slope' (s := Ioi σ) (by simp)] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  simp only [slope_def_field]; ring

/-! ### Pairings of `g` with translates of a test function -/

section Pairing

variable {g : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
  {w : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {t₁ α C : ℝ}

/-- `m(s, z) = ∫ g(s, y) ψ(y − z) dy`. -/
def mPair (g : ℝ × E → ℝ) (ψ : E → ℝ) (s : ℝ) (z : E) : ℝ := ∫ y, g (s, y) * ψ (y - z)

/-- `A(s, z) = ∫ g(s, y)(∇ψ(y − z) · w(s, y) − Λψ(y − z)) dy`. -/
def aPair (g : ℝ × E → ℝ) (w : ℝ × E → E) (ψ : E → ℝ) (s : ℝ) (z : E) : ℝ :=
  ∫ y, g (s, y) * (fderiv ℝ ψ (y - z) (w (s, y)) - fracLap ψ (y - z))

/-- `m(s, z) = ∫ g(s, y + z) ψ(y) dy`. -/
theorem mPair_eq (s : ℝ) (z : E) : mPair g ψ s z = ∫ y, g (s, y + z) * ψ y := by
  rw [mPair, ← integral_add_right_eq_self (fun y => g (s, y) * ψ (y - z)) z]
  simp only [add_sub_cancel_right]

/-- `A(s, z) = ∫ g(s, y + z)(∇ψ(y) · w(s, y + z) − Λψ(y)) dy`. -/
theorem aPair_eq (s : ℝ) (z : E) :
    aPair g w ψ s z = ∫ y, g (s, y + z) * (fderiv ℝ ψ y (w (s, y + z)) - fracLap ψ y) := by
  rw [aPair, ← integral_add_right_eq_self
    (fun y => g (s, y) * (fderiv ℝ ψ (y - z) (w (s, y)) - fracLap ψ (y - z))) z]
  simp only [add_sub_cancel_right]

/-- The weak formulation for translates: `m(s₂, z) − m(s₁, z) = ∫_{s₁}^{s₂} A(r, z) dr`. -/
theorem mPair_sub {θ : ℝ → E → ℝ} {u : ℝ → E → E} (hN : 1 ≤ N)
    (hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T) (ht₁ : 0 < t₁) (hgc : Continuous g)
    (hwc : Continuous w) (hg : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ C)
    (hw : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ C)
    (hθg : ∀ t, t₁ ≤ t → θ t =ᵐ[volume] fun x => g (t, x))
    (huw : ∀ t, t₁ ≤ t → u t =ᵐ[volume] fun x => w (t, x))
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (z : E) {s₁ s₂ : ℝ} (h1 : t₁ ≤ s₁)
    (h12 : s₁ ≤ s₂) :
    mPair g ψ s₂ z - mPair g ψ s₁ z = ∫ r in s₁..s₂, aPair g w ψ r z := by
  have hf : ContDiff ℝ ∞ (fun y => ψ (y - z)) := hψ.comp (contDiff_id.sub contDiff_const)
  have hfc : HasCompactSupport (fun y => ψ (y - z)) := hψc.comp_homeomorph (Homeomorph.subRight z)
  have h := weak_time_identity hN hsol ht₁ hgc hwc hg hw hθg huw hf hfc h1 h12
  simp only [fderiv_comp_sub, fracLap_comp_sub] at h
  exact h

/-- `|a (L v − b)| ≤ C (C ‖L‖ + |b|)` for `|a| ≤ C`, `‖v‖ ≤ C`. -/
theorem abs_mul_apply_sub_le {a b : ℝ} {L : E →L[ℝ] ℝ} {v : E} (ha : |a| ≤ C) (hv : ‖v‖ ≤ C) :
    |a * (L v - b)| ≤ C * (C * ‖L‖ + |b|) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans ha
  have h3 : |L v| ≤ C * ‖L‖ := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq
      (mul_comm _ _))
  rw [abs_mul]
  exact mul_le_mul ha ((abs_sub _ _).trans (add_le_add h3 le_rfl)) (abs_nonneg _) hC0

/-- The shifted integrand of `m` is integrable. -/
theorem integrable_mPair_integrand (hgc : Continuous g) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hψi : Integrable ψ) {s : ℝ} (hs : t₁ ≤ s) (z : E) :
    Integrable fun y => g (s, y + z) * ψ y :=
  hψi.bdd_mul (c := C) (hgc.comp (continuous_const.prodMk
    (continuous_id.add continuous_const))).aestronglyMeasurable
    (ae_of_all _ fun _ => holder_bound hg hs _)

/-- `|m(s, z)| ≤ C ‖ψ‖₁` for `s ≥ t₁`. -/
theorem abs_mPair_le (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C) (hψi : Integrable ψ) {s : ℝ}
    (hs : t₁ ≤ s) (z : E) : |mPair g ψ s z| ≤ C * ∫ y, |ψ y| := by
  rw [mPair_eq, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hψi.abs.const_mul C) (ae_of_all _ fun y => by
    rw [norm_mul, Real.norm_eq_abs (ψ y)]
    exact mul_le_mul_of_nonneg_right (holder_bound hg hs _) (abs_nonneg _))

/-- `|A(s, z)| ≤ C ∫ (C |∇ψ| + |Λψ|)` for `s ≥ t₁`. -/
theorem abs_aPair_le (hN : 1 ≤ N) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {s : ℝ} (hs : t₁ ≤ s) (z : E) :
    |aPair g w ψ s z| ≤ C * ∫ y, (C * ‖fderiv ℝ ψ y‖ + |fracLap ψ y|) := by
  rw [aPair_eq, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((((testFn_integrable_fderiv hψ hψc).norm.const_mul C).add
    (integrable_fracLap hN hψ hψc).abs).const_mul C) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact abs_mul_apply_sub_le (by rw [← Real.norm_eq_abs]; exact holder_bound hg hs _)
        (holder_bound hw hs _))

/-- `z ↦ m(s, z)` is continuous for `s ≥ t₁`. -/
theorem continuous_mPair (hgc : Continuous g) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hψi : Integrable ψ) {s : ℝ} (hs : t₁ ≤ s) : Continuous (mPair g ψ s) := by
  rw [show mPair g ψ s = fun z => ∫ y, g (s, y + z) * ψ y from funext (mPair_eq s)]
  refine continuous_of_dominated (bound := fun y => C * |ψ y|)
    (fun z => (integrable_mPair_integrand hgc hg hψi hs z).1) (fun z => ae_of_all _ fun y => ?_)
    (hψi.abs.const_mul C) (ae_of_all _ fun _ => by fun_prop)
  rw [norm_mul, Real.norm_eq_abs (ψ y)]
  exact mul_le_mul_of_nonneg_right (holder_bound hg hs _) (abs_nonneg _)

/-- `z ↦ A(s, z)` is continuous for `s ≥ t₁`. -/
theorem continuous_aPair (hN : 1 ≤ N) (hgc : Continuous g) (hwc : Continuous w)
    (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C) (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {s : ℝ} (hs : t₁ ≤ s) :
    Continuous (aPair g w ψ s) := by
  rw [show aPair g w ψ s = fun z => ∫ y, g (s, y + z) * (fderiv ℝ ψ y (w (s, y + z)) -
    fracLap ψ y) from funext (aPair_eq s)]
  have hDc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  refine continuous_of_dominated (bound := fun y => C * (C * ‖fderiv ℝ ψ y‖ + |fracLap ψ y|))
    (fun z => ?_) (fun z => ae_of_all _ fun _ => ?_)
    ((((testFn_integrable_fderiv hψ hψc).norm.const_mul C).add
      (integrable_fracLap hN hψ hψc).abs).const_mul C) (ae_of_all _ fun y => by fun_prop)
  · exact ((hgc.comp (continuous_const.prodMk (continuous_id.add continuous_const))).measurable.mul
      (((hDc.clm_apply (hwc.comp (continuous_const.prodMk (continuous_id.add
        continuous_const)))).measurable).sub (measurable_fracLap hψ))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_mul_apply_sub_le (by rw [← Real.norm_eq_abs]; exact holder_bound hg hs _)
      (holder_bound hw hs _)

/-- Hölder continuity of `m`: `|m(r, z) − m(s, z')| ≤ C (|r − s|^α + |z − z'|^α) ‖ψ‖₁`. -/
theorem abs_mPair_sub_le (hgc : Continuous g) (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C)
    (hψi : Integrable ψ) {r s : ℝ} (hr : t₁ ≤ r) (hs : t₁ ≤ s) (z z' : E) :
    |mPair g ψ r z - mPair g ψ s z'| ≤ C * (|r - s| ^ α + ‖z - z'‖ ^ α) * ∫ y, |ψ y| := by
  rw [mPair_eq, mPair_eq, ← integral_sub (integrable_mPair_integrand hgc hg hψi hr z)
    (integrable_mPair_integrand hgc hg hψi hs z'), ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hψi.abs.const_mul _) (ae_of_all _ fun y => ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs (ψ y)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := holder_le hg hr hs (y + z) (y + z')
  rwa [add_sub_add_left_eq_sub] at this

/-- Hölder continuity of `A` in time: `|A(r, z) − A(s, z)| ≤ |r − s|^α ∫ (2C² |∇ψ| + C |Λψ|)`. -/
theorem abs_aPair_sub_le (hN : 1 ≤ N) (hgc : Continuous g) (hwc : Continuous w)
    (hg : BddHolderOn g (Ici t₁ ×ˢ univ) α C) (hw : BddHolderOn w (Ici t₁ ×ˢ univ) α C)
    (hα : 0 < α) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {r s : ℝ} (hr : t₁ ≤ r)
    (hs : t₁ ≤ s) (z : E) :
    |aPair g w ψ r z - aPair g w ψ s z| ≤
      |r - s| ^ α * ∫ y, (2 * C ^ 2 * ‖fderiv ℝ ψ y‖ + C * |fracLap ψ y|) := by
  have hDi := testFn_integrable_fderiv hψ hψc
  have hΛi := integrable_fracLap hN hψ hψc
  have hDc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hint : ∀ s, t₁ ≤ s → Integrable fun y => g (s, y + z) *
      (fderiv ℝ ψ y (w (s, y + z)) - fracLap ψ y) := fun s hs =>
    Integrable.mono' (((hDi.norm.const_mul C).add hΛi.abs).const_mul C)
      ((hgc.comp (continuous_const.prodMk (continuous_id.add continuous_const))).measurable.mul
      (((hDc.clm_apply (hwc.comp (continuous_const.prodMk (continuous_id.add
        continuous_const)))).measurable).sub (measurable_fracLap hψ))).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact abs_mul_apply_sub_le (by rw [← Real.norm_eq_abs]; exact holder_bound hg hs _)
          (holder_bound hw hs _))
  rw [aPair_eq, aPair_eq, ← integral_sub (hint r hr) (hint s hs), ← Real.norm_eq_abs,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((((hDi.norm.const_mul _).add
    (hΛi.abs.const_mul _))).const_mul _) (ae_of_all _ fun y => ?_)
  set gr := g (r, y + z); set gs := g (s, y + z); set wr := w (r, y + z); set ws := w (s, y + z)
  have hg1 : |gr - gs| ≤ C * |r - s| ^ α := by
    have := holder_le hg hr hs (y + z) (y + z)
    rwa [sub_self, norm_zero, Real.zero_rpow hα.ne', add_zero, Real.norm_eq_abs] at this
  have hw1 : ‖wr - ws‖ ≤ C * |r - s| ^ α := by
    have := holder_le hw hr hs (y + z) (y + z)
    rwa [sub_self, norm_zero, Real.zero_rpow hα.ne', add_zero] at this
  have hgs : |gs| ≤ C := by rw [← Real.norm_eq_abs]; exact holder_bound hg hs _
  have hwr : ‖wr‖ ≤ C := holder_bound hw hr _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hgs
  have hgw : ‖gr • wr - gs • ws‖ ≤ 2 * C ^ 2 * |r - s| ^ α := by
    have : gr • wr - gs • ws = (gr - gs) • wr + gs • (wr - ws) := by
      rw [sub_smul, smul_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul hg1 hwr (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul hgs hw1 (norm_nonneg _) hC0
    nlinarith
  have key : gr * (fderiv ℝ ψ y wr - fracLap ψ y) - gs * (fderiv ℝ ψ y ws - fracLap ψ y) =
      fderiv ℝ ψ y (gr • wr - gs • ws) - (gr - gs) * fracLap ψ y := by
    simp only [map_sub, map_smul, smul_eq_mul]; ring
  rw [key, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, ← Real.norm_eq_abs (fderiv ℝ ψ y _)]
  have e1 := ((fderiv ℝ ψ y).le_opNorm (gr • wr - gs • ws)).trans
    (mul_le_mul_of_nonneg_left hgw (norm_nonneg _))
  have e2 := mul_le_mul_of_nonneg_right hg1 (abs_nonneg (fracLap ψ y))
  calc _ ≤ ‖fderiv ℝ ψ y‖ * (2 * C ^ 2 * |r - s| ^ α) + C * |r - s| ^ α * |fracLap ψ y| :=
        add_le_add e1 e2
    _ = _ := by ring

end Pairing

end CaffarelliVasseur2010
