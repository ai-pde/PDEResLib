import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.EnergyInequality.Commutator
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.EnergyInequality.WeakWindow

/-!
# Appendix B, energy bound: the energy is nonincreasing on a window

Let `g`, `w` be bounded continuous representatives of `θ`, `u` on a window `[t₁, T)`, spatially
Hölder, with `g(t), w(t)_j ∈ L²` uniformly and `∫_{t₁}^T [g(t)]²_{Ḣ^{1/2}} dt < ∞`. With
`G_ε = g ∗ ρ_ε`:

* `energy_ineq_moll` — `∫ G_ε(s₂)² ≤ ∫ g(s₁)² + 2c ε^γ ∫_{t₁}^T [g]²_{Ḣ^{1/2}}` for `t₁ < s₁ ≤ s₂ < T`
  (time identity of `EnergyInequality/WeakWindow` + FTC for `G_ε(·, x)²` + Fubini + the slice estimate of
  `EnergyInequality/Commutator` + Young `‖G_ε(s₁)‖₂ ≤ ‖g(s₁)‖₂`);
* `energy_mono_window` — letting `ε → 0` (Fatou), `‖g(s₂)‖₂ ≤ ‖g(s₁)‖₂`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Generic helpers -/

/-- `y ↦ ρ(x − y)` has compact support. -/
theorem hasCompactSupport_reflect {ρ : E → ℝ} (hρc : HasCompactSupport ρ) (x : E) :
    HasCompactSupport (fun y => ρ (x - y)) := by
  have hK := hρc.isCompact.image (f := fun z : E => x - z) (by fun_prop)
  refine IsCompact.of_isClosed_subset hK (isClosed_tsupport _) ?_
  exact closure_minimal (fun y hy => ⟨x - y, subset_tsupport _ hy, by simp⟩) hK.isClosed

/-- The mollifier gives a `SliceHyp` with `a = S₀ ε^{−N}`, `b = S₁ ε^{−N−1}`. -/
theorem sliceHyp_moll {ε S₀ S₁ B M γ : ℝ} (hε : 0 < ε)
    (hS : ∀ z : E, moll ε z ≤ S₀ / ε ^ N ∧ ‖fderiv ℝ (moll ε) z‖ ≤ S₁ / ε ^ (N + 1))
    {g₀ : E → ℝ} {w₀ : E → E} (hgc : Continuous g₀) (hgB : ∀ y, |g₀ y| ≤ B)
    (hg2 : MemLp g₀ 2 volume) (hwc : Continuous w₀) (hwB : ∀ y, ‖w₀ y‖ ≤ B)
    (hw2 : ∀ j, MemLp (fun y => w₀ y j) 2 volume) (hwH : ∀ x y, ‖w₀ x - w₀ y‖ ≤ M * ‖x - y‖ ^ γ)
    (hdiv : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ y, fderiv ℝ f y (w₀ y) = 0)
    (hM : 0 ≤ M) (hγ : 0 ≤ γ) :
    SliceHyp (moll ε) g₀ w₀ B M γ ε (S₀ / ε ^ N) (S₁ / ε ^ (N + 1)) :=
  ⟨contDiff_moll ε, hasCompactSupport_moll hε, moll_nonneg hε, integral_moll hε,
    fun _ hz => norm_le_of_moll_ne_zero hε hz, fun _ hz => norm_le_of_fderiv_moll_ne_zero hε hz,
    fun z => (hS z).1, fun z => (hS z).2, hgc, hgB, hg2, hwc, hwB, hw2, hwH, hdiv, hε, hM, hγ⟩

/-- `|ρ_ε ∗ f − f| ≤ C ε^α` for `α`-Hölder `f`. -/
theorem abs_cv_moll_sub_le {ε C α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (hC0 : 0 ≤ C) {f : E → ℝ}
    (hfc : Continuous f) {B : ℝ} (hfB : ∀ y, |f y| ≤ B) (hfH : ∀ x y, |f x - f y| ≤ C * ‖x - y‖ ^ α)
    (x : E) : |cv (moll ε) f x - f x| ≤ C * ε ^ α := by
  have hρi : Integrable (moll (N := N) ε) := testFn_integrable (contDiff_moll ε) (hasCompactSupport_moll hε)
  have hρx := hρi.comp_sub_left x
  have i1 : Integrable (fun y => f y * moll ε (x - y)) :=
    SliceHyp.integrable_mul_sub hfc hfB hρi x
  have e1 : ∫ y, moll ε (x - y) = 1 := by
    rw [integral_sub_left_eq_self (fun z => moll ε z) volume x, integral_moll hε]
  have e : cv (moll ε) f x - f x = ∫ y, (f y - f x) * moll ε (x - y) := by
    have : ∫ y, (f y - f x) * moll ε (x - y) = ∫ y, (f y * moll ε (x - y) - f x * moll ε (x - y)) :=
      by congr 1; funext y; ring
    rw [this, integral_sub i1 (hρx.const_mul _), integral_const_mul, e1, mul_one, cv]
  rw [e]
  have hC : ∀ y, |(f y - f x) * moll ε (x - y)| ≤ C * ε ^ α * moll ε (x - y) := fun y => by
    rw [abs_mul, abs_of_nonneg (moll_nonneg hε _)]
    by_cases hz : moll ε (x - y) = 0
    · rw [hz]; simp
    refine mul_le_mul_of_nonneg_right ((hfH y x).trans ?_) (moll_nonneg hε _)
    have h1 : ‖y - x‖ ≤ ε := by rw [norm_sub_rev]; exact norm_le_of_moll_ne_zero hε hz
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 hα) hC0
  calc |∫ y, (f y - f x) * moll ε (x - y)| ≤ ∫ y, C * ε ^ α * moll ε (x - y) :=
        (abs_integral_le_integral_abs).trans (integral_mono (((hfc.sub continuous_const).mul
          ((contDiff_moll ε).continuous.comp (continuous_const.sub continuous_id))).abs.integrable_of_hasCompactSupport ?_) (hρx.const_mul _) hC)
    _ = C * ε ^ α := by rw [integral_const_mul, e1, mul_one]
  exact ((hasCompactSupport_reflect (hasCompactSupport_moll hε) x).mul_left).abs

/-- `r ↦ [g(r)]²_{Ḣ^{1/2}}` is measurable. -/
theorem measurable_halfEnergy_slice {g : ℝ × E → ℝ} (hgc : Continuous g) :
    Measurable (fun r => halfEnergy (fun x => g (r, x))) := by
  have hm : Measurable (fun q : (ℝ × E) × E => ENNReal.ofReal
      ((g (q.1.1, q.1.2) - g (q.1.1, q.2)) ^ 2 * ‖q.1.2 - q.2‖ ^ (-((N : ℝ) + 1)))) := by
    have := hgc.measurable; fun_prop
  exact hm.lintegral_prod_right'.lintegral_prod_right'

/-- **Fatou**: if `G_n → f` pointwise and `∫ G_n² ≤ A + b_n` with `b_n → 0`, then `∫ f² ≤ A`. -/
theorem lintegral_sq_le_of_tendsto {f : E → ℝ} {Gn : ℕ → E → ℝ} (hGc : ∀ n, Continuous (Gn n))
    (hlim : ∀ x, Tendsto (fun n => Gn n x) atTop (𝓝 (f x))) {A : ℝ≥0∞} {b : ℕ → ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 0))
    (hle : ∀ n, ∫⁻ x, ENNReal.ofReal (Gn n x ^ 2) ≤ A + b n) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ≤ A := by
  have hpt : ∀ x, ENNReal.ofReal (f x ^ 2) =
      liminf (fun n => ENNReal.ofReal (Gn n x ^ 2)) atTop := fun x =>
    (((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto _).comp (hlim x)).liminf_eq.symm
  have hA : Tendsto (fun n => A + b n) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).add hb
  calc ∫⁻ x, ENNReal.ofReal (f x ^ 2)
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (Gn n x ^ 2)) atTop := lintegral_congr hpt
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (Gn n x ^ 2)) atTop :=
        lintegral_liminf_le' fun n => (ENNReal.continuous_ofReal.comp
          ((hGc n).pow 2)).measurable.aemeasurable
    _ ≤ liminf (fun n => A + b n) atTop := liminf_le_liminf (Eventually.of_forall hle)
    _ = A := hA.liminf_eq

/-- Squares of uniformly `L²`-bounded slices are integrable on `(s₁, s₂] × ℝᴺ`. -/
theorem integrable_sq_prod {Φ : ℝ → E → ℝ} (hΦm : Measurable (Function.uncurry Φ)) {s₁ s₂ : ℝ}
    {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hΦ : ∀ r ∈ Ioc s₁ s₂, MemLp (Φ r) 2 volume ∧ eLpNorm (Φ r) 2 volume ≤ K) :
    Integrable (fun p : ℝ × E => Φ p.1 p.2 ^ 2) ((volume.restrict (Ioc s₁ s₂)).prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × E => Φ p.1 p.2 ^ 2)
      ((volume.restrict (Ioc s₁ s₂)).prod volume) :=
    (hΦm.pow_const 2).aestronglyMeasurable
  haveI : IsFiniteMeasure (volume.restrict (Ioc s₁ s₂)) := ⟨by simp⟩
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
    exact (memLp_two_iff_integrable_sq (hΦ r hr).1.1).1 (hΦ r hr).1
  · refine Integrable.mono' (integrable_const (K.toReal ^ 2)) hm.norm.integral_prod_right' ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs, abs_pow, sq_abs]
    rw [integral_sq_eq_eLpNorm (hΦ r hr).1]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hK (hΦ r hr).2) 2

/-- The flux with the reflected derivatives written out. -/
theorem flux_eq_reflect {ρ : E → ℝ} (hρ : Differentiable ℝ ρ) (g₀ : E → ℝ) (w₀ : E → E) (x : E) :
    flux ρ g₀ w₀ x = ∫ y, g₀ y * (-fderiv ℝ ρ (x - y) (w₀ y) - fracLap ρ (x - y)) := by
  unfold flux; simp_rw [fderiv_reflect hρ, fracLap_reflect]

/-- `‖ρ_ε‖₁ = 1`. -/
theorem eLpNorm_moll_one {ε : ℝ} (hε : 0 < ε) : eLpNorm (moll (N := N) ε) 1 volume = 1 := by
  rw [eLpNorm_one_eq_ofReal (testFn_integrable (contDiff_moll ε) (hasCompactSupport_moll hε))]
  simp_rw [abs_of_nonneg (moll_nonneg hε _)]
  rw [integral_moll hε, ENNReal.ofReal_one]

/-- `|B_ε| = ε^N |B_1|`. -/
theorem volume_closedBall_toReal {ε : ℝ} (hε : 0 < ε) :
    (volume (closedBall (0 : E) ε)).toReal = ε ^ N * (volume (closedBall (0 : E) 1)).toReal := by
  rw [Measure.addHaar_closedBall' volume (0 : E) hε.le, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The hypotheses on a window `[t₁, T)`: bounded continuous representatives `g`, `w` of `θ`,
`u`, spatially Hölder, uniformly in `L²`, with finite `∫ [g]²_{Ḣ^{1/2}}`. -/
structure WindowHyp (θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (g : ℝ × EuclideanSpace ℝ (Fin N) → ℝ)
    (w : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (t₁ T B M γ Cg αg : ℝ) (Kg Kw : ℝ≥0∞) : Prop where
  hN : 1 ≤ N
  hsol : ∀ T : ℝ, 0 < T → IsWeakSolution θ u (θ 0) T
  ht₁ : 0 < t₁
  hT : t₁ < T
  gc : Continuous g
  wc : Continuous w
  gB : ∀ p, |g p| ≤ B
  wB : ∀ p, ‖w p‖ ≤ B
  θg : ∀ t, t₁ ≤ t → t < T → θ t =ᵐ[volume] fun x => g (t, x)
  uw : ∀ t, t₁ ≤ t → t < T → u t =ᵐ[volume] fun x => w (t, x)
  gH : ∀ t x y, |g (t, x) - g (t, y)| ≤ Cg * ‖x - y‖ ^ αg
  Cg0 : 0 ≤ Cg
  αg0 : 0 < αg
  wH : ∀ t x y, ‖w (t, x) - w (t, y)‖ ≤ M * ‖x - y‖ ^ γ
  M0 : 0 ≤ M
  γ0 : 0 < γ
  gL2 : ∀ t ∈ Ioo t₁ T, MemLp (fun x => g (t, x)) 2 volume ∧
    eLpNorm (fun x => g (t, x)) 2 volume ≤ Kg
  wL2 : ∀ t ∈ Ioo t₁ T, ∀ j, MemLp (fun x => w (t, x) j) 2 volume ∧
    eLpNorm (fun x => w (t, x) j) 2 volume ≤ Kw
  Kg_ne : Kg ≠ ⊤
  Kw_ne : Kw ≠ ⊤
  HE : ∫⁻ t in Ioo t₁ T, halfEnergy (fun x => g (t, x)) ≠ ⊤

namespace WindowHyp

variable {θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {g : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
  {w : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {t₁ T B M γ Cg αg : ℝ}
  {Kg Kw : ℝ≥0∞} (W : WindowHyp θ u g w t₁ T B M γ Cg αg Kg Kw)

include W

theorem gB' : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖g p‖ ≤ B := fun p _ => by
  rw [Real.norm_eq_abs]; exact W.gB p

theorem wB' : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), ‖w p‖ ≤ B := fun p _ => W.wB p

theorem continuous_slice_g (t : ℝ) : Continuous (fun x => g (t, x)) :=
  W.gc.comp (continuous_const.prodMk continuous_id)

theorem continuous_slice_w (t : ℝ) : Continuous (fun x => w (t, x)) :=
  W.wc.comp (continuous_const.prodMk continuous_id)

/-- The slice hypotheses at a time `r ∈ (t₁, T)`. -/
theorem slice {ε S₀ S₁ : ℝ} (hε : 0 < ε)
    (hS : ∀ z : E, moll ε z ≤ S₀ / ε ^ N ∧ ‖fderiv ℝ (moll ε) z‖ ≤ S₁ / ε ^ (N + 1))
    {r : ℝ} (hr : r ∈ Ioo t₁ T) :
    SliceHyp (moll ε) (fun x => g (r, x)) (fun x => w (r, x)) B M γ ε (S₀ / ε ^ N)
      (S₁ / ε ^ (N + 1)) :=
  sliceHyp_moll hε hS (W.continuous_slice_g r) (fun _ => W.gB _) (W.gL2 r hr).1
    (W.continuous_slice_w r) (fun _ => W.wB _) (fun j => (W.wL2 r hr j).1)
    (fun x y => W.wH r x y)
    (fun _ hf hfc => divFree_window W.hN W.hsol W.ht₁ W.hT W.gc W.wc W.gB' W.wB' W.θg W.uw hf hfc
      hr.1 hr.2) W.M0 W.γ0.le

/-- **Time derivative of `G_ε`**: `∂_r G_ε(r, x) = F_ε(r, x)` on `(t₁, T)`. -/
theorem hasDerivAt_G {ε : ℝ} (hε : 0 < ε) (x : E) {r : ℝ} (hr : r ∈ Ioo t₁ T) :
    HasDerivAt (fun s => cv (moll ε) (fun y => g (s, y)) x)
      (flux (moll ε) (fun y => g (r, y)) (fun y => w (r, y)) x) r := by
  set f : E → ℝ := fun y => moll ε (x - y)
  have hf : ContDiff ℝ ∞ f := (contDiff_moll ε).comp (contDiff_const.sub contDiff_id)
  have hfc : HasCompactSupport f := hasCompactSupport_reflect (hasCompactSupport_moll hε) x
  set A : ℝ → ℝ := fun r =>
    ∫ y, g (max r t₁, y) * (fderiv ℝ f y (w (max r t₁, y)) - fracLap f y)
  have hAc : Continuous A := continuous_clamp_A W.hN W.gc W.wc W.gB' W.wB' hf hfc
  have hAr : A r = flux (moll ε) (fun y => g (r, y)) (fun y => w (r, y)) x := by
    simp only [A, max_eq_left hr.1.le, flux, f]
  rw [← hAr]
  have hprim := ((hAc.integral_hasStrictDerivAt t₁ r).hasDerivAt).const_add
    (cv (moll ε) (fun y => g (t₁, y)) x)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  have hid := weak_time_identity_window W.hN W.hsol W.ht₁ W.hT W.gc W.wc W.gB' W.wB' W.θg W.uw hf
    hfc le_rfl hs.1.le hs.2
  have hAA : ∫ r' in t₁..s, A r' =
      ∫ r' in t₁..s, ∫ y, g (r', y) * (fderiv ℝ f y (w (r', y)) - fracLap f y) :=
    intervalIntegral.integral_congr fun r' hr' => by
      rw [uIcc_of_le hs.1.le] at hr'; simp only [A, max_eq_left hr'.1]
  simp only [cv]
  rw [hAA, ← hid]
  simp only [f]; ring

/-- `r ↦ F_ε(r, x)` is continuous on `[t₁, ∞)`. -/
theorem continuousOn_flux {ε : ℝ} (hε : 0 < ε) (x : E) :
    ContinuousOn (fun r => flux (moll ε) (fun y => g (r, y)) (fun y => w (r, y)) x) (Ici t₁) := by
  set f : E → ℝ := fun y => moll ε (x - y)
  have hf : ContDiff ℝ ∞ f := (contDiff_moll ε).comp (contDiff_const.sub contDiff_id)
  have hfc : HasCompactSupport f := hasCompactSupport_reflect (hasCompactSupport_moll hε) x
  have hAc := continuous_clamp_A W.hN W.gc W.wc W.gB' W.wB' hf hfc
  refine hAc.continuousOn.congr fun r hr => ?_
  simp only [max_eq_left (mem_Ici.1 hr), flux, f]

/-- **Pointwise energy identity**: `G_ε(s₂, x)² − G_ε(s₁, x)² = ∫_{s₁}^{s₂} 2 G_ε F_ε`. -/
theorem sq_G_sub {ε : ℝ} (hε : 0 < ε) (x : E) {s₁ s₂ : ℝ} (h1 : t₁ < s₁) (h12 : s₁ ≤ s₂)
    (h2 : s₂ < T) :
    cv (moll ε) (fun y => g (s₂, y)) x ^ 2 - cv (moll ε) (fun y => g (s₁, y)) x ^ 2 =
      ∫ r in s₁..s₂, 2 * cv (moll ε) (fun y => g (r, y)) x *
        flux (moll ε) (fun y => g (r, y)) (fun y => w (r, y)) x := by
  have hmem : ∀ r ∈ uIcc s₁ s₂, r ∈ Ioo t₁ T := fun r hr => by
    rw [uIcc_of_le h12] at hr; exact ⟨h1.trans_le hr.1, hr.2.trans_lt h2⟩
  have hd : ∀ r ∈ uIcc s₁ s₂, HasDerivAt (fun s => cv (moll ε) (fun y => g (s, y)) x ^ 2)
      (2 * cv (moll ε) (fun y => g (r, y)) x *
        flux (moll ε) (fun y => g (r, y)) (fun y => w (r, y)) x) r := fun r hr => by
    have hG := W.hasDerivAt_G hε x (hmem r hr)
    exact ((hG.mul hG).congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_).symm
  refine ContinuousOn.intervalIntegrable fun r hr => ?_
  refine ContinuousWithinAt.mul (ContinuousWithinAt.mul continuousWithinAt_const
    (W.hasDerivAt_G hε x (hmem r hr)).continuousAt.continuousWithinAt) ?_
  exact ((W.continuousOn_flux hε x) r (mem_Ici.2 (hmem r hr).1.le)).mono fun r' hr' =>
    mem_Ici.2 (hmem r' hr').1.le

/-- `G_ε` is jointly measurable. -/
theorem measurable_G (ε : ℝ) :
    Measurable (Function.uncurry fun r x => cv (moll (N := N) ε) (fun y => g (r, y)) x) := by
  have hm : Measurable (fun q : (ℝ × E) × E => g (q.1.1, q.2) * moll ε (q.1.2 - q.2)) := by
    have := W.gc.measurable; have := (contDiff_moll (N := N) ε).continuous.measurable; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `F_ε` is jointly measurable. -/
theorem measurable_F (ε : ℝ) : Measurable (Function.uncurry fun r x =>
    flux (moll (N := N) ε) (fun y => g (r, y)) (fun y => w (r, y)) x) := by
  have hd : Differentiable ℝ (moll (N := N) ε) := (contDiff_moll ε).differentiable (by simp)
  have e : (Function.uncurry fun r x =>
      flux (moll (N := N) ε) (fun y => g (r, y)) (fun y => w (r, y)) x) = fun p : ℝ × E =>
      ∫ y, g (p.1, y) * (-fderiv ℝ (moll ε) (p.2 - y) (w (p.1, y)) - fracLap (moll ε) (p.2 - y)) := by
    funext p; exact flux_eq_reflect hd _ _ p.2
  rw [e]
  have h1 : Continuous (fun q : (ℝ × E) × E => fderiv ℝ (moll (N := N) ε) (q.1.2 - q.2)
      (w (q.1.1, q.2))) :=
    (((contDiff_moll ε).continuous_fderiv (by simp)).comp
      ((continuous_snd.comp continuous_fst).sub continuous_snd)).clm_apply
      (W.wc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have h2 : Measurable (fun q : (ℝ × E) × E => fracLap (moll (N := N) ε) (q.1.2 - q.2)) :=
    (measurable_fracLap (contDiff_moll ε)).comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hm : Measurable (fun q : (ℝ × E) × E => g (q.1.1, q.2) *
      (-fderiv ℝ (moll ε) (q.1.2 - q.2) (w (q.1.1, q.2)) - fracLap (moll ε) (q.1.2 - q.2))) :=
    (W.gc.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (h1.measurable.neg.sub h2)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- **The mollified energy inequality**:
`∫ G_ε(s₂)² ≤ ∫ G_ε(s₁)² + 2 c_ε ∫_{t₁}^T [g]²_{Ḣ^{1/2}}`, `c_ε = 2abMε^γ |B_ε| ε^{N+1}`. -/
theorem energy_ineq_moll {ε S₀ S₁ : ℝ} (hε : 0 < ε) (hS₀ : 0 ≤ S₀) (hS₁ : 0 ≤ S₁)
    (hS : ∀ z : E, moll ε z ≤ S₀ / ε ^ N ∧ ‖fderiv ℝ (moll ε) z‖ ≤ S₁ / ε ^ (N + 1))
    {s₁ s₂ : ℝ} (h1 : t₁ < s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ < T) :
    ∫ x, cv (moll ε) (fun y => g (s₂, y)) x ^ 2 ≤ (∫ x, cv (moll ε) (fun y => g (s₁, y)) x ^ 2) +
      2 * (2 * (S₀ / ε ^ N) * (S₁ / ε ^ (N + 1)) * M * ε ^ γ *
        ((volume (closedBall (0 : E) ε)).toReal * ε ^ (N + 1))) *
        (∫⁻ t in Ioo t₁ T, halfEnergy (fun x => g (t, x))).toReal := by
  set ρ := moll (N := N) ε
  set G : ℝ → E → ℝ := fun r x => cv ρ (fun y => g (r, y)) x
  set F : ℝ → E → ℝ := fun r x => flux ρ (fun y => g (r, y)) (fun y => w (r, y)) x
  set H : ℝ → ℝ≥0∞ := fun r => halfEnergy (fun x => g (r, x))
  set c := 2 * (S₀ / ε ^ N) * (S₁ / ε ^ (N + 1)) * M * ε ^ γ *
    ((volume (closedBall (0 : E) ε)).toReal * ε ^ (N + 1))
  have hc : 0 ≤ c := by have := W.M0; positivity
  set ν := volume.restrict (Ioc s₁ s₂)
  have hsub : ∀ r ∈ Ioc s₁ s₂, r ∈ Ioo t₁ T := fun r hr => ⟨h1.trans hr.1, hr.2.trans_lt h2⟩
  have hs1 : s₁ ∈ Ioo t₁ T := ⟨h1, h12.trans_lt h2⟩
  have hs2 : s₂ ∈ Ioo t₁ T := ⟨h1.trans_le h12, h2⟩
  have hρi : Integrable ρ := testFn_integrable (contDiff_moll ε) (hasCompactSupport_moll hε)
  -- `L²` bounds of the slices
  have hGL2 : ∀ r ∈ Ioo t₁ T, MemLp (G r) 2 volume ∧ eLpNorm (G r) 2 volume ≤ Kg := by
    intro r hr
    have := memLp_conv (W.gL2 r hr).1 hρi
    rw [eLpNorm_moll_one hε, mul_one] at this
    exact ⟨this.1, this.2.trans (W.gL2 r hr).2⟩
  set KF : ℝ≥0∞ := (∑ j, ENNReal.ofReal B * Kw * eLpNorm (fun z => fderiv ℝ ρ z (bv j)) 1 volume) +
    Kg * eLpNorm (fracLap ρ) 1 volume
  have hKF : KF ≠ ⊤ := by
    have hd : ∀ j, eLpNorm (fun z => fderiv ℝ ρ z (bv j)) 1 volume ≠ ⊤ := fun j =>
      (memLp_one_iff_integrable.2 ((W.slice hε hS hs1).integrable_dρ (bv j))).eLpNorm_ne_top
    have hΛ : eLpNorm (fracLap ρ) 1 volume ≠ ⊤ :=
      (memLp_one_iff_integrable.2 (integrable_fracLap W.hN (contDiff_moll ε)
        (hasCompactSupport_moll hε))).eLpNorm_ne_top
    refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => ?_, ENNReal.mul_ne_top W.Kg_ne hΛ⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top W.Kw_ne) (hd j)
  have hFL2 : ∀ r ∈ Ioo t₁ T, MemLp (F r) 2 volume ∧ eLpNorm (F r) 2 volume ≤ KF := by
    intro r hr
    obtain ⟨hm, hle⟩ := (W.slice hε hS hr).memLp_flux W.hN
    refine ⟨hm, hle.trans (add_le_add (Finset.sum_le_sum fun j _ => ?_)
      (mul_le_mul_of_nonneg_right (W.gL2 r hr).2 (zero_le)))⟩
    refine mul_le_mul_of_nonneg_right ?_ (zero_le)
    calc eLpNorm (fun y => g (r, y) * w (r, y) j) 2 volume
        ≤ eLpNorm (fun y => B * w (r, y) j) 2 volume := eLpNorm_mono fun y => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg
            ((abs_nonneg _).trans (W.gB (r, y)))]
          exact mul_le_mul_of_nonneg_right (W.gB _) (abs_nonneg _)
      _ = ENNReal.ofReal B * eLpNorm (fun y => w (r, y) j) 2 volume := by
          rw [show (fun y => B * w (r, y) j) = B • fun y => w (r, y) j from rfl,
            eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
            abs_of_nonneg ((abs_nonneg _).trans (W.gB (r, 0)))]
      _ ≤ ENNReal.ofReal B * Kw := mul_le_mul_of_nonneg_left (W.wL2 r hr j).2 (zero_le)
  -- integrability on `(s₁, s₂] × ℝᴺ`
  have hGm := W.measurable_G (N := N) ε
  have hFm := W.measurable_F (N := N) ε
  have iG2 := integrable_sq_prod hGm W.Kg_ne fun r hr => hGL2 r (hsub r hr)
  have iF2 := integrable_sq_prod hFm hKF fun r hr => hFL2 r (hsub r hr)
  have iΦ : Integrable (fun p : ℝ × E => 2 * G p.1 p.2 * F p.1 p.2) (ν.prod volume) := by
    refine (iG2.add iF2).mono' ((measurable_const.mul hGm).mul hFm).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|G p.1 p.2| - |F p.1 p.2|), sq_abs (G p.1 p.2), sq_abs (F p.1 p.2)]
  -- Fubini
  have hswap := integral_integral_swap (f := fun r x => 2 * G r x * F r x) iΦ
  have hx : ∀ x, ∫ r, 2 * G r x * F r x ∂ν = G s₂ x ^ 2 - G s₁ x ^ 2 := fun x => by
    rw [W.sq_G_sub hε x h1 h12 h2, intervalIntegral.integral_of_le h12]
  simp_rw [hx] at hswap
  have iGs : ∀ s ∈ Ioo t₁ T, Integrable (fun x => G s x ^ 2) := fun s hs =>
    (memLp_two_iff_integrable_sq (hGL2 s hs).1.1).1 (hGL2 s hs).1
  rw [integral_sub (iGs s₂ hs2) (iGs s₁ hs1)] at hswap
  -- the slice estimate, integrated in time
  have hHm : Measurable H := measurable_halfEnergy_slice W.gc
  have hHle : ∫⁻ r, H r ∂ν ≤ ∫⁻ t in Ioo t₁ T, H t := lintegral_mono_set fun r hr => hsub r hr
  have hHne : ∫⁻ r, H r ∂ν ≠ ⊤ := ne_top_of_le_ne_top W.HE hHle
  have hHae : ∀ᵐ r ∂ν, H r < ⊤ := ae_lt_top hHm hHne
  have hslice : ∀ᵐ r ∂ν, ∫ x, 2 * G r x * F r x ≤ 2 * c * (H r).toReal := by
    filter_upwards [hHae, ae_restrict_mem measurableSet_Ioc] with r hHr hr
    have := (W.slice hε hS (hsub r hr)).integral_mul_flux_le W.hN hHr.ne
    have e : c * (H r).toReal = 2 * (S₀ / ε ^ N) * (S₁ / ε ^ (N + 1)) * M * ε ^ γ *
        ((volume (closedBall (0 : E) ε)).toReal * ε ^ (N + 1) * (H r).toReal) := by
      simp only [c]; ring
    have key : ∫ x, G r x * F r x ≤ c * (H r).toReal := by rw [e]; exact this
    calc ∫ x, 2 * G r x * F r x = 2 * ∫ x, G r x * F r x := by
          rw [← integral_const_mul]; congr 1; funext x; ring
      _ ≤ 2 * (c * (H r).toReal) := mul_le_mul_of_nonneg_left key (by norm_num)
      _ = 2 * c * (H r).toReal := by ring
  have hint1 : Integrable (fun r => ∫ x, 2 * G r x * F r x) ν := iΦ.integral_prod_left
  have hint2 : Integrable (fun r => 2 * c * (H r).toReal) ν :=
    (integrable_toReal_of_lintegral_ne_top hHm.aemeasurable hHne).const_mul _
  have hmono := integral_mono_ae hint1 hint2 hslice
  have hI : ∫ r, 2 * c * (H r).toReal ∂ν ≤
      2 * c * (∫⁻ t in Ioo t₁ T, H t).toReal := by
    rw [integral_const_mul, integral_toReal hHm.aemeasurable hHae]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono W.HE hHle) (by positivity)
  rw [hswap] at hmono
  show ∫ x, G s₂ x ^ 2 ≤ (∫ x, G s₁ x ^ 2) + 2 * c * (∫⁻ t in Ioo t₁ T, H t).toReal
  linarith

/-- **The energy is nonincreasing on the window**: `‖g(s₂)‖₂ ≤ ‖g(s₁)‖₂` for
`t₁ < s₁ ≤ s₂ < T`. -/
theorem energy_mono {s₁ s₂ : ℝ} (h1 : t₁ < s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ < T) :
    ∫⁻ x, ENNReal.ofReal (g (s₂, x) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (g (s₁, x) ^ 2) := by
  obtain ⟨S₀, S₁, hS₀, hS₁, hS⟩ := exists_moll_bounds (N := N)
  have hs1 : s₁ ∈ Ioo t₁ T := ⟨h1, h12.trans_lt h2⟩
  have hs2 : s₂ ∈ Ioo t₁ T := ⟨h1.trans_le h12, h2⟩
  set V₁ := (volume (closedBall (0 : E) 1)).toReal
  set I := (∫⁻ t in Ioo t₁ T, halfEnergy (fun x => g (t, x))).toReal
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set κ := 2 * (2 * S₀ * S₁ * M * V₁) * I
  refine lintegral_sq_le_of_tendsto (Gn := fun n => cv (moll (ε n)) (fun y => g (s₂, y)))
    (fun n => (W.slice (hεpos n) (hS _ (hεpos n)) hs2).continuous_G) (fun x => ?_)
    (b := fun n => ENNReal.ofReal (κ * ε n ^ γ)) ?_ (fun n => ?_)
  · -- pointwise convergence of the mollifications
    have hb : Tendsto (fun n => Cg * ε n ^ αg) atTop (𝓝 0) := by
      have := (hε0.rpow_const (Or.inr W.αg0.le)).const_mul Cg
      rwa [Real.zero_rpow W.αg0.ne', mul_zero] at this
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) hb)
    rw [Real.norm_eq_abs]
    exact abs_cv_moll_sub_le (hεpos n) W.αg0.le W.Cg0 (W.continuous_slice_g s₂)
      (fun y => W.gB _) (fun x y => W.gH s₂ x y) x
  · have := ((hε0.rpow_const (Or.inr W.γ0.le)).const_mul κ)
    rw [Real.zero_rpow W.γ0.ne', mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  · -- the mollified energy inequality, with `‖G_ε(s₁)‖₂ ≤ ‖g(s₁)‖₂`
    have hε := hεpos n
    have hineq := W.energy_ineq_moll hε hS₀ hS₁ (hS _ hε) h1 h12 h2
    have hc : 2 * (2 * (S₀ / ε n ^ N) * (S₁ / ε n ^ (N + 1)) * M * ε n ^ γ *
        ((volume (closedBall (0 : E) (ε n))).toReal * ε n ^ (N + 1))) * I = κ * ε n ^ γ := by
      rw [volume_closedBall_toReal hε]
      simp only [κ, V₁]
      field_simp
    rw [hc] at hineq
    have hsl1 := W.slice hε (hS _ hε) hs1
    have hsl2 := W.slice hε (hS _ hε) hs2
    have iG2 := (memLp_two_iff_integrable_sq hsl2.memLp_G.1).1 hsl2.memLp_G
    have iG1 := (memLp_two_iff_integrable_sq hsl1.memLp_G.1).1 hsl1.memLp_G
    have hY := memLp_conv (W.gL2 s₁ hs1).1
      (testFn_integrable (contDiff_moll (N := N) (ε n)) (hasCompactSupport_moll hε))
    rw [eLpNorm_moll_one hε, mul_one] at hY
    calc ∫⁻ x, ENNReal.ofReal (cv (moll (ε n)) (fun y => g (s₂, y)) x ^ 2)
        = ENNReal.ofReal (∫ x, cv (moll (ε n)) (fun y => g (s₂, y)) x ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal iG2 (ae_of_all _ fun x => sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (∫ x, cv (moll (ε n)) (fun y => g (s₁, y)) x ^ 2) +
            ENNReal.ofReal (κ * ε n ^ γ) :=
          (ENNReal.ofReal_le_ofReal hineq).trans ENNReal.ofReal_add_le
      _ ≤ (∫⁻ x, ENNReal.ofReal (g (s₁, x) ^ 2)) + ENNReal.ofReal (κ * ε n ^ γ) := by
          gcongr ?_ + _
          rw [ofReal_integral_eq_lintegral_ofReal iG1 (ae_of_all _ fun x => sq_nonneg _),
            lintegral_sq_eq_eLpNorm, lintegral_sq_eq_eLpNorm (fun x => g (s₁, x))]
          exact pow_le_pow_left₀ (zero_le) hY.2 2

end WindowHyp

end CaffarelliVasseur2010
