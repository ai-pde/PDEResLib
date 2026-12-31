import PDEResLib.EllipticRegularity.Nonlocal.Equation.WeakSolutions

/-!
# Long-range terms in the nonlocal form

Let `u₁` be the restriction of `u` to the ball `B_r(x₀)`, extended by zero. For test functions
`φ ≥ 0` supported in `B_{r/2}(x₀)` the values of `u` outside `B_r(x₀)` enter the form only through
`−∬ φ(x) u(y) K(x, y) dy dx`, and the kernel is comparable to `|y − x₀|^{−d−2s}` there. This gives

  `E_K(u, φ) + G ∫ φ ≤ E_K(u₁, φ)`,
  `G = ∫_{ℝᵈ ∖ B_r(x₀)} (c₁ u₊ − C₁ u₋)(y) |y − x₀|^{−d−2s} dy`

(`nonlocalForm_add_farGain_le`), where `c₁` and `C₁` depend only on the dimension, `s` and the
constants of the kernel. So `u₁` is a supersolution with a constant right-hand side in the smaller
ball if `u` is a supersolution. No bound for the antisymmetric part of the kernel is needed here.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The density `(c₁ u₊ − C₁ u₋)(y) |y − x₀|^{−d−2s}` with `c₁ = λ (3/2)^{−d−2s}` and
`C₁ = Λ 2^{d+2s}`, a lower bound of `u(y) K(x, y)` for `x` close to `x₀` and `y` far away. -/
def farDensity (s lam Lam : ℝ) (x₀ : E) (u : E → ℝ) (y : E) : ℝ :=
  (lam * (3 / 2) ^ (-((d : ℝ) + 2 * s)) * max (u y) 0 -
    Lam * 2 ^ ((d : ℝ) + 2 * s) * max (-u y) 0) * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))

/-- **The gain from the values outside `B_r(x₀)`**: the integral of the density over the complement
of the ball. -/
def farGain (s lam Lam : ℝ) (x₀ : E) (r : ℝ) (u : E → ℝ) : ℝ :=
  ∫ y in (ball x₀ r)ᶜ, farDensity s lam Lam x₀ u y

/-- **The far mass** `∫_{ℝᵈ ∖ B_r(x₀)} u₊(y) |y − x₀|^{−d−2s} dy`. -/
def farMass (s : ℝ) (x₀ : E) (r : ℝ) (u : E → ℝ) : ℝ :=
  ∫ y in (ball x₀ r)ᶜ, max (u y) 0 * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))

/-- The far mass is nonnegative. -/
theorem farMass_nonneg (s : ℝ) (x₀ : E) (r : ℝ) (u : E → ℝ) : 0 ≤ farMass s x₀ r u :=
  integral_nonneg fun _ ↦ by positivity

/-- `|u(y)| |y − x₀|^{−d−2s}` is integrable away from `x₀`. -/
theorem IntegrableWeighted.integrableOn_compl_ball_mul_rpow (hs : 0 < s) {u : E → ℝ}
    (hu : IntegrableWeighted (2 * s) u) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ |u y| * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))) (ball x₀ r)ᶜ := by
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight (d := d) hs (isCompact_singleton (x := x₀)) hr
  refine Integrable.mono' ((hu.integrable.abs.const_mul M).integrableOn)
    ((continuous_abs.comp_aestronglyMeasurable hu.aestronglyMeasurable).restrict.mul
      (by fun_prop : Measurable fun y : E ↦
        ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  have hy' : r ≤ ‖x₀ - y‖ := by simpa [dist_eq_norm, norm_sub_rev] using hy
  have h1 := hM x₀ rfl y hy'
  rw [norm_sub_rev] at h1
  rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)))]
  calc |u y| * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))
      ≤ |u y| * (M * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))) := by gcongr
    _ = _ := by ring

/-- `u₊(y) |y − x₀|^{−d−2s}` is integrable away from `x₀`. -/
theorem IntegrableWeighted.integrableOn_farMass (hs : 0 < s) {u : E → ℝ}
    (hu : IntegrableWeighted (2 * s) u) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ max (u y) 0 * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))) (ball x₀ r)ᶜ := by
  refine (hu.integrableOn_compl_ball_mul_rpow hs x₀ hr).mono'
    ((hu.aestronglyMeasurable.sup aestronglyMeasurable_const).restrict.mul
      (by fun_prop : Measurable fun y : E ↦
        ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- The density in terms of the far masses of `u` and `−u`. -/
theorem farDensity_eq (s lam Lam : ℝ) (x₀ : E) (u : E → ℝ) (y : E) : farDensity s lam Lam x₀ u y =
    lam * (3 / 2) ^ (-((d : ℝ) + 2 * s)) * (max (u y) 0 * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))) -
      Lam * 2 ^ ((d : ℝ) + 2 * s) * (max (-u y) 0 * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))) := by
  unfold farDensity
  ring

/-- The density is integrable away from `x₀`. -/
theorem integrableOn_farDensity (hs : 0 < s) (lam Lam : ℝ) {u : E → ℝ}
    (hu : IntegrableWeighted (2 * s) u) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (farDensity s lam Lam x₀ u) (ball x₀ r)ᶜ := by
  simp only [funext (farDensity_eq s lam Lam x₀ u)]
  exact ((hu.integrableOn_farMass hs x₀ hr).const_mul _).sub
    ((hu.neg.integrableOn_farMass hs x₀ hr).const_mul _)

/-- The gain is a combination of the far masses of `u` and `−u`. -/
theorem farGain_eq (hs : 0 < s) (lam Lam : ℝ) {u : E → ℝ} (hu : IntegrableWeighted (2 * s) u)
    (x₀ : E) {r : ℝ} (hr : 0 < r) : farGain s lam Lam x₀ r u =
      lam * (3 / 2) ^ (-((d : ℝ) + 2 * s)) * farMass s x₀ r u -
        Lam * 2 ^ ((d : ℝ) + 2 * s) * farMass s x₀ r fun y ↦ -u y := by
  simp only [farGain, farDensity_eq, farMass]
  rw [integral_sub ((hu.integrableOn_farMass hs x₀ hr).const_mul _)
    ((hu.neg.integrableOn_farMass hs x₀ hr).const_mul _), integral_const_mul, integral_const_mul]

/-- The density is a lower bound of `u(y) K(x, y)` for `x ∈ B_{r/2}(x₀)` and `y ∉ B_r(x₀)`. -/
theorem farDensity_le_mul {x₀ x y : E} {r k : ℝ} (hs : 0 < s) (hr : 0 < r) (hlam : 0 < lam)
    (u : E → ℝ) (hx : x ∈ ball x₀ (r / 2)) (hy : y ∉ ball x₀ r)
    (h1 : lam * ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤ k)
    (h2 : k ≤ Lam * ‖x - y‖ ^ (-((d : ℝ) + 2 * s))) : farDensity s lam Lam x₀ u y ≤ u y * k := by
  set q : ℝ := (d : ℝ) + 2 * s
  have hq : 0 < q := by positivity
  have hx' : ‖x - x₀‖ < r / 2 := by rwa [← dist_eq_norm]
  have hy' : r ≤ ‖y - x₀‖ := by rw [← dist_eq_norm]; exact not_lt.1 hy
  have hD : 0 < ‖y - x₀‖ := hr.trans_le hy'
  have t1 : ‖x - y‖ ≤ 3 / 2 * ‖y - x₀‖ := by
    have := norm_sub_le (x - x₀) (y - x₀)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have t2 : 1 / 2 * ‖y - x₀‖ ≤ ‖x - y‖ := by
    have := norm_sub_norm_le (y - x₀) (x - x₀)
    rw [sub_sub_sub_cancel_right, norm_sub_rev y x] at this
    linarith
  have hxy : 0 < ‖x - y‖ := by linarith
  have k1 : (3 / 2 : ℝ) ^ (-q) * ‖y - x₀‖ ^ (-q) ≤ ‖x - y‖ ^ (-q) := by
    rw [← Real.mul_rpow (by norm_num) hD.le]
    exact Real.rpow_le_rpow_of_nonpos hxy t1 (by linarith)
  have k2 : ‖x - y‖ ^ (-q) ≤ 2 ^ q * ‖y - x₀‖ ^ (-q) := by
    have e : (2 : ℝ) ^ q = (1 / 2) ^ (-q) := by
      rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
    rw [e, ← Real.mul_rpow (by norm_num) hD.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) t2 (by linarith)
  have hP : 0 < ‖x - y‖ ^ (-q) := by positivity
  have hLam : 0 < Lam := by
    have : 0 < Lam * ‖x - y‖ ^ (-q) := (mul_pos hlam hP).trans_le (h1.trans h2)
    exact pos_of_mul_pos_left this hP.le
  have m1 : lam * (3 / 2) ^ (-q) * ‖y - x₀‖ ^ (-q) ≤ k :=
    le_trans (by rw [mul_assoc]; gcongr) h1
  have m2 : k ≤ Lam * 2 ^ q * ‖y - x₀‖ ^ (-q) :=
    h2.trans (by rw [mul_assoc]; gcongr)
  have hu : u y = max (u y) 0 - max (-u y) 0 := by
    rcases le_total (u y) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have n1 := mul_le_mul_of_nonneg_left m1 (le_max_right (u y) 0)
  have n2 := mul_le_mul_of_nonneg_left m2 (le_max_right (-u y) 0)
  calc farDensity s lam Lam x₀ u y
      = max (u y) 0 * (lam * (3 / 2) ^ (-q) * ‖y - x₀‖ ^ (-q)) -
        max (-u y) 0 * (Lam * 2 ^ q * ‖y - x₀‖ ^ (-q)) := by
        simp only [farDensity]
        ring
    _ ≤ max (u y) 0 * k - max (-u y) 0 * k := sub_le_sub n1 n2
    _ = u y * k := by rw [← sub_mul, ← hu]

/-- Local energy functions in `Ω` can be changed outside `Ω`. -/
theorem HasLocalEnergy.congr_on {Ω : Set E} {u v : E → ℝ} (hu : HasLocalEnergy s Ω u)
    (hv : IntegrableWeighted (2 * s) v) (h : ∀ x ∈ Ω, u x = v x) : HasLocalEnergy s Ω v where
  weighted := hv
  memLp C hC hC' := (hu.memLp C hC hC').ae_eq
    ((ae_restrict_mem hC'.measurableSet).mono fun x hx ↦ h x (hC hx))
  energy C hC hC' := by
    rw [← fracDiffENorm_congr_ae ((ae_restrict_mem hC'.measurableSet).mono fun x hx ↦ h x (hC hx))]
    exact hu.energy C hC hC'

/-- Weighted integrability of restrictions. -/
theorem IntegrableWeighted.indicator {σ : ℝ} {u : E → ℝ} (hu : IntegrableWeighted σ u) {D : Set E}
    (hD : MeasurableSet D) : IntegrableWeighted σ (D.indicator u) :=
  hu.mono (hu.aestronglyMeasurable.indicator hD) fun y ↦ by
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, abs_zero]
      exact abs_nonneg _

/-- The integral of the symmetrization of a function of two variables. -/
theorem integral_add_swap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : X × X → ℝ} (hF : Integrable F (μ.prod μ)) :
    ∫ z, (F z + F z.swap) ∂(μ.prod μ) = 2 * ∫ z, F z ∂(μ.prod μ) := by
  have h1 : ∫ z, F z.swap ∂(μ.prod μ) = ∫ z, F z ∂(μ.prod μ) := integral_prod_swap F
  have h2 : Integrable (fun z ↦ F z.swap) (μ.prod μ) := hF.swap
  rw [integral_add hF h2, h1, two_mul]

/-- **Cutting off outside a ball**: for `φ ≥ 0` supported in `B_{r/2}(x₀)`, the form of the
restriction of `u` to `B_r(x₀)` exceeds the form of `u` by at least the gain times `∫ φ`. -/
theorem nonlocalForm_add_farGain_le {K : E → E → ℝ} {u φ : E → ℝ} {x₀ : E} {r : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hK : IsNonlocalKernel s lam Lam A K) (hu : HasLocalEnergy s (ball x₀ (r / 2)) u)
    (hφ : IsNonlocalTest s (ball x₀ (r / 2)) φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    nonlocalForm K u φ + farGain s lam Lam x₀ r u * ∫ x, φ x ≤
      nonlocalForm K ((ball x₀ r).indicator u) φ := by
  set D := ball x₀ r with hD
  have hsub : ball x₀ (r / 2) ⊆ D := ball_subset_ball (by linarith)
  have hφz : ∀ x ∉ ball x₀ (r / 2), φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ.subset h)
  set v : E → ℝ := Dᶜ.indicator u with hv
  have hv0 : ∀ x ∈ ball x₀ (r / 2), v x = 0 := fun x hx ↦
    indicator_of_notMem (not_not.2 (hsub hx)) _
  have hu₁ : HasLocalEnergy s (ball x₀ (r / 2)) (D.indicator u) :=
    hu.congr_on (hu.weighted.indicator measurableSet_ball) fun x hx ↦
      (indicator_of_mem (hsub hx) _).symm
  -- the integrand of the difference
  set F : E × E → ℝ := fun z ↦ φ z.1 * (v z.2 * K z.1 z.2) with hF
  have hsplit : ∀ z, nonlocalIntegrand K u φ z =
      nonlocalIntegrand K (D.indicator u) φ z - (F z + F z.swap) := fun z ↦ by
    have e : ∀ x, u x = D.indicator u x + v x := fun x ↦
      (congrFun (indicator_self_add_compl D u) x).symm
    have h0 : ∀ x, v x * φ x = 0 := fun x ↦ by
      by_cases hx : x ∈ ball x₀ (r / 2)
      · rw [hv0 x hx, zero_mul]
      · rw [hφz x hx, mul_zero]
    simp only [nonlocalIntegrand, hF, Prod.fst_swap, Prod.snd_swap]
    rw [e z.1, e z.2]
    linear_combination K z.1 z.2 * h0 z.1 + K z.2 z.1 * h0 z.2
  have hi1 := integrable_nonlocalIntegrand hs hK hu isOpen_ball hφ
  have hi2 := integrable_nonlocalIntegrand hs hK hu₁ isOpen_ball hφ
  have hFs : Integrable (fun z ↦ F z + F z.swap) (volume.prod volume) :=
    (hi2.sub hi1).congr (.of_forall fun z ↦ by simp only [Pi.sub_apply, hsplit z]; ring)
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    hφ.memLp.aestronglyMeasurable.comp_fst.mul
      (((hu.weighted.aestronglyMeasurable.indicator measurableSet_ball.compl).comp_snd).mul
        hK.measurable.aestronglyMeasurable)
  have hFi : Integrable F (volume.prod volume) := by
    refine hFs.mono hFm (.of_forall fun z ↦ ?_)
    by_cases hz : z.1 ∈ ball x₀ (r / 2)
    · have : F z.swap = 0 := by simp only [hF, Prod.fst_swap, Prod.snd_swap, hv0 _ hz]; ring
      rw [this, add_zero]
    · have : F z = 0 := by simp only [hF, hφz _ hz]; ring
      rw [this, norm_zero]
      exact norm_nonneg _
  have hform : nonlocalForm K u φ = nonlocalForm K (D.indicator u) φ -
      ∫ z, F z ∂(volume.prod volume) := by
    simp only [nonlocalForm, hsplit]
    rw [integral_sub hi2 hFs, integral_add_swap hFi]
    ring
  -- the lower bound of the integrand
  have hdi := (integrableOn_farDensity hs lam Lam hu.weighted x₀ hr).integrable_indicator
    measurableSet_ball.compl
  have hlow : (∫ x, φ x) * farGain s lam Lam x₀ r u ≤ ∫ z, F z ∂(volume.prod volume) := by
    rw [farGain, ← integral_indicator measurableSet_ball.compl, ← integral_prod_mul]
    refine integral_mono_ae (hφ.integrable.mul_prod hdi) hFi ?_
    filter_upwards [hK.lower, hK.upper] with z h1 h2
    by_cases hz : z.1 ∈ ball x₀ (r / 2)
    · refine mul_le_mul_of_nonneg_left ?_ (hφ0 _)
      by_cases hz2 : z.2 ∈ D
      · rw [indicator_of_notMem (not_not.2 hz2), hv, indicator_of_notMem (not_not.2 hz2), zero_mul]
      · rw [indicator_of_mem (mem_compl hz2), hv, indicator_of_mem (mem_compl hz2)]
        exact farDensity_le_mul hs hr hK.lam_pos u hz hz2 h1 h2
    · simp only [hF, hφz _ hz, zero_mul, le_refl]
  rw [hform, mul_comm]
  linarith

end EllipticRegularity
