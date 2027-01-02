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
  obtain ⟨M, hM0, hM⟩ := exists_norm_sub_rpow_le_weight (d := d) hs x₀ hr
  refine (hu.integrable.abs.const_mul M).integrableOn.mono'
    ((continuous_abs.comp_aestronglyMeasurable hu.aestronglyMeasurable).restrict.mul
      (by fun_prop : Measurable fun y : E ↦
        ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_of_pos (weight_pos _ y), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hM y hy) (abs_nonneg _)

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
  have hx' := mem_ball_iff_norm.1 hx
  have hy' : r ≤ ‖y - x₀‖ := not_lt.1 fun h ↦ hy (mem_ball_iff_norm.2 h)
  have t1 := norm_sub_norm_le (y - x₀) (x - x₀)
  have t2 := norm_sub_le (x - x₀) (y - x₀)
  rw [sub_sub_sub_cancel_right] at t1 t2
  rw [norm_sub_rev y x] at t1
  have hxy : 0 < ‖x - y‖ := by linarith
  have k1 : (3 / 2 : ℝ) ^ (-q) * ‖y - x₀‖ ^ (-q) ≤ ‖x - y‖ ^ (-q) := by
    rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos hxy (by linarith) (by linarith)
  have k2 := norm_sub_rpow_neg_le hq.le (half_lt_self hr) hx'.le hy'
  rw [sub_half, div_div_cancel₀ hr.ne'] at k2
  have hP : 0 < ‖x - y‖ ^ (-q) := by positivity
  have hLam : 0 < Lam := pos_of_mul_pos_left ((mul_pos hlam hP).trans_le (h1.trans h2)) hP.le
  have m1 := (mul_le_mul_of_nonneg_left k1 hlam.le).trans h1
  have m2 := h2.trans (mul_le_mul_of_nonneg_left k2 hLam.le)
  calc farDensity s lam Lam x₀ u y
      = max (u y) 0 * (lam * ((3 / 2) ^ (-q) * ‖y - x₀‖ ^ (-q))) -
        max (-u y) 0 * (Lam * (2 ^ q * ‖y - x₀‖ ^ (-q))) := by
        simp only [farDensity]
        ring
    _ ≤ max (u y) 0 * k - max (-u y) 0 * k := by gcongr
    _ = u y * k := by rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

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
  hu.mono (hu.aestronglyMeasurable.indicator hD) fun y ↦ norm_indicator_le_norm_self u y

/-- **The form of a restriction to a ball**: for `φ` supported in `B_{r/2}(x₀)`, the form of `u`
and the form of the restriction of `u` to `B_r(x₀)` differ by the integral of
`φ(x) u(y) K(x, y)` over `y ∉ B_r(x₀)`. -/
theorem nonlocalForm_eq_indicator_ball_sub {K : E → E → ℝ} {u φ : E → ℝ} {x₀ : E} {r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hK : IsNonlocalKernel s lam Lam A K)
    (hu : HasLocalEnergy s (ball x₀ (r / 2)) u) (hφ : IsNonlocalTest s (ball x₀ (r / 2)) φ) :
    Integrable (fun z : E × E ↦ φ z.1 * ((ball x₀ r)ᶜ.indicator u z.2 * K z.1 z.2))
        (volume.prod volume) ∧
      nonlocalForm K u φ = nonlocalForm K ((ball x₀ r).indicator u) φ -
        ∫ z : E × E, φ z.1 * ((ball x₀ r)ᶜ.indicator u z.2 * K z.1 z.2) ∂(volume.prod volume) := by
  set D := ball x₀ r
  have hsub : ball x₀ (r / 2) ⊆ D := ball_subset_ball (by linarith)
  set v : E → ℝ := Dᶜ.indicator u
  have h0 (x : E) : φ x = 0 ∨ v x = 0 := or_iff_not_imp_left.2 fun hx ↦
    indicator_of_notMem (not_not.2 (hsub (hφ.subset (subset_tsupport φ hx)))) _
  set F : E × E → ℝ := fun z ↦ φ z.1 * (v z.2 * K z.1 z.2) with hF
  have hsplit (z : E × E) : nonlocalIntegrand K u φ z =
      nonlocalIntegrand K (D.indicator u) φ z - (F z + F z.swap) := by
    have e (x : E) : u x = D.indicator u x + v x := (congrFun (indicator_self_add_compl D u) x).symm
    have h1 (x : E) : v x * φ x = 0 := mul_eq_zero.2 (h0 x).symm
    simp only [nonlocalIntegrand, hF, Prod.fst_swap, Prod.snd_swap]
    rw [e z.1, e z.2]
    linear_combination K z.1 z.2 * h1 z.1 + K z.2 z.1 * h1 z.2
  have hi2 := integrable_nonlocalIntegrand hs hK (hu.congr_on (hu.weighted.indicator
    measurableSet_ball) fun x hx ↦ (indicator_of_mem (hsub hx) _).symm) isOpen_ball hφ
  have hFs : Integrable (fun z ↦ F z + F z.swap) (volume.prod volume) :=
    (hi2.sub (integrable_nonlocalIntegrand hs hK hu isOpen_ball hφ)).congr
      (.of_forall fun z ↦ by simp only [Pi.sub_apply, hsplit z]; ring)
  have hFi : Integrable F (volume.prod volume) := by
    refine hFs.mono (hφ.memLp.aestronglyMeasurable.comp_fst.mul
      (((hu.weighted.aestronglyMeasurable.indicator measurableSet_ball.compl).comp_snd).mul
        hK.measurable.aestronglyMeasurable)) (.of_forall fun z ↦ ?_)
    rcases h0 z.1 with hz | hz
    · simp only [F, hz, zero_mul, norm_zero, norm_nonneg]
    · simp [F, hz]
  refine ⟨hFi, ?_⟩
  simp only [nonlocalForm, hsplit]
  rw [integral_sub hi2 hFs, integral_add_swap hFi]
  ring

/-- **Cutting off outside a ball**: for `φ ≥ 0` supported in `B_{r/2}(x₀)`, the form of the
restriction of `u` to `B_r(x₀)` exceeds the form of `u` by at least the gain times `∫ φ`. -/
theorem nonlocalForm_add_farGain_le {K : E → E → ℝ} {u φ : E → ℝ} {x₀ : E} {r : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hK : IsNonlocalKernel s lam Lam A K) (hu : HasLocalEnergy s (ball x₀ (r / 2)) u)
    (hφ : IsNonlocalTest s (ball x₀ (r / 2)) φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    nonlocalForm K u φ + farGain s lam Lam x₀ r u * ∫ x, φ x ≤
      nonlocalForm K ((ball x₀ r).indicator u) φ := by
  obtain ⟨hFi, hform⟩ := nonlocalForm_eq_indicator_ball_sub hs hr hK hu hφ
  have hdi := (integrableOn_farDensity hs lam Lam hu.weighted x₀ hr).integrable_indicator
    measurableSet_ball.compl
  have hlow : (∫ x, φ x) * farGain s lam Lam x₀ r u ≤ ∫ z : E × E,
      φ z.1 * ((ball x₀ r)ᶜ.indicator u z.2 * K z.1 z.2) ∂(volume.prod volume) := by
    rw [farGain, ← integral_indicator measurableSet_ball.compl, ← integral_prod_mul]
    refine integral_mono_ae (hφ.integrable.mul_prod hdi) hFi ?_
    filter_upwards [hK.lower, hK.upper] with z h1 h2
    by_cases hz : z.1 ∈ ball x₀ (r / 2)
    · refine mul_le_mul_of_nonneg_left ?_ (hφ0 _)
      by_cases hz2 : z.2 ∈ ball x₀ r
      · rw [indicator_of_notMem (not_not.2 hz2), indicator_of_notMem (not_not.2 hz2), zero_mul]
      · rw [indicator_of_mem (mem_compl hz2), indicator_of_mem (mem_compl hz2)]
        exact farDensity_le_mul hs hr hK.lam_pos u hz hz2 h1 h2
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφ.subset h)]
  rw [hform, mul_comm]
  linarith

end EllipticRegularity
