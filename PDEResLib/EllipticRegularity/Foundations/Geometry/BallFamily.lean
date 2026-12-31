import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Ball families and Hölder continuity without dilations

A `BallFamily` on a measure space `(X, μ)` is a family of balls `B(x, r)`, monotone in `r`, of
positive finite measure, **doubling** (`μ(B(x, 2r)) ≤ C_D μ(B(x, r))`) and **engulfing**
(`B(z, r) ⊆ B(x, R)` for `z ∈ B(x, R/2)`, `r ≤ R/2`). No dilations are assumed, so this covers
weighted measures (`A₂` weights, `|y|^a`), Carnot groups and doubling metric measure spaces, as well
as `ℝᵈ`.

A **ball class** `S x r` (functions "in the class on `B(x, r)`") is closed under restriction to
smaller balls, `u ↦ a u + b` (`a ≥ 0`) and `u ↦ −u`. The **measure-to-pointwise estimate**
(De Giorgi's second lemma) is required at *every* ball with uniform constants, in the three-radius
form: `u ≤ 1` on `B(z, r)` and `u ≤ 0` on a fraction `μ₀` of `B(z, r/2)` give `u ≤ 1 − θ` on
`B(z, r/4)`.

* `exists_holder_ballFamily` — this gives **Hölder continuity**: `|u − c| ≤ C (r/R)^α M` on every
  `B(z, r)`, `z ∈ B(x, R/2)`, `r ≤ R/2`, for `u` in the class on `B(x, R)` with `|u| ≤ M` there.
* `exists_holder_region_source` — the same for classes with a **source term** of size `K r^β` on
  balls of radius `r` (`IsBallClassSource`): `|u − c| ≤ C (r/R)^α (M + K R^β)`. Only balls with
  small source term need the measure-to-pointwise estimate.

This is the dilation-free counterpart of `exists_holder` (`Foundations/Mechanisms/Holder.lean`).
-/

open MeasureTheory

noncomputable section

namespace EllipticRegularity

/-- A **ball family**: monotone, doubling, engulfing balls of positive finite measure. -/
structure BallFamily (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  /-- The ball `B(x, r)`. -/
  ball : X → ℝ → Set X
  /-- Each ball is measurable. -/
  measurableSet_ball : ∀ x r, MeasurableSet (ball x r)
  /-- Balls with the same center are nested as the radius increases. -/
  ball_mono : ∀ x, Monotone (ball x)
  /-- Every ball of positive radius has positive measure. -/
  measure_ball_pos : ∀ x r, 0 < r → 0 < μ (ball x r)
  /-- Every ball has finite measure. -/
  measure_ball_lt_top : ∀ x r, μ (ball x r) < ⊤
  /-- The doubling constant `C_D`. -/
  doublingConst : ℝ
  /-- Doubling a positive radius increases the measure by at most the factor `doublingConst`. -/
  measure_ball_two_mul_le : ∀ x r, 0 < r →
    μ (ball x (2 * r)) ≤ ENNReal.ofReal doublingConst * μ (ball x r)
  /-- A ball of radius at most `R / 2` centered in the half-ball lies in the ball of radius `R`.
  -/
  ball_subset_ball : ∀ x z R r, z ∈ ball x (R / 2) → r ≤ R / 2 → ball z r ⊆ ball x R

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (B : BallFamily X μ)

/-- A **ball class**: closed under restriction, monotone affine maps and negation. -/
structure IsBallClass (S : X → ℝ → Set (X → ℝ)) : Prop where
  /-- Membership passes to every contained ball of positive radius. -/
  restrict : ∀ z r z' r', 0 < r' → B.ball z' r' ⊆ B.ball z r → S z r ⊆ S z' r'
  /-- The class is closed under affine changes of the dependent variable with nonnegative slope.
  -/
  affine : ∀ z r, ∀ u ∈ S z r, ∀ a b : ℝ, 0 ≤ a → (fun y ↦ a * u y + b) ∈ S z r
  /-- The class is closed under pointwise negation. -/
  neg : ∀ z r, ∀ u ∈ S z r, (fun y ↦ -u y) ∈ S z r

/-- The **measure-to-pointwise estimate** at every ball, with constants `μ₀, θ`. -/
def MeasureToPointwiseBall (S : X → ℝ → Set (X → ℝ)) (μ₀ θ : ℝ) : Prop :=
  ∀ z r, 0 < r → ∀ u ∈ S z r, (∀ᵐ y ∂μ.restrict (B.ball z r), u y ≤ 1) →
    ENNReal.ofReal μ₀ * μ (B.ball z (r / 2)) ≤ μ {y | y ∈ B.ball z (r / 2) ∧ u y ≤ 0} →
    ∀ᵐ y ∂μ.restrict (B.ball z (r / 4)), u y ≤ 1 - θ

/-- The **measure-to-pointwise estimate with an information region** `I z r ⊆ B(z, r)`: `u ≤ 1` on
`B(z, r)` and `u ≤ 0` on a fraction `μ₀` of `I z r` give `u ≤ 1 − θ` on `B(z, r/4)`. Elliptic:
`I z r = B(z, r/2)`; parabolic: a cylinder in the past of `B(z, r/4)` (the time lag is necessary).
-/
def MeasureToPointwiseRegion (I : X → ℝ → Set X) (S : X → ℝ → Set (X → ℝ)) (μ₀ θ : ℝ) : Prop :=
  ∀ z r, 0 < r → ∀ u ∈ S z r, (∀ᵐ y ∂μ.restrict (B.ball z r), u y ≤ 1) →
    ENNReal.ofReal μ₀ * μ (I z r) ≤ μ {y | y ∈ I z r ∧ u y ≤ 0} →
    ∀ᵐ y ∂μ.restrict (B.ball z (r / 4)), u y ≤ 1 - θ

/-- A bound `|u| ≤ M` a.e. on a ball of positive radius forces `M ≥ 0`. -/
theorem nonneg_of_ae_abs_le_ball {x : X} {R : ℝ} (hR : 0 < R) {u : X → ℝ} {M : ℝ}
    (hM : ∀ᵐ y ∂μ.restrict (B.ball x R), |u y| ≤ M) : 0 ≤ M := by
  have : (ae (μ.restrict (B.ball x R))).NeBot :=
    ae_neBot.mpr (Measure.restrict_eq_zero.not.mpr (B.measure_ball_pos x R hR).ne')
  obtain ⟨y, hy⟩ := hM.exists
  exact (abs_nonneg _).trans hy

/-- **Dichotomy on the information region**: if `|w| ≤ 1` on `B(z, r)`, then `w ≤ 0` or `−w ≤ 0`
on half of `I z r` (outer-measure subadditivity and `μ₀ ≤ 1/2`), so the measure-to-pointwise
estimate gives `w ≤ 1 − θ` or `−w ≤ 1 − θ` on `B(z, r/4)`. -/
theorem region_dichotomy {S : X → ℝ → Set (X → ℝ)}
    (hS : ∀ z r, ∀ u ∈ S z r, (fun y ↦ -u y) ∈ S z r) {I : X → ℝ → Set X}
    {μ₀ θ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2) (hMP : MeasureToPointwiseRegion B I S μ₀ θ) {z : X} {r : ℝ}
    (hr : 0 < r) {w : X → ℝ} (hw : w ∈ S z r)
    (h1 : ∀ᵐ y ∂μ.restrict (B.ball z r), w y ≤ 1 ∧ -w y ≤ 1) :
    (∀ᵐ y ∂μ.restrict (B.ball z (r / 4)), w y ≤ 1 - θ) ∨
      ∀ᵐ y ∂μ.restrict (B.ball z (r / 4)), -w y ≤ 1 - θ := by
  set Q := I z r
  by_cases hA : ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ w y ≤ 0}
  · exact .inl (hMP z r hr w hw (h1.mono fun _ h ↦ h.1) hA)
  by_cases hB : ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ -w y ≤ 0}
  · exact .inr (hMP z r hr _ (hS _ _ w hw) (h1.mono fun _ h ↦ h.2) hB)
  exfalso
  have hcov : μ Q ≤ μ {y | y ∈ Q ∧ w y ≤ 0} + μ {y | y ∈ Q ∧ -w y ≤ 0} :=
    (measure_mono fun y hy ↦ by
      rcases le_total (w y) 0 with h | h
      exacts [.inl ⟨hy, h⟩, .inr ⟨hy, by linarith⟩]).trans (measure_union_le _ _)
  have h2 : ENNReal.ofReal μ₀ + ENNReal.ofReal μ₀ ≤ 1 := by
    calc ENNReal.ofReal μ₀ + ENNReal.ofReal μ₀ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal hμ₀') (ENNReal.ofReal_le_ofReal hμ₀')
      _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have := hcov.trans_lt (ENNReal.add_lt_add (not_le.mp hA) (not_le.mp hB))
  rw [← add_mul] at this
  exact (this.trans_le (mul_le_of_le_one_left' h2)).false

/-- **One step of oscillation decay**: if `a ≤ u ≤ b` on `B(z, r)` and the normalized function
`(2u − (a + b))/(b − a)` is in the class, then on `B(z, r/4)` the function `u` lies between
`a' ≤ b'` with `b' − a' ≤ (1 − θ/2)(b − a)`. -/
theorem decay_step_region {S : X → ℝ → Set (X → ℝ)}
    (hS : ∀ z r, ∀ u ∈ S z r, (fun y ↦ -u y) ∈ S z r) {I : X → ℝ → Set X}
    {μ₀ θ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2) (hθ' : θ ≤ 1) (hMP : MeasureToPointwiseRegion B I S μ₀ θ)
    {z : X} {r : ℝ} (hr : 0 < r) {u : X → ℝ} {a b : ℝ} (hab : a < b)
    (hv : (fun y ↦ 2 / (b - a) * u y + -(a + b) / (b - a)) ∈ S z r)
    (h : ∀ᵐ y ∂μ.restrict (B.ball z r), a ≤ u y ∧ u y ≤ b) :
    ∃ a' b', a' ≤ b' ∧ b' - a' ≤ (1 - θ / 2) * (b - a) ∧
      ∀ᵐ y ∂μ.restrict (B.ball z (r / 4)), a' ≤ u y ∧ u y ≤ b' := by
  have h' := ae_restrict_of_ae_restrict_of_subset (B.ball_mono z (by linarith : r / 4 ≤ r)) h
  have hs : 0 < b - a := sub_pos.mpr hab
  -- the normalized function `v` satisfies `|v| ≤ 1` on `B(z, r)`
  set v : X → ℝ := fun y ↦ 2 / (b - a) * u y + -(a + b) / (b - a)
  have hvs : ∀ y, v y * (b - a) = 2 * u y - (a + b) := fun y ↦ by
    simp only [v]; field_simp; ring
  have hv1 : ∀ᵐ y ∂μ.restrict (B.ball z r), v y ≤ 1 ∧ -v y ≤ 1 := by
    filter_upwards [h] with y hy
    have := hvs y
    constructor <;> nlinarith
  rcases region_dichotomy B hS hμ₀' hMP hr hv hv1 with hw | hw
  · refine ⟨a, b - θ / 2 * (b - a), by nlinarith, by linarith, ?_⟩
    filter_upwards [h', hw] with y hy hwy
    have := hvs y
    exact ⟨hy.1, by nlinarith⟩
  · refine ⟨a + θ / 2 * (b - a), b, by nlinarith, by linarith, ?_⟩
    filter_upwards [h', hw] with y hy hwy
    have := hvs y
    exact ⟨by nlinarith, hy.2⟩

/-! ### Classes with a source term -/

/-- A **ball class with a source term**: classes `S K z r` depending on the size `K ≥ 0` of a source
term, closed under restriction, under `u ↦ a u + b` with `a ≥ 0` (which multiplies `K` by `a`) and
under `u ↦ −u`. -/
structure IsBallClassSource (S : ℝ → X → ℝ → Set (X → ℝ)) : Prop where
  /-- Restriction to smaller balls. -/
  restrict : ∀ K z r z' r', 0 < r' → B.ball z' r' ⊆ B.ball z r → S K z r ⊆ S K z' r'
  /-- Affine maps with nonnegative slope. -/
  affine : ∀ K z r, 0 ≤ K → ∀ u ∈ S K z r, ∀ a b : ℝ, 0 ≤ a →
    (fun y ↦ a * u y + b) ∈ S (a * K) z r
  /-- Change of sign. -/
  neg : ∀ K z r, ∀ u ∈ S K z r, (fun y ↦ -u y) ∈ S K z r

/-- The functions of a class with a source term on the balls `B(z, r)` where the source term is
small: `K r^β ≤ h₀`. -/
def smallSourceClass (S : ℝ → X → ℝ → Set (X → ℝ)) (β h₀ : ℝ) (z : X) (r : ℝ) : Set (X → ℝ) :=
  {u | ∃ K, 0 ≤ K ∧ K * r ^ β ≤ h₀ ∧ u ∈ S K z r}

/-- **Iterated decay**: for `z ∈ B(x, R/2)` and `k ∈ ℕ`, `u` lies on `B(z, (R/2)/4ᵏ)` in an interval
of length `≤ λᵏ (2M + 2/(h₀ λ) K R^β)`, for `λ < 1` with `λ ≥ 1 − θ/2` and `λ ≥ 4^{−β}`. At each
step either the source term is small and the interval shrinks, or its length is already bounded by
the source term. -/
theorem decay_iterate_region {S : ℝ → X → ℝ → Set (X → ℝ)} (hS : IsBallClassSource B S)
    {I : X → ℝ → Set X} {μ₀ θ β h₀ lam : ℝ} (hμ₀' : μ₀ ≤ 1 / 2) (hθ' : θ ≤ 1) (hβ : 0 ≤ β)
    (hh₀ : 0 < h₀) (hlam : 0 < lam) (hlamθ : 1 - θ / 2 ≤ lam) (hlamβ : (1 / 4 : ℝ) ^ β ≤ lam)
    (hMP : MeasureToPointwiseRegion B I (smallSourceClass S β h₀) μ₀ θ) {K : ℝ} (hK : 0 ≤ K)
    {x : X} {R : ℝ} (hR : 0 < R) {u : X → ℝ} (hu : u ∈ S K x R) {M : ℝ}
    (hM : ∀ᵐ y ∂μ.restrict (B.ball x R), |u y| ≤ M) {z : X} (hz : z ∈ B.ball x (R / 2)) (k : ℕ) :
    ∃ a b, a ≤ b ∧ b - a ≤ lam ^ k * (2 * M + 2 / (h₀ * lam) * (K * R ^ β)) ∧
      ∀ᵐ y ∂μ.restrict (B.ball z (R / 2 / 4 ^ k)), a ≤ u y ∧ u y ≤ b := by
  have hzR : B.ball z (R / 2) ⊆ B.ball x R := B.ball_subset_ball x z R (R / 2) hz le_rfl
  have hsub : ∀ k : ℕ, B.ball z (R / 2 / 4 ^ k) ⊆ B.ball x R := fun k ↦
    (B.ball_mono z (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))).trans hzR
  have hM0 := nonneg_of_ae_abs_le_ball B hR hM
  have hKR : 0 ≤ K * R ^ β := by positivity
  set W := 2 * M + 2 / (h₀ * lam) * (K * R ^ β)
  have hW : 0 ≤ W := by positivity
  induction k with
  | zero =>
    refine ⟨-M, M, by linarith, ?_, ?_⟩
    · rw [pow_zero, one_mul]
      have : 0 ≤ 2 / (h₀ * lam) * (K * R ^ β) := by positivity
      linarith
    · exact ae_restrict_of_ae_restrict_of_subset (hsub 0) (hM.mono fun y hy ↦ abs_le.mp hy)
  | succ k ih =>
    obtain ⟨a, b, hab, hba, h⟩ := ih
    set r := R / 2 / 4 ^ k with hr_def
    have hr : 0 < r := by positivity
    rw [pow_succ (4 : ℝ), ← div_div, ← hr_def]
    by_cases hc : a < b ∧ 2 / (b - a) * K * r ^ β ≤ h₀
    · have hs : 0 < b - a := sub_pos.2 hc.1
      obtain ⟨a', b', hab', hba', h'⟩ := decay_step_region B
        (S := smallSourceClass S β h₀)
        (fun z r u hu ↦ hu.imp fun K h ↦ ⟨h.1, h.2.1, hS.neg K z r u h.2.2⟩) hμ₀' hθ' hMP hr hc.1
        ⟨2 / (b - a) * K, by positivity, hc.2,
          hS.affine K z r hK u (hS.restrict _ _ _ _ _ hr (hsub k) hu) _ _ (by positivity)⟩ h
      refine ⟨a', b', hab', hba'.trans ?_, h'⟩
      calc (1 - θ / 2) * (b - a) ≤ lam * (lam ^ k * W) :=
            mul_le_mul hlamθ hba hs.le hlam.le
        _ = lam ^ (k + 1) * W := by ring
    · refine ⟨a, b, hab, ?_, ae_restrict_of_ae_restrict_of_subset
        (B.ball_mono z (by linarith : r / 4 ≤ r)) h⟩
      -- the length is bounded by the source term
      have h1 : b - a ≤ 2 / h₀ * (K * r ^ β) := by
        rcases hab.eq_or_lt with rfl | hab
        · rw [sub_self]
          positivity
        · have hs : 0 < b - a := sub_pos.2 hab
          have h2 : h₀ < 2 / (b - a) * K * r ^ β := lt_of_not_ge fun h ↦ hc ⟨hab, h⟩
          rw [div_mul_eq_mul_div, le_div_iff₀ hh₀]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hs] at h2
          linarith
      have h2 : r ^ β ≤ R ^ β * lam ^ k := by
        calc r ^ β ≤ (R * (1 / 4) ^ k) ^ β := by
              refine Real.rpow_le_rpow hr.le ?_ hβ
              rw [hr_def, one_div_pow, mul_one_div]
              gcongr
              linarith
          _ = R ^ β * ((1 / 4 : ℝ) ^ β) ^ k := by
              rw [Real.mul_rpow hR.le (by positivity), Real.rpow_pow_comm (by norm_num)]
          _ ≤ R ^ β * lam ^ k := by gcongr
      calc b - a ≤ 2 / h₀ * (K * (R ^ β * lam ^ k)) := h1.trans (by gcongr)
        _ = lam ^ (k + 1) * (2 / (h₀ * lam) * (K * R ^ β)) := by
            rw [pow_succ]
            field_simp
        _ ≤ lam ^ (k + 1) * W := by
            gcongr
            linarith

/-- **Hölder continuity with a source term** from the measure-to-pointwise estimate with an
information region, assumed only where the source term is small (`K r^β ≤ h₀`). -/
theorem exists_holder_region_source {S : ℝ → X → ℝ → Set (X → ℝ)} (hS : IsBallClassSource B S)
    {I : X → ℝ → Set X} {μ₀ θ β h₀ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hβ : 0 < β) (hh₀ : 0 < h₀)
    (hMP : MeasureToPointwiseRegion B I (smallSourceClass S β h₀) μ₀ θ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ K, 0 ≤ K → ∀ x R, 0 < R → ∀ u ∈ S K x R, ∀ M : ℝ,
      (∀ᵐ y ∂μ.restrict (B.ball x R), |u y| ≤ M) →
      ∀ z ∈ B.ball x (R / 2), ∀ r, 0 < r → r ≤ R / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (B.ball z r), |u y - c| ≤ C * (r / R) ^ α * (M + K * R ^ β) := by
  set η := max (1 - θ / 2) ((1 / 4 : ℝ) ^ β) with hη
  have hη0 : 0 < η := lt_max_of_lt_left (by linarith)
  have hη1 : η < 1 := max_lt (by linarith) (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  have hα : 0 < Real.logb (1 / 4) η :=
    Real.logb_pos_of_base_lt_one (by norm_num) (by norm_num) hη0 hη1
  refine ⟨Real.logb (1 / 4) η, 8 ^ Real.logb (1 / 4) η * (1 + 2 / (h₀ * η)), hα, by positivity, ?_⟩
  intro K hK x R hR u hu M hM z hz r hr hr2
  set α := Real.logb (1 / 4) η
  have hM0 := nonneg_of_ae_abs_le_ball B hR hM
  -- choose `k` with `4ᵏ ≤ R/(2r) < 4^{k+1}`
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := R / (2 * r)) (y := (4 : ℝ))
    (by rw [le_div_iff₀ (by positivity)]; linarith) (by norm_num)
  rw [le_div_iff₀ (by positivity)] at hk1
  rw [div_lt_iff₀ (by positivity)] at hk2
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  have hrk : r ≤ R / 2 / 4 ^ k := by
    rw [le_div_iff₀ h4k]; linarith
  have hkr : (1 / 4 : ℝ) ^ k ≤ 8 * (r / R) := by
    rw [one_div_pow, div_le_iff₀ h4k, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hR]
    rw [pow_succ] at hk2
    linarith
  obtain ⟨a, b, -, hba, h⟩ := decay_iterate_region B hS hμ₀' hθ' hβ.le hh₀ hη0 (le_max_left _ _)
    (le_max_right _ _) hMP hK hR hu hM hz k
  -- `ηᵏ = (4^{−k})^α ≤ (8 r/R)^α`
  have hηk : η ^ k ≤ 8 ^ α * (r / R) ^ α := by
    rw [← Real.rpow_logb (b := 1 / 4) (by norm_num) (by norm_num) hη0,
      Real.rpow_pow_comm (by norm_num), ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hkr hα.le
  refine ⟨(a + b) / 2, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (B.ball_mono z hrk) h] with y hy
  have hKR : 0 ≤ K * R ^ β := by positivity
  have hq : 0 ≤ 2 / (h₀ * η) := by positivity
  have hrα : 0 ≤ 8 ^ α * (r / R) ^ α := by positivity
  have : (b - a) / 2 ≤ 8 ^ α * (1 + 2 / (h₀ * η)) * (r / R) ^ α * (M + K * R ^ β) := by
    have h1 : b - a ≤ 8 ^ α * (r / R) ^ α * (2 * M + 2 / (h₀ * η) * (K * R ^ β)) :=
      hba.trans (mul_le_mul_of_nonneg_right hηk (by positivity))
    have h2 : 2 * M + 2 / (h₀ * η) * (K * R ^ β) ≤
        2 * ((1 + 2 / (h₀ * η)) * (M + K * R ^ β)) := by
      nlinarith [mul_nonneg hq hM0, mul_nonneg hq hKR]
    nlinarith [mul_le_mul_of_nonneg_left h2 hrα]
  exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- **Hölder continuity from the measure-to-pointwise estimate with an information region.** No
condition on the region is needed: the dichotomy only uses subadditivity and `μ₀ ≤ 1/2`. -/
theorem exists_holder_region {S : X → ℝ → Set (X → ℝ)} (hS : IsBallClass B S)
    {I : X → ℝ → Set X} {μ₀ θ : ℝ}
    (hμ₀' : μ₀ ≤ 1 / 2) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hMP : MeasureToPointwiseRegion B I S μ₀ θ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ x R, 0 < R → ∀ u ∈ S x R, ∀ M : ℝ,
      (∀ᵐ y ∂μ.restrict (B.ball x R), |u y| ≤ M) →
      ∀ z ∈ B.ball x (R / 2), ∀ r, 0 < r → r ≤ R / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (B.ball z r), |u y - c| ≤ C * (r / R) ^ α * M := by
  -- a class without source term is a class with source term that does not depend on `K`
  obtain ⟨α, C, hα, hC, h⟩ := exists_holder_region_source B (S := fun _ ↦ S) (I := I) (β := 1)
    (h₀ := 1) ⟨fun _ ↦ hS.restrict, fun _ z r _ ↦ hS.affine z r, fun _ ↦ hS.neg⟩ hμ₀' hθ hθ'
    one_pos one_pos fun z r hr u ⟨_, _, _, hu⟩ ↦ hMP z r hr u hu
  refine ⟨α, C, hα, hC, fun x R hR u hu M hM z hz r hr hr2 ↦ ?_⟩
  simpa using h 0 le_rfl x R hR u hu M hM z hz r hr hr2

/-- **Hölder continuity from the measure-to-pointwise estimate**, without dilations. -/
theorem exists_holder_ballFamily {S : X → ℝ → Set (X → ℝ)} (hS : IsBallClass B S) {μ₀ θ : ℝ}
    (hμ₀' : μ₀ ≤ 1 / 2) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hMP : MeasureToPointwiseBall B S μ₀ θ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ x R, 0 < R → ∀ u ∈ S x R, ∀ M : ℝ,
      (∀ᵐ y ∂μ.restrict (B.ball x R), |u y| ≤ M) →
      ∀ z ∈ B.ball x (R / 2), ∀ r, 0 < r → r ≤ R / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (B.ball z r), |u y - c| ≤ C * (r / R) ^ α * M :=
  exists_holder_region B hS (I := fun z r ↦ B.ball z (r / 2)) hμ₀' hθ hθ' hMP

end EllipticRegularity
