import PDEResLib.EllipticRegularity.Foundations.Geometry.Cylinders
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration

/-!
# Hölder continuity from a measure-to-pointwise estimate

The common last step of De Giorgi–Nash–Moser and Krylov–Safonov theory, on any cylinder geometry
(`CylinderGeometry`: elliptic, parabolic or kinetic).

A **scale-invariant class** `S` assigns to each cylinder `Q_r(z)` a set `S z r` of functions (e.g.
"solutions in `Q_r(z)` of an equation with given structural constants"), closed under restriction to
smaller cylinders, rescaling `u ↦ u ∘ T_{z,r}` to the unit cylinder, monotone affine maps
`u ↦ a u + b` (`a ≥ 0`) and `u ↦ −u`.

The **measure-to-pointwise estimate** (De Giorgi's second lemma; the Krylov–Safonov growth lemma)
at unit scale: if `u ∈ S o 1`, `u ≤ 1` in `Q_1` and `u ≤ 0` on a fraction `μ₀` of `Q_1`, then
`u ≤ 1 − θ` in `Q_{1/2}`.

* `exists_holder` — the estimate gives **Hölder continuity**: for `u ∈ S o 1` with `|u| ≤ M` in
  `Q_1`, every `Q_r(z)` with `z ∈ Q_{1/2}` and `r ≤ 1/2` carries a constant `c` with
  `|u − c| ≤ C r^α M` there; `α, C` depend only on `μ₀` and `θ`.

This is the local version: the hypotheses and conclusions only see `u` on cylinders. Nonlocal
classes, where `u` outside the cylinder enters through a tail term, are treated separately.
-/

open MeasureTheory

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (G : CylinderGeometry X μ)

/-- A **scale-invariant class** of functions on the cylinders of `G`. -/
structure IsScaleInvariantClass (S : X → ℝ → Set (X → ℝ)) : Prop where
  /-- Membership passes to contained cylinders of positive radius. -/
  restrict : ∀ z r z' r', 0 < r' → G.cyl z' r' ⊆ G.cyl z r → S z r ⊆ S z' r'
  /-- Pulling back a member on a cylinder of positive radius gives a member on the unit cylinder.
  -/
  rescale : ∀ z r, 0 < r → ∀ u ∈ S z r, u ∘ G.map z r ∈ S G.origin 1
  /-- The class is closed under affine changes of the dependent variable with nonnegative slope.
  -/
  affine : ∀ z r, ∀ u ∈ S z r, ∀ a b : ℝ, 0 ≤ a → (fun y ↦ a * u y + b) ∈ S z r
  /-- The class is closed under pointwise negation. -/
  neg : ∀ z r, ∀ u ∈ S z r, (fun y ↦ -u y) ∈ S z r

/-- The **measure-to-pointwise estimate** at unit scale with constants `μ₀, θ`. -/
def MeasureToPointwise (S : X → ℝ → Set (X → ℝ)) (μ₀ θ : ℝ) : Prop :=
  ∀ u ∈ S G.origin 1, (∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), u y ≤ 1) →
    ENNReal.ofReal μ₀ * μ (G.cyl G.origin 1) ≤ μ {y | y ∈ G.cyl G.origin 1 ∧ u y ≤ 0} →
    ∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), u y ≤ 1 - θ

variable {G}

/-- **Change of variables for a.e. statements**: `P` holds a.e. on `Q_{rρ}(z)` iff `P ∘ T_{z,r}`
holds a.e. on `Q_ρ(o)`. -/
theorem ae_restrict_cyl_iff {z : X} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {P : X → Prop} :
    (∀ᵐ y ∂μ.restrict (G.cyl z (r * ρ)), P y) ↔
      ∀ᵐ y ∂μ.restrict (G.cyl G.origin ρ), P (G.map z r y) := by
  have hT := G.measurableEmbedding_map z r hr
  have hpre : G.map z r ⁻¹' G.cyl z (r * ρ) = G.cyl G.origin ρ := by
    rw [← G.map_cyl z r ρ hr hρ, hT.injective.preimage_image]
  have hc : ENNReal.ofReal (r ^ (-G.dim)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
  rw [← Measure.ae_ennreal_smul_measure_iff hc, ← Measure.restrict_smul, ← G.map_measure z r hr,
    hT.restrict_map, hpre, hT.ae_map_iff]

/-- A bound `|u| ≤ M` a.e. on `Q_1(o)` forces `M ≥ 0`, since `μ(Q_1(o)) > 0`. -/
theorem nonneg_of_ae_abs_le {u : X → ℝ} {M : ℝ}
    (hM : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M) : 0 ≤ M := by
  have : (ae (μ.restrict (G.cyl G.origin 1))).NeBot :=
    ae_neBot.mpr (Measure.restrict_eq_zero.not.mpr G.measure_cyl_pos.ne')
  obtain ⟨y, hy⟩ := hM.exists
  exact (abs_nonneg _).trans hy

omit [MeasurableSpace X] in
/-- **Half of the measure**: if `μ₀ ≤ 1/2`, then `w ≤ 0` or `−w ≤ 0` on the fraction `μ₀` of a given
set `Q`. -/
theorem le_measure_nonpos_or_le_measure_neg_nonpos {_ : MeasurableSpace X} (μ : Measure X)
    {μ₀ : ℝ} (hμ₀ : μ₀ ≤ 1 / 2) (Q : Set X) (w : X → ℝ) :
    ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ w y ≤ 0} ∨
      ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ -w y ≤ 0} := by
  by_contra! h
  have hcov : Q ⊆ {y | y ∈ Q ∧ w y ≤ 0} ∪ {y | y ∈ Q ∧ -w y ≤ 0} := fun y hy ↦
    (le_total (w y) 0).imp (⟨hy, ·⟩) fun h ↦ ⟨hy, neg_nonpos.2 h⟩
  have h2 : ENNReal.ofReal μ₀ ≤ 1 / 2 := ENNReal.ofReal_le_of_le_toReal (by simpa using hμ₀)
  refine lt_irrefl (μ Q) (((measure_mono hcov).trans (measure_union_le _ _)).trans_lt
    ((ENNReal.add_lt_add h.1 h.2).trans_le ?_))
  calc _ ≤ 1 / 2 * μ Q + 1 / 2 * μ Q := by gcongr
    _ = μ Q := by rw [← add_mul, ENNReal.add_halves, one_mul]

/-- **Half of the measure**: if `μ₀ ≤ 1/2`, either `w ≤ 0` or `−w ≤ 0` on the fraction `μ₀` of
`Q_1(o)`. -/
theorem le_measure_nonpos_or_le_measure_nonneg {μ₀ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2) (w : X → ℝ) :
    ENNReal.ofReal μ₀ * μ (G.cyl G.origin 1) ≤ μ {y | y ∈ G.cyl G.origin 1 ∧ w y ≤ 0} ∨
      ENNReal.ofReal μ₀ * μ (G.cyl G.origin 1) ≤ μ {y | y ∈ G.cyl G.origin 1 ∧ -w y ≤ 0} :=
  le_measure_nonpos_or_le_measure_neg_nonpos μ hμ₀' _ w

/-- **Unit-scale dichotomy**: if `|w| ≤ 1` on `Q_1(o)`, either `w ≤ 0` or `−w ≤ 0` on half of
`Q_1(o)`, so the measure-to-pointwise estimate gives `w ≤ 1 − θ` or `−w ≤ 1 − θ` on `Q_{1/2}(o)`. -/
theorem unit_dichotomy {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S) {μ₀ θ : ℝ}
    (hμ₀' : μ₀ ≤ 1 / 2) (hMP : MeasureToPointwise G S μ₀ θ) {w : X → ℝ}
    (hw : w ∈ S G.origin 1) (h1 : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), w y ≤ 1 ∧ -w y ≤ 1) :
    (∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), w y ≤ 1 - θ) ∨
      ∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), -w y ≤ 1 - θ := by
  rcases le_measure_nonpos_or_le_measure_nonneg (G := G) hμ₀' w with hA | hB
  · exact .inl (hMP w hw (h1.mono fun _ h ↦ h.1) hA)
  · exact .inr (hMP _ (hS.neg _ _ w hw) (h1.mono fun _ h ↦ h.2) hB)

omit [MeasurableSpace X] in
/-- **From the normalized function back to `u`.** Let `a ≤ u ≤ b` on `Q`, and let
`v = (2u − (a + b))/(b − a)`, so that `|v| ≤ 1` on `Q`. If `v ≤ 1 − θ` or `−v ≤ 1 − θ` on `Q' ⊆ Q`,
then `u ≤ b − θ/2 (b − a)` or `u ≥ a + θ/2 (b − a)` on `Q'`. -/
theorem ae_mem_subinterval_of_dichotomy {_ : MeasurableSpace X} {μ : Measure X} {Q Q' : Set X}
    (hQ : Q' ⊆ Q) {θ a b : ℝ} (hab : a < b) {u v : X → ℝ}
    (hv : ∀ y, v y * (b - a) = 2 * u y - (a + b)) (h : ∀ᵐ y ∂μ.restrict Q, a ≤ u y ∧ u y ≤ b)
    (hdich : (∀ᵐ y ∂μ.restrict Q, v y ≤ 1 ∧ -v y ≤ 1) →
      (∀ᵐ y ∂μ.restrict Q', v y ≤ 1 - θ) ∨ ∀ᵐ y ∂μ.restrict Q', -v y ≤ 1 - θ) :
    (∀ᵐ y ∂μ.restrict Q', a ≤ u y ∧ u y ≤ b - θ / 2 * (b - a)) ∨
      ∀ᵐ y ∂μ.restrict Q', a + θ / 2 * (b - a) ≤ u y ∧ u y ≤ b := by
  have hs : 0 < b - a := sub_pos.2 hab
  refine (hdich (h.mono fun y hy ↦ ?_)).imp (fun hw ↦ ?_) fun hw ↦ ?_
  · have := hv y
    constructor <;> nlinarith
  all_goals filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ h, hw] with y hy hwy
  exacts [⟨hy.1, by nlinarith [hv y]⟩, ⟨by nlinarith [hv y], hy.2⟩]

/-- **From the unit scale to a cylinder.** `ae_mem_subinterval_of_dichotomy` for `Q_{r/2}(z)` in
`Q_r(z)`, where the dichotomy is given in the coordinates of `Q_1(o)`. -/
theorem IsScaleInvariantClass.or_of_unit_dichotomy {S : X → ℝ → Set (X → ℝ)}
    (hS : IsScaleInvariantClass G S) {θ : ℝ} {z : X} {r : ℝ} (hr : 0 < r) {u : X → ℝ}
    (hu : u ∈ S z r) {a b : ℝ} (hab : a < b) (h : ∀ᵐ y ∂μ.restrict (G.cyl z r), a ≤ u y ∧ u y ≤ b)
    (hunit : ∀ w ∈ S G.origin 1, (∀ y, w y = 2 / (b - a) * u (G.map z r y) + -(a + b) / (b - a)) →
      (∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), w y ≤ 1 ∧ -w y ≤ 1) →
      (∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), w y ≤ 1 - θ) ∨
        ∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), -w y ≤ 1 - θ) :
    (∀ᵐ y ∂μ.restrict (G.cyl z (r / 2)), a ≤ u y ∧ u y ≤ b - θ / 2 * (b - a)) ∨
      ∀ᵐ y ∂μ.restrict (G.cyl z (r / 2)), a + θ / 2 * (b - a) ≤ u y ∧ u y ≤ b := by
  have hs : 0 < b - a := sub_pos.2 hab
  set v : X → ℝ := fun y ↦ 2 / (b - a) * u y + -(a + b) / (b - a)
  refine ae_mem_subinterval_of_dichotomy (v := v) (G.cyl_mono z (half_le_self hr.le)) hab
    (fun y ↦ by simp only [v]; field_simp; ring) h fun hv ↦ ?_
  rw [← mul_one r, ae_restrict_cyl_iff hr one_pos] at hv
  have hw := hunit _ (hS.rescale z r hr v (hS.affine z r u hu _ _ (by positivity)))
    (fun _ ↦ rfl) hv
  rwa [← mul_one_div, ae_restrict_cyl_iff hr one_half_pos, ae_restrict_cyl_iff hr one_half_pos]

/-- **One step of oscillation decay**: if `a ≤ u ≤ b` on `Q_r(z)`, then on `Q_{r/2}(z)` the
function `u` lies between `a' ≤ b'` with `b' − a' ≤ (1 − θ/2)(b − a)`. -/
theorem decay_step {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S) {μ₀ θ : ℝ}
    (hμ₀' : μ₀ ≤ 1 / 2) (hθ' : θ ≤ 1) (hMP : MeasureToPointwise G S μ₀ θ) {z : X} {r : ℝ}
    (hr : 0 < r) {u : X → ℝ} (hu : u ∈ S z r) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ y ∂μ.restrict (G.cyl z r), a ≤ u y ∧ u y ≤ b) :
    ∃ a' b', a' ≤ b' ∧ b' - a' ≤ (1 - θ / 2) * (b - a) ∧
      ∀ᵐ y ∂μ.restrict (G.cyl z (r / 2)), a' ≤ u y ∧ u y ≤ b' := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, a, le_rfl, by simp,
      ae_restrict_of_ae_restrict_of_subset (G.cyl_mono z (half_le_self hr.le)) h⟩
  rcases hS.or_of_unit_dichotomy hr hu hab h fun w hw _ h1 ↦ unit_dichotomy hS hμ₀' hMP hw h1
    with hw | hw
  exacts [⟨a, _, by nlinarith, by linarith, hw⟩, ⟨_, b, by nlinarith, by linarith, hw⟩]

/-- For `z ∈ Q_{1/2}(o)` the cylinders `Q_{2^{−(k+1)}}(z)` lie in `Q_1(o)`. -/
theorem cyl_half_pow_subset {z : X} (hz : z ∈ G.cyl G.origin (1 / 2)) (k : ℕ) :
    G.cyl z ((1 / 2) ^ (k + 1)) ⊆ G.cyl G.origin 1 :=
  G.cyl_subset z hz _ (by positivity) (by
    rw [pow_succ]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))

omit [MeasurableSpace X] in
/-- **Geometric oscillation decay gives Hölder continuity.** Let `Q r` be an increasing family of
sets. If `u` lies on `Q (τ^k R)` in an interval of length at most `A η^k`, for every `k`, then it
lies within `C (r/R)^α A` of a constant on `Q r`, `r ≤ R`, where `α = log_τ η` and `C = 1/η`. -/
theorem exists_ae_abs_sub_le_of_geometric {τ η : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hη0 : 0 < η)
    (hη1 : η < 1) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ {_ : MeasurableSpace X} {μ : Measure X} (u : X → ℝ)
      (Q : ℝ → Set X) (R A : ℝ), 0 < R → 0 ≤ A → Monotone Q →
      (∀ k : ℕ, ∃ a b, b - a ≤ A * η ^ k ∧
        ∀ᵐ y ∂μ.restrict (Q (τ ^ k * R)), a ≤ u y ∧ u y ≤ b) →
      ∀ r, 0 < r → r ≤ R → ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (Q r), |u y - c| ≤ C * (r / R) ^ α * A := by
  have hα : 0 < Real.logb τ η := Real.logb_pos_of_base_lt_one hτ0 hτ1 hη0 hη1
  refine ⟨Real.logb τ η, η⁻¹, hα, by positivity, fun {_ μ} u Q R A hR hA hQ h r hr hrR ↦ ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR) ((div_le_one hR).2 hrR)
    hτ0 hτ1
  obtain ⟨a, b, hba, h⟩ := h k
  -- `η^{k+1} = (τ^{k+1})^α ≤ (r/R)^α`
  have hηk : η ^ k ≤ η⁻¹ * (r / R) ^ Real.logb τ η := by
    rw [← div_eq_inv_mul, le_div_iff₀ hη0, ← pow_succ]
    nth_rw 1 [← Real.rpow_logb hτ0 hτ1.ne hη0]
    rw [Real.rpow_pow_comm hτ0.le]
    exact Real.rpow_le_rpow (by positivity) hk1.le hα.le
  refine ⟨(a + b) / 2, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hQ ((div_le_iff₀ hR).1 hk2)) h] with y hy
  have h1 := mul_le_mul_of_nonneg_right hηk hA
  have h2 : 0 ≤ A * η ^ k := by positivity
  exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- **Iterated decay**: for `z ∈ Q_{1/2}(o)` and `k ∈ ℕ`, `u` lies on `Q_{2^{−(k+1)}}(z)` in an
interval of length `≤ (1 − θ/2)^k · 2M`. -/
theorem decay_iterate {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S) {μ₀ θ : ℝ}
    (hμ₀' : μ₀ ≤ 1 / 2) (hθ' : θ ≤ 1) (hMP : MeasureToPointwise G S μ₀ θ) {u : X → ℝ}
    (hu : u ∈ S G.origin 1) {M : ℝ} (hM : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M)
    {z : X} (hz : z ∈ G.cyl G.origin (1 / 2)) (k : ℕ) :
    ∃ a b, a ≤ b ∧ b - a ≤ (1 - θ / 2) ^ k * (2 * M) ∧
      ∀ᵐ y ∂μ.restrict (G.cyl z ((1 / 2) ^ (k + 1))), a ≤ u y ∧ u y ≤ b := by
  induction k with
  | zero =>
    exact ⟨-M, M, by linarith [nonneg_of_ae_abs_le hM], by linarith,
      ae_restrict_of_ae_restrict_of_subset (cyl_half_pow_subset hz 0)
        (hM.mono fun y hy ↦ abs_le.mp hy)⟩
  | succ k ih =>
    obtain ⟨a, b, hab, hba, h⟩ := ih
    obtain ⟨a', b', hab', hba', h'⟩ := decay_step hS hμ₀' hθ' hMP (by positivity)
      (hS.restrict _ _ _ _ (by positivity) (cyl_half_pow_subset hz k) hu) hab h
    refine ⟨a', b', hab', ?_, by rwa [pow_succ _ (k + 1), ← div_eq_mul_one_div]⟩
    rw [pow_succ]
    nlinarith

variable (G) in
/-- **Hölder continuity from the measure-to-pointwise estimate.** -/
theorem exists_holder {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S) {μ₀ θ : ℝ}
    (hμ₀' : μ₀ ≤ 1 / 2) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hMP : MeasureToPointwise G S μ₀ θ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ u ∈ S G.origin 1, ∀ M : ℝ,
      (∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M) →
      ∀ z ∈ G.cyl G.origin (1 / 2), ∀ r, 0 < r → r ≤ 1 / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (G.cyl z r), |u y - c| ≤ C * r ^ α * M := by
  obtain ⟨α, C, hα, hC, h⟩ := exists_ae_abs_sub_le_of_geometric (X := X) (τ := 1 / 2)
    (η := 1 - θ / 2) (by norm_num) (by norm_num) (by linarith) (by linarith)
  refine ⟨α, C * 2 ^ α * 2, hα, by positivity, fun u hu M hM z hz r hr hr2 ↦ ?_⟩
  obtain ⟨c, hc⟩ := h u (G.cyl z) (1 / 2) (2 * M) one_half_pos
    (by linarith [nonneg_of_ae_abs_le hM]) (G.cyl_mono z) (fun k ↦ by
      obtain ⟨a, b, -, hba, h⟩ := decay_iterate hS hμ₀' hθ' hMP hu hM hz k
      exact ⟨a, b, by rwa [mul_comm], h⟩) r hr hr2
  refine ⟨c, hc.mono fun y hy ↦ hy.trans_eq ?_⟩
  rw [div_div_eq_mul_div, div_one, Real.mul_rpow hr.le zero_le_two]
  ring

end EllipticRegularity
