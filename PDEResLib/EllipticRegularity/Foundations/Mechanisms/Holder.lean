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

/-- **Half of the measure**: if `μ₀ ≤ 1/2`, either `w ≤ 0` or `−w ≤ 0` on the fraction `μ₀` of
`Q_1(o)`. -/
theorem le_measure_nonpos_or_le_measure_nonneg {μ₀ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2) (w : X → ℝ) :
    ENNReal.ofReal μ₀ * μ (G.cyl G.origin 1) ≤ μ {y | y ∈ G.cyl G.origin 1 ∧ w y ≤ 0} ∨
      ENNReal.ofReal μ₀ * μ (G.cyl G.origin 1) ≤ μ {y | y ∈ G.cyl G.origin 1 ∧ -w y ≤ 0} := by
  by_contra! h
  obtain ⟨hA, hB⟩ := h
  set Q := G.cyl G.origin 1
  have hcov : μ Q ≤ μ {y | y ∈ Q ∧ w y ≤ 0} + μ {y | y ∈ Q ∧ -w y ≤ 0} :=
    (measure_mono fun y hy ↦ by
      rcases le_total (w y) 0 with h | h
      exacts [.inl ⟨hy, h⟩, .inr ⟨hy, by linarith⟩]).trans (measure_union_le _ _)
  have h2 : ENNReal.ofReal μ₀ + ENNReal.ofReal μ₀ ≤ 1 := by
    calc ENNReal.ofReal μ₀ + ENNReal.ofReal μ₀ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal hμ₀') (ENNReal.ofReal_le_ofReal hμ₀')
      _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have := hcov.trans_lt (ENNReal.add_lt_add hA hB)
  rw [← add_mul] at this
  exact (this.trans_le (mul_le_of_le_one_left' h2)).false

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

/-- **One step of oscillation decay**: if `a ≤ u ≤ b` on `Q_r(z)`, then on `Q_{r/2}(z)` the
function `u` lies between `a' ≤ b'` with `b' − a' ≤ (1 − θ/2)(b − a)`. -/
theorem decay_step {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S) {μ₀ θ : ℝ}
    (hμ₀' : μ₀ ≤ 1 / 2) (hθ' : θ ≤ 1) (hMP : MeasureToPointwise G S μ₀ θ) {z : X} {r : ℝ}
    (hr : 0 < r) {u : X → ℝ} (hu : u ∈ S z r) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ y ∂μ.restrict (G.cyl z r), a ≤ u y ∧ u y ≤ b) :
    ∃ a' b', a' ≤ b' ∧ b' - a' ≤ (1 - θ / 2) * (b - a) ∧
      ∀ᵐ y ∂μ.restrict (G.cyl z (r / 2)), a' ≤ u y ∧ u y ≤ b' := by
  have hsub : G.cyl z (r / 2) ⊆ G.cyl z r := G.cyl_mono z (by linarith)
  have h' := ae_restrict_of_ae_restrict_of_subset hsub h
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, a, le_rfl, by simp, h'⟩
  have hs : 0 < b - a := sub_pos.mpr hab
  -- normalize: `v = (2u − (a + b))/(b − a)`, so `|v| ≤ 1` on `Q_r(z)`
  set v : X → ℝ := fun y ↦ 2 / (b - a) * u y + -(a + b) / (b - a)
  have hv : v ∈ S z r := hS.affine z r u hu _ _ (by positivity)
  have hvs : ∀ y, v y * (b - a) = 2 * u y - (a + b) := fun y ↦ by
    simp only [v]; field_simp; ring
  have hv1 : ∀ᵐ y ∂μ.restrict (G.cyl z (r * 1)), v y ≤ 1 ∧ -v y ≤ 1 := by
    rw [mul_one]
    filter_upwards [h] with y hy
    have := hvs y
    constructor <;> nlinarith
  rw [ae_restrict_cyl_iff hr one_pos] at hv1
  have hhalf : r * (1 / 2) = r / 2 := by ring
  rcases unit_dichotomy hS hμ₀' hMP (hS.rescale z r hr v hv) hv1 with hw | hw
  · replace hw := (ae_restrict_cyl_iff (P := fun y ↦ v y ≤ 1 - θ) hr one_half_pos).mpr hw
    rw [hhalf] at hw
    refine ⟨a, b - θ / 2 * (b - a), by nlinarith, by linarith, ?_⟩
    filter_upwards [h', hw] with y hy hwy
    have := hvs y
    exact ⟨hy.1, by nlinarith⟩
  · replace hw := (ae_restrict_cyl_iff (P := fun y ↦ -v y ≤ 1 - θ) hr one_half_pos).mpr hw
    rw [hhalf] at hw
    refine ⟨a + θ / 2 * (b - a), b, by nlinarith, by linarith, ?_⟩
    filter_upwards [h', hw] with y hy hwy
    have := hvs y
    exact ⟨by nlinarith, hy.2⟩

/-- **Iterated decay**: for `z ∈ Q_{1/2}(o)` and `k ∈ ℕ`, `u` lies on `Q_{2^{−(k+1)}}(z)` in an
interval of length `≤ (1 − θ/2)^k · 2M`. -/
theorem decay_iterate {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S) {μ₀ θ : ℝ}
    (hμ₀' : μ₀ ≤ 1 / 2) (hθ' : θ ≤ 1) (hMP : MeasureToPointwise G S μ₀ θ) {u : X → ℝ}
    (hu : u ∈ S G.origin 1) {M : ℝ} (hM : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M)
    {z : X} (hz : z ∈ G.cyl G.origin (1 / 2)) (k : ℕ) :
    ∃ a b, a ≤ b ∧ b - a ≤ (1 - θ / 2) ^ k * (2 * M) ∧
      ∀ᵐ y ∂μ.restrict (G.cyl z ((1 / 2) ^ (k + 1))), a ≤ u y ∧ u y ≤ b := by
  have hsub : ∀ k : ℕ, G.cyl z ((1 / 2) ^ (k + 1)) ⊆ G.cyl G.origin 1 := fun k ↦
    G.cyl_subset z hz _ (by positivity) (by
      rw [pow_succ]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num)
        (by norm_num)))
  induction k with
  | zero =>
    refine ⟨-M, M, by linarith [nonneg_of_ae_abs_le hM], by simp; ring_nf; rfl, ?_⟩
    exact ae_restrict_of_ae_restrict_of_subset (hsub 0) (hM.mono fun y hy ↦ abs_le.mp hy)
  | succ k ih =>
    obtain ⟨a, b, hab, hba, h⟩ := ih
    obtain ⟨a', b', hab', hba', h'⟩ := decay_step hS hμ₀' hθ' hMP (by positivity)
      (hS.restrict _ _ _ _ (by positivity) (hsub k) hu) hab h
    refine ⟨a', b', hab', ?_, by rwa [pow_succ _ (k + 1), ← div_eq_mul_one_div] ⟩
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
  set η := 1 - θ / 2 with hη
  have hη0 : 0 < η := by linarith
  have hη1 : η < 1 := by linarith
  refine ⟨Real.logb (1 / 2) η, 4 ^ Real.logb (1 / 2) η,
    Real.logb_pos_of_base_lt_one (by norm_num) (by norm_num) hη0 hη1, by positivity, ?_⟩
  intro u hu M hM z hz r hr hr2
  set α := Real.logb (1 / 2) η
  have hM0 := nonneg_of_ae_abs_le hM
  -- choose `k` with `2^{−(k+1)} ≥ r > 2^{−(k+2)}`
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := 1 / (2 * r)) (y := (2 : ℝ))
    (by rw [le_div_iff₀ (by positivity)]; linarith) one_lt_two
  rw [le_div_iff₀ (by positivity)] at hk1
  rw [div_lt_iff₀ (by positivity)] at hk2
  have hrk : r ≤ (1 / 2) ^ (k + 1) := by
    rw [one_div_pow, le_div_iff₀ (by positivity), pow_succ]; linarith
  have hkr : (1 / 2 : ℝ) ^ k ≤ 4 * r := by
    rw [one_div_pow, div_le_iff₀ (by positivity)]; rw [pow_succ] at hk2; linarith
  obtain ⟨a, b, -, hba, h⟩ := decay_iterate hS hμ₀' (by linarith) hMP hu hM hz k
  -- `η^k = (2^{−k})^α ≤ (4r)^α`
  have hηk : η ^ k ≤ 4 ^ α * r ^ α := by
    rw [← Real.rpow_logb (b := 1 / 2) (by norm_num) (by norm_num) hη0,
      Real.rpow_pow_comm (by norm_num), ← Real.mul_rpow (by norm_num) hr.le]
    exact Real.rpow_le_rpow (by positivity) hkr
      (Real.logb_pos_of_base_lt_one (by norm_num) (by norm_num) hη0 hη1).le
  refine ⟨(a + b) / 2, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.cyl_mono z hrk) h] with y hy
  have : (b - a) / 2 ≤ 4 ^ α * r ^ α * M := by nlinarith
  exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

end EllipticRegularity
