import PDEResearchLib.EllipticRegularity.Holder
import PDEResearchLib.EllipticRegularity.Harnack

/-!
# Nonlocal regularity: tails

For nonlocal equations (fractional, integro-differential) the value of `u` far away influences
`u` near a point, so the local estimates acquire a **tail** term. A `TailFunctional` on a cylinder
geometry assigns to `v` and a cylinder `Q_r(z)` a quantity `Tail(v; z, r) ∈ [0, ∞]` measuring `|v|`
outside `Q_r(z)`, with

* monotonicity in `|v|`, homogeneity, subadditivity (in a measurable summand), and
  `Tail(1; z, r) ≤ C`;
* **scale invariance**: `Tail(v ∘ T_{z,r}; o, ρ) = Tail(v; z, rρ)`;
* **dyadic decomposition** with decay exponent `σ > 0`: if `|v| ≤ M_j` on `Q_{2^{j+1} r}(z)` for
  `j < k`, then `Tail(v; z, r) ≤ C Σ_{j<k} 2^{−jσ} M_j + C 2^{−kσ} Tail(v; z, 2ᵏ r)`;
* **recentring**: for `z ∈ Q_{1/2}(o)` and `|v| ≤ M` on `Q_1(o)`,
  `Tail(v; z, 1/2) ≤ C M + C Tail(v; o, 1)`.

The model is `Tail(v; z, r) = r^{2s} ∫_{ℝᵈ ∖ B_r(z)} |v(y)| |y − z|^{−d−2s} dy` (`σ = 2s`,
`Tail/Fractional.lean`).

* `MeasureToPointwiseTail` — the nonlocal measure-to-pointwise estimate (De Giorgi's second lemma
  for nonlocal equations; Caffarelli–Silvestre's point estimate): if `u ≤ 1` in `Q_1`, the excess
  `(u − 1)₊` outside has tail at most `ε₀`, and `u ≤ 0` on a fraction `μ₀` of `Q_1`, then
  `u ≤ 1 − θ` in `Q_{1/2}`;
* `exists_holder_tail` — **nonlocal Hölder continuity**: for `u ∈ S o 1` with `|u| ≤ M` in `Q_1`
  and `Tail(u; o, 1) ≤ M`, `u` lies within `C r^α M` of a constant on every `Q_r(z)`,
  `z ∈ Q_{1/2}`, `r ≤ 1/2`;
* `ae_le_mul_add_of_setAverage_rpow_le_of_le_setAverage_rpow` — **nonlocal Harnack from its two
  halves**, with an additive tail term `T` in both halves.
-/

open MeasureTheory

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A **tail functional** on a cylinder geometry. -/
structure TailFunctional (G : CylinderGeometry X μ) where
  /-- `Tail(v; z, r)`. -/
  tail : (X → ℝ) → X → ℝ → ENNReal
  /-- The decay exponent `σ` (the order `2s` for fractional kernels). -/
  σ : ℝ
  /-- The structural constant. -/
  C : ℝ
  /-- The dyadic tail decay exponent is strictly positive. -/
  σ_pos : 0 < σ
  /-- The constant in the tail estimates is strictly positive. -/
  C_pos : 0 < C
  /-- Pointwise domination in absolute value implies domination of tails at every center and
  scale. -/
  mono : ∀ v w z r, (∀ y, |v y| ≤ |w y|) → tail v z r ≤ tail w z r
  /-- Scalar multiplication multiplies the tail by the extended norm of the scalar. -/
  smul : ∀ (a : ℝ) v z r, tail (fun y => a * v y) z r = ‖a‖ₑ * tail v z r
  /-- The tail is subadditive when the second summand is almost everywhere measurable. -/
  add_le : ∀ v w z r, AEMeasurable w μ → tail (v + w) z r ≤ tail v z r + tail w z r
  /-- The tail of the constant function one is at most `C` at every positive scale. -/
  const_le : ∀ z r, 0 < r → tail (fun _ => 1) z r ≤ ENNReal.ofReal C
  /-- Pullback by a cylinder dilation identifies the centered tail with the original tail at the
  rescaled radius. -/
  scale : ∀ v z r ρ, 0 < r → 0 < ρ → tail (v ∘ G.map z r) G.origin ρ = tail v z (r * ρ)
  /-- Dyadic local bounds control the tail by a weighted geometric sum and a remainder at the
  outermost radius. -/
  decomp : ∀ v z r (k : ℕ) (M : ℕ → ℝ), 0 < r →
    (∀ j < k, ∀ᵐ y ∂μ.restrict (G.cyl z (2 ^ (j + 1) * r)), |v y| ≤ M j) →
    tail v z r ≤ ENNReal.ofReal (C * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(σ * j)) * M j) +
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(σ * k))) * tail v z (2 ^ k * r)
  /-- The tail at half scale about a point of the half cylinder is controlled by a local essential
  bound and the tail on the unit cylinder. -/
  recenter : ∀ v, ∀ z ∈ G.cyl G.origin (1 / 2), ∀ M : ℝ,
    (∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |v y| ≤ M) →
    tail v z (1 / 2) ≤ ENNReal.ofReal (C * M) + ENNReal.ofReal C * tail v G.origin 1

variable {G : CylinderGeometry X μ}

/-- The **nonlocal measure-to-pointwise estimate** at unit scale with constants `μ₀, θ, ε₀`. -/
def MeasureToPointwiseTail (T : TailFunctional G) (S : X → ℝ → Set (X → ℝ)) (μ₀ θ ε₀ : ℝ) :
    Prop :=
  ∀ u ∈ S G.origin 1, (∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), u y ≤ 1) →
    T.tail (fun y => max (u y - 1) 0) G.origin 1 ≤ ENNReal.ofReal ε₀ →
    ENNReal.ofReal μ₀ * μ (G.cyl G.origin 1) ≤ μ {y | y ∈ G.cyl G.origin 1 ∧ u y ≤ 0} →
    ∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), u y ≤ 1 - θ

/-! ### Elementary tail bounds -/

/-- If `|f| ≤ c₁ |u| + c₂` pointwise, then `Tail(f) ≤ c₁ Tail(u) + c₂ C`. -/
theorem TailFunctional.tail_le_of_abs_le (T : TailFunctional G) {f u : X → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h : ∀ y, |f y| ≤ c₁ * |u y| + c₂) (z : X) {r : ℝ}
    (hr : 0 < r) :
    T.tail f z r ≤ ENNReal.ofReal c₁ * T.tail u z r + ENNReal.ofReal (c₂ * T.C) := by
  calc T.tail f z r ≤ T.tail ((fun y => c₁ * |u y|) + fun _ => c₂ * 1) z r :=
        T.mono _ _ _ _ fun y => by
          simp only [Pi.add_apply, mul_one]
          rw [abs_of_nonneg (show 0 ≤ c₁ * |u y| + c₂ by positivity)]
          exact h y
    _ ≤ T.tail (fun y => c₁ * |u y|) z r + T.tail (fun _ => c₂ * 1) z r :=
        T.add_le _ _ _ _ aemeasurable_const
    _ = ENNReal.ofReal c₁ * T.tail (fun y => |u y|) z r +
          ENNReal.ofReal c₂ * T.tail (fun _ => 1) z r := by
        rw [T.smul c₁ (fun y => |u y|), T.smul c₂ (fun _ => 1), Real.enorm_eq_ofReal hc₁,
          Real.enorm_eq_ofReal hc₂]
    _ ≤ ENNReal.ofReal c₁ * T.tail u z r + ENNReal.ofReal c₂ * ENNReal.ofReal T.C := by
        gcongr
        · exact T.mono _ _ _ _ fun y => (abs_abs _).le
        · exact T.const_le z r hr
    _ = _ := by rw [← ENNReal.ofReal_mul hc₂]

/-- **Recentred tail of the data**: for `z ∈ Q_{1/2}(o)`, `|u| ≤ M` on `Q_1(o)` and
`Tail(u; o, 1) ≤ M` give `Tail(u; z, 1/2) ≤ 2 C M`. -/
theorem TailFunctional.tail_half_le (T : TailFunctional G) {u : X → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M)
    (hT : T.tail u G.origin 1 ≤ ENNReal.ofReal M) {z : X} (hz : z ∈ G.cyl G.origin (1 / 2)) :
    T.tail u z (1 / 2) ≤ ENNReal.ofReal (2 * T.C * M) := by
  calc T.tail u z (1 / 2) ≤ ENNReal.ofReal (T.C * M) + ENNReal.ofReal T.C * ENNReal.ofReal M :=
        (T.recenter u z hz M hM).trans (by gcongr)
    _ = _ := by
        rw [← ENNReal.ofReal_mul T.C_pos.le, ← ENNReal.ofReal_add (by have := T.C_pos; positivity)
          (by have := T.C_pos; positivity)]
        ring_nf

/-- An a.e. statement on a cylinder of positive radius has a witness, since `μ(Q_r(z)) > 0`. -/
theorem exists_of_ae_restrict_cyl {z : X} {r : ℝ} (hr : 0 < r) {P : X → Prop}
    (h : ∀ᵐ y ∂μ.restrict (G.cyl z r), P y) : ∃ y, P y := by
  have : (ae (μ.restrict (G.cyl G.origin 1))).NeBot :=
    ae_neBot.mpr (Measure.restrict_eq_zero.not.mpr G.measure_cyl_pos.ne')
  have h' : ∀ᵐ y ∂μ.restrict (G.cyl z (r * 1)), P y := by rwa [mul_one]
  obtain ⟨y, hy⟩ := ((ae_restrict_cyl_iff hr one_pos).mp h').exists
  exact ⟨_, hy⟩

/-! ### The tail of the normalized excess -/

/-- **Tail of the normalized excess.** Let `ω_i = K M / λ^i` and `r_i = 2^{−(i+1)}`. If
`u ≤ β_i` on `Q_{r_i}(z)` for `i ≤ k` with `β_i − β_k ≤ ω_i − ω_k` and `β_k ≥ −M`, then the excess
`(2(u − β_k)/ω_k)₊` has `Tail(·; z, r_k) ≤ C Σ_{j<k} 2^{−σj} 2(λ^{j+1} − 1) + 6 C² 2^{−σk} λᵏ / K`:
the near annuli by the dyadic decomposition, the far part by recentring. -/
theorem TailFunctional.tail_excess_le (T : TailFunctional G) {u : X → ℝ} {M K lam : ℝ}
    (hM0 : 0 < M) (hK : 0 < K) (hlam : 1 ≤ lam)
    (hM : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M)
    (hT : T.tail u G.origin 1 ≤ ENNReal.ofReal M) {z : X} (hz : z ∈ G.cyl G.origin (1 / 2))
    {k : ℕ} {β : ℕ → ℝ} (hβ : ∀ i ≤ k, ∀ᵐ y ∂μ.restrict (G.cyl z ((1 / 2) ^ (i + 1))), u y ≤ β i)
    (hβk : ∀ i ≤ k, β i - β k ≤ K * M / lam ^ i - K * M / lam ^ k) (hβM : -M ≤ β k) :
    T.tail (fun y => max (2 * (u y - β k) / (K * M / lam ^ k)) 0) z ((1 / 2) ^ (k + 1)) ≤
      ENNReal.ofReal (T.C * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(T.σ * j)) *
        (2 * (lam ^ (j + 1) - 1)) + 6 * T.C ^ 2 * (2 : ℝ) ^ (-(T.σ * k)) * lam ^ k / K) := by
  have hC := T.C_pos
  have hlam0 : 0 < lam := by linarith
  set ω := K * M / lam ^ k with hω_def
  have hω : 0 < ω := by positivity
  set f : X → ℝ := fun y => max (2 * (u y - β k) / ω) 0
  have hdec := T.decomp f z ((1 / 2) ^ (k + 1)) k (fun j => 2 * (lam ^ (j + 1) - 1))
    (by positivity) fun j hj => by
      obtain ⟨i, rfl⟩ : ∃ i, k = i + (j + 1) := ⟨k - (j + 1), by omega⟩
      have hrad : (2 : ℝ) ^ (j + 1) * (1 / 2) ^ (i + (j + 1) + 1) = (1 / 2) ^ (i + 1) := by
        rw [show i + (j + 1) + 1 = (i + 1) + (j + 1) by ring, pow_add (1 / 2 : ℝ) (i + 1) (j + 1),
          mul_left_comm, ← mul_pow]
        norm_num
      rw [hrad]
      filter_upwards [hβ i (by omega)] with y hy
      have hβi := hβk i (by omega)
      have hωi : K * M / lam ^ i - ω = ω * (lam ^ (j + 1) - 1) := by
        rw [hω_def, pow_add]; field_simp
      have h1 : 1 ≤ lam ^ (j + 1) := one_le_pow₀ hlam
      rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by linarith)
      rw [div_le_iff₀ hω]
      nlinarith
  have hfar : T.tail f z (2 ^ k * (1 / 2) ^ (k + 1)) ≤ ENNReal.ofReal (6 * T.C * M / ω) := by
    rw [show (2 : ℝ) ^ k * (1 / 2) ^ (k + 1) = 1 / 2 by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num]
    calc T.tail f z (1 / 2)
        ≤ ENNReal.ofReal (2 / ω) * T.tail u z (1 / 2) + ENNReal.ofReal (2 * M / ω * T.C) :=
          T.tail_le_of_abs_le (by positivity) (by positivity) (fun y => by
            rw [abs_of_nonneg (le_max_right _ _)]
            refine max_le ?_ (by positivity)
            have : 2 * (u y - β k) / ω = 2 / ω * (u y - β k) := by ring
            rw [this, show 2 * M / ω = 2 / ω * M by ring, ← mul_add]
            gcongr
            linarith [le_abs_self (u y)]) z one_half_pos
      _ ≤ ENNReal.ofReal (2 / ω) * ENNReal.ofReal (2 * T.C * M) +
            ENNReal.ofReal (2 * M / ω * T.C) := by
          gcongr; exact T.tail_half_le hM0.le hM hT hz
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1; ring
  have hsum : 0 ≤ ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(T.σ * j)) * (2 * (lam ^ (j + 1) - 1)) :=
    Finset.sum_nonneg fun j _ => by
      have := one_le_pow₀ (n := j + 1) hlam
      have := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (-(T.σ * j))
      positivity
  refine hdec.trans ?_
  calc _ ≤ ENNReal.ofReal (T.C * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(T.σ * j)) *
          (2 * (lam ^ (j + 1) - 1))) +
        ENNReal.ofReal (T.C * (2 : ℝ) ^ (-(T.σ * k))) * ENNReal.ofReal (6 * T.C * M / ω) := by
        gcongr
    _ = _ := by
        have := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (-(T.σ * k))
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 2
        rw [hω_def]
        field_simp

/-! ### The iteration -/

/-- **Unit-scale dichotomy with tails**: if `|w| ≤ 1` on `Q_1(o)` and both excesses `(±w − 1)₊`
have tail `≤ ε₀`, then `w ≤ 1 − θ` or `−w ≤ 1 − θ` on `Q_{1/2}(o)`. -/
theorem unit_dichotomy_tail {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S)
    {T : TailFunctional G} {μ₀ θ ε₀ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2)
    (hMP : MeasureToPointwiseTail T S μ₀ θ ε₀) {w : X → ℝ} (hw : w ∈ S G.origin 1)
    (h1 : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), w y ≤ 1 ∧ -w y ≤ 1)
    (ht1 : T.tail (fun y => max (w y - 1) 0) G.origin 1 ≤ ENNReal.ofReal ε₀)
    (ht2 : T.tail (fun y => max (-w y - 1) 0) G.origin 1 ≤ ENNReal.ofReal ε₀) :
    (∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), w y ≤ 1 - θ) ∨
      ∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), -w y ≤ 1 - θ := by
  set Q := G.cyl G.origin 1
  by_cases hA : ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ w y ≤ 0}
  · exact .inl (hMP w hw (h1.mono fun _ h => h.1) ht1 hA)
  by_cases hB : ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ -w y ≤ 0}
  · exact .inr (hMP _ (hS.neg _ _ w hw) (h1.mono fun _ h => h.2) ht2 hB)
  exfalso
  have hcov : μ Q ≤ μ {y | y ∈ Q ∧ w y ≤ 0} + μ {y | y ∈ Q ∧ -w y ≤ 0} :=
    (measure_mono fun y hy => by
      rcases le_total (w y) 0 with h | h
      exacts [.inl ⟨hy, h⟩, .inr ⟨hy, by linarith⟩]).trans (measure_union_le _ _)
  have h2 : ENNReal.ofReal μ₀ + ENNReal.ofReal μ₀ ≤ 1 := by
    calc ENNReal.ofReal μ₀ + ENNReal.ofReal μ₀ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal hμ₀') (ENNReal.ofReal_le_ofReal hμ₀')
      _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have := hcov.trans_lt (ENNReal.add_lt_add (not_le.mp hA) (not_le.mp hB))
  rw [← add_mul] at this
  exact (this.trans_le (mul_le_of_le_one_left' h2)).false

/-- **One step of oscillation decay with tails**: if `a ≤ u ≤ b = a + ω` on `Q_r(z)` and the
normalized excesses `(2(u − b)/ω)₊`, `(2(a − u)/ω)₊` have tail `≤ ε₀` at `(z, r)`, then for any
`ω' ∈ [(1 − θ/2) ω, ω]`, `u` lies on `Q_{r/2}(z)` in a subinterval `[a', a' + ω'] ⊆ [a, b]`. -/
theorem decay_step_tail {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S)
    (T : TailFunctional G) {μ₀ θ ε₀ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2)
    (hMP : MeasureToPointwiseTail T S μ₀ θ ε₀) {z : X} {r : ℝ} (hr : 0 < r) {u : X → ℝ}
    (hu : u ∈ S z r) {a b ω ω' : ℝ} (hω : 0 < ω) (hab : b - a = ω) (hω' : (1 - θ / 2) * ω ≤ ω')
    (hω'' : ω' ≤ ω) (h : ∀ᵐ y ∂μ.restrict (G.cyl z r), a ≤ u y ∧ u y ≤ b)
    (ht1 : T.tail (fun y => max (2 * (u y - b) / ω) 0) z r ≤ ENNReal.ofReal ε₀)
    (ht2 : T.tail (fun y => max (2 * (-u y - -a) / ω) 0) z r ≤ ENNReal.ofReal ε₀) :
    ∃ a', a ≤ a' ∧ a' + ω' ≤ b ∧
      ∀ᵐ y ∂μ.restrict (G.cyl z (r / 2)), a' ≤ u y ∧ u y ≤ a' + ω' := by
  have hsub : G.cyl z (r / 2) ⊆ G.cyl z r := G.cyl_mono z (by linarith)
  have h' := ae_restrict_of_ae_restrict_of_subset hsub h
  -- normalize: `v = (2u − (a + b))/ω`, so `|v| ≤ 1` on `Q_r(z)`
  set v : X → ℝ := fun y => 2 / ω * u y + -(a + b) / ω
  have hv : v ∈ S z r := hS.affine z r u hu _ _ (by positivity)
  have hvs : ∀ y, v y * ω = 2 * u y - (a + b) := fun y => by
    simp only [v]; field_simp; ring
  have hv1 : ∀ᵐ y ∂μ.restrict (G.cyl z (r * 1)), v y ≤ 1 ∧ -v y ≤ 1 := by
    rw [mul_one]
    filter_upwards [h] with y hy
    have := hvs y
    constructor <;> nlinarith
  rw [ae_restrict_cyl_iff hr one_pos] at hv1
  have hexc1 : (fun y => max ((v ∘ G.map z r) y - 1) 0) =
      (fun y => max (2 * (u y - b) / ω) 0) ∘ G.map z r := by
    funext y; simp only [Function.comp, v]; congr 1; field_simp; linarith
  have hexc2 : (fun y => max (-(v ∘ G.map z r) y - 1) 0) =
      (fun y => max (2 * (-u y - -a) / ω) 0) ∘ G.map z r := by
    funext y; simp only [Function.comp, v]; congr 1; field_simp; linarith
  have hhalf : r * (1 / 2) = r / 2 := by ring
  rcases unit_dichotomy_tail hS hμ₀' hMP (hS.rescale z r hr v hv) hv1
    (by rw [hexc1, T.scale _ _ _ _ hr one_pos, mul_one]; exact ht1)
    (by rw [hexc2, T.scale _ _ _ _ hr one_pos, mul_one]; exact ht2) with hw | hw
  · replace hw := (ae_restrict_cyl_iff (P := fun y => v y ≤ 1 - θ) hr one_half_pos).mpr hw
    rw [hhalf] at hw
    refine ⟨a, by rfl, by linarith, ?_⟩
    filter_upwards [h', hw] with y hy hwy
    have := hvs y
    exact ⟨hy.1, by nlinarith⟩
  · replace hw := (ae_restrict_cyl_iff (P := fun y => -v y ≤ 1 - θ) hr one_half_pos).mpr hw
    rw [hhalf] at hw
    refine ⟨b - ω', by linarith, by linarith, ?_⟩
    filter_upwards [h', hw] with y hy hwy
    have := hvs y
    exact ⟨by nlinarith, by linarith [hy.2]⟩

/-- **Iterated decay with tails.** With `ω_i = K M / λ^i`, `(1 − θ/2) λ ≤ 1`, `K ≥ 2`, and the
total tail bound `≤ ε₀` at every stage, there are nested intervals `[a_i, b_i]` of length exactly
`ω_i` (`i ≤ k`) with `a_i ≤ u ≤ b_i` on `Q_{2^{−(i+1)}}(z)`. Exact lengths make the excess of the
normalized function on `Q_{r_i}` at most `2(ω_i/ω_k − 1)`, small for `λ` near `1`. -/
theorem decay_iterate_tail {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S)
    (T : TailFunctional G) {μ₀ θ ε₀ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2)
    (hMP : MeasureToPointwiseTail T S μ₀ θ ε₀) {lam K : ℝ} (hlam : 1 ≤ lam)
    (hθlam : (1 - θ / 2) * lam ≤ 1) (hK : 2 ≤ K)
    (hsmall : ∀ k : ℕ, T.C * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(T.σ * j)) *
      (2 * (lam ^ (j + 1) - 1)) + 6 * T.C ^ 2 * (2 : ℝ) ^ (-(T.σ * k)) * lam ^ k / K ≤ ε₀)
    {u : X → ℝ} (hu : u ∈ S G.origin 1) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M)
    (hT : T.tail u G.origin 1 ≤ ENNReal.ofReal M) {z : X} (hz : z ∈ G.cyl G.origin (1 / 2))
    (k : ℕ) :
    ∃ a b : ℕ → ℝ, Monotone a ∧ Antitone b ∧ ∀ i ≤ k, b i - a i = K * M / lam ^ i ∧
      ∀ᵐ y ∂μ.restrict (G.cyl z ((1 / 2) ^ (i + 1))), a i ≤ u y ∧ u y ≤ b i := by
  have hsub : ∀ k : ℕ, G.cyl z ((1 / 2) ^ (k + 1)) ⊆ G.cyl G.origin 1 := fun k =>
    G.cyl_subset z hz _ (by positivity) (by
      rw [pow_succ]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num)
        (by norm_num)))
  have hlam0 : 0 < lam := by linarith
  induction k with
  | zero =>
    refine ⟨fun _ => -(K * M / 2), fun _ => K * M / 2, monotone_const, antitone_const,
      fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    refine ⟨by ring, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub 0) hM] with y hy
    obtain ⟨h1, h2⟩ := abs_le.mp hy
    constructor <;> nlinarith
  | succ k ih =>
    obtain ⟨a, b, ha, hb, h⟩ := ih
    obtain ⟨hab, hk⟩ := h k le_rfl
    set ω := K * M / lam ^ k with hω_def
    have hω : 0 < ω := by positivity
    -- `[a_k, b_k]` meets `[−M, M]`
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := exists_of_ae_restrict_cyl (by positivity)
      (hk.and (ae_restrict_of_ae_restrict_of_subset (hsub k) hM))
    obtain ⟨hy4, hy5⟩ := abs_le.mp hy3
    have ht1 := T.tail_excess_le (K := K) (k := k) hM0 (by linarith) hlam hM hT hz (β := b)
      (fun i hi => (h i hi).2.mono fun _ hy => hy.2)
      (fun i hi => by linarith [(h i hi).1, ha hi]) (by linarith)
    have ht2 := T.tail_excess_le (u := fun y => -u y) (K := K) (k := k) hM0 (by linarith) hlam
      (hM.mono fun y hy => by rwa [abs_neg]) ((T.mono _ _ _ _ fun y => (abs_neg _).le).trans hT)
      hz (β := fun i => -a i)
      (fun i hi => (h i hi).2.mono fun _ hy => neg_le_neg hy.1)
      (fun i hi => by linarith [(h i hi).1, hb hi]) (by linarith)
    have hω' : K * M / lam ^ (k + 1) = ω / lam := by rw [pow_succ, div_div]
    obtain ⟨a', ha', ha'b, hnew⟩ := decay_step_tail hS T hμ₀' hMP (r := (1 / 2) ^ (k + 1))
      (by positivity) (hS.restrict _ _ _ _ (by positivity) (hsub k) hu) hω hab
      (ω' := K * M / lam ^ (k + 1))
      (by rw [hω', le_div_iff₀ hlam0]; nlinarith)
      (by rw [hω']; exact div_le_self hω.le hlam) hk
      (ht1.trans (ENNReal.ofReal_le_ofReal (hsmall k)))
      (ht2.trans (ENNReal.ofReal_le_ofReal (hsmall k)))
    refine ⟨fun i => if i ≤ k then a i else a', fun i => if i ≤ k then b i else
      a' + K * M / lam ^ (k + 1), monotone_nat_of_le_succ fun n => ?_,
      antitone_nat_of_succ_le fun n => ?_, fun i hi => ?_⟩
    · rcases lt_trichotomy n k with hn | rfl | hn
      · simp [hn.le, Nat.succ_le_of_lt hn, ha (Nat.le_succ n)]
      · simpa using ha'
      · simp [hn.not_ge, (hn.trans (Nat.lt_succ_self n)).not_ge]
    · rcases lt_trichotomy n k with hn | rfl | hn
      · simp [hn.le, Nat.succ_le_of_lt hn, hb (Nat.le_succ n)]
      · simpa using ha'b
      · simp [hn.not_ge, (hn.trans (Nat.lt_succ_self n)).not_ge]
    · rcases (Nat.le_succ_iff.mp hi) with hi | rfl
      · simpa [hi] using h i hi
      · refine ⟨by simp, ?_⟩
        simp only [Nat.not_succ_le_self, if_false]
        rwa [show (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2) ^ (k + 1) / 2 by rw [pow_succ]; ring]

/-- `λ^{n+1} − 1 ≤ (λ − 1)(n + 1) λⁿ` for `λ ≥ 1`. -/
theorem pow_succ_sub_one_le {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) :
    lam ^ (n + 1) - 1 ≤ (lam - 1) * (n + 1) * lam ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ lam ^ (n + 1) := one_le_pow₀ hlam
    push_cast
    rw [pow_succ lam (n + 1), pow_succ lam n] at *
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ lam)]

/-- **Choice of constants**: for `σ, C, ε₀, θ > 0` there are `λ > 1` with `(1 − θ/2) λ ≤ 1` and
`K ≥ 2` such that `C Σ_{j<k} 2^{−σj} 2(λ^{j+1} − 1) + 6 C² 2^{−σk} λᵏ / K ≤ ε₀` for all `k`. -/
theorem exists_tail_constants {σ C ε₀ θ : ℝ} (hσ : 0 < σ) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (hθ : 0 < θ) :
    ∃ lam K : ℝ, 1 < lam ∧ (1 - θ / 2) * lam ≤ 1 ∧ 2 ≤ K ∧ ∀ k : ℕ,
      C * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(σ * j)) * (2 * (lam ^ (j + 1) - 1)) +
        6 * C ^ 2 * (2 : ℝ) ^ (-(σ * k)) * lam ^ k / K ≤ ε₀ := by
  set q : ℝ := (2 : ℝ) ^ (-σ)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ (-(σ * n)) = q ^ n := fun n => by
    rw [show -(σ * n) = -σ * n by ring, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  set p : ℝ := (1 + q) / 2 with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p < 1 := by linarith
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) * p ^ n := by
    have := (summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hp0])).add (summable_geometric_of_lt_one hp0 hp1)
    exact this.congr fun n => by ring
  set B : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * p ^ n
  have hB : 0 ≤ B := tsum_nonneg fun n => by positivity
  set t : ℝ := ε₀ / (4 * C * (B + 1)) with ht_def
  have ht : 0 < t := by positivity
  have ht' : t * (4 * C * (B + 1)) = ε₀ := by rw [ht_def]; field_simp
  obtain ⟨lam, hlam1, hlamθ, hqlam, hlamt⟩ :
      ∃ lam : ℝ, 1 < lam ∧ lam ≤ 1 + θ / 2 ∧ q * lam ≤ p ∧ lam - 1 ≤ t := by
    refine ⟨min (1 + θ / 2) (min (p / q) (1 + t)), lt_min (by linarith) (lt_min ?_ (by linarith)),
      min_le_left _ _, ?_, ?_⟩
    · rw [lt_div_iff₀ hq0]; linarith
    · rw [mul_comm, ← le_div_iff₀ hq0]; exact (min_le_right _ _).trans (min_le_left _ _)
    · linarith [(min_le_right (1 + θ / 2) _).trans (min_le_right (p / q) (1 + t))]
  set K := max 2 (12 * C ^ 2 / ε₀)
  refine ⟨lam, K, hlam1, by nlinarith, le_max_left _ _, fun k => ?_⟩
  replace hlam1 := hlam1.le
  have hK0 : 0 < K := lt_of_lt_of_le two_pos (le_max_left _ _)
  -- near annuli
  have hnear : ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(σ * j)) * (2 * (lam ^ (j + 1) - 1)) ≤
      2 * (lam - 1) * B := by
    calc _ ≤ ∑ j ∈ Finset.range k, 2 * (lam - 1) * (((j : ℝ) + 1) * p ^ j) :=
          Finset.sum_le_sum fun j _ => by
            rw [hpow]
            have h1 := pow_succ_sub_one_le hlam1 j
            have h2 : (q * lam) ^ j ≤ p ^ j := pow_le_pow_left₀ (by positivity) hqlam j
            rw [mul_pow] at h2
            have h3 : 0 ≤ lam - 1 := by linarith
            calc q ^ j * (2 * (lam ^ (j + 1) - 1))
                ≤ q ^ j * (2 * ((lam - 1) * (j + 1) * lam ^ j)) := by gcongr
              _ = 2 * (lam - 1) * ((j + 1) * (q ^ j * lam ^ j)) := by ring
              _ ≤ _ := by gcongr
      _ = 2 * (lam - 1) * ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * p ^ j := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (lam - 1) * B :=
          mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun n _ => by positivity) (by linarith)
  -- far part
  have hfar : 6 * C ^ 2 * (2 : ℝ) ^ (-(σ * k)) * lam ^ k / K ≤ ε₀ / 2 := by
    rw [hpow, div_le_iff₀ hK0]
    have h1 : (q * lam) ^ k ≤ 1 := pow_le_one₀ (by positivity) (hqlam.trans hp1.le)
    have h2 : 12 * C ^ 2 / ε₀ ≤ K := le_max_right _ _
    rw [div_le_iff₀ hε₀] at h2
    rw [mul_pow] at h1
    nlinarith [sq_nonneg C]
  have : C * (2 * (lam - 1) * B) ≤ ε₀ / 2 := by
    have : C * (2 * (lam - 1) * B) ≤ C * (2 * t * B) := by gcongr
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hnear hC.le]

/-- **Nonlocal Hölder continuity** from the nonlocal measure-to-pointwise estimate. -/
theorem exists_holder_tail {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S)
    (T : TailFunctional G) {μ₀ θ ε₀ : ℝ} (hμ₀ : μ₀ ≤ 1 / 2) (hθ : 0 < θ)
    (hε₀ : 0 < ε₀) (hMP : MeasureToPointwiseTail T S μ₀ θ ε₀) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ u ∈ S G.origin 1, ∀ M : ℝ,
      (∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M) → T.tail u G.origin 1 ≤ ENNReal.ofReal M →
      ∀ z ∈ G.cyl G.origin (1 / 2), ∀ r, 0 < r → r ≤ 1 / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (G.cyl z r), |u y - c| ≤ C * r ^ α * M := by
  obtain ⟨lam, K, hlam, hθlam, hK, hsmall⟩ := exists_tail_constants T.σ_pos T.C_pos hε₀ hθ
  set η := lam⁻¹ with hη
  have hη0 : 0 < η := inv_pos.mpr (by linarith)
  have hη1 : η < 1 := inv_lt_one_of_one_lt₀ hlam
  have hαpos := Real.logb_pos_of_base_lt_one (b := 1 / 2) (by norm_num) (by norm_num) hη0 hη1
  refine ⟨Real.logb (1 / 2) η, K * 4 ^ Real.logb (1 / 2) η, hαpos, by positivity, ?_⟩
  intro u hu M hM hT z hz r hr hr2
  set α := Real.logb (1 / 2) η
  rcases (nonneg_of_ae_abs_le hM).eq_or_lt with rfl | hM0
  · refine ⟨0, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.cyl_subset z hz r hr hr2) hM]
      with y hy
    simpa using hy
  -- choose `k` with `2^{−(k+1)} ≥ r > 2^{−(k+2)}`
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := 1 / (2 * r)) (y := (2 : ℝ))
    (by rw [le_div_iff₀ (by positivity)]; linarith) one_lt_two
  rw [le_div_iff₀ (by positivity)] at hk1
  rw [div_lt_iff₀ (by positivity)] at hk2
  have hrk : r ≤ (1 / 2) ^ (k + 1) := by
    rw [one_div_pow, le_div_iff₀ (by positivity), pow_succ]; linarith
  have hkr : (1 / 2 : ℝ) ^ k ≤ 4 * r := by
    rw [one_div_pow, div_le_iff₀ (by positivity)]; rw [pow_succ] at hk2; linarith
  obtain ⟨a, b, -, -, h⟩ := decay_iterate_tail hS T hμ₀ hMP hlam.le hθlam hK hsmall hu hM0 hM hT
    hz k
  obtain ⟨hba, hk⟩ := h k le_rfl
  -- `η^k = (2^{−k})^α ≤ (4r)^α`
  have hηk : η ^ k ≤ 4 ^ α * r ^ α := by
    rw [← Real.rpow_logb (b := 1 / 2) (by norm_num) (by norm_num) hη0,
      Real.rpow_pow_comm (by norm_num), ← Real.mul_rpow (by norm_num) hr.le]
    exact Real.rpow_le_rpow (by positivity) hkr hαpos.le
  have hba' : b k - a k = K * M * η ^ k := by rw [hba, hη, inv_pow, div_eq_mul_inv]
  refine ⟨(a k + b k) / 2, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.cyl_mono z hrk) hk] with y hy
  have h1 : 0 ≤ K * M * η ^ k := by have := hK; positivity
  have : (b k - a k) / 2 ≤ K * 4 ^ α * r ^ α * M := by
    rw [hba']
    calc K * M * η ^ k / 2 ≤ K * M * η ^ k := by linarith
      _ ≤ K * M * (4 ^ α * r ^ α) := by gcongr
      _ = _ := by ring
  exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- **Nonlocal Harnack from its two halves**: with a tail term `T ≥ 0`, a weak Harnack bound
`(⨍_A u^ε)^{1/ε} ≤ C₁ (u + T)` on `A⁺` and a local bound `u ≤ C₂ ((⨍_A u^ε)^{1/ε} + T)` on `A⁻` give
`u(x) ≤ C₁ C₂ u(y) + (C₁ + 1) C₂ T`. -/
theorem ae_le_mul_add_of_setAverage_rpow_le_of_le_setAverage_rpow {A Aminus Aplus : Set X}
    {u : X → ℝ} {ε C₁ C₂ T : ℝ} (hC₂ : 0 ≤ C₂)
    (hweak : ∀ᵐ y ∂μ.restrict Aplus, (⨍ x in A, u x ^ ε ∂μ) ^ (1 / ε) ≤ C₁ * (u y + T))
    (hlocal : ∀ᵐ x ∂μ.restrict Aminus, u x ≤ C₂ * ((⨍ x' in A, u x' ^ ε ∂μ) ^ (1 / ε) + T)) :
    ∀ᵐ x ∂μ.restrict Aminus, ∀ᵐ y ∂μ.restrict Aplus,
      u x ≤ C₁ * C₂ * u y + (C₁ + 1) * C₂ * T := by
  filter_upwards [hlocal] with x hx
  filter_upwards [hweak] with y hy
  nlinarith [mul_le_mul_of_nonneg_left hy hC₂]

end EllipticRegularity
