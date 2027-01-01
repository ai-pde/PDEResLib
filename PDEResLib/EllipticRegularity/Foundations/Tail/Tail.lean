import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageMeasure
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Holder
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Harnack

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
`Foundations/Tail/Fractional.lean`).

* `MeasureToPointwiseTail` — the nonlocal measure-to-pointwise estimate (De Giorgi's second lemma
  for nonlocal equations; Caffarelli–Silvestre's point estimate): if `u ≤ 1` in `Q_1`, the excess
  `(u − 1)₊` outside has tail at most `ε₀`, and `u ≤ 0` on a fraction `μ₀` of `Q_1`, then
  `u ≤ 1 − θ` in `Q_{1/2}`;
* `exists_holder_tail` — **nonlocal Hölder continuity**: for `u ∈ S o 1` with `|u| ≤ M` in `Q_1`
  and `Tail(u; o, 1) ≤ M`, `u` lies within `C r^α M` of a constant on every `Q_r(z)`,
  `z ∈ Q_{1/2}`, `r ≤ 1/2`;
* `ae_le_mul_add_of_setAverage_rpow_le_of_le_setAverage_rpow` — **nonlocal Harnack from its two
  halves**, with an additive tail term `T` in both halves.

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Local behavior of fractional p-minimizers*, Ann. Inst. H.
  Poincaré Anal. Non Linéaire 33 (2016).
-/

open MeasureTheory Filter Topology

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
  smul : ∀ (a : ℝ) v z r, tail (fun y ↦ a * v y) z r = ‖a‖ₑ * tail v z r
  /-- The tail is subadditive when the second summand is almost everywhere measurable. -/
  add_le : ∀ v w z r, AEMeasurable w μ → tail (v + w) z r ≤ tail v z r + tail w z r
  /-- The tail of the constant function one is at most `C` at every positive scale. -/
  const_le : ∀ z r, 0 < r → tail (fun _ ↦ 1) z r ≤ ENNReal.ofReal C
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
    T.tail (fun y ↦ max (u y - 1) 0) G.origin 1 ≤ ENNReal.ofReal ε₀ →
    ENNReal.ofReal μ₀ * μ (G.cyl G.origin 1) ≤ μ {y | y ∈ G.cyl G.origin 1 ∧ u y ≤ 0} →
    ∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), u y ≤ 1 - θ

/-! ### Elementary tail bounds -/

/-- If `|f| ≤ c₁ |u| + c₂` pointwise, then `Tail(f) ≤ c₁ Tail(u) + c₂ C`. -/
theorem TailFunctional.tail_le_of_abs_le (T : TailFunctional G) {f u : X → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h : ∀ y, |f y| ≤ c₁ * |u y| + c₂) (z : X) {r : ℝ}
    (hr : 0 < r) :
    T.tail f z r ≤ ENNReal.ofReal c₁ * T.tail u z r + ENNReal.ofReal (c₂ * T.C) := by
  calc T.tail f z r ≤ T.tail ((fun y ↦ c₁ * |u y|) + fun _ ↦ c₂ * 1) z r :=
        T.mono _ _ _ _ fun y ↦ by
          simp only [Pi.add_apply, mul_one]
          rw [abs_of_nonneg (show 0 ≤ c₁ * |u y| + c₂ by positivity)]
          exact h y
    _ ≤ T.tail (fun y ↦ c₁ * |u y|) z r + T.tail (fun _ ↦ c₂ * 1) z r :=
        T.add_le _ _ _ _ aemeasurable_const
    _ = ENNReal.ofReal c₁ * T.tail (fun y ↦ |u y|) z r +
          ENNReal.ofReal c₂ * T.tail (fun _ ↦ 1) z r := by
        rw [T.smul c₁ (fun y ↦ |u y|), T.smul c₂ (fun _ ↦ 1), Real.eNorm_eq_ofReal hc₁,
          Real.eNorm_eq_ofReal hc₂]
    _ ≤ ENNReal.ofReal c₁ * T.tail u z r + ENNReal.ofReal c₂ * ENNReal.ofReal T.C := by
        gcongr
        · exact T.mono _ _ _ _ fun y ↦ (abs_abs _).le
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
  have := ae_restrict_neBot.2 (G.measure_cyl_ne_zero z hr)
  exact h.exists

/-! ### The tail of the normalized excess -/

/-- **The far part of the excess.** If `|u| ≤ M` on `Q_1(o)` and `Tail(u; o, 1) ≤ M`, then the
excess `(2(u − β)/ω)₊` over a level `β ≥ −M` has `Tail(·; z, 1/2) ≤ 6 C M / ω`. -/
theorem TailFunctional.tail_half_excess_le (T : TailFunctional G) {u : X → ℝ} {M β ω : ℝ}
    (hM0 : 0 ≤ M) (hω : 0 < ω) (hM : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M)
    (hT : T.tail u G.origin 1 ≤ ENNReal.ofReal M) {z : X} (hz : z ∈ G.cyl G.origin (1 / 2))
    (hβ : -M ≤ β) :
    T.tail (fun y ↦ max (2 * (u y - β) / ω) 0) z (1 / 2) ≤ ENNReal.ofReal (6 * T.C * M / ω) := by
  have hC := T.C_pos
  calc _ ≤ ENNReal.ofReal (2 / ω) * T.tail u z (1 / 2) + ENNReal.ofReal (2 * M / ω * T.C) :=
        T.tail_le_of_abs_le (by positivity) (by positivity) (fun y ↦ by
          rw [abs_of_nonneg (le_max_right _ _), div_mul_eq_mul_div, ← add_div]
          refine max_le ?_ (by positivity)
          gcongr
          linarith [le_abs_self (u y)]) z one_half_pos
    _ ≤ ENNReal.ofReal (2 / ω) * ENNReal.ofReal (2 * T.C * M) +
          ENNReal.ofReal (2 * M / ω * T.C) := by
        gcongr
        exact T.tail_half_le hM0 hM hT hz
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        ring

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
    T.tail (fun y ↦ max (2 * (u y - β k) / (K * M / lam ^ k)) 0) z ((1 / 2) ^ (k + 1)) ≤
      ENNReal.ofReal (T.C * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(T.σ * j)) *
        (2 * (lam ^ (j + 1) - 1)) + 6 * T.C ^ 2 * (2 : ℝ) ^ (-(T.σ * k)) * lam ^ k / K) := by
  have hC := T.C_pos
  have hlam0 : 0 < lam := by linarith
  set ω := K * M / lam ^ k with hω_def
  have hω : 0 < ω := by positivity
  refine (T.decomp _ z ((1 / 2) ^ (k + 1)) k (fun j ↦ 2 * (lam ^ (j + 1) - 1))
    (by positivity) fun j hj ↦ ?_).trans ?_
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + (j + 1) := ⟨k - (j + 1), by omega⟩
    rw [show (2 : ℝ) ^ (j + 1) * (1 / 2) ^ (i + (j + 1) + 1) = (1 / 2) ^ (i + 1) by
      rw [add_right_comm, pow_add _ (i + 1), mul_left_comm, ← mul_pow]; norm_num]
    filter_upwards [hβ i (by omega)] with y hy
    have hβi := hβk i (by omega)
    have hωi : K * M / lam ^ i = ω * lam ^ (j + 1) := by
      rw [hω_def, pow_add]
      field_simp
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by linarith [one_le_pow₀ hlam (n := j + 1)])
    rw [div_le_iff₀ hω]
    linarith
  · rw [show (2 : ℝ) ^ k * (1 / 2) ^ (k + 1) = 1 / 2 by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num]
    have hsum : 0 ≤ ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(T.σ * j)) * (2 * (lam ^ (j + 1) - 1)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
        (by linarith [one_le_pow₀ hlam (n := j + 1)])
    refine (add_le_add_right (mul_le_mul_right
      (T.tail_half_excess_le hM0.le hω hM hT hz hβM) _) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), hω_def]
    congr 2
    field_simp

/-! ### The iteration -/

/-- **Unit-scale dichotomy with tails**: if `|w| ≤ 1` on `Q_1(o)` and both excesses `(±w − 1)₊`
have tail `≤ ε₀`, then `w ≤ 1 − θ` or `−w ≤ 1 − θ` on `Q_{1/2}(o)`. -/
theorem unit_dichotomy_tail {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S)
    {T : TailFunctional G} {μ₀ θ ε₀ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2)
    (hMP : MeasureToPointwiseTail T S μ₀ θ ε₀) {w : X → ℝ} (hw : w ∈ S G.origin 1)
    (h1 : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), w y ≤ 1 ∧ -w y ≤ 1)
    (ht1 : T.tail (fun y ↦ max (w y - 1) 0) G.origin 1 ≤ ENNReal.ofReal ε₀)
    (ht2 : T.tail (fun y ↦ max (-w y - 1) 0) G.origin 1 ≤ ENNReal.ofReal ε₀) :
    (∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), w y ≤ 1 - θ) ∨
      ∀ᵐ y ∂μ.restrict (G.cyl G.origin (1 / 2)), -w y ≤ 1 - θ := by
  rcases le_measure_nonpos_or_le_measure_nonneg (G := G) hμ₀' w with hA | hB
  · exact .inl (hMP w hw (h1.mono fun _ h ↦ h.1) ht1 hA)
  · exact .inr (hMP _ (hS.neg _ _ w hw) (h1.mono fun _ h ↦ h.2) ht2 hB)

/-- **One step of oscillation decay with tails**: if `a ≤ u ≤ b = a + ω` on `Q_r(z)` and the
normalized excesses `(2(u − b)/ω)₊`, `(2(a − u)/ω)₊` have tail `≤ ε₀` at `(z, r)`, then for any
`ω' ∈ [(1 − θ/2) ω, ω]`, `u` lies on `Q_{r/2}(z)` in a subinterval `[a', a' + ω'] ⊆ [a, b]`. -/
theorem decay_step_tail {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S)
    (T : TailFunctional G) {μ₀ θ ε₀ : ℝ} (hμ₀' : μ₀ ≤ 1 / 2)
    (hMP : MeasureToPointwiseTail T S μ₀ θ ε₀) {z : X} {r : ℝ} (hr : 0 < r) {u : X → ℝ}
    (hu : u ∈ S z r) {a b ω ω' : ℝ} (hω : 0 < ω) (hab : b - a = ω) (hω' : (1 - θ / 2) * ω ≤ ω')
    (hω'' : ω' ≤ ω) (h : ∀ᵐ y ∂μ.restrict (G.cyl z r), a ≤ u y ∧ u y ≤ b)
    (ht1 : T.tail (fun y ↦ max (2 * (u y - b) / ω) 0) z r ≤ ENNReal.ofReal ε₀)
    (ht2 : T.tail (fun y ↦ max (2 * (-u y - -a) / ω) 0) z r ≤ ENNReal.ofReal ε₀) :
    ∃ a', a ≤ a' ∧ a' + ω' ≤ b ∧
      ∀ᵐ y ∂μ.restrict (G.cyl z (r / 2)), a' ≤ u y ∧ u y ≤ a' + ω' := by
  subst hab
  have hunit (w) (hw : w ∈ S G.origin 1)
      (hwy : ∀ y, w y = 2 / (b - a) * u (G.map z r y) + -(a + b) / (b - a))
      (h1 : ∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), w y ≤ 1 ∧ -w y ≤ 1) :=
    unit_dichotomy_tail hS hμ₀' hMP hw h1
      (by
        rw [show (fun y ↦ max (w y - 1) 0) = (fun y ↦ max (2 * (u y - b) / (b - a)) 0) ∘
          G.map z r by funext y; simp only [hwy, Function.comp]; congr 1; field_simp; ring,
          T.scale _ _ _ _ hr one_pos, mul_one]
        exact ht1)
      (by
        rw [show (fun y ↦ max (-w y - 1) 0) = (fun y ↦ max (2 * (-u y - -a) / (b - a)) 0) ∘
          G.map z r by funext y; simp only [hwy, Function.comp]; congr 1; field_simp; ring,
          T.scale _ _ _ _ hr one_pos, mul_one]
        exact ht2)
  rcases hS.or_of_unit_dichotomy hr hu (sub_pos.1 hω) h hunit with hw | hw
  · exact ⟨a, le_rfl, by linarith, hw.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩⟩
  · exact ⟨b - ω', by linarith, by linarith, hw.mono fun y hy ↦ ⟨by linarith [hy.1],
      by linarith [hy.2]⟩⟩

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
  have hlam0 : 0 < lam := by linarith
  suffices h : ∃ a b : ℕ → ℝ, Monotone a ∧ Antitone b ∧ a 0 = -(K * M / 2) ∧ b 0 = K * M / 2 ∧
      ∀ i ≤ k, b i - a i = K * M / lam ^ i ∧
        ∀ᵐ y ∂μ.restrict (G.cyl z ((1 / 2) ^ (i + 1))), a i ≤ u y ∧ u y ≤ b i by
    obtain ⟨a, b, ha, hb, -, -, h⟩ := h
    exact ⟨a, b, ha, hb, h⟩
  refine exists_nested_bounds (P := fun i a b ↦ b - a = K * M / lam ^ i ∧
    ∀ᵐ y ∂μ.restrict (G.cyl z ((1 / 2) ^ (i + 1))), a ≤ u y ∧ u y ≤ b) ⟨by ring, ?_⟩
    (fun k a b ha hb _ _ h ↦ ?_) k
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (cyl_half_pow_subset hz 0) hM] with y hy
    obtain ⟨h1, h2⟩ := abs_le.mp hy
    constructor <;> nlinarith
  obtain ⟨hab, hk⟩ := h k le_rfl
  set ω := K * M / lam ^ k with hω_def
  have hω : 0 < ω := by positivity
  have hω' : K * M / lam ^ (k + 1) = ω / lam := by rw [pow_succ, div_div]
  -- `[a_k, b_k]` meets `[−M, M]`
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := exists_of_ae_restrict_cyl (by positivity)
    (hk.and (ae_restrict_of_ae_restrict_of_subset (cyl_half_pow_subset hz k) hM))
  obtain ⟨hy4, hy5⟩ := abs_le.mp hy3
  have ht1 := T.tail_excess_le (K := K) (k := k) hM0 (by linarith) hlam hM hT hz (β := b)
    (fun i hi ↦ (h i hi).2.mono fun _ hy ↦ hy.2)
    (fun i hi ↦ by linarith [(h i hi).1, ha hi]) (by linarith)
  have ht2 := T.tail_excess_le (u := fun y ↦ -u y) (K := K) (k := k) hM0 (by linarith) hlam
    (hM.mono fun y hy ↦ by rwa [abs_neg]) ((T.mono _ _ _ _ fun y ↦ (abs_neg _).le).trans hT)
    hz (β := fun i ↦ -a i) (fun i hi ↦ (h i hi).2.mono fun _ hy ↦ neg_le_neg hy.1)
    (fun i hi ↦ by linarith [(h i hi).1, hb hi]) (by linarith)
  obtain ⟨a', ha', ha'b, hnew⟩ := decay_step_tail hS T hμ₀' hMP (by positivity)
    (hS.restrict _ _ _ _ (by positivity) (cyl_half_pow_subset hz k) hu) hω hab
    (ω' := K * M / lam ^ (k + 1)) (by rw [hω', le_div_iff₀ hlam0]; nlinarith)
    (by rw [hω']; exact div_le_self hω.le hlam) hk
    (ht1.trans (ENNReal.ofReal_le_ofReal (hsmall k)))
    (ht2.trans (ENNReal.ofReal_le_ofReal (hsmall k)))
  rw [← mul_one_div ((1 / 2 : ℝ) ^ (k + 1)), ← pow_succ] at hnew
  exact ⟨a', a' + K * M / lam ^ (k + 1), ha', ha'b, by ring, hnew⟩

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
  have hpow (n : ℕ) : (2 : ℝ) ^ (-(σ * n)) = q ^ n := by
    rw [← neg_mul, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  -- the full series of the near annuli is `2 (λ/(1 − qλ) − 1/(1 − q))`, which vanishes at `λ = 1`
  have hlim : Tendsto (fun lam ↦ C * (2 * (lam * (1 - q * lam)⁻¹ - (1 - q)⁻¹))) (𝓝 1) (𝓝 0) := by
    have : ContinuousAt (fun lam ↦ C * (2 * (lam * (1 - q * lam)⁻¹ - (1 - q)⁻¹))) 1 := by
      fun_prop (disch := simp; linarith)
    simpa [ContinuousAt] using this
  have hθ1 : ∀ᶠ lam : ℝ in 𝓝 1, (1 - θ / 2) * lam < 1 :=
    (Continuous.tendsto' (by fun_prop) _ _ (mul_one _)).eventually_lt_const (by linarith)
  have hq2 : ∀ᶠ lam : ℝ in 𝓝 1, q * lam < 1 :=
    (Continuous.tendsto' (by fun_prop) _ _ (mul_one _)).eventually_lt_const hq1
  obtain ⟨lam, ⟨h1, h2, h3⟩, hlam : 1 < lam⟩ :=
    ((((hlim.eventually_lt_const (half_pos hε₀)).and (hθ1.and hq2)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 1))).exists
  refine ⟨lam, max 2 (12 * C ^ 2 / ε₀), hlam, h2.le, le_max_left _ _, fun k ↦ ?_⟩
  simp only [hpow]
  have hqlam : 0 ≤ q * lam := by positivity
  have hnear : ∑ j ∈ Finset.range k, q ^ j * (2 * (lam ^ (j + 1) - 1)) ≤
      2 * (lam * (1 - q * lam)⁻¹ - (1 - q)⁻¹) := by
    have hs := ((((hasSum_geometric_of_lt_one hqlam h3).mul_left lam).sub
      (hasSum_geometric_of_lt_one hq0.le hq1)).mul_left 2).congr_fun
        (g := fun j ↦ q ^ j * (2 * (lam ^ (j + 1) - 1))) fun j ↦ by ring
    exact sum_le_hasSum _ (fun j _ ↦ mul_nonneg (by positivity)
      (by linarith [one_le_pow₀ hlam.le (n := j + 1)])) hs
  have hfar : 6 * C ^ 2 * q ^ k * lam ^ k / max 2 (12 * C ^ 2 / ε₀) ≤ ε₀ / 2 := by
    calc _ ≤ 6 * C ^ 2 / (12 * C ^ 2 / ε₀) := by
          rw [mul_assoc, ← mul_pow]
          exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ hqlam h3.le)) (by positivity) (le_max_right _ _)
      _ = _ := by field_simp; norm_num
  linarith [mul_le_mul_of_nonneg_left hnear hC.le]

/-- **Nonlocal Hölder continuity** from the nonlocal measure-to-pointwise estimate. -/
theorem exists_holder_tail {S : X → ℝ → Set (X → ℝ)} (hS : IsScaleInvariantClass G S)
    (T : TailFunctional G) {μ₀ θ ε₀ : ℝ} (hμ₀ : μ₀ ≤ 1 / 2) (hθ : 0 < θ)
    (hε₀ : 0 < ε₀) (hMP : MeasureToPointwiseTail T S μ₀ θ ε₀) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ u ∈ S G.origin 1, ∀ M : ℝ,
      (∀ᵐ y ∂μ.restrict (G.cyl G.origin 1), |u y| ≤ M) → T.tail u G.origin 1 ≤ ENNReal.ofReal M →
      ∀ z ∈ G.cyl G.origin (1 / 2), ∀ r, 0 < r → r ≤ 1 / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (G.cyl z r), |u y - c| ≤ C * r ^ α * M := by
  obtain ⟨lam, K, hlam, hθlam, hK, hsmall⟩ := exists_tail_constants T.σ_pos T.C_pos hε₀ hθ
  obtain ⟨α, C, hα, hC, h⟩ := exists_ae_abs_sub_le_of_geometric (X := X) (τ := 1 / 2)
    (η := lam⁻¹) (by norm_num) (by norm_num) (by positivity) (inv_lt_one_of_one_lt₀ hlam)
  refine ⟨α, C * 2 ^ α * K, hα, by positivity, fun u hu M hM hT z hz r hr hr2 ↦ ?_⟩
  rcases (nonneg_of_ae_abs_le hM).eq_or_lt with rfl | hM0
  · exact ⟨0, by simpa using ae_restrict_of_ae_restrict_of_subset (G.cyl_subset z hz r hr hr2) hM⟩
  obtain ⟨c, hc⟩ := h u (G.cyl z) (1 / 2) (K * M) one_half_pos (by positivity) (G.cyl_mono z)
    (fun k ↦ by
      obtain ⟨a, b, -, -, h⟩ := decay_iterate_tail hS T hμ₀ hMP hlam.le hθlam hK hsmall hu hM0 hM
        hT hz k
      exact ⟨a k, b k, by rw [(h k le_rfl).1, inv_pow, div_eq_mul_inv], (h k le_rfl).2⟩) r hr hr2
  refine ⟨c, hc.mono fun y hy ↦ hy.trans_eq ?_⟩
  rw [div_div_eq_mul_div, div_one, Real.mul_rpow hr.le zero_le_two]
  ring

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
