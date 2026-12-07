import PDEResearchLib.EllipticRegularity.BallFamily
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Parabolic energy settings and parabolic De Giorgi classes

Classical sources: Ladyzhenskaya–Solonnikov–Ural'tseva (Ch. II), DiBenedetto (*Degenerate Parabolic
Equations*, Ch. II), Lieberman (Ch. VI). Everything is abstract over the **spatial** setting: a ball
family `B(x, r)` on `(Y, μ_Y)` (Euclidean balls, half-balls, weighted or metric settings).

* `parabolicBallFamily` — backward cylinders `Q_r(t, x) = (t − r², t] × B(x, r)` on `ℝ × Y` with
  `dt ⊗ μ_Y` form a ball family (doubling constant `4 C_D`);
* `pastRegion` — the information region `(t − r², t − r²/2] × B(x, r/2)`, in the past of `Q_{r/4}`;
* `ParabolicEnergySetting` — admissible pairs `(u, g)` on cylinders (`g ≥ 0` plays `|∇ₓu|`,
  exponent `2`) with
  * the **parabolic (localized) Sobolev inequality** with gain `2/(ν + 2)`:
    `∫_{Q_ρ} (u−k)₊² ≤ S (|Q_r ∩ {u>k}|/|Q_r|)^{2/(ν+2)} (r² ∫_{Q_r ∩ {u>k}} g²
      + (|Q_r|/|B_r|) ess sup_s ∫_{B_r} (u(s)−k)₊² + r²/(r−ρ)² ∫_{Q_r} (u−k)₊²)`,
  * the **isoperimetric inequality on a.e. time slice**;
* `MemPDGPlus`, `MemPDGMinus` — **parabolic De Giorgi classes**, in the two-time energy form:
  for spatial balls `B_ρ(x₀) ⊆ B_r(x₀) ⊆ B(x, R)` and a.e. `t₁ < t₂` in `(t − R², t]`,
  `∫_{B_ρ} (u(t₂)−k)₊² + ∫_{t₁}^{t₂}∫_{B_ρ ∩ {u>k}} g² ≤ ∫_{B_r} (u(t₁)−k)₊²
    + γ (r−ρ)^{−2} ∫_{t₁}^{t₂}∫_{B_r} (u−k)₊²`;
* `pdgClass` — the resulting ball class (`isBallClass_pdgClass`).

Local boundedness (`ae_le_add_of_memPDGPlus`, also on cylinders of height `θ r²`) is in
`Parabolic/Boundedness.lean`. The parabolic second lemma (`measureToPointwise_pdgClass`) and Hölder
continuity (`exists_holder_pdgClass`) are in `Parabolic/Oscillation.lean`. Their helpers live in
`Parabolic/Slices.lean` (Fubini, windows, radii), `Parabolic/Strip.lean` (level strips) and
`Parabolic/Step.lean` (one propagation–regain step).
-/

open MeasureTheory Set

noncomputable section

namespace EllipticRegularity

variable {Y : Type*} [MeasurableSpace Y] {μY : Measure Y}

/-- The backward parabolic cylinder `Q_r(t, x) = (t − r², t] × B(x, r)` (with `r⁺` in place of `r`). -/
def parabolicCyl (BY : BallFamily Y μY) (z : ℝ × Y) (r : ℝ) : Set (ℝ × Y) :=
  Ioc (z.1 - max r 0 ^ 2) z.1 ×ˢ BY.ball z.2 r

/-- `|Q_r(z)| = (r⁺)² |B(z₂, r)|`. -/
theorem measure_parabolicCyl [SFinite μY] (BY : BallFamily Y μY) (z : ℝ × Y) (r : ℝ) :
    (volume.prod μY) (parabolicCyl BY z r) = ENNReal.ofReal (max r 0 ^ 2) * μY (BY.ball z.2 r) := by
  rw [parabolicCyl, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel]

/-- A cylinder `Q_r(z)` with `r ≤ 0` is empty. -/
theorem parabolicCyl_of_nonpos (BY : BallFamily Y μY) (z : ℝ × Y) {r : ℝ} (hr : r ≤ 0) :
    parabolicCyl BY z r = ∅ := by
  simp [parabolicCyl, max_eq_right hr]

/-- Backward parabolic cylinders form a ball family. -/
def parabolicBallFamily (BY : BallFamily Y μY) [SFinite μY] :
    BallFamily (ℝ × Y) ((volume : Measure ℝ).prod μY) where
  ball := parabolicCyl BY
  measurableSet_ball z r := measurableSet_Ioc.prod (BY.measurableSet_ball _ _)
  ball_mono z r r' h := prod_mono
    (Ioc_subset_Ioc_left (by gcongr))
    (BY.ball_mono z.2 h)
  measure_ball_pos z r hr := by
    rw [measure_parabolicCyl, max_eq_left hr.le]
    exact ENNReal.mul_pos (by simpa using hr.ne') (BY.measure_ball_pos z.2 r hr).ne'
  measure_ball_lt_top z r := by
    rw [measure_parabolicCyl]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (BY.measure_ball_lt_top _ _)
  doublingConst := 4 * BY.doublingConst
  measure_ball_two_mul_le z r hr := by
    rw [measure_parabolicCyl, measure_parabolicCyl, max_eq_left (by positivity),
      max_eq_left hr.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (2 * r) ^ 2 = 4 * r ^ 2 by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    calc ENNReal.ofReal 4 * ENNReal.ofReal (r ^ 2) * μY (BY.ball z.2 (2 * r))
        ≤ ENNReal.ofReal 4 * ENNReal.ofReal (r ^ 2) *
            (ENNReal.ofReal BY.doublingConst * μY (BY.ball z.2 r)) := by
          gcongr; exact BY.measure_ball_two_mul_le _ _ hr
      _ = _ := by ring
  ball_subset_ball x z R r hz hr := by
    obtain ⟨⟨hz1, hz1'⟩, hz2⟩ := hz
    have hR : 0 < R := by
      by_contra h
      rw [max_eq_right (by linarith)] at hz1
      linarith
    rintro ⟨s, y⟩ ⟨⟨hs, hs'⟩, hy⟩
    refine ⟨⟨?_, hs'.trans hz1'⟩, BY.ball_subset_ball _ _ _ _ hz2 hr hy⟩
    rw [max_eq_left (by linarith : 0 ≤ R / 2)] at hz1
    have h1 : max r 0 ^ 2 ≤ (R / 2) ^ 2 := by gcongr; exact max_le hr (by linarith)
    rw [max_eq_left hR.le]
    dsimp only at hs ⊢
    nlinarith

/-- The **past information region** `(t − r², t − r²/2] × B(x, r/2)`. -/
def pastRegion (BY : BallFamily Y μY) (z : ℝ × Y) (r : ℝ) : Set (ℝ × Y) :=
  Ioc (z.1 - r ^ 2) (z.1 - r ^ 2 / 2) ×ˢ BY.ball z.2 (r / 2)

/-- A **parabolic energy setting** over a spatial ball family. -/
structure ParabolicEnergySetting (Y : Type*) [MeasurableSpace Y] (μY : Measure Y) [SFinite μY] where
  /-- The spatial ball family. -/
  spatial : BallFamily Y μY
  /-- The spatial Sobolev gain `ν ≥ 1` (`ν = d` in `ℝᵈ`). -/
  nu : ℝ
  /-- The spatial exponent in the parabolic level-set estimate is at least one. -/
  one_le_nu : 1 ≤ nu
  /-- Admissible pairs `(u, g)` on the cylinder `Q_r(z)`; `g` bounds `|∇ₓu|`. -/
  adm : ℝ × Y → ℝ → Set ((ℝ × Y → ℝ) × (ℝ × Y → ℝ))
  /-- Admissibility passes to contained parabolic cylinders of positive radius. -/
  adm_restrict : ∀ z r z' r', 0 < r' → parabolicCyl spatial z' r' ⊆ parabolicCyl spatial z r →
    adm z r ⊆ adm z' r'
  /-- A nonnegative affine change of an admissible function scales its gradient bound by the
  slope. -/
  adm_affine : ∀ z r, ∀ ug ∈ adm z r, ∀ a b : ℝ, 0 ≤ a →
    ((fun y => a * ug.1 y + b), (fun y => a * ug.2 y)) ∈ adm z r
  /-- Negating an admissible function preserves its gradient bound. -/
  adm_neg : ∀ z r, ∀ ug ∈ adm z r, ((fun y => -ug.1 y), ug.2) ∈ adm z r
  /-- The function in an admissible parabolic pair is measurable. -/
  measurable_fst : ∀ z r, ∀ ug ∈ adm z r, Measurable ug.1
  /-- The gradient bound in an admissible parabolic pair is measurable. -/
  measurable_snd : ∀ z r, ∀ ug ∈ adm z r, Measurable ug.2
  /-- An admissible parabolic gradient bound is pointwise nonnegative. -/
  snd_nonneg : ∀ z r, ∀ ug ∈ adm z r, ∀ y, 0 ≤ ug.2 y
  /-- An admissible function is square integrable on its parabolic cylinder. -/
  lintegral_lt_top : ∀ z r, ∀ ug ∈ adm z r,
    ∫⁻ y in parabolicCyl spatial z r, ENNReal.ofReal (ug.1 y ^ 2) ∂(volume.prod μY) < ⊤
  /-- The parabolic Sobolev constant `S`. -/
  sobolevConst : ℝ → ℝ
  /-- The localized parabolic Sobolev inequality on cylinders of height `θ r²`, `0 < θ ≤ 1`, with
  constant `S(θ)` (`θ = 1`: the standard cylinders `Q_r`). -/
  sobolev : ∀ z r, 0 < r → ∀ θ, 0 < θ → θ ≤ 1 → ∀ ug ∈ adm z r, ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
    ∫⁻ y in Ioc (z.1 - θ * ρ ^ 2) z.1 ×ˢ spatial.ball z.2 ρ,
        ENNReal.ofReal (max (ug.1 y - k) 0 ^ 2) ∂(volume.prod μY) ≤
      ENNReal.ofReal (sobolevConst θ) *
        ((volume.prod μY) (Ioc (z.1 - θ * r ^ 2) z.1 ×ˢ spatial.ball z.2 r ∩ {y | k < ug.1 y}) /
          (volume.prod μY) (Ioc (z.1 - θ * r ^ 2) z.1 ×ˢ spatial.ball z.2 r)) ^ (2 / (nu + 2)) *
        (ENNReal.ofReal (r ^ 2) *
            ∫⁻ y in Ioc (z.1 - θ * r ^ 2) z.1 ×ˢ spatial.ball z.2 r ∩ {y | k < ug.1 y},
              ENNReal.ofReal (ug.2 y ^ 2) ∂(volume.prod μY) +
          (volume.prod μY) (Ioc (z.1 - θ * r ^ 2) z.1 ×ˢ spatial.ball z.2 r) / μY (spatial.ball z.2 r) *
            essSup (fun s => ∫⁻ x in spatial.ball z.2 r, ENNReal.ofReal (max (ug.1 (s, x) - k) 0 ^ 2) ∂μY)
              (volume.restrict (Ioc (z.1 - θ * r ^ 2) z.1)) +
          ENNReal.ofReal (r ^ 2 / (r - ρ) ^ 2) *
            ∫⁻ y in Ioc (z.1 - θ * r ^ 2) z.1 ×ˢ spatial.ball z.2 r,
              ENNReal.ofReal (max (ug.1 y - k) 0 ^ 2) ∂(volume.prod μY))
  /-- The isoperimetric constant `C_I`. -/
  isoConst : ℝ
  /-- The relative isoperimetric inequality holds on almost every time slice of a cylinder of
  positive radius. -/
  isoperimetric : ∀ z r, 0 < r → ∀ ug ∈ adm z r,
    ∀ᵐ s ∂(volume.restrict (Ioc (z.1 - r ^ 2) z.1)), ∀ k h : ℝ, k < h →
      μY {x | x ∈ spatial.ball z.2 r ∧ ug.1 (s, x) ≤ k} ≠ 0 →
      ENNReal.ofReal (h - k) * μY {x | x ∈ spatial.ball z.2 r ∧ h ≤ ug.1 (s, x)} *
          μY {x | x ∈ spatial.ball z.2 r ∧ ug.1 (s, x) ≤ k} ^ (1 - 1 / nu) ≤
        ENNReal.ofReal (isoConst * r) * μY (spatial.ball z.2 r) ^ (1 - 1 / nu) *
          ∫⁻ x in spatial.ball z.2 r ∩ {x | k < ug.1 (s, x) ∧ ug.1 (s, x) < h}, ENNReal.ofReal (ug.2 (s, x)) ∂μY

variable [SFinite μY] (P : ParabolicEnergySetting Y μY)

/-- `(u, g) ∈ PDG⁺(Q_R(z), γ)`: the two-time energy inequality for all upper truncations. -/
def MemPDGPlus (γ : ℝ) (z : ℝ × Y) (R : ℝ) (u g : ℝ × Y → ℝ) : Prop :=
  ∀ x₀ r, P.spatial.ball x₀ r ⊆ P.spatial.ball z.2 R → ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
    ∀ᵐ t₁ ∂(volume.restrict (Ioc (z.1 - R ^ 2) z.1)), ∀ᵐ t₂ ∂(volume.restrict (Ioc t₁ z.1)),
      ∫⁻ x in P.spatial.ball x₀ ρ, ENNReal.ofReal (max (u (t₂, x) - k) 0 ^ 2) ∂μY +
          ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball x₀ ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ 2) ∂(volume.prod μY) ≤
        ∫⁻ x in P.spatial.ball x₀ r, ENNReal.ofReal (max (u (t₁, x) - k) 0 ^ 2) ∂μY +
          ENNReal.ofReal (γ * (r - ρ) ^ (-2 : ℝ)) *
            ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ 2) ∂(volume.prod μY)

/-- `(u, g) ∈ PDG⁻(Q_R(z), γ)`: the same for lower truncations `(k − u)₊`. -/
def MemPDGMinus (γ : ℝ) (z : ℝ × Y) (R : ℝ) (u g : ℝ × Y → ℝ) : Prop :=
  ∀ x₀ r, P.spatial.ball x₀ r ⊆ P.spatial.ball z.2 R → ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
    ∀ᵐ t₁ ∂(volume.restrict (Ioc (z.1 - R ^ 2) z.1)), ∀ᵐ t₂ ∂(volume.restrict (Ioc t₁ z.1)),
      ∫⁻ x in P.spatial.ball x₀ ρ, ENNReal.ofReal (max (k - u (t₂, x)) 0 ^ 2) ∂μY +
          ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball x₀ ρ ∩ {y | u y < k}, ENNReal.ofReal (g y ^ 2) ∂(volume.prod μY) ≤
        ∫⁻ x in P.spatial.ball x₀ r, ENNReal.ofReal (max (k - u (t₁, x)) 0 ^ 2) ∂μY +
          ENNReal.ofReal (γ * (r - ρ) ^ (-2 : ℝ)) *
            ∫⁻ y in Ioc t₁ t₂ ×ˢ P.spatial.ball x₀ r, ENNReal.ofReal (max (k - u y) 0 ^ 2) ∂(volume.prod μY)

/-- The **parabolic De Giorgi class** on `Q_r(z)`. -/
def pdgClass (γ : ℝ) (z : ℝ × Y) (r : ℝ) : Set (ℝ × Y → ℝ) :=
  {u | ∃ g, (u, g) ∈ P.adm z r ∧ MemPDGPlus P γ z r u g ∧ MemPDGMinus P γ z r u g}

omit [SFinite μY] in
/-- A nonempty cylinder `Q_{r'}(z') ⊆ Q_r(z)` has its ball and its time interval inside those of
`Q_r(z)`, and `r > 0`. -/
theorem parabolicCyl_subset_aux (BY : BallFamily Y μY) {z z' : ℝ × Y} {r r' : ℝ} (hr' : 0 < r')
    (h : parabolicCyl BY z' r' ⊆ parabolicCyl BY z r) :
    0 < r ∧ BY.ball z'.2 r' ⊆ BY.ball z.2 r ∧ z.1 - r ^ 2 ≤ z'.1 - r' ^ 2 ∧ z'.1 ≤ z.1 := by
  obtain ⟨x', hx'⟩ := nonempty_of_measure_ne_zero (BY.measure_ball_pos z'.2 r' hr').ne'
  have mem : ∀ s ∈ Ioc (z'.1 - r' ^ 2) z'.1, ∀ y ∈ BY.ball z'.2 r',
      s ∈ Ioc (z.1 - max r 0 ^ 2) z.1 ∧ y ∈ BY.ball z.2 r := fun s hs y hy =>
    h (show (s, y) ∈ parabolicCyl BY z' r' from ⟨by rwa [max_eq_left hr'.le], hy⟩)
  have htop : z'.1 ∈ Ioc (z'.1 - r' ^ 2) z'.1 := ⟨by linarith [pow_pos hr' 2], le_rfl⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := mem _ htop _ hx'
  have hr : 0 < r := by
    by_contra hr
    rw [max_eq_right (not_lt.1 hr)] at h1
    linarith
  rw [max_eq_left hr.le] at mem
  refine ⟨hr, fun y hy => (mem _ htop y hy).2, ?_, h2⟩
  by_contra hlt
  rw [not_le] at hlt
  set s := min z'.1 ((z'.1 - r' ^ 2 + (z.1 - r ^ 2)) / 2)
  have hs : s ∈ Ioc (z'.1 - r' ^ 2) z'.1 :=
    ⟨lt_min (by linarith [pow_pos hr' 2]) (by linarith), min_le_left _ _⟩
  have := (mem s hs x' hx').1.1
  linarith [min_le_right z'.1 ((z'.1 - r' ^ 2 + (z.1 - r ^ 2)) / 2)]

/-- Restricting a "for a.e. `t₁`, for a.e. `t₂ > t₁`" statement to a smaller time interval. -/
theorem ae_ae_Ioc_mono {a a' b b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) {p : ℝ → ℝ → Prop}
    (h : ∀ᵐ t₁ ∂(volume.restrict (Ioc a b)), ∀ᵐ t₂ ∂(volume.restrict (Ioc t₁ b)), p t₁ t₂) :
    ∀ᵐ t₁ ∂(volume.restrict (Ioc a' b')), ∀ᵐ t₂ ∂(volume.restrict (Ioc t₁ b')), p t₁ t₂ :=
  ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha hb)
    (h.mono fun _ ht => ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hb) ht)

variable {P}

/-- `PDG⁺` passes to smaller cylinders. -/
theorem MemPDGPlus.mono {γ : ℝ} {z z' : ℝ × Y} {R R' : ℝ} {u g : ℝ × Y → ℝ}
    (h : MemPDGPlus P γ z R u g) (hB : P.spatial.ball z'.2 R' ⊆ P.spatial.ball z.2 R)
    (ht : z.1 - R ^ 2 ≤ z'.1 - R' ^ 2) (hz : z'.1 ≤ z.1) : MemPDGPlus P γ z' R' u g :=
  fun x₀ r hr ρ hρ hρr k => ae_ae_Ioc_mono ht hz (h x₀ r (hr.trans hB) ρ hρ hρr k)

/-- `PDG⁻` passes to smaller cylinders. -/
theorem MemPDGMinus.mono {γ : ℝ} {z z' : ℝ × Y} {R R' : ℝ} {u g : ℝ × Y → ℝ}
    (h : MemPDGMinus P γ z R u g) (hB : P.spatial.ball z'.2 R' ⊆ P.spatial.ball z.2 R)
    (ht : z.1 - R ^ 2 ≤ z'.1 - R' ^ 2) (hz : z'.1 ≤ z.1) : MemPDGMinus P γ z' R' u g :=
  fun x₀ r hr ρ hρ hρr k => ae_ae_Ioc_mono ht hz (h x₀ r (hr.trans hB) ρ hρ hρr k)

/-- `(a v + b − k)₊² = a² (v − (k − b)/a)₊²` for `a > 0`. -/
theorem ofReal_max_affine_sub_sq {a : ℝ} (ha : 0 < a) (v b k : ℝ) :
    ENNReal.ofReal (max (a * v + b - k) 0 ^ 2) =
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (max (v - (k - b) / a) 0 ^ 2) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg a), ← mul_pow, mul_max_of_nonneg _ _ ha.le, mul_sub,
    mul_div_cancel₀ _ ha.ne', mul_zero]
  ring_nf

/-- `(k − (a v + b))₊² = a² ((k − b)/a − v)₊²` for `a > 0`. -/
theorem ofReal_max_sub_affine_sq {a : ℝ} (ha : 0 < a) (v b k : ℝ) :
    ENNReal.ofReal (max (k - (a * v + b)) 0 ^ 2) =
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (max ((k - b) / a - v) 0 ^ 2) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg a), ← mul_pow, mul_max_of_nonneg _ _ ha.le, mul_sub,
    mul_div_cancel₀ _ ha.ne', mul_zero]
  ring_nf

/-- `PDG⁺` is invariant under `u ↦ a u + b`, `g ↦ a g` (`a ≥ 0`). -/
theorem MemPDGPlus.affine {γ : ℝ} {z : ℝ × Y} {R : ℝ} {u g : ℝ × Y → ℝ}
    (h : MemPDGPlus P γ z R u g) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    MemPDGPlus P γ z R (fun y => a * u y + b) (fun y => a * g y) := by
  intro x₀ r hr ρ hρ hρr k
  rcases ha.eq_or_lt with rfl | ha
  · refine Filter.Eventually.of_forall fun t₁ => Filter.Eventually.of_forall fun t₂ => ?_
    simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, lintegral_zero, add_zero, lintegral_const, Measure.restrict_apply,
      MeasurableSet.univ, univ_inter]
    exact le_add_right (by gcongr; exact P.spatial.ball_mono x₀ hρr.le)
  filter_upwards [h x₀ r hr ρ hρ hρr ((k - b) / a)] with t₁ ht₁
  filter_upwards [ht₁] with t₂ ht₂
  have e2 : ∀ v : ℝ, ENNReal.ofReal ((a * v) ^ 2) = ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (v ^ 2) :=
    fun v => by rw [← ENNReal.ofReal_mul (sq_nonneg a), mul_pow]
  have e3 : {y | k < a * u y + b} = {y | (k - b) / a < u y} := by
    ext y; simp only [mem_setOf_eq, div_lt_iff₀ ha]; constructor <;> intro <;> linarith
  simp only [ofReal_max_affine_sub_sq ha, e2, e3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_add, mul_left_comm, ← mul_add]
  exact mul_le_mul_right ht₂ _

/-- `PDG⁻` is invariant under `u ↦ a u + b`, `g ↦ a g` (`a ≥ 0`). -/
theorem MemPDGMinus.affine {γ : ℝ} {z : ℝ × Y} {R : ℝ} {u g : ℝ × Y → ℝ}
    (h : MemPDGMinus P γ z R u g) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    MemPDGMinus P γ z R (fun y => a * u y + b) (fun y => a * g y) := by
  intro x₀ r hr ρ hρ hρr k
  rcases ha.eq_or_lt with rfl | ha
  · refine Filter.Eventually.of_forall fun t₁ => Filter.Eventually.of_forall fun t₂ => ?_
    simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, lintegral_zero, add_zero, lintegral_const, Measure.restrict_apply,
      MeasurableSet.univ, univ_inter]
    exact le_add_right (by gcongr; exact P.spatial.ball_mono x₀ hρr.le)
  filter_upwards [h x₀ r hr ρ hρ hρr ((k - b) / a)] with t₁ ht₁
  filter_upwards [ht₁] with t₂ ht₂
  have e2 : ∀ v : ℝ, ENNReal.ofReal ((a * v) ^ 2) = ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (v ^ 2) :=
    fun v => by rw [← ENNReal.ofReal_mul (sq_nonneg a), mul_pow]
  have e3 : {y | a * u y + b < k} = {y | u y < (k - b) / a} := by
    ext y; simp only [mem_setOf_eq, lt_div_iff₀ ha]; constructor <;> intro <;> linarith
  simp only [ofReal_max_sub_affine_sq ha, e2, e3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_add, mul_left_comm, ← mul_add]
  exact mul_le_mul_right ht₂ _

/-- `PDG⁻` of `u` gives `PDG⁺` of `−u` (levels `k ↦ −k`). -/
theorem MemPDGMinus.neg {γ : ℝ} {z : ℝ × Y} {R : ℝ} {u g : ℝ × Y → ℝ}
    (h : MemPDGMinus P γ z R u g) : MemPDGPlus P γ z R (fun y => -u y) g := by
  intro x₀ r hr ρ hρ hρr k
  have e1 : ∀ v : ℝ, -v - k = -k - v := fun v => by ring
  have e3 : {y | k < -u y} = {y | u y < -k} := by ext y; simp only [mem_setOf_eq, lt_neg]
  simpa only [e1, e3] using h x₀ r hr ρ hρ hρr (-k)

/-- `PDG⁺` of `u` gives `PDG⁻` of `−u` (levels `k ↦ −k`). -/
theorem MemPDGPlus.neg {γ : ℝ} {z : ℝ × Y} {R : ℝ} {u g : ℝ × Y → ℝ}
    (h : MemPDGPlus P γ z R u g) : MemPDGMinus P γ z R (fun y => -u y) g := by
  intro x₀ r hr ρ hρ hρr k
  have e1 : ∀ v : ℝ, k - -v = v - -k := fun v => by ring
  have e3 : {y | -u y < k} = {y | -k < u y} := by ext y; simp only [mem_setOf_eq, neg_lt]
  simpa only [e1, e3] using h x₀ r hr ρ hρ hρr (-k)

variable (P)

/-- Parabolic De Giorgi classes form a ball class for backward cylinders. -/
theorem isBallClass_pdgClass (γ : ℝ) :
    IsBallClass (parabolicBallFamily P.spatial) (pdgClass P γ) where
  restrict z r z' r' hr' hsub := by
    rintro u ⟨g, hadm, hP, hM⟩
    obtain ⟨-, hB, ht, hz⟩ := parabolicCyl_subset_aux P.spatial hr' hsub
    exact ⟨g, P.adm_restrict z r z' r' hr' hsub hadm, hP.mono hB ht hz, hM.mono hB ht hz⟩
  affine z r := by
    rintro u ⟨g, hadm, hP, hM⟩ a b ha
    exact ⟨_, P.adm_affine z r (u, g) hadm a b ha, hP.affine ha b, hM.affine ha b⟩
  neg z r := by
    rintro u ⟨g, hadm, hP, hM⟩
    exact ⟨g, P.adm_neg z r (u, g) hadm, hM.neg, hP.neg⟩

end EllipticRegularity
