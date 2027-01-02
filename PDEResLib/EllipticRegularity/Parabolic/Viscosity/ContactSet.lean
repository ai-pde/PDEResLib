import PDEResLib.EllipticRegularity.Foundations.Covering.Parabolic
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.ABP

/-!
# The parabolic contact set

Let `u` be continuous on `[a, b] × B̄₁`. An affine function `ℓ` of the space variable *supports* `u`
from the past at `z = (t, x)` if `ℓ(x) = u(z)` and `ℓ ≤ u` on `[a, t] × B̄₁`. If `u ≥ 0` on the
parabolic boundary and `u = −m < 0` at some point, every affine function whose slope and height lie
in a set of measure `∼ m^{d+1}` supports `u` from the past at a point where `u ≤ −m/8`.

If the slopes and heights of the supporting functions vary by at most `A r` and `A r²` in the
parabolic cylinders of size `r`, a covering by dyadic cylinders gives
`m^{d+1} ≤ C ∫ A^{d+1}` over the contact set. This is the geometric half of the parabolic
Alexandrov–Bakelman–Pucci estimate; the bound on the variation is the part which uses the equation.

## Main definitions

* `SupportsPast a u z p`, `deepContact a b u m`.

## Main results

* `isCompact_deepContact`, `exists_supportsPast`.
* `exists_pow_le_lintegral_deepContact`.

## References

* K. Tso, *On an Aleksandrov–Bakelman type maximum principle for second-order parabolic equations*,
  Comm. Partial Differential Equations 10 (1985), 543–553.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {a b m : ℝ} {u : ℝ × (𝔼 d) → ℝ}

/-- The affine function with slope `p` and the value `u(z)` at `z = (t, x)` lies below `u` on
`[a, t] × B̄₁`. -/
def SupportsPast (a : ℝ) (u : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d) (p : 𝔼 d) : Prop :=
  ∀ s ∈ Icc a z.1, ∀ y ∈ closedBall (0 : 𝔼 d) 1, u z + ⟪p, y - z.2⟫ ≤ u (s, y)

/-- The points of `[a, b] × B̄₁` with `u ≤ −m/8` at which an affine function of slope at most `m/4`
supports `u` from the past. -/
def deepContact (a b : ℝ) (u : ℝ × (𝔼 d) → ℝ) (m : ℝ) : Set (ℝ × 𝔼 d) :=
  {z | z ∈ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1 ∧ u z ≤ -(m / 8) ∧
    ∃ p : 𝔼 d, ‖p‖ ≤ m / 4 ∧ SupportsPast a u z p}

/-- The deep part of the contact set is compact. -/
theorem isCompact_deepContact (hu : ContinuousOn u (Icc a b ×ˢ closedBall 0 1)) :
    IsCompact (deepContact a b u m) := by
  set K : Set ((ℝ × 𝔼 d) × 𝔼 d) := (Icc a b ×ˢ closedBall 0 1) ×ˢ closedBall 0 (m / 4)
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have hu1 : ContinuousOn (fun q : (ℝ × 𝔼 d) × 𝔼 d ↦ u q.1) K :=
    hu.comp continuous_fst.continuousOn fun q hq ↦ hq.1
  have hPc : IsClosed ({q ∈ K | u q.1 ≤ -(m / 8)} ∩ ⋂ s ∈ Icc a b, ⋂ y ∈ closedBall (0 : 𝔼 d) 1,
      {q ∈ K | u q.1 + ⟪q.2, y - q.1.2⟫ ≤ u (min s q.1.1, y)}) := by
    refine (hKc.isClosed.isClosed_le hu1 continuousOn_const).inter
      (isClosed_biInter fun s hs ↦ isClosed_biInter fun y hy ↦
        hKc.isClosed.isClosed_le (hu1.add (by fun_prop)) ?_)
    exact hu.comp (f := fun q : (ℝ × 𝔼 d) × 𝔼 d ↦ (min s q.1.1, y)) (by fun_prop) fun q hq ↦
      ⟨⟨le_min hs.1 hq.1.1.1, (min_le_left _ _).trans hs.2⟩, hy⟩
  convert (hKc.of_isClosed_subset hPc fun q hq ↦ hq.1.1).image continuous_fst using 1
  ext z
  constructor
  · rintro ⟨hz, hzm, p, hp, hs⟩
    have hq : ((z, p) : (ℝ × 𝔼 d) × 𝔼 d) ∈ K := ⟨hz, mem_closedBall_zero_iff.2 hp⟩
    exact ⟨(z, p), ⟨⟨hq, hzm⟩, mem_iInter₂.2 fun s hs' ↦ mem_iInter₂.2 fun y hy ↦
      ⟨hq, hs _ ⟨le_min hs'.1 hz.1.1, min_le_right _ _⟩ y hy⟩⟩, rfl⟩
  · rintro ⟨⟨z, p⟩, ⟨⟨hq, hqm⟩, hq2⟩, rfl⟩
    refine ⟨hq.1, hqm, p, mem_closedBall_zero_iff.1 hq.2, fun s hs y hy ↦ ?_⟩
    have := (mem_iInter₂.1 (mem_iInter₂.1 hq2 s ⟨hs.1, hs.2.trans hq.1.1.2⟩) y hy).2
    rwa [min_eq_left hs.2] at this

/-- **Slopes reach contact points.** Let `u ≥ 0` on the parabolic boundary and `u(z₀) = −m < 0`.
Every function `⟪p, y⟫ + h` with `|p| ≤ m/4` and `−5m/8 ≤ h ≤ −3m/8` supports `u` from the past at a
point of the deep contact set: at the first time at which its graph meets that of `u`. -/
theorem exists_supportsPast (hu : ContinuousOn u (Icc a b ×ˢ closedBall 0 1))
    (hinit : ∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ u (a, y)) (hm : 0 < m) {z₀ : ℝ × 𝔼 d}
    (hz₀ : z₀ ∈ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1) (huz₀ : u z₀ = -m) {p : 𝔼 d} {h : ℝ}
    (hp : ‖p‖ ≤ m / 4) (hh : h ∈ Icc (-(5 * m / 8)) (-(3 * m / 8))) :
    ∃ z ∈ deepContact a b u m, SupportsPast a u z p ∧ h = u z - ⟪p, z.2⟫ := by
  have hin : ∀ y ∈ closedBall (0 : 𝔼 d) 1, |⟪p, y⟫| ≤ m / 4 := fun y hy ↦
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hp (mem_closedBall_zero_iff.1 hy)
      (norm_nonneg _) (by positivity))).trans_eq (mul_one _)
  obtain ⟨F, hF⟩ : ∃ F : ℝ × (𝔼 d) → ℝ, ∀ z, F z = u z - ⟪p, z.2⟫ - h := ⟨_, fun _ ↦ rfl⟩
  have hFc : ContinuousOn F (Icc a b ×ˢ closedBall 0 1) := by
    rw [funext hF]
    fun_prop
  have hKc : IsCompact (Icc a b ×ˢ closedBall (0 : 𝔼 d) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  -- the first time at which `F ≤ 0` somewhere
  obtain ⟨z, ⟨hzK, hz0⟩, hzmin⟩ := (hKc.of_isClosed_subset
    (hKc.isClosed.isClosed_le hFc continuousOn_const) fun _ h ↦ h.1).exists_isMinOn
      (s := {z ∈ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1 | F z ≤ 0}) ⟨z₀, hz₀, by
        linarith [hF z₀, (abs_le.1 (hin z₀.2 hz₀.2)).1, hh.1]⟩ continuous_fst.continuousOn
  have hall : ∀ s ∈ Icc a z.1, ∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ F (s, y) := by
    intro s hs y hy
    by_contra! h0
    have hsb := hs.2.trans hzK.1.2
    obtain ⟨s', hs', h1⟩ := intermediate_value_Icc' hs.1 (f := fun s ↦ F (s, y))
      (hFc.comp (by fun_prop) fun s hs' ↦ ⟨⟨hs'.1, hs'.2.trans hsb⟩, hy⟩)
      ⟨h0.le, by linarith [hF (a, y), (abs_le.1 (hin y hy)).2, hh.2, hinit y hy]⟩
    have h2 : z.1 ≤ s' :=
      hzmin (a := (s', y)) ⟨⟨⟨hs'.1, hs'.2.trans hsb⟩, hy⟩, h1.le⟩
    obtain rfl : s' = s := le_antisymm hs'.2 (hs.2.trans h2)
    exact h0.ne h1
  have hz1 := (hF z).symm.trans (le_antisymm hz0 (hall z.1 ⟨hzK.1.1, le_rfl⟩ z.2 hzK.2))
  have hsupp : SupportsPast a u z p := fun s hs y hy ↦ by
    rw [inner_sub_right]
    linarith [hall s hs y hy, hF (s, y)]
  exact ⟨z, ⟨hzK, by linarith [(abs_le.1 (hin z.2 hzK.2)).2, hh.2], p, hp, hsupp⟩, hsupp,
    by linarith⟩

/-- Deep contact points stay away from the parabolic boundary. -/
theorem exists_forall_deepContact (hu : ContinuousOn u (Icc a b ×ˢ closedBall 0 1))
    (hinit : ∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ u (a, y))
    (hlat : ∀ s ∈ Icc a b, ∀ y ∈ sphere (0 : 𝔼 d) 1, 0 ≤ u (s, y)) (hm : 0 < m) :
    ∃ δ > 0, ∀ z ∈ deepContact a b u m, a + δ ≤ z.1 ∧ ‖z.2‖ + δ ≤ 1 := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_deepContact (m := m) hu).exists_forall_le' (a := 0)
    (f := fun z ↦ min (z.1 - a) (1 - ‖z.2‖)) (by fun_prop) fun z hz ↦ by
      refine lt_min (sub_pos.2 (lt_of_le_of_ne hz.1.1.1 fun hcon ↦ ?_))
        (sub_pos.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.1.2) fun hcon ↦ ?_))
      · have h1 : 0 ≤ u (z.1, z.2) := hcon ▸ hinit z.2 hz.1.2
        linarith [hz.2.1]
      · have h1 : 0 ≤ u (z.1, z.2) := hlat z.1 hz.1.1 z.2 (mem_sphere_zero_iff_norm.2 hcon)
        linarith [hz.2.1]
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have h1 := le_min_iff.1 (h z hz)
  constructor <;> linarith

/-! ### The covering -/

/-- The measure of a set of heights and slopes which vary little around those of one affine
function. -/
theorem volume_le_of_slopes {S : Set (ℝ × 𝔼 d)} {p₀ x₀ : 𝔼 d} {c σ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hS : ∀ q ∈ S, ‖q.2 - p₀‖ ≤ ρ ∧ |q.1 + ⟪q.2, x₀⟫ - c| ≤ σ) :
    volume S ≤
      ENNReal.ofReal (2 * σ) * (ENNReal.ofReal ρ ^ d * volume (closedBall (0 : 𝔼 d) 1)) := by
  set T : Set (ℝ × 𝔼 d) := {q | ‖q.2 - p₀‖ ≤ ρ} ∩ {q | |q.1 + ⟪q.2, x₀⟫ - c| ≤ σ}
  have hTm : MeasurableSet T := ((isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)).measurableSet
  have hslice : ∀ y, volume ((fun x ↦ (x, y)) ⁻¹' T) ≤
      (closedBall p₀ ρ).indicator (fun _ ↦ ENNReal.ofReal (2 * σ)) y := fun y ↦ by
    by_cases hy : y ∈ closedBall p₀ ρ
    · rw [indicator_of_mem hy]
      refine (measure_mono (t := Icc (c - ⟪y, x₀⟫ - σ) (c - ⟪y, x₀⟫ + σ)) fun s hs ↦ ?_).trans_eq
        (by rw [Real.volume_Icc]; ring_nf)
      have h1 : |s + ⟪y, x₀⟫ - c| ≤ σ := hs.2
      rw [abs_le] at h1
      constructor <;> linarith [h1.1, h1.2]
    · rw [indicator_of_notMem hy, nonpos_iff_eq_zero]
      exact measure_mono_null (fun s hs ↦ hy (mem_closedBall_iff_norm.2 hs.1)) measure_empty
  calc volume S ≤ volume T := measure_mono hS
    _ ≤ ∫⁻ y, (closedBall p₀ ρ).indicator (fun _ ↦ ENNReal.ofReal (2 * σ)) y := by
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTm]
        exact lintegral_mono hslice
    _ = _ := by
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
          Measure.addHaar_closedBall' volume p₀ hρ, finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow hρ]

/-- The bound on the variation of the supporting functions used in the covering: the slopes and
heights of two of them in a cylinder of size `r` differ by at most `A r` and `A r²`, for every upper
bound `A` of the function `g` near the cylinder. -/
def SupportVariation (a b : ℝ) (u : ℝ × (𝔼 d) → ℝ) (m M : ℝ) (g : ℝ × (𝔼 d) → ℝ) (r : ℝ) : Prop :=
  ∀ z₀ ∈ deepContact a b u m, ∀ z₁ ∈ deepContact a b u m, ∀ p₀ p₁ : 𝔼 d,
    SupportsPast a u z₀ p₀ → SupportsPast a u z₁ p₁ → z₁.1 ∈ Icc (z₀.1 - r ^ 2) z₀.1 →
    ‖z₁.2 - z₀.2‖ ≤ r → ∀ A : ℝ, (∀ q ∈ closedBall z₀ (M * r), g q ≤ A) →
      ‖p₁ - p₀‖ ≤ A * r ∧ |u z₁ + ⟪p₁, z₀.2 - z₁.2⟫ - u z₀| ≤ A * r ^ 2

/-- A point `z` of a parabolic dyadic cylinder of side `s = 2⁻ᵏ` and a point `w` of its closure
satisfy `w.1 − z.1 ≤ s²`, `|z.2 − w.2| ≤ d s` and `dist z w ≤ (1 + √d) s`. -/
private theorem sub_le_of_mem_closure_parabolicDyadicCube {k : ℕ} {j : ℤ} {n : Fin d → ℤ}
    {z w : ℝ × 𝔼 d} (hz : z ∈ parabolicDyadicCube k j n)
    (hw : w ∈ closure (parabolicDyadicCube k j n)) :
    w.1 - z.1 ≤ (2 ^ k)⁻¹ ^ 2 ∧ ‖z.2 - w.2‖ ≤ d * (2 ^ k)⁻¹ ∧
      dist z w ≤ (1 + √d) * (2 ^ k)⁻¹ := by
  have h : closure (parabolicDyadicCube k j n) ⊆ {w : ℝ × 𝔼 d | w.1 - z.1 ≤ (2 ^ k)⁻¹ ^ 2} ∩
      ({w | ‖z.2 - w.2‖ ≤ d * (2 ^ k)⁻¹} ∩ {w | dist z w ≤ (1 + √d) * (2 ^ k)⁻¹}) := by
    refine closure_minimal (fun w hw ↦ ⟨?_, norm_sub_le_of_mem_dyadicCube hz.2 hw.2, ?_⟩)
      ((isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const)))
    · have h1 : ((2 : ℝ) ^ k)⁻¹ ^ 2 = -(j : ℝ) / 4 ^ k - -((j : ℝ) + 1) / 4 ^ k := by
        rw [inv_pow, ← pow_mul, mul_comm k, pow_mul]
        ring
      exact (sub_le_sub hw.1.2 hz.1.1.le).trans_eq h1.symm
    · simpa using dist_le_of_mem_parabolicDyadicCube hz hw
  exact h hw

/-- **The slopes in one cylinder.** -/
theorem volume_slopes_dyadicCube_le (hd : 0 < d) (hu : ContinuousOn u (Icc a b ×ˢ closedBall 0 1))
    {M : ℝ} {g : ℝ × (𝔼 d) → ℝ} (k : ℕ) (hvar : SupportVariation a b u m M g (d * (2 ^ k)⁻¹))
    (hg0 : ∀ q, 0 ≤ g q) {ε δ : ℝ} (hε : 0 < ε) (hMδ : (M * d + (1 + √d)) * (2 ^ k)⁻¹ ≤ δ)
    (hM : 0 ≤ M) (hunif : ∀ z ∈ deepContact a b u m, ∀ q ∈ closedBall z δ, |g q - g z| ≤ ε / 2)
    (j : ℤ) (n : Fin d → ℤ) :
    volume {q : ℝ × 𝔼 d | ∃ z ∈ deepContact a b u m ∩ parabolicDyadicCube k j n,
        SupportsPast a u z q.2 ∧ q.1 = u z - ⟪q.2, z.2⟫} ≤
      ENNReal.ofReal (2 * d ^ (d + 2)) * volume (closedBall (0 : 𝔼 d) 1) *
        ∫⁻ z in parabolicDyadicCube k j n ∩ cthickening δ (deepContact a b u m),
          ENNReal.ofReal (g z + ε) ^ (d + 1) := by
  set D := deepContact a b u m
  set Q := parabolicDyadicCube k j n with hQ
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (2 ^ k)⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  rw [← hs] at hMδ hvar
  rcases (D ∩ closure Q).eq_empty_or_nonempty with he | hne
  · refine (measure_mono_null (t := ∅) ?_ measure_empty).trans_le bot_le
    rintro q ⟨z, hz, -⟩
    exact (he.subset ⟨hz.1, subset_closure hz.2⟩ : z ∈ (∅ : Set _)).elim
  -- the contact point with the latest time
  obtain ⟨z₀, ⟨hz₀, hz₀Q⟩, hmax⟩ := ((isCompact_deepContact (m := m) hu).inter_right
    isClosed_closure).exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨p₀, -, hp₀⟩ := hz₀.2.2
  have hcl := fun z (hz : z ∈ Q) ↦ sub_le_of_mem_closure_parabolicDyadicCube hz hz₀Q
  rw [← hs] at hcl
  have hMd : 0 ≤ M * d * s := by positivity
  have hQδ : ∀ z ∈ Q, z ∈ closedBall z₀ δ := fun z hz ↦ (hcl z hz).2.2.trans (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = g z₀ + ε / 2 := ⟨_, rfl⟩
  have hA0 : 0 < A := by linarith [hg0 z₀]
  have hsub : ∀ q ∈ {q : ℝ × 𝔼 d | ∃ z ∈ D ∩ Q, SupportsPast a u z q.2 ∧ q.1 = u z - ⟪q.2, z.2⟫},
      ‖q.2 - p₀‖ ≤ A * (d * s) ∧ |q.1 + ⟪q.2, z₀.2⟫ - u z₀| ≤ A * (d * s) ^ 2 := by
    rintro q ⟨z, ⟨hzD, hzQ⟩, hsupp, hq⟩
    obtain ⟨htime, hspace, -⟩ := hcl z hzQ
    have h3 : s ^ 2 ≤ (d * s) ^ 2 := by
      gcongr
      exact le_mul_of_one_le_left hs0.le (Nat.one_le_cast.2 hd)
    have h1 := hvar z₀ hz₀ z hzD p₀ q.2 hp₀ hsupp ⟨by linarith, hmax ⟨hzD, subset_closure hzQ⟩⟩
      hspace A fun w hw ↦ by
        have h0 : 0 ≤ (1 + √d) * s := by positivity
        linarith [(abs_le.1 (hunif z₀ hz₀ w (closedBall_subset_closedBall (by linarith) hw))).2]
    rw [inner_sub_right] at h1
    rw [hq]
    exact ⟨h1.1, by convert h1.2 using 2; ring⟩
  have hint : ENNReal.ofReal A ^ (d + 1) * volume Q ≤
      ∫⁻ z in Q ∩ cthickening δ D, ENNReal.ofReal (g z + ε) ^ (d + 1) := by
    rw [inter_eq_left.2 fun z hz ↦ mem_cthickening_of_dist_le z z₀ δ D hz₀ (hQδ z hz),
      ← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_parabolicDyadicCube k j n) fun z hz ↦ ?_
    gcongr
    linarith [(abs_le.1 (hunif z₀ hz₀ z (hQδ z hz))).1]
  refine ((volume_le_of_slopes (by positivity) hsub).trans_eq ?_).trans (mul_le_mul_right hint _)
  rw [hQ, volume_parabolicDyadicCube, ← hs, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow hA0.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_right_comm (ENNReal.ofReal (2 * _)),
    ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

/-- **The covering at one scale.** The set of all slopes `|p| ≤ m/4` and heights in
`[−5m/8, −3m/8]` is bounded by the integral over a neighbourhood of the deep contact set. -/
theorem volume_slopes_le_lintegral_cthickening (hd : 0 < d) {M ε δ₁ : ℝ} {g : ℝ × (𝔼 d) → ℝ}
    (hu : ContinuousOn u (Icc a b ×ˢ closedBall 0 1))
    (hinit : ∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ u (a, y)) (hm : 0 < m) {z₀ : ℝ × 𝔼 d}
    (hz₀ : z₀ ∈ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1) (huz₀ : u z₀ = -m) (hM : 0 ≤ M)
    (hg : Continuous g) (hg0 : ∀ q, 0 ≤ g q)
    (hvar : ∀ᶠ r in 𝓝[>] (0 : ℝ), SupportVariation a b u m M g r) (hε : 0 < ε) (hδ₁ : 0 < δ₁) :
    volume (Icc (-(5 * m / 8)) (-(3 * m / 8)) ×ˢ closedBall (0 : 𝔼 d) (m / 4)) ≤
      ENNReal.ofReal (2 * d ^ (d + 2)) * volume (closedBall (0 : 𝔼 d) 1) *
        ∫⁻ z in cthickening (min δ₁ 1) (deepContact a b u m),
          ENNReal.ofReal (g z + ε) ^ (d + 1) := by
  set D := deepContact a b u m
  have hDc : IsCompact D := isCompact_deepContact hu
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * d ^ (d + 2)) * volume (closedBall (0 : 𝔼 d) 1)
  -- uniform continuity near the contact set
  obtain ⟨δ₂, hδ₂, hunif⟩ := Metric.mem_uniformity_dist.1
    (hDc.uniformContinuousAt_of_continuousAt g (fun _ _ ↦ hg.continuousAt)
      (Metric.dist_mem_uniformity (half_pos hε)))
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min (lt_min hδ₁ one_pos) hδ₂)
  rw [lt_min_iff] at hδ
  have hun : ∀ z ∈ D, ∀ q ∈ closedBall z δ, |g q - g z| ≤ ε / 2 := fun z hz q hq ↦ by
    rw [← Real.dist_eq, dist_comm]
    exact (hunif ((dist_comm z q).trans_lt ((mem_closedBall.1 hq).trans_lt hδ.2)) hz).le
  -- a small scale
  have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨k, hk1, hk2⟩ := (((tendsto_nhdsWithin_iff.2 ⟨by simpa using hpow.const_mul (d : ℝ),
    .of_forall fun k ↦ mem_Ioi.2 (by positivity)⟩).eventually hvar).and
      ((hpow.const_mul (M * d + (1 + √d))).eventually
        (gt_mem_nhds (by rwa [mul_zero] : _ < δ)))).exists
  -- the sum over the cylinders
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ℤ × (Fin d → ℤ) ↦
      parabolicDyadicCube k i.1 i.2 ∩ cthickening δ D) := fun i i' hii ↦
    Disjoint.mono inter_subset_left inter_subset_left (Set.disjoint_left.2 fun z hz hz' ↦
      hii (Prod.ext (index_eq_of_mem hz hz').1 (index_eq_of_mem hz hz').2))
  have hterm := fun i : ℤ × (Fin d → ℤ) ↦ volume_slopes_dyadicCube_le (δ := δ) hd hu k hk1 hg0 hε
    hk2.le hM hun i.1 i.2
  have hmeas : ∀ i : ℤ × (Fin d → ℤ),
      MeasurableSet (parabolicDyadicCube k i.1 i.2 ∩ cthickening δ D) := fun i ↦
    (measurableSet_parabolicDyadicCube k i.1 i.2).inter isClosed_cthickening.measurableSet
  set Q : ℤ × (Fin d → ℤ) → Set (ℝ × 𝔼 d) := fun i ↦ parabolicDyadicCube k i.1 i.2
  calc _ ≤ volume (⋃ i, {q : ℝ × 𝔼 d | ∃ z ∈ D ∩ Q i,
          SupportsPast a u z q.2 ∧ q.1 = u z - ⟪q.2, z.2⟫}) := by
        refine measure_mono fun q ⟨hq1, hq2⟩ ↦ ?_
        obtain ⟨z, hz, hz1, hz2⟩ := exists_supportsPast hu hinit hm hz₀ huz₀
          (mem_closedBall_zero_iff.1 hq2) hq1
        exact mem_iUnion.2 ⟨(⌊-z.1 * 4 ^ k⌋, fun i ↦ ⌊z.2 i * 2 ^ k⌋), z,
          ⟨hz, mem_parabolicDyadicCube_iff.2 ⟨rfl, fun i ↦ rfl⟩⟩, hz1, hz2⟩
    _ ≤ ∑' i, c * ∫⁻ z in Q i ∩ cthickening δ D, ENNReal.ofReal (g z + ε) ^ (d + 1) :=
        (measure_iUnion_le _).trans (tsum_le_tsum hterm)
    _ = c * ∫⁻ z in ⋃ i, Q i ∩ cthickening δ D, ENNReal.ofReal (g z + ε) ^ (d + 1) := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion hmeas hdisj]
    _ ≤ c * ∫⁻ z in cthickening (min δ₁ 1) D, ENNReal.ofReal (g z + ε) ^ (d + 1) := by
        gcongr
        exact iUnion_subset fun i ↦ inter_subset_right.trans (cthickening_mono hδ.1.le D)

/-- **The covering estimate.** Let `u ≥ 0` at the initial time and `u(z₀) = −m < 0`. If the
variation of the supporting functions at all small scales is controlled by a continuous function
`g ≥ 0`, then `m^{d+1} ≤ C ∫ g^{d+1}` over the deep contact set, `C = C(d)`. -/
theorem exists_pow_le_lintegral_deepContact (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b m M : ℝ) (u g : ℝ × (𝔼 d) → ℝ),
      ContinuousOn u (Icc a b ×ˢ closedBall 0 1) → (∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ u (a, y)) →
      0 < m → (∃ z₀ ∈ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1, u z₀ = -m) → 0 ≤ M → Continuous g →
      (∀ q, 0 ≤ g q) → (∀ᶠ r in 𝓝[>] (0 : ℝ), SupportVariation a b u m M g r) →
      ENNReal.ofReal m ^ (d + 1) ≤
        ENNReal.ofReal C * ∫⁻ z in deepContact a b u m, ENNReal.ofReal (g z) ^ (d + 1) := by
  refine ⟨4 ^ (d + 1) * (2 * d ^ (d + 2)), by positivity, ?_⟩
  rintro a b m M u g hu hinit hm ⟨z₀, hz₀, huz₀⟩ hM hg hg0 hvar
  have hDc : IsCompact (deepContact a b u m) := isCompact_deepContact hu
  set ω := volume (closedBall (0 : 𝔼 d) 1)
  have hω0 : ω ≠ 0 := (measure_closedBall_pos volume (0 : 𝔼 d) one_pos).ne'
  have hωt : ω ≠ ∞ := measure_closedBall_lt_top.ne
  have key := le_setLIntegral_of_cthickening_add (μ := volume) (d := d + 1)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt) hDc hDc.cthickening (self_subset_cthickening _)
    hg.continuousOn fun ε hε δ₁ hδ₁ ↦
      (volume_slopes_le_lintegral_cthickening hd hu hinit hm hz₀ huz₀ hM hg hg0 hvar hε hδ₁).trans
        (mul_le_mul_right (lintegral_mono_set (subset_inter
          (cthickening_mono (min_le_right _ _) _) (cthickening_mono (min_le_left _ _) _))) _)
  -- the measure of the set of all slopes and heights
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Measure.addHaar_closedBall' volume _ (by positivity), finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow (by positivity), ← mul_assoc, mul_right_comm _ ω,
    show -(3 * m / 8) - -(5 * m / 8) = m / 4 by ring, ← pow_succ',
    ENNReal.mul_le_mul_iff_left hω0 hωt] at key
  calc ENNReal.ofReal m ^ (d + 1)
      = ENNReal.ofReal (4 ^ (d + 1)) * ENNReal.ofReal (m / 4) ^ (d + 1) := by
        rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow, ← ENNReal.ofReal_mul (by norm_num),
          mul_div_cancel₀ _ (by norm_num)]
    _ ≤ _ := mul_le_mul_right key _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        rfl

end EllipticRegularity.Parabolic
