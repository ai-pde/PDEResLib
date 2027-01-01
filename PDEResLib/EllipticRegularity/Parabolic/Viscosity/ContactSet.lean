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
  set K : Set ((ℝ × 𝔼 d) × 𝔼 d) := (Icc a b ×ˢ closedBall 0 1) ×ˢ closedBall 0 (m / 4) with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have hcl : ∀ F : (ℝ × 𝔼 d) × (𝔼 d) → ℝ, ContinuousOn F K → IsClosed (K ∩ F ⁻¹' Iic 0) :=
    fun F hF ↦ hF.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Iic
  have hu1 : ContinuousOn (fun q : (ℝ × 𝔼 d) × 𝔼 d ↦ u q.1) K :=
    hu.comp continuous_fst.continuousOn fun q hq ↦ hq.1
  set P := (K ∩ (fun q ↦ u q.1 + m / 8) ⁻¹' Iic 0) ∩
    ⋂ s ∈ Icc a b, ⋂ y ∈ closedBall (0 : 𝔼 d) 1,
      K ∩ (fun q ↦ u q.1 + ⟪q.2, y - q.1.2⟫ - u (min s q.1.1, y)) ⁻¹' Iic 0 with hP
  have hPc : IsClosed P := by
    refine (hcl _ (hu1.add continuousOn_const)).inter
      (isClosed_iInter fun s ↦ isClosed_iInter fun hs ↦ isClosed_iInter fun y ↦
        isClosed_iInter fun hy ↦ hcl _ ((hu1.add (by fun_prop)).sub ?_))
    refine hu.comp (f := fun q : (ℝ × 𝔼 d) × 𝔼 d ↦ (min s q.1.1, y)) (by fun_prop) fun q hq ↦ ?_
    exact ⟨⟨le_min hs.1 hq.1.1.1, (min_le_left _ _).trans hs.2⟩, hy⟩
  have hPK : IsCompact P := hKc.of_isClosed_subset hPc fun q hq ↦ hq.1.1
  convert hPK.image continuous_fst using 1
  ext z
  constructor
  · rintro ⟨hz, hzm, p, hp, hs⟩
    have hq : ((z, p) : (ℝ × 𝔼 d) × 𝔼 d) ∈ K := ⟨hz, mem_closedBall_zero_iff.2 hp⟩
    refine ⟨(z, p), ⟨⟨hq, by simpa using by linarith⟩, ?_⟩, rfl⟩
    simp only [mem_iInter]
    refine fun s hs' y hy ↦ ⟨hq, ?_⟩
    have := hs (min s z.1) ⟨le_min hs'.1 hz.1.1, min_le_right _ _⟩ y hy
    simpa using this
  · rintro ⟨⟨z, p⟩, ⟨⟨hq, hqm⟩, hq2⟩, rfl⟩
    simp only [mem_iInter] at hq2
    refine ⟨hq.1, ?_, p, mem_closedBall_zero_iff.1 hq.2, fun s hs y hy ↦ ?_⟩
    · have : u z + m / 8 ≤ 0 := hqm
      linarith
    · have := (hq2 s ⟨hs.1, hs.2.trans hq.1.1.2⟩ y hy).2
      simp only [mem_preimage, mem_Iic, min_eq_left hs.2] at this
      linarith

/-- **Slopes reach contact points.** Let `u ≥ 0` on the parabolic boundary and `u(z₀) = −m < 0`.
Every function `⟪p, y⟫ + h` with `|p| ≤ m/4` and `−5m/8 ≤ h ≤ −3m/8` supports `u` from the past at a
point of the deep contact set: at the first time at which its graph meets that of `u`. -/
theorem exists_supportsPast (hu : ContinuousOn u (Icc a b ×ˢ closedBall 0 1))
    (hinit : ∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ u (a, y)) (hm : 0 < m) {z₀ : ℝ × 𝔼 d}
    (hz₀ : z₀ ∈ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1) (huz₀ : u z₀ = -m) {p : 𝔼 d} {h : ℝ}
    (hp : ‖p‖ ≤ m / 4) (hh : h ∈ Icc (-(5 * m / 8)) (-(3 * m / 8))) :
    ∃ z ∈ deepContact a b u m, SupportsPast a u z p ∧ h = u z - ⟪p, z.2⟫ := by
  have hin : ∀ y ∈ closedBall (0 : 𝔼 d) 1, |⟪p, y⟫| ≤ m / 4 := fun y hy ↦ by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖p‖ * ‖y‖ ≤ m / 4 * 1 :=
          mul_le_mul hp (mem_closedBall_zero_iff.1 hy) (norm_nonneg _) (by positivity)
      _ = m / 4 := mul_one _
  set F : ℝ × (𝔼 d) → ℝ := fun z ↦ u z - ⟪p, z.2⟫ - h with hF
  have hFc : ContinuousOn F (Icc a b ×ˢ closedBall 0 1) :=
    (hu.sub (by fun_prop)).sub continuousOn_const
  have hKc : IsCompact (Icc a b ×ˢ closedBall (0 : 𝔼 d) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hZ : IsCompact (Icc a b ×ˢ closedBall (0 : 𝔼 d) 1 ∩ F ⁻¹' Iic 0) :=
    hKc.of_isClosed_subset (hFc.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Iic)
      inter_subset_left
  obtain ⟨z, ⟨hzK, hz0⟩, hzmin⟩ := hZ.exists_isMinOn ⟨z₀, hz₀, by
    have := abs_le.1 (hin z₀.2 hz₀.2)
    simp only [mem_preimage, mem_Iic, hF, huz₀]
    linarith [hh.1, this.1]⟩ continuous_fst.continuousOn
  have hz0' : F z ≤ 0 := hz0
  have hbefore : ∀ s ∈ Ico a z.1, ∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 < F (s, y) := by
    intro s hs y hy
    by_contra hcon
    exact absurd (hzmin (a := (s, y)) ⟨⟨⟨hs.1, hs.2.le.trans hzK.1.2⟩, hy⟩, not_lt.1 hcon⟩)
      (not_le.2 hs.2)
  have haz : a < z.1 := by
    refine lt_of_le_of_ne hzK.1.1 fun hcon ↦ ?_
    have h1 := hinit z.2 hzK.2
    rw [hcon] at h1
    have h2 := abs_le.1 (hin z.2 hzK.2)
    simp only [hF] at hz0'
    have h3 : u (z.1, z.2) = u z := rfl
    linarith [hh.2, h2.2]
  have hall : ∀ s ∈ Icc a z.1, ∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ F (s, y) := by
    intro s hs y hy
    rcases hs.2.lt_or_eq with hlt | rfl
    · exact (hbefore s ⟨hs.1, hlt⟩ y hy).le
    have h1 : ContinuousOn (fun s ↦ F (s, y)) (Icc a z.1) :=
      hFc.comp (by fun_prop) fun s hs' ↦ ⟨⟨hs'.1, hs'.2.trans hzK.1.2⟩, hy⟩
    have h2 := (h1 z.1 ⟨haz.le, le_rfl⟩).mono Ico_subset_Icc_self
    have : (𝓝[Ico a z.1] z.1).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT haz]
      infer_instance
    exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun s hs' ↦ (hbefore s hs' y hy).le)
  have hz1 : F z = 0 := le_antisymm hz0' (hall z.1 ⟨haz.le, le_rfl⟩ z.2 hzK.2)
  have hz2 : u z = ⟪p, z.2⟫ + h := by simp only [hF] at hz1; linarith
  have hsupp : SupportsPast a u z p := fun s hs y hy ↦ by
    have := hall s hs y hy
    simp only [hF] at this
    rw [inner_sub_right]
    linarith
  refine ⟨z, ⟨hzK, ?_, p, hp, hsupp⟩, hsupp, by linarith⟩
  linarith [(abs_le.1 (hin z.2 hzK.2)).2, hh.2]

/-- Deep contact points stay away from the parabolic boundary. -/
theorem exists_forall_deepContact (hu : ContinuousOn u (Icc a b ×ˢ closedBall 0 1))
    (hinit : ∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ u (a, y))
    (hlat : ∀ s ∈ Icc a b, ∀ y ∈ sphere (0 : 𝔼 d) 1, 0 ≤ u (s, y)) (hm : 0 < m) :
    ∃ δ > 0, ∀ z ∈ deepContact a b u m, a + δ ≤ z.1 ∧ ‖z.2‖ + δ ≤ 1 := by
  rcases (deepContact a b u m).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨z, hz, hmin⟩ := (isCompact_deepContact (m := m) hu).exists_isMinOn hne
    (f := fun z ↦ min (z.1 - a) (1 - ‖z.2‖)) (by fun_prop)
  refine ⟨min (z.1 - a) (1 - ‖z.2‖), lt_min ?_ ?_, fun w hw ↦ ?_⟩
  · refine sub_pos.2 (lt_of_le_of_ne hz.1.1.1 fun hcon ↦ ?_)
    have h1 := hinit z.2 hz.1.2
    rw [hcon] at h1
    have h3 : u (z.1, z.2) = u z := rfl
    linarith [hz.2.1]
  · refine sub_pos.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.1.2) fun hcon ↦ ?_)
    have h1 := hlat z.1 hz.1.1 z.2 (mem_sphere_zero_iff_norm.2 hcon)
    have h3 : u (z.1, z.2) = u z := rfl
    linarith [hz.2.1]
  · have h0 : min (z.1 - a) (1 - ‖z.2‖) ≤ min (w.1 - a) (1 - ‖w.2‖) := hmin hw
    have h1 := le_min_iff.1 h0
    constructor <;> linarith [h1.1, h1.2]

/-! ### The covering -/

/-- The measure of a set of heights and slopes which vary little around those of one affine
function. -/
theorem volume_le_of_slopes {S : Set (ℝ × 𝔼 d)} {p₀ x₀ : 𝔼 d} {c σ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hS : ∀ q ∈ S, ‖q.2 - p₀‖ ≤ ρ ∧ |q.1 + ⟪q.2, x₀⟫ - c| ≤ σ) :
    volume S ≤
      ENNReal.ofReal (2 * σ) * (ENNReal.ofReal ρ ^ d * volume (closedBall (0 : 𝔼 d) 1)) := by
  set T : Set (ℝ × 𝔼 d) := {q | ‖q.2 - p₀‖ ≤ ρ ∧ |q.1 + ⟪q.2, x₀⟫ - c| ≤ σ} with hT
  have h1 : Continuous fun q : ℝ × 𝔼 d ↦ ‖q.2 - p₀‖ := by fun_prop
  have h2 : Continuous fun q : ℝ × 𝔼 d ↦ |q.1 + ⟪q.2, x₀⟫ - c| := by fun_prop
  have hTm : MeasurableSet T :=
    ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)).measurableSet
  refine (measure_mono (t := T) hS).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTm]
  calc ∫⁻ y, volume ((fun x ↦ (x, y)) ⁻¹' T)
      ≤ ∫⁻ y, (closedBall p₀ ρ).indicator (fun _ ↦ ENNReal.ofReal (2 * σ)) y := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ closedBall p₀ ρ
        · rw [indicator_of_mem hy]
          calc volume ((fun x ↦ (x, y)) ⁻¹' T)
              ≤ volume (Icc (c - ⟪y, x₀⟫ - σ) (c - ⟪y, x₀⟫ + σ)) := by
                refine measure_mono fun s hs ↦ ?_
                have h1 := abs_le.1 hs.2
                constructor <;> linarith [h1.1, h1.2]
            _ = _ := by
                rw [Real.volume_Icc]
                congr 1
                ring
        · rw [indicator_of_notMem hy, nonpos_iff_eq_zero]
          convert measure_empty (μ := (volume : Measure ℝ))
          refine eq_empty_of_forall_notMem fun s hs ↦ hy ?_
          rw [mem_closedBall, dist_eq_norm]
          exact hs.1
    _ = _ := by
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
          Measure.addHaar_closedBall' volume p₀ hρ, finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow hρ]

/-- The measure of a parabolic dyadic cylinder. -/
theorem volume_parabolicDyadicCube (k : ℕ) (j : ℤ) (n : Fin d → ℤ) :
    volume (parabolicDyadicCube k j n) = ENNReal.ofReal ((2 ^ k)⁻¹ ^ (d + 2)) := by
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [parabolicDyadicCube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
    volume_dyadicCube, ← ENNReal.ofReal_mul (by
      rw [← sub_div]
      exact div_nonneg (by linarith) (by positivity))]
  congr 1
  rw [h4, pow_add]
  field_simp
  ring

/-- The bound on the variation of the supporting functions used in the covering: the slopes and
heights of two of them in a cylinder of size `r` differ by at most `A r` and `A r²`, for every upper
bound `A` of the function `g` near the cylinder. -/
def SupportVariation (a b : ℝ) (u : ℝ × (𝔼 d) → ℝ) (m M : ℝ) (g : ℝ × (𝔼 d) → ℝ) (r : ℝ) : Prop :=
  ∀ z₀ ∈ deepContact a b u m, ∀ z₁ ∈ deepContact a b u m, ∀ p₀ p₁ : 𝔼 d,
    SupportsPast a u z₀ p₀ → SupportsPast a u z₁ p₁ → z₁.1 ∈ Icc (z₀.1 - r ^ 2) z₀.1 →
    ‖z₁.2 - z₀.2‖ ≤ r → ∀ A : ℝ, (∀ q ∈ closedBall z₀ (M * r), g q ≤ A) →
      ‖p₁ - p₀‖ ≤ A * r ∧ |u z₁ + ⟪p₁, z₀.2 - z₁.2⟫ - u z₀| ≤ A * r ^ 2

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
  set D := deepContact a b u m with hD
  set Q := parabolicDyadicCube k j n with hQ
  set s : ℝ := (2 ^ k)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  set r : ℝ := d * s with hr
  have hr0 : 0 < r := by positivity
  rcases (D ∩ closure Q).eq_empty_or_nonempty with he | hne
  · refine (measure_mono_null (t := ∅) ?_ measure_empty).trans_le bot_le
    rintro q ⟨z, hz, -⟩
    exact (he ▸ (⟨hz.1, subset_closure hz.2⟩ : z ∈ D ∩ closure Q) : z ∈ (∅ : Set _))
  -- the contact point with the latest time
  obtain ⟨z₀, ⟨hz₀, hz₀Q⟩, hmax⟩ := ((isCompact_deepContact (m := m) hu).inter_right
    isClosed_closure).exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨p₀, -, hp₀⟩ := hz₀.2.2
  have hdist : ∀ z ∈ Q, dist z z₀ ≤ (1 + √d) * s := fun z hz ↦ by
    have : closure Q ⊆ closedBall z ((1 + √d) * s) := closure_minimal (fun w hw ↦ by
      have := dist_le_of_mem_parabolicDyadicCube hw hz
      rwa [one_div, inv_pow] at this) isClosed_closedBall
    rw [dist_comm]
    exact this hz₀Q
  have hMd : 0 ≤ M * d * s := by positivity
  have hQδ : ∀ z ∈ Q, z ∈ closedBall z₀ δ := fun z hz ↦
    (hdist z hz).trans (le_trans (by linarith) hMδ)
  set A : ℝ := g z₀ + ε / 2 with hA
  have hA0 : 0 < A := by linarith [hg0 z₀]
  have hsub : ∀ q ∈ {q : ℝ × 𝔼 d | ∃ z ∈ D ∩ Q, SupportsPast a u z q.2 ∧ q.1 = u z - ⟪q.2, z.2⟫},
      ‖q.2 - p₀‖ ≤ A * r ∧ |q.1 + ⟪q.2, z₀.2⟫ - u z₀| ≤ A * r ^ 2 := by
    rintro q ⟨z, ⟨hzD, hzQ⟩, hsupp, hq⟩
    have htime : z₀.1 - z.1 ≤ r ^ 2 := by
      have h1 : closure Q ⊆ {w | w.1 - z.1 ≤ s ^ 2} := by
        refine closure_minimal (fun w hw ↦ ?_) (isClosed_le (by fun_prop) continuous_const)
        have h2 := hw.1.2
        have h3 := hzQ.1.1
        have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
        have h5 : s ^ 2 = -(j : ℝ) / 4 ^ k - -((j : ℝ) + 1) / 4 ^ k := by
          rw [hs, h4]
          field_simp
          ring
        simp only [mem_ofPred_eq]
        linarith
      have h2 : z₀.1 - z.1 ≤ s ^ 2 := h1 hz₀Q
      have h3 : s ^ 2 ≤ r ^ 2 := by
        gcongr
        exact le_mul_of_one_le_left hs0.le hd1
      linarith
    have hspace : ‖z.2 - z₀.2‖ ≤ r := by
      have h1 : closure Q ⊆ {w | ‖z.2 - w.2‖ ≤ d * s} := by
        refine closure_minimal (fun w hw ↦ ?_) (isClosed_le (by fun_prop) continuous_const)
        have := norm_sub_le_of_mem_dyadicCube hzQ.2 hw.2
        simpa [hs, div_eq_mul_inv] using this
      exact h1 hz₀Q
    have h1 := hvar z₀ hz₀ z hzD p₀ q.2 hp₀ hsupp ⟨by linarith, hmax ⟨hzD, subset_closure hzQ⟩⟩
      hspace A fun w hw ↦ by
        have h2 := abs_le.1 (hunif z₀ hz₀ w (closedBall_subset_closedBall (le_trans (by
          have : 0 ≤ (1 + √d) * s := by positivity
          rw [hr]
          linarith) hMδ) hw))
        linarith [h2.2]
    refine ⟨h1.1, ?_⟩
    rw [hq]
    convert h1.2 using 2
    rw [inner_sub_right]
    ring
  refine (volume_le_of_slopes (by positivity) hsub).trans ?_
  have hint : ENNReal.ofReal A ^ (d + 1) * volume Q ≤
      ∫⁻ z in Q ∩ cthickening δ D, ENNReal.ofReal (g z + ε) ^ (d + 1) := by
    have h1 : Q ∩ cthickening δ D = Q := inter_eq_left.2 fun z hz ↦
      mem_cthickening_of_dist_le z z₀ δ D hz₀ (hQδ z hz)
    rw [h1, ← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_parabolicDyadicCube k j n) fun z hz ↦ ?_
    have h2 := abs_le.1 (hunif z₀ hz₀ z (hQδ z hz))
    gcongr
    linarith [h2.1]
  calc ENNReal.ofReal (2 * (A * r ^ 2)) *
        (ENNReal.ofReal (A * r) ^ d * volume (closedBall (0 : 𝔼 d) 1))
      = ENNReal.ofReal (2 * d ^ (d + 2)) * volume (closedBall (0 : 𝔼 d) 1) *
          (ENNReal.ofReal A ^ (d + 1) * volume Q) := by
        rw [hQ, volume_parabolicDyadicCube, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_pow hA0.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_right_comm (ENNReal.ofReal (2 * _)),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [hr, ← hs]
        ring_nf
    _ ≤ _ := by gcongr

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
  set P : Set (ℝ × 𝔼 d) := Icc (-(5 * m / 8)) (-(3 * m / 8)) ×ˢ closedBall 0 (m / 4)
  set D := deepContact a b u m with hD
  have hDc : IsCompact D := isCompact_deepContact hu
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * d ^ (d + 2)) * volume (closedBall (0 : 𝔼 d) 1)
  set N := cthickening 1 D
  have hNc : IsCompact N := hDc.cthickening
  have hDN : D ⊆ N := self_subset_cthickening D
  -- uniform continuity near the contact set
  obtain ⟨δ₂, hδ₂, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hNc.uniformContinuousOn_of_continuous hg.continuousOn) (ε / 2) (by positivity)
  set δ := min δ₁ (min (δ₂ / 2) 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ min δ₁ 1 := le_min (min_le_left _ _) hδ1
  have hδ2 : δ < δ₂ := by
    have : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hun : ∀ z ∈ D, ∀ q ∈ closedBall z δ, |g q - g z| ≤ ε / 2 := fun z hz q hq ↦
    (hunif q (mem_cthickening_of_dist_le q z 1 D hz ((mem_closedBall.1 hq).trans hδ1)) z
      (hDN hz) ((mem_closedBall.1 hq).trans_lt hδ2)).le
  -- a small scale
  have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h2 : ∀ᶠ k : ℕ in atTop, SupportVariation a b u m M g (d * (2 ^ k)⁻¹) :=
    (tendsto_nhdsWithin_iff.2 ⟨by simpa using hpow.const_mul (d : ℝ),
      .of_forall fun k ↦ mem_Ioi.2 (by positivity)⟩).eventually hvar
  have h3 : ∀ᶠ k : ℕ in atTop, (M * d + (1 + √d)) * ((2 : ℝ) ^ k)⁻¹ < δ := by
    have := hpow.const_mul (M * d + (1 + √d))
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hδ0)
  obtain ⟨k, hk1, hk2⟩ := (h2.and h3).exists
  -- the sum over the cylinders
  set Q : ℤ × (Fin d → ℤ) → Set (ℝ × 𝔼 d) := fun i ↦ parabolicDyadicCube k i.1 i.2 with hQ
  have hcov : P ⊆ ⋃ i, {q : ℝ × 𝔼 d | ∃ z ∈ D ∩ Q i,
      SupportsPast a u z q.2 ∧ q.1 = u z - ⟪q.2, z.2⟫} := by
    rintro q ⟨hq1, hq2⟩
    obtain ⟨z, hz, hz1, hz2⟩ := exists_supportsPast hu hinit hm hz₀ huz₀
      (mem_closedBall_zero_iff.1 hq2) hq1
    exact mem_iUnion.2 ⟨(⌊-z.1 * 4 ^ k⌋, fun i ↦ ⌊z.2 i * 2 ^ k⌋), z,
      ⟨hz, mem_parabolicDyadicCube_iff.2 ⟨rfl, fun i ↦ rfl⟩⟩, hz1, hz2⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ Q i ∩ cthickening δ D) := by
    intro i i' hii
    refine Disjoint.mono inter_subset_left inter_subset_left (Set.disjoint_left.2 ?_)
    intro z hz hz'
    obtain ⟨h4, h5⟩ := index_eq_of_mem hz hz'
    exact hii (Prod.ext h4 h5)
  have hterm : ∀ i, volume {q : ℝ × 𝔼 d | ∃ z ∈ D ∩ Q i,
      SupportsPast a u z q.2 ∧ q.1 = u z - ⟪q.2, z.2⟫} ≤
        c * ∫⁻ z in Q i ∩ cthickening δ D, ENNReal.ofReal (g z + ε) ^ (d + 1) := fun i ↦
    volume_slopes_dyadicCube_le (M := M) (g := g) (ε := ε) (δ := δ) hd hu k hk1 hg0 hε hk2.le hM
      hun i.1 i.2
  have hmeas : ∀ i, MeasurableSet (Q i ∩ cthickening δ D) := fun i ↦
    (measurableSet_parabolicDyadicCube k i.1 i.2).inter isClosed_cthickening.measurableSet
  clear_value Q c δ
  calc volume P ≤ ∑' i, volume {q : ℝ × 𝔼 d | ∃ z ∈ D ∩ Q i,
          SupportsPast a u z q.2 ∧ q.1 = u z - ⟪q.2, z.2⟫} :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ ≤ ∑' i, c * ∫⁻ z in Q i ∩ cthickening δ D, ENNReal.ofReal (g z + ε) ^ (d + 1) :=
        tsum_le_tsum hterm
    _ = c * ∫⁻ z in ⋃ i, Q i ∩ cthickening δ D, ENNReal.ofReal (g z + ε) ^ (d + 1) := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion hmeas hdisj]
    _ ≤ c * ∫⁻ z in cthickening (min δ₁ 1) D, ENNReal.ofReal (g z + ε) ^ (d + 1) := by
        gcongr
        exact iUnion_subset fun i ↦ inter_subset_right.trans (cthickening_mono hδ3 D)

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
  set D := deepContact a b u m with hD
  have hDc : IsCompact D := isCompact_deepContact hu
  set ω := volume (closedBall (0 : 𝔼 d) 1)
  have hω0 : ω ≠ 0 := (measure_closedBall_pos volume (0 : 𝔼 d) one_pos).ne'
  have hωt : ω ≠ ∞ := measure_closedBall_lt_top.ne
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * d ^ (d + 2)) * ω
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt
  -- the measure of the set of all slopes and heights
  set P : Set (ℝ × 𝔼 d) := Icc (-(5 * m / 8)) (-(3 * m / 8)) ×ˢ closedBall 0 (m / 4) with hP
  have hPv : volume P = ENNReal.ofReal (m / 4) ^ (d + 1) * ω := by
    rw [hP, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Measure.addHaar_closedBall' volume _ (by positivity), finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow (by positivity), pow_succ', mul_assoc]
    congr 2
    ring
  obtain ⟨B, hB⟩ := hDc.bddAbove_image hg.continuousOn
  have key : volume P ≤ c * ∫⁻ z in D, ENNReal.ofReal (g z) ^ (d + 1) := by
    refine le_setLIntegral_of_add hc hDc.measurableSet hDc.measure_lt_top.ne hg.continuousOn
      (B := B) (fun y hy ↦ hB ⟨y, hy, rfl⟩) fun ε hε ↦ ?_
    -- a bounded neighbourhood, on which the integrand is integrable
    set N := cthickening 1 D
    have hNc : IsCompact N := hDc.cthickening
    have hψ : ∫⁻ z, N.indicator (fun z ↦ ENNReal.ofReal (g z + ε) ^ (d + 1)) z ≠ ∞ := by
      obtain ⟨B', hB'⟩ := hNc.bddAbove_image hg.continuousOn
      rw [lintegral_indicator hNc.measurableSet]
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in N, ENNReal.ofReal (B' + ε) ^ (d + 1)) ?_
        (setLIntegral_mono' hNc.measurableSet fun y hy ↦ ?_)
      · rw [setLIntegral_const]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hNc.measure_lt_top.ne
      · gcongr
        exact hB' ⟨y, hy, rfl⟩
    have hDN : D ⊆ N := self_subset_cthickening D
    have h1 : volume P ≤ c * ∫⁻ z in D,
        N.indicator (fun z ↦ ENNReal.ofReal (g z + ε) ^ (d + 1)) z := by
      refine le_setLIntegral_of_cthickening hc hDc.isClosed hψ fun δ₁ hδ₁ ↦ ?_
      refine (volume_slopes_le_lintegral_cthickening hd hu hinit hm hz₀ huz₀ hM hg hg0 hvar hε
        hδ₁).trans (mul_le_mul_right ?_ c)
      calc ∫⁻ z in cthickening (min δ₁ 1) D, ENNReal.ofReal (g z + ε) ^ (d + 1)
          = ∫⁻ z in cthickening (min δ₁ 1) D,
              N.indicator (fun z ↦ ENNReal.ofReal (g z + ε) ^ (d + 1)) z :=
            setLIntegral_congr_fun isClosed_cthickening.measurableSet fun z hz ↦
              (indicator_of_mem (s := N) (cthickening_mono (min_le_right _ _) D hz)
                (fun z ↦ ENNReal.ofReal (g z + ε) ^ (d + 1))).symm
        _ ≤ _ := lintegral_mono_set (cthickening_mono (min_le_left _ _) D)
    rwa [setLIntegral_congr_fun hDc.measurableSet
      (fun z hz ↦ indicator_of_mem (hDN hz) _)] at h1
  rw [hPv] at key
  have h1 : ENNReal.ofReal (m / 4) ^ (d + 1) ≤
      ENNReal.ofReal (2 * d ^ (d + 2)) * ∫⁻ z in D, ENNReal.ofReal (g z) ^ (d + 1) := by
    refine (ENNReal.mul_le_mul_iff_left hω0 hωt).1 (key.trans_eq ?_)
    ring
  calc ENNReal.ofReal m ^ (d + 1)
      = ENNReal.ofReal (4 ^ (d + 1)) * ENNReal.ofReal (m / 4) ^ (d + 1) := by
        rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (4 ^ (d + 1)) * (ENNReal.ofReal (2 * d ^ (d + 2)) *
          ∫⁻ z in D, ENNReal.ofReal (g z) ^ (d + 1)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end EllipticRegularity.Parabolic
