import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.Barrier
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.ABP
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The nonlocal ABP estimate and the basic measure estimate

Caffarelli–Silvestre (CPAM 2009), §7 and Lemma 9.1, in the coordinates of the ABP engine
(`Foundations/Mechanisms/ABP.lean`: contact points in `B_1`, convex envelope on `B_3`):

* `pinch_of_ring` — CS Lemma 7.4: if the convex envelope exceeds a supporting plane by more than `h`
  only on a small part of the ring `B_r ∖ B_{r/2}`, it is pinched within `h` on `B_{r/2}` (via a
  supporting half-space of a sublevel set, `geometric_hahn_banach_point_open`);
* `exists_good_rings` — CS Lemma 7.1 (ring lemma), in a two-ring form: from
  `(2 − σ) ∫ h |y|^{−d−σ} ≤ F` over dyadic annuli, two rings `k` and `k + 5` are good;
* `contact_integral_le` — the viscosity inequality at a contact point, tested with
  "supporting plane + barrier", gives that integral bound with `F = (ε₀ − 𝓜⁻Φ(x))/λ`;
* `pinched_radius` — pinching on `B_{12ρ}` and density of `{u ≤ M}` in `B_ρ`;
* `abp_measure_estimate` — CS Lemma 9.1: Vitali covering of the contact set, the covering bound
  `ofReal_pow_le_tsum_of_cover`, and the sum split into cores near / away from `B_{ρ₁}`.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), §7 and Lemma 9.1.
-/

open MeasureTheory Metric Set Geometry
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Pinching from a small bad set (CS Lemma 7.4) -/

/-- **Pinching from the ring.** Let `Γ` be convex and continuous on `B_3`, supported at `x` by
`ℓ(y) = Γ x + ⟪ξ, y − x⟫` (any affine function), `B_r(x) ⊆ B_3`,
`h ≥ 0`. If the set of `y` in the ring
`B_r(x) ∖ B_{r/2}(x)` where `Γ > ℓ + h` has measure less than `|B_{r/4}|`, then `Γ ≤ ℓ + h` on
`B_{r/2}(x)`. (Otherwise a supporting half-space of a sublevel set of `Γ − ℓ` at a bad point of
`B_{r/2}(x)` contains a ball of radius `r/4` in the ring.) -/
theorem pinch_of_ring {Γ : E → ℝ} (hΓ : ConvexOn ℝ (ball 0 3) Γ)
    (hΓc : ContinuousOn Γ (ball 0 3)) {x ξ : E} {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hxr : ball x r ⊆ ball 0 3)
    (hsmall : volume {y | y ∈ ball x r ∧ r / 2 ≤ ‖y - x‖ ∧ Γ x + ⟪ξ, y - x⟫ + h < Γ y} <
      volume (ball (0 : E) (r / 4))) :
    ∀ z ∈ ball x (r / 2), Γ z ≤ Γ x + ⟪ξ, z - x⟫ + h := by
  intro z hz
  by_contra hbad
  rw [not_le] at hbad
  set G : E → ℝ := fun y ↦ Γ y - ⟪ξ, y⟫
  have hGc : ConvexOn ℝ (ball 0 3) G :=
    hΓ.sub (((innerSL ℝ ξ : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ).concaveOn (convex_ball 0 3))
  have hGcont : ContinuousOn G (ball 0 3) := hΓc.sub (by fun_prop)
  set S := {y | y ∈ ball (0 : E) 3 ∧ G y < G z}
  have hSconv : Convex ℝ S := hGc.convex_lt _
  have hSopen : IsOpen S := by
    have := hGcont.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := G z))
    simpa [S, Set.preimage, Set.inter_def] using this
  have hzS : z ∉ S := fun h ↦ lt_irrefl _ h.2
  have hx3 : x ∈ ball (0 : E) 3 := hxr (mem_ball_self hr)
  have hxS : x ∈ S := by
    refine ⟨hx3, ?_⟩
    simp only [G]
    have : ⟪ξ, z - x⟫ = ⟪ξ, z⟫ - ⟪ξ, x⟫ := inner_sub_right _ _ _
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hSconv hSopen hzS
  set ν : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfν : ∀ y, f y = ⟪ν, y⟫ := fun y ↦ (InnerProductSpace.toDual_symm_apply).symm
  have hν : ν ≠ 0 := by
    intro h0
    have := hf x hxS
    rw [hfν, hfν, h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hνpos : 0 < ‖ν‖ := norm_pos_iff.2 hν
  set c : E := x - (3 * r / 4 / ‖ν‖) • ν
  have hsub : ball c (r / 4) ⊆
      {y | y ∈ ball x r ∧ r / 2 ≤ ‖y - x‖ ∧ Γ x + ⟪ξ, y - x⟫ + h < Γ y} := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hcx : ‖c - x‖ = 3 * r / 4 := by
      simp only [c, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg
        (by positivity : (0 : ℝ) ≤ 3 * r / 4 / ‖ν‖)]
      field_simp
    have hyx1 : ‖y - x‖ < r := by
      calc ‖y - x‖ = ‖(y - c) + (c - x)‖ := by congr 1; abel
        _ ≤ ‖y - c‖ + ‖c - x‖ := norm_add_le _ _
        _ < r := by rw [hcx]; linarith
    have hyx2 : r / 2 ≤ ‖y - x‖ := by
      have : ‖c - x‖ ≤ ‖c - y‖ + ‖y - x‖ := by
        calc ‖c - x‖ = ‖(c - y) + (y - x)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      rw [hcx, norm_sub_rev] at this; linarith
    have hy3 : y ∈ ball (0 : E) 3 := hxr (by rw [mem_ball, dist_eq_norm]; exact hyx1)
    -- `f y < f z`, so `y ∉ S`
    have hfyz : f y < f z := by
      rw [hfν, hfν]
      have h1 : ⟪ν, y⟫ = ⟪ν, x⟫ - 3 * r / 4 * ‖ν‖ + ⟪ν, y - c⟫ := by
        have : y = x - (3 * r / 4 / ‖ν‖) • ν + (y - c) := by simp [c]
        conv_lhs => rw [this]
        rw [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      have h2 : ⟪ν, y - c⟫ < r / 4 * ‖ν‖ :=
        (real_inner_le_norm _ _).trans_lt (by have := mul_lt_mul_of_pos_left hy hνpos; linarith)
      have h3 : ⟪ν, x⟫ - r / 2 * ‖ν‖ < ⟪ν, z⟫ := by
        have hzx : ‖z - x‖ < r / 2 := by rw [← dist_eq_norm]; exact hz
        have : -⟪ν, z - x⟫ ≤ ‖ν‖ * ‖z - x‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        rw [inner_sub_right] at this
        nlinarith
      linarith
    have hyS : y ∉ S := fun hyS ↦ lt_asymm (hf y hyS) hfyz
    have hGy : G z ≤ G y := by
      by_contra hlt; exact hyS ⟨hy3, not_le.1 hlt⟩
    refine ⟨by rw [mem_ball, dist_eq_norm]; exact hyx1, hyx2, ?_⟩
    simp only [G] at hGy
    rw [inner_sub_right] at hbad ⊢
    linarith
  have := (measure_mono hsub).trans_lt hsmall
  rw [Measure.addHaar_ball_of_pos _ _ (by positivity : 0 < r / 4),
    Measure.addHaar_ball_of_pos _ _ (by positivity : 0 < r / 4)] at this
  exact lt_irrefl _ this

/-! ### The ring lemma (CS Lemma 7.1) -/

variable (d) in
/-- **The ring lemma** (CS Lemma 7.1, in the two-ring form needed for the covering): if
`(2 − σ) ∫_{r₀ 2^{−K} ≤ |y| < r₀} h |y|^{−d−σ} ≤ F` for all `K`, then there is `k` such that on
both rings `k` and `k + 5` the set `{h > C_r F r_j²}` has measure `< ε |B_1| r_j^d`. -/
theorem exists_good_rings {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ (σ F : ℝ) (h : E → ℝ), 0 < σ → σ < 2 → 0 < F → (∀ y, 0 ≤ h y) →
      ContinuousOn h (ball 0 r₀) →
      (∀ K : ℕ, ENNReal.ofReal (2 - σ) *
        ∫⁻ y in dyAnnulus d r₀ K, ENNReal.ofReal (h y * nlKernel d σ y) ≤ ENNReal.ofReal F) →
      ∃ k : ℕ, ∀ j ∈ ({k, k + 5} : Set ℕ),
        volume {y | y ∈ dyRing d r₀ j ∧ Cr * F * (r₀ / 2 ^ j) ^ 2 < h y} <
          ENNReal.ofReal (ε * volume.real (ball (0 : E) 1) * (r₀ / 2 ^ j) ^ d) := by
  set ω := volume.real (ball (0 : E) 1)
  have hω : 0 < ω := volume_real_ball_pos d
  refine ⟨2 ^ 15 / (ε * ω * r₀ ^ 2), by positivity, ?_⟩
  intro σ F h hσ0 hσ2 hF h0 hcont hint
  set Cr : ℝ := 2 ^ 15 / (ε * ω * r₀ ^ 2) with hCr
  set t : ℝ := 2 - σ with ht_def
  have ht : 0 < t := by linarith
  by_contra hcon
  push Not at hcon
  -- every pair contains a bad ring
  have hbad : ∀ k : ℕ, ∃ j ∈ ({k, k + 5} : Set ℕ),
      ENNReal.ofReal (ε * ω * (r₀ / 2 ^ j) ^ d) ≤
        volume {y | y ∈ dyRing d r₀ j ∧ Cr * F * (r₀ / 2 ^ j) ^ 2 < h y} := hcon
  set I : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ y in dyRing d r₀ j, ENNReal.ofReal (h y * nlKernel d σ y)
  -- a bad ring carries a definite amount of the integral
  have hring : ∀ j : ℕ, ENNReal.ofReal (ε * ω * (r₀ / 2 ^ j) ^ d) ≤
      volume {y | y ∈ dyRing d r₀ j ∧ Cr * F * (r₀ / 2 ^ j) ^ 2 < h y} →
      ENNReal.ofReal (Cr * F * ε * ω * (r₀ / 2 ^ j) ^ t) ≤ I j := by
    intro j hj
    set rj := r₀ / 2 ^ j
    have hrj : 0 < rj := by positivity
    set S := {y | y ∈ dyRing d r₀ j ∧ Cr * F * rj ^ 2 < h y}
    have hSring : S ⊆ dyRing d r₀ j := fun y hy ↦ hy.1
    have hSmeas : MeasurableSet S := by
      have hsub : dyRing d r₀ j ⊆ ball (0 : E) r₀ := fun y hy ↦ by
        rw [mem_ball_zero_iff]
        exact hy.2.trans_le (div_le_self hr₀.le (one_le_pow₀ (by norm_num)))
      have hopen : IsOpen (ball (0 : E) r₀ ∩ h ⁻¹' Ioi (Cr * F * rj ^ 2)) :=
        hcont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
      convert (measurableSet_dyRing r₀ j).inter hopen.measurableSet using 1
      ext y
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hlow : ∀ y ∈ S, Cr * F * rj ^ 2 * rj ^ (-((d : ℝ) + σ)) ≤ h y * nlKernel d σ y := by
      intro y hy
      have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy.1.1
      have hk : rj ^ (-((d : ℝ) + σ)) ≤ nlKernel d σ y :=
        Real.rpow_le_rpow_of_nonpos hy0 hy.1.2.le (by linarith [hσ0])
      exact mul_le_mul hy.2.le hk (by positivity) (h0 y)
    have h1 : ∫⁻ y in S, ENNReal.ofReal (Cr * F * rj ^ 2 * rj ^ (-((d : ℝ) + σ))) ≤ I j := by
      refine le_trans ?_ (lintegral_mono_set hSring)
      exact lintegral_mono_ae ((ae_restrict_iff' hSmeas).2 (.of_forall fun y hy ↦
        ENNReal.ofReal_le_ofReal (hlow y hy)))
    rw [setLIntegral_const] at h1
    refine le_trans ?_ h1
    calc ENNReal.ofReal (Cr * F * ε * ω * rj ^ t)
        = ENNReal.ofReal (Cr * F * rj ^ 2 * rj ^ (-((d : ℝ) + σ))) *
            ENNReal.ofReal (ε * ω * rj ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ht_def, show Cr * F * rj ^ 2 * rj ^ (-((d : ℝ) + σ)) * (ε * ω * rj ^ d) =
            Cr * F * ε * ω * (rj ^ (2 : ℝ) * rj ^ (-((d : ℝ) + σ)) * rj ^ (d : ℝ)) by
              rw [Real.rpow_two, Real.rpow_natCast]; ring,
            ← Real.rpow_add hrj, ← Real.rpow_add hrj]
          congr 2; ring
      _ ≤ _ := by gcongr
  -- sum over the first `K ≈ 1/t` pairs
  set K : ℕ := ⌈1 / t⌉₊ with hK_def
  have hK : 1 / t ≤ K := Nat.le_ceil _
  have hKt : 1 ≤ t * K := by rw [div_le_iff₀ ht] at hK; linarith
  have hKt' : (K : ℝ) * t < 1 + t := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / t)
    rw [← hK_def] at this
    calc (K : ℝ) * t < (1 / t + 1) * t := by gcongr
      _ = 1 + t := by field_simp
  set c : ℝ := Cr * F * ε * ω * (r₀ ^ 2 * 2 ^ (-13 : ℝ))
  have hc : c = 4 * F := by
    simp only [c, hCr]
    rw [Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (13 : ℝ) = 2 ^ 13 by norm_num]
    field_simp; norm_num
  have hpair : ∀ k < K, ENNReal.ofReal c ≤ I k + I (k + 5) := by
    intro k hk
    obtain ⟨j, hj, hjbad⟩ := hbad k
    have hjle : j ≤ k + 5 := by rcases hj with rfl | rfl <;> simp
    have hlow : c ≤ Cr * F * ε * ω * (r₀ / 2 ^ j) ^ t := by
      have hA : r₀ ^ 2 ≤ r₀ ^ t := by
        have := Real.rpow_le_rpow_of_exponent_ge hr₀ hr₀1 (by linarith : t ≤ 2)
        rwa [Real.rpow_two] at this
      have hB : (2 : ℝ) ^ (-13 : ℝ) ≤ 2 ^ (-((j : ℝ) * t)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hk' : (k : ℝ) < K := by exact_mod_cast hk
        have hj' : (j : ℝ) ≤ k + 5 := by exact_mod_cast hjle
        nlinarith
      have hsplit : (r₀ / 2 ^ j) ^ t = r₀ ^ t * 2 ^ (-((j : ℝ) * t)) := by
        rw [Real.div_rpow hr₀.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
          (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
      rw [hsplit]
      simp only [c]
      have : r₀ ^ 2 * 2 ^ (-13 : ℝ) ≤ r₀ ^ t * 2 ^ (-((j : ℝ) * t)) :=
        mul_le_mul hA hB (by positivity) (by positivity)
      have hpos : 0 ≤ Cr * F * ε * ω := by positivity
      exact mul_le_mul_of_nonneg_left this hpos
    have := (ENNReal.ofReal_le_ofReal hlow).trans (hring j hjbad)
    rcases hj with rfl | rfl
    · exact this.trans le_self_add
    · exact this.trans le_add_self
  have hsum : (K : ℝ≥0∞) * ENNReal.ofReal c ≤
      2 * ∫⁻ y in dyAnnulus d r₀ (K + 5), ENNReal.ofReal (h y * nlKernel d σ y) := by
    rw [lintegral_dyAnnulus hr₀.le]
    calc (K : ℝ≥0∞) * ENNReal.ofReal c = ∑ k ∈ Finset.range K, ENNReal.ofReal c := by simp
      _ ≤ ∑ k ∈ Finset.range K, (I k + I (k + 5)) :=
          Finset.sum_le_sum fun k hk ↦ hpair k (Finset.mem_range.1 hk)
      _ = ∑ k ∈ Finset.range K, I k + ∑ k ∈ Finset.range K, I (5 + k) := by
          rw [Finset.sum_add_distrib]; simp only [add_comm _ 5]
      _ ≤ ∑ j ∈ Finset.range (K + 5), I j + ∑ j ∈ Finset.range (K + 5), I j := by
          refine add_le_add (Finset.sum_le_sum_of_subset (f := I)
            ((Finset.range_subset_range (n := K) (m := K + 5)).2 (by omega))) ?_
          rw [add_comm K 5, Finset.sum_range_add]; exact le_add_self
      _ = 2 * ∑ j ∈ Finset.range (K + 5), I j := by ring
  have h1 := hint (K + 5)
  have h2 : ENNReal.ofReal t * ((K : ℝ≥0∞) * ENNReal.ofReal c) ≤ 2 * ENNReal.ofReal F := by
    calc ENNReal.ofReal t * ((K : ℝ≥0∞) * ENNReal.ofReal c)
        ≤ ENNReal.ofReal t * (2 * ∫⁻ y in dyAnnulus d r₀ (K + 5),
            ENNReal.ofReal (h y * nlKernel d σ y)) := by gcongr
      _ = 2 * (ENNReal.ofReal t * ∫⁻ y in dyAnnulus d r₀ (K + 5),
            ENNReal.ofReal (h y * nlKernel d σ y)) := by ring
      _ ≤ 2 * ENNReal.ofReal F := by gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity), hc] at h2
  nlinarith

/-! ### The viscosity inequality at a contact point -/

/-- A bounded measurable function is weighted-integrable (`σ > 0`). -/
theorem integrableWeighted_of_bounded {σ : ℝ} (hσ : 0 < σ) {v : E → ℝ}
    (hv : AEStronglyMeasurable v volume) {B : ℝ} (hB : ∀ x, |v x| ≤ B) : IntegrableWeighted σ v :=
  (integrableWeighted_const hσ B).mono hv fun x ↦ (hB x).trans (le_abs_self B)

/-- **The integral inequality at a contact point** (CS, proof of Lemma 7.1). Let `u ≥ 0` satisfy
`𝓜⁻ u ≤ ε₀` in `B_2`, `Φ` be the barrier (`Φ = Ψ` in `B_1` with `Ψ ∈ C²`, `Φ = 0` outside `B_1`),
`g = u − Φ`, and let `x` be a contact point of the convex envelope `Γ` of `g` on `B_3`, supported
by `ℓ(y) = Γ x + ⟪ξ, y − x⟫`. Then for `r₀ ≤ 1` and all `K`,
`λ (2 − σ) ∫_{r₀ 2^{−K} ≤ |y| < r₀} (g − ℓ)⁺(x + y) |y|^{−d−σ} dy ≤ ε₀ − 𝓜⁻ Φ(x)`. -/
theorem contact_integral_le (hd : 0 < d) {σ lam Lam ε₀ B : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2)
    (hl : 0 < lam) (hlL : lam ≤ Lam) {u Φ Ψ : E → ℝ}
    (hu : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₀) (ball 0 2) u) (hu0 : ∀ x, 0 ≤ u x)
    (hΦc : AEStronglyMeasurable Φ) (hΨ : ContDiff ℝ 2 Ψ) (hΦB : ∀ x, 0 ≤ Φ x ∧ Φ x ≤ B)
    (hΦ0 : ∀ x : E, 1 ≤ ‖x‖ → Φ x = 0) (hΦΨ : ∀ x ∈ ball (0 : E) 1, Φ x = Ψ x)
    {x ξ : E} (hx : x ∈ abpContact (fun y ↦ u y - Φ y))
    (hsupp : ∀ y ∈ ball (0 : E) 3, convexEnvelope (ball 0 3) (fun y ↦ u y - Φ y) x + ⟪ξ, y - x⟫ ≤
      convexEnvelope (ball 0 3) (fun y ↦ u y - Φ y) y)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (K : ℕ) :
    ENNReal.ofReal (2 - σ) * ∫⁻ y in dyAnnulus d r₀ K, ENNReal.ofReal
      (max (u (x + y) - Φ (x + y) - (convexEnvelope (ball 0 3) (fun y ↦ u y - Φ y) x + ⟪ξ, y⟫)) 0 *
        nlKernel d σ y) ≤
      ENNReal.ofReal ((ε₀ - nonlocalPucciMinus σ lam Lam Φ x) / lam) := by
  classical
  set g : E → ℝ := fun y ↦ u y - Φ y with hg_def
  set Γ := convexEnvelope (ball (0 : E) 3) g with hΓ_def
  obtain ⟨hx1, hΓx, hgx⟩ := hx
  have hL : 0 < Lam := hl.trans_le hlL
  have h2σ : 0 < 2 - σ := by linarith
  have hgB : BddBelow (g '' ball 0 3) := ⟨-B, by
    rintro _ ⟨y, -, rfl⟩; simp only [g]; linarith [hu0 y, (hΦB y).2]⟩
  have hΓg : ∀ y ∈ ball (0 : E) 3, Γ y ≤ g y := fun y hy ↦ convexEnvelope_le hgB hy
  set L : E → ℝ := fun z ↦ Γ x + ⟪ξ, z - x⟫ with hL_def
  have hLg : ∀ z ∈ ball (0 : E) 3, L z ≤ g z := fun z hz ↦ (hsupp z hz).trans (hΓg z hz)
  have hLx : L x = g x := by
    simp only [L, sub_self, inner_zero_right, add_zero]; exact hΓx
  have hx1' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx1
  -- the test neighbourhood `N = B_η(x) ⊆ B_1`
  set η := min (r₀ / 2 ^ K) ((1 - ‖x‖) / 2) with hη_def
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  set N := ball x η
  have hN1 : N ⊆ ball 0 1 := ball_subset_ball' (by
    rw [dist_zero_right]; linarith [min_le_right (r₀ / 2 ^ K) ((1 - ‖x‖) / 2)])
  have hN2 : N ⊆ ball 0 2 := hN1.trans (ball_subset_ball (by norm_num))
  set ψ : E → ℝ := fun z ↦ L z + Ψ z
  have hψ : ContDiff ℝ 2 ψ := (contDiff_const.add ((innerSL ℝ ξ).contDiff.comp
    (contDiff_id.sub contDiff_const))).add hΨ
  have hψu : ∀ z ∈ N, ψ z ≤ u z := fun z hz ↦ by
    have h1 := hLg z (ball_subset_ball (by norm_num) (hN1 hz))
    have h2 := hΦΨ z (hN1 hz)
    simp only [ψ, g] at h1 ⊢; linarith
  have hψx : ψ x = u x := by
    have := hΦΨ x hx1; simp only [ψ, hLx, g] at this ⊢; linarith
  have htest := hu.2.2 x (ball_subset_ball (by norm_num) hx1) N isOpen_ball (mem_ball_self hη) hN2
    ψ hψ.contDiffOn (hψ.continuous.exists_abs_le_ball x η) hψx hψu
  set V := N.piecewise ψ u
  set w := N.piecewise L g
  have hVw : V = fun z ↦ Φ z + w z := by
    funext z
    by_cases hz : z ∈ N
    · simp only [V, w, piecewise_eq_of_mem _ _ _ hz, ψ]; rw [hΦΨ z (hN1 hz)]; ring
    · simp only [V, w, piecewise_eq_of_notMem _ _ _ hz, g]; ring
  have hδ : ∀ y, secondDiff V x y = secondDiff Φ x y + secondDiff w x y := fun y ↦ by
    rw [hVw, secondDiff_add]
  have hwx : w x = L x := piecewise_eq_of_mem _ _ _ (mem_ball_self hη)
  have hwL : ∀ z ∈ ball (0 : E) 3, L z ≤ w z := fun z hz ↦ by
    by_cases hzN : z ∈ N
    · simp only [w, piecewise_eq_of_mem _ _ _ hzN]; rfl
    · simp only [w, piecewise_eq_of_notMem _ _ _ hzN]; exact hLg z hz
  have hLsum : ∀ y, L (x + y) + L (x - y) = 2 * L x := fun y ↦ by
    simp only [L, add_sub_cancel_left, sub_self, inner_zero_right, add_zero, sub_sub_cancel_left,
      inner_neg_right]; ring
  have hw_nonneg : ∀ y, 0 ≤ secondDiff w x y := fun y ↦ by
    by_cases h3 : x + y ∈ ball (0 : E) 3 ∧ x - y ∈ ball (0 : E) 3
    · have := hwL _ h3.1; have := hwL _ h3.2; have := hLsum y
      simp only [secondDiff, hwx]; linarith
    · have hy2 : 2 < ‖y‖ := by
        rw [not_and_or, mem_ball_zero_iff, mem_ball_zero_iff, not_lt, not_lt] at h3
        rcases h3 with h | h
        · linarith [norm_add_le x y]
        · linarith [norm_sub_le x y]
      have hout : ∀ z : E, 1 < ‖z‖ → w z = u z := fun z hz ↦ by
        have hzN : z ∉ N := fun h ↦ by have := mem_ball_zero_iff.1 (hN1 h); linarith
        simp only [w, piecewise_eq_of_notMem _ _ _ hzN, g, hΦ0 z hz.le, sub_zero]
      have h1' : 1 < ‖x + y‖ := by
        have := norm_sub_norm_le y (-x); rw [sub_neg_eq_add, add_comm, norm_neg] at this; linarith
      have h2 : 1 < ‖x - y‖ := by
        have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
      simp only [secondDiff, hout _ h1', hout _ h2, hwx, hLx]
      linarith [hu0 (x + y), hu0 (x - y)]
  have hw_low : ∀ y ∈ dyAnnulus d r₀ K,
      max (u (x + y) - Φ (x + y) - (Γ x + ⟪ξ, y⟫)) 0 ≤ secondDiff w x y := fun y hy ↦ by
    obtain ⟨hy1, hy2⟩ := hy
    have hb : ∀ z, ‖z‖ < 2 → z ∈ ball (0 : E) 3 := fun z hz ↦ by
      rw [mem_ball_zero_iff]; linarith
    have hp : x + y ∈ ball (0 : E) 3 := hb _ (by linarith [norm_add_le x y])
    have hm : x - y ∈ ball (0 : E) 3 := hb _ (by linarith [norm_sub_le x y])
    have hyN : x + y ∉ N := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, not_lt]
      exact (min_le_left _ _).trans hy1
    have hw1 : w (x + y) = g (x + y) := piecewise_eq_of_notMem _ _ _ hyN
    have hLy : L (x + y) = Γ x + ⟪ξ, y⟫ := by simp [L]
    refine max_le ?_ (hw_nonneg y)
    have := hwL _ hm; have := hLsum y
    simp only [secondDiff, hwx]
    rw [hw1]; simp only [g] at hLy ⊢; linarith
  -- integrability
  have hBnn : 0 ≤ B := (hΦB 0).1.trans (hΦB 0).2
  have hΦw : IntegrableWeighted σ Φ := integrableWeighted_of_bounded hσ0 hΦc
    fun z ↦ by rw [abs_of_nonneg (hΦB z).1]; exact (hΦB z).2
  obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall x η).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  have hFV : Integrable (fun y ↦ pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y) :=
    integrable_testFn hd hσ0 hσ2 hL.le (abs_pucciMinusFn_le hl.le hlL) pucciMinusFn_continuous hu.1
      hη hψ.contDiffOn (M := Mψ) fun z hz ↦ by
        rw [← Real.norm_eq_abs]; exact hMψ z (ball_subset_closedBall hz)
  obtain ⟨MΨ, hMΨ⟩ := (isCompact_closedBall x η).exists_bound_of_continuousOn
    hΨ.continuous.continuousOn
  have hFΦ : Integrable (fun y ↦ pucciMinusFn lam Lam (secondDiff Φ x y) * nlKernel d σ y) := by
    have h1 := integrable_testFn hd hσ0 hσ2 hL.le (abs_pucciMinusFn_le hl.le hlL)
      pucciMinusFn_continuous hΦw hη hΨ.contDiffOn (M := MΨ) (fun z hz ↦ by
        rw [← Real.norm_eq_abs]; exact hMΨ z (ball_subset_closedBall hz))
    have h2 : (ball x η).piecewise Ψ Φ = Φ := by
      funext z
      by_cases hz : z ∈ ball x η
      · rw [piecewise_eq_of_mem _ _ _ hz, hΦΨ z (hN1 hz)]
      · rw [piecewise_eq_of_notMem _ _ _ hz]
    rwa [h2] at h1
  have hwm : AEStronglyMeasurable w volume :=
    aestronglyMeasurable_piecewise isOpen_ball.measurableSet
      (by fun_prop : Continuous L).continuousOn
      (hu.1.aestronglyMeasurable.sub hΦc)
  have hineq : ∀ y, pucciMinusFn lam Lam (secondDiff Φ x y) * nlKernel d σ y +
      lam * (secondDiff w x y * nlKernel d σ y) ≤
      pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y := fun y ↦ by
    rw [hδ y]
    have := pucciMinusFn_add_nonneg hlL (secondDiff Φ x y) (hw_nonneg y)
    have hk := nlKernel_nonneg σ y
    nlinarith
  have hwint : Integrable (fun y ↦ secondDiff w x y * nlKernel d σ y) := by
    refine ((hFV.sub hFΦ).const_mul lam⁻¹).mono'
      ((aestronglyMeasurable_secondDiff hwm x).mul (measurable_nlKernel σ).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg y) (nlKernel_nonneg σ y))]
    have := hineq y
    simp only [Pi.sub_apply]
    rw [le_inv_mul_iff₀ hl]; linarith
  have hmain : (2 - σ) * ∫ y, secondDiff w x y * nlKernel d σ y ≤
      (ε₀ - nonlocalPucciMinus σ lam Lam Φ x) / lam := by
    have h1 : (∫ y, pucciMinusFn lam Lam (secondDiff Φ x y) * nlKernel d σ y) +
        lam * ∫ y, secondDiff w x y * nlKernel d σ y ≤
        ∫ y, pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y := by
      rw [← integral_const_mul, ← integral_add hFΦ (hwint.const_mul lam)]
      exact integral_mono (hFΦ.add (hwint.const_mul lam)) hFV hineq
    have h2 := htest
    rw [nonlocalPucciMinus_eq] at h2 ⊢
    rw [le_div_iff₀ hl]
    have := mul_le_mul_of_nonneg_left h1 h2σ.le
    linarith
  -- conclude
  have hlin : ∫⁻ y in dyAnnulus d r₀ K, ENNReal.ofReal
      (max (u (x + y) - Φ (x + y) - (Γ x + ⟪ξ, y⟫)) 0 * nlKernel d σ y) ≤
      ENNReal.ofReal (∫ y, secondDiff w x y * nlKernel d σ y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hwint
      (.of_forall fun y ↦ mul_nonneg (hw_nonneg y) (nlKernel_nonneg σ y))]
    refine le_trans ?_ (setLIntegral_le_lintegral (dyAnnulus d r₀ K) _)
    have hmeas : MeasurableSet (dyAnnulus d r₀ K) :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    exact lintegral_mono_ae ((ae_restrict_iff' hmeas).2 (.of_forall fun y hy ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw_low y hy) (nlKernel_nonneg σ y))))
  calc ENNReal.ofReal (2 - σ) * ∫⁻ y in dyAnnulus d r₀ K, ENNReal.ofReal
        (max (u (x + y) - Φ (x + y) - (Γ x + ⟪ξ, y⟫)) 0 * nlKernel d σ y)
      ≤ ENNReal.ofReal (2 - σ) * ENNReal.ofReal (∫ y, secondDiff w x y * nlKernel d σ y) := by
        gcongr
    _ = ENNReal.ofReal ((2 - σ) * ∫ y, secondDiff w x y * nlKernel d σ y) :=
        (ENNReal.ofReal_mul h2σ.le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hmain

/-! ### Pinching and density at a contact point -/

/-- **Pinching and density at a contact point.** Combining the contact inequality, the ring
lemma and `pinch_of_ring`: at a contact point `x` with slope `ξ`, there is a radius `ρ ≤ r₀/32`
such that `Γ` is pinched within `A (6ρ)²` of `ℓ` on `B_{12ρ}(x)`, `A = C_r F (32/6)²`, and
`g ≤ ℓ + C_r F ρ²` on a set of measure `≥ (3/8) |B_ρ(x)|` in `B_ρ(x)`. -/
theorem pinched_radius (hd : 0 < d) {σ lam Lam ε₀ B Cr r₀ F : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2)
    (hCr0 : 0 ≤ Cr)
    (hl : 0 < lam) (hlL : lam ≤ Lam) {u Φ Ψ : E → ℝ}
    (hu : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₀) (ball 0 2) u) (hu0 : ∀ x, 0 ≤ u x)
    (hΦc : Continuous Φ) (hΨ : ContDiff ℝ 2 Ψ) (hΦB : ∀ x, 0 ≤ Φ x ∧ Φ x ≤ B)
    (hΦ0 : ∀ x : E, 1 ≤ ‖x‖ → Φ x = 0) (hΦΨ : ∀ x ∈ ball (0 : E) 1, Φ x = Ψ x)
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hCr : ∀ (h : E → ℝ) (F : ℝ), 0 < F → (∀ y, 0 ≤ h y) → ContinuousOn h (ball 0 r₀) →
      (∀ K : ℕ, ENNReal.ofReal (2 - σ) *
        ∫⁻ y in dyAnnulus d r₀ K, ENNReal.ofReal (h y * nlKernel d σ y) ≤ ENNReal.ofReal F) →
      ∃ k : ℕ, ∀ j ∈ ({k, k + 5} : Set ℕ),
        volume {y | y ∈ dyRing d r₀ j ∧ Cr * F * (r₀ / 2 ^ j) ^ 2 < h y} <
          ENNReal.ofReal ((1 / 4) ^ d / 2 * volume.real (ball (0 : E) 1) * (r₀ / 2 ^ j) ^ d))
    {x ξ : E} (hx : x ∈ abpContact (fun y ↦ u y - Φ y))
    (hsupp : ∀ y ∈ ball (0 : E) 3, convexEnvelope (ball 0 3) (fun y ↦ u y - Φ y) x + ⟪ξ, y - x⟫ ≤
      convexEnvelope (ball 0 3) (fun y ↦ u y - Φ y) y)
    (hF : 0 < F) (hFx : (ε₀ - nonlocalPucciMinus σ lam Lam Φ x) / lam ≤ F) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r₀ / 32 ∧
      (∀ y ∈ ball x (2 * (6 * ρ)), convexEnvelope (ball 0 3) (fun y ↦ u y - Φ y) y ≤
        convexEnvelope (ball 0 3) (fun y ↦ u y - Φ y) x + ⟪ξ, y - x⟫ +
          Cr * F * (32 / 6) ^ 2 * (6 * ρ) ^ 2) ∧
      ENNReal.ofReal (3 / 8 * volume.real (ball (0 : E) 1) * ρ ^ d) ≤
        volume {z | z ∈ ball x ρ ∧ u z - Φ z ≤
          convexEnvelope (ball 0 3) (fun y ↦ u y - Φ y) x + ⟪ξ, z - x⟫ + Cr * F * ρ ^ 2} := by
  classical
  set g : E → ℝ := fun y ↦ u y - Φ y with hg_def
  set Γ := convexEnvelope (ball (0 : E) 3) g with hΓ_def
  have hx' := hx
  obtain ⟨hx1, hΓx, hgx⟩ := hx'
  have hx1' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx1
  set ω := volume.real (ball (0 : E) 1)
  have hω : 0 < ω := volume_real_ball_pos d
  set hf : E → ℝ := fun y ↦ max (u (x + y) - Φ (x + y) - (Γ x + ⟪ξ, y⟫)) 0
  have hf0 : ∀ y, 0 ≤ hf y := fun y ↦ le_max_right _ _
  have hfc : ContinuousOn hf (ball 0 r₀) := by
    have hmaps : MapsTo (fun y : E ↦ x + y) (ball 0 r₀) (ball 0 2) := fun y hy ↦ by
      rw [mem_ball_zero_iff] at hy ⊢; linarith [norm_add_le x y]
    have h1 : ContinuousOn (fun y ↦ u (x + y)) (ball 0 r₀) :=
      hu.2.1.comp (by fun_prop) hmaps
    have h2 : ContinuousOn (fun y ↦ u (x + y) - Φ (x + y) - (Γ x + ⟪ξ, y⟫)) (ball 0 r₀) :=
      (h1.sub (hΦc.comp (continuous_const.add continuous_id)).continuousOn).sub
        (continuous_const.add (continuous_const.inner continuous_id)).continuousOn
    exact (continuous_id.max continuous_const).comp_continuousOn h2
  have hint : ∀ K : ℕ, ENNReal.ofReal (2 - σ) *
      ∫⁻ y in dyAnnulus d r₀ K, ENNReal.ofReal (hf y * nlKernel d σ y) ≤ ENNReal.ofReal F :=
    fun K ↦ (contact_integral_le hd hσ0 hσ2 hl hlL hu hu0 hΦc.aestronglyMeasurable hΨ hΦB hΦ0 hΦΨ
      hx hsupp hr₀
      hr₀1 K).trans (ENNReal.ofReal_le_ofReal hFx)
  obtain ⟨k, hk⟩ := hCr hf F hF hf0 hfc hint
  set r := r₀ / 2 ^ k with hr_def
  have hr : 0 < r := by positivity
  set ρ := r₀ / 2 ^ (k + 5) with hρ_def
  have hρ : 0 < ρ := by positivity
  have hρr : r = 32 * ρ := by rw [hr_def, hρ_def, pow_add]; field_simp; norm_num
  have hr1 : r ≤ r₀ := div_le_self hr₀.le (one_le_pow₀ (by norm_num))
  have hgB : BddBelow (g '' ball 0 3) := ⟨-B, by
    rintro _ ⟨y, -, rfl⟩; simp only [g]; linarith [hu0 y, (hΦB y).2]⟩
  have hΓg : ∀ y ∈ ball (0 : E) 3, Γ y ≤ g y := fun y hy ↦ convexEnvelope_le hgB hy
  have hballr : ball x r ⊆ ball (0 : E) 3 := ball_subset_ball' (by
    rw [dist_zero_right]; linarith)
  -- pinching from the good ring `k`
  have hpinch : ∀ z ∈ ball x (r / 2), Γ z ≤ Γ x + ⟪ξ, z - x⟫ + Cr * F * r ^ 2 := by
    refine pinch_of_ring
      ((convexOn_convexEnvelope (convex_ball 0 3) hgB))
      ((convexOn_convexEnvelope (convex_ball 0 3) hgB).continuousOn isOpen_ball) hr
      (by positivity) hballr ?_
    have hbad := hk k (by simp)
    refine lt_of_le_of_lt ?_ (hbad.trans_le ?_)
    · refine le_trans (measure_mono (t := (fun z ↦ z + -x) ⁻¹'
        {y | y ∈ dyRing d r₀ k ∧ Cr * F * (r₀ / 2 ^ k) ^ 2 < hf y}) fun z hz ↦ ?_)
        (measure_preimage_add_right volume (-x) _).le
      obtain ⟨hz1, hz2, hz3⟩ := hz
      simp only [mem_preimage, mem_ofPred_eq]
      have hzx : z + -x = z - x := by abel
      rw [hzx]
      rw [mem_ball, dist_eq_norm] at hz1
      refine ⟨⟨by rw [pow_succ, ← div_div]; exact hz2, hz1⟩, ?_⟩
      have h1 := hΓg z (hballr (by rw [mem_ball, dist_eq_norm]; exact hz1))
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      have : x + (z - x) = z := by abel
      rw [this]
      simp only [g] at h1
      linarith
    · rw [volume_ball_eq _ (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : (r / 4) ^ d = (1 / 4) ^ d * r ^ d := by rw [← mul_pow]; ring
      rw [e, ← hr_def]
      have : 0 ≤ (1 / 4 : ℝ) ^ d * r ^ d * ω := by positivity
      have e2 : (1 / 4 : ℝ) ^ d / 2 * ω * r ^ d = (1 / 4) ^ d * r ^ d * ω / 2 := by ring
      linarith
  have h32 : (32 : ℝ) ≤ 2 ^ (k + 5) := by
    rw [pow_add]; have := one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2); norm_num; linarith
  refine ⟨ρ, hρ, div_le_div_of_nonneg_left hr₀.le (by norm_num) h32, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ ball x (r / 2) := ball_subset_ball (by rw [hρr]; linarith) hy
    have := hpinch y hy'
    rw [hρr] at this
    calc Γ y ≤ Γ x + ⟪ξ, y - x⟫ + Cr * F * (32 * ρ) ^ 2 := this
      _ = _ := by ring
  · -- density from the good ring `k + 5`
    have hbad := hk (k + 5) (by simp)
    rw [← hρ_def] at hbad
    set bad := {y | y ∈ dyRing d r₀ (k + 5) ∧ Cr * F * ρ ^ 2 < hf y}
    set good := {y | y ∈ dyRing d r₀ (k + 5) ∧ hf y ≤ Cr * F * ρ ^ 2}
    have hcov : dyRing d r₀ (k + 5) ⊆ good ∪ bad := fun y hy ↦ by
      by_cases h : hf y ≤ Cr * F * ρ ^ 2
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, not_le.1 h⟩
    have hring := (volume_dyRing_ge hd hr₀ (k + 5) (d := d)).trans
      ((measure_mono hcov).trans (measure_union_le good bad))
    rw [← hρ_def] at hring
    have hgood : ENNReal.ofReal (3 / 8 * ω * ρ ^ d) ≤ volume good := by
      have h1 : ENNReal.ofReal (ω * ρ ^ d / 2) ≤
          volume good + ENNReal.ofReal ((1 / 4) ^ d / 2 * ω * ρ ^ d) :=
        hring.trans (add_le_add le_rfl hbad.le)
      have h2 : (1 / 4 : ℝ) ^ d / 2 * ω * ρ ^ d ≤ ω * ρ ^ d / 8 := by
        have : (1 / 4 : ℝ) ^ d ≤ 1 / 4 := by
          calc (1 / 4 : ℝ) ^ d ≤ (1 / 4) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
            _ = 1 / 4 := pow_one _
        have : 0 ≤ ω * ρ ^ d := by positivity
        nlinarith
      have h3 : ENNReal.ofReal (ω * ρ ^ d / 2) ≤
          volume good + ENNReal.ofReal (ω * ρ ^ d / 8) :=
        h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h2))
      have h4 := tsub_le_iff_right.2 h3
      rw [← ENNReal.ofReal_sub _ (by positivity)] at h4
      refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) h4
      ring
    refine hgood.trans (le_trans (measure_mono (t := (fun y ↦ x + y) ⁻¹'
      {z | z ∈ ball x ρ ∧ u z - Φ z ≤ Γ x + ⟪ξ, z - x⟫ + Cr * F * ρ ^ 2}) fun y hy ↦ ?_)
      (measure_preimage_add volume x _).le)
    obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
    simp only [mem_preimage, mem_ofPred_eq]
    refine ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy2, ?_⟩
    have := (le_max_left _ _).trans hy3
    rw [add_sub_cancel_left]
    linarith

/-- Bound of the measure of each ball by a small part of it and its intersection with `G` (step in
the proof of `abp_measure_estimate`). -/
private theorem abp_measure_estimate_step {d : ℕ} {lam : ℝ} (hl : 0 < lam) {ρ₁ : ℝ}
    (hρ₁' : ρ₁ ≤ 1 / 8) {Φ : E → ℝ} {CΦ B : ℝ} (hCΦ : 0 ≤ CΦ) (hΦB : ∀ (x : E), 0 ≤ Φ x ∧ Φ x ≤ B)
    {ω : ℝ} (hω_def : ω = volume.real (ball (0 : E) 1)) (hω : 0 < ω) {Cr : ℝ} (hCr0 : 0 < Cr)
    {κ : ℝ} (hκ_def : κ = Cr * (32 / 6) ^ 2 * 6) {ε₀ : ℝ} (hε₀_def : ε₀ = min 1 (lam / (28 * κ)))
    {a' : ℝ} (ha'_def : a' = (κ * ε₀ / lam) ^ d / ω) {b' : ℝ}
    (hb'_def : b' = (κ * (1 + CΦ) / lam) ^ d / ω * (8 / 3)) (hb' : 0 < b') {M : ℝ}
    (hM_def : M = B + B / 7 + Cr * ((1 + CΦ) / lam)) {u : E → ℝ} {xb : E} {g : E → ℝ}
    (hg_def : g = fun y ↦ u y - Φ y) {Γ : E → ℝ} (hΓ_def : Γ = convexEnvelope (ball (0 : E) 3) g)
    (hgxb : g xb ≤ -1) {ρs : ℝ} (hρs_def : ρs = -g xb / 7) (hρsB : ρs ≤ B / 7) {S' : Set E}
    (hS'_def : S' = {x | x ∈ abpContact g ∧ ∃ ξ : E, ‖ξ‖ ≤ ρs ∧ ∀ y ∈ ball (0 : E) 3, Γ x + ⟪ξ, y -
    x⟫ ≤ Γ y}) {ξ : E → E} (hξ : ∀ x ∈ S', ‖ξ x‖ ≤ ρs ∧ ∀ y ∈ ball 0 3, Γ x + ⟪ξ x, y - x⟫ ≤ Γ y)
    {Fx : E → ℝ} (hFx_def : Fx = fun x ↦ (ε₀ + if ‖x‖ < ρ₁ then CΦ else 0) / lam)
    (hFpos : ∀ x, 0 < Fx x) (hFle : ∀ x, Fx x ≤ (1 + CΦ) / lam) {ρ : E → ℝ} {U : Set E}
    (hmem : ∀ i : U, (i : E) ∈ S') {G : Set E}
    (hG_def : G = {y | y ∈ ball (0 : E) (2 * ρ₁) ∧ u y ≤ M}) {i : (↑U : Type)}
    (hρ0 : 0 < ρ (↑i : E)) (hρle : ρ (↑i : E) ≤ ρ₁ / 32)
    (hdens : ENNReal.ofReal (3 / 8 * ω * ρ (↑i : E) ^ d) ≤ (volume : Set E → ℝ≥0∞) {z | z ∈ ball (↑i
    : E) (ρ (↑i : E)) ∧ u z - Φ z ≤ Γ (↑i : E) + ⟪ξ (↑i : E), z - (↑i : E)⟫ + Cr * Fx (↑i : E) * ρ
    (↑i : E) ^ 2}) (hρ1 : ρ i ≤ 1)
    (hvol : (volume : Set E → ℝ≥0∞) (ball (↑i : E) (ρ (↑i : E))) = ENNReal.ofReal (ρ (↑i : E) ^ d *
    ω)) (hx : ‖(↑i : E)‖ < ρ₁) : ENNReal.ofReal ((κ * Fx (↑i : E)) ^ d / ω) * (volume : Set E →
    ℝ≥0∞) (ball (↑i : E) (ρ (↑i : E))) ≤ ENNReal.ofReal a' * (volume : Set E → ℝ≥0∞) (ball (↑i : E)
    (ρ (↑i : E))) + ENNReal.ofReal b' *
        (volume : Set E → ℝ≥0∞) (ball (↑i : E) (ρ (↑i : E)) ∩ G) := by
  subst hG_def hFx_def hS'_def hρs_def hΓ_def hg_def hM_def hb'_def ha'_def hε₀_def hκ_def hω_def
  set ω : ℝ := volume.real (ball (0 : E) 1) with hω_def
  set κ : ℝ := Cr * (32 / 6) ^ 2 * 6 with hκ_def
  set ε₀ : ℝ := min 1 (lam / (28 * κ)) with hε₀_def
  set a' : ℝ := (κ * ε₀ / lam) ^ d / ω with ha'_def
  set b' : ℝ := (κ * (1 + CΦ) / lam) ^ d / ω * (8 / 3) with hb'_def
  set M : ℝ := B + B / 7 + Cr * ((1 + CΦ) / lam) with hM_def
  set g : E → ℝ := fun y ↦ u y - Φ y with hg_def
  set Γ : E → ℝ := convexEnvelope (ball (0 : E) 3) g with hΓ_def
  set ρs : ℝ := -g xb / 7 with hρs_def
  set S' : Set E :=
    {x | x ∈ abpContact g ∧ ∃ ξ : E, ‖ξ‖ ≤ ρs ∧ ∀ y ∈ ball (0 : E) 3, Γ x + ⟪ξ, y - x⟫
      ≤ Γ y} with hS'_def
  set Fx : E → ℝ := fun x ↦ (ε₀ + if ‖x‖ < ρ₁ then CΦ else 0) / lam with hFx_def
  set G : Set E := {y | y ∈ ball (0 : E) (2 * ρ₁) ∧ u y ≤ M} with hG_def
  -- near the barrier's bad set: use the density of `G`
  refine le_add_left ?_
  have hsubG : {z | z ∈ ball (i : E) (ρ i) ∧ u z - Φ z ≤ Γ i + ⟪ξ i, z - i⟫ +
      Cr * Fx i * ρ i ^ 2} ⊆ ball (i : E) (ρ i) ∩ G := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨hz1, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hz1
      linarith [norm_sub_norm_le z (i : E)]
    · have hΓi : Γ i < 0 := by
        obtain ⟨-, h1, h2⟩ := (hmem i).1; rw [hΓ_def, h1]; exact h2
      have hξz : ⟪ξ i, z - i⟫ ≤ B / 7 := by
        have h1 := (hξ i (hmem i)).1
        rw [mem_ball, dist_eq_norm] at hz1
        calc ⟪ξ i, z - i⟫ ≤ ‖ξ i‖ * ‖z - i‖ := real_inner_le_norm _ _
          _ ≤ ρs * 1 := mul_le_mul h1 (hz1.le.trans hρ1) (norm_nonneg _)
              (by linarith)
          _ ≤ B / 7 := by linarith
      have hCF : Cr * Fx i * ρ i ^ 2 ≤ Cr * ((1 + CΦ) / lam) := by
        have : ρ i ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
        calc Cr * Fx i * ρ i ^ 2 ≤ Cr * Fx i * 1 := by
              gcongr
          _ ≤ Cr * ((1 + CΦ) / lam) := by rw [mul_one]; gcongr; exact hFle i
      linarith [(hΦB z).2]
  have h1 := hdens.trans (measure_mono hsubG)
  have hle : ENNReal.ofReal ((κ * Fx i) ^ d / ω) * volume (ball (i : E) (ρ i)) ≤
      ENNReal.ofReal b' * ENNReal.ofReal (3 / 8 * ω * ρ i ^ d) := by
    rw [hvol, ← ENNReal.ofReal_mul (by have := hFpos i; positivity),
      ← ENNReal.ofReal_mul hb'.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hb'_def]
    have hF1 : κ * Fx i ≤ κ * (1 + CΦ) / lam := by
      rw [mul_div_assoc]; gcongr; exact hFle i
    have hpow : (κ * Fx i) ^ d ≤ (κ * (1 + CΦ) / lam) ^ d :=
      pow_le_pow_left₀ (by have := hFpos i; positivity) hF1 d
    have e : (κ * (1 + CΦ) / lam) ^ d / ω * (8 / 3) * (3 / 8 * ω * ρ i ^ d) =
        (κ * (1 + CΦ) / lam) ^ d / ω * (ρ i ^ d * ω) := by ring
    rw [e]; gcongr
  exact hle.trans (by gcongr)

variable (d) in
/-- **Basic measure estimate** (CS Lemma 9.1, in the coordinates of the ABP engine): a nonnegative
supersolution of `𝓜⁻ u ≤ ε₀` in `B_2` with `u ≤ 1` somewhere in `B_{1/2}` satisfies `u ≤ M` on a set
of measure `≥ c` in `B_{2ρ₁}`. -/
theorem abp_measure_estimate (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁' : ρ₁ ≤ 1 / 8) :
    ∃ ε₀ c M : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ σ, σ₀ ≤ σ → σ < 2 → ∀ u : E → ℝ, (∀ x, 0 ≤ u x) →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₀) (ball 0 2) u →
      (∃ x ∈ ball (0 : E) (1 / 2), u x ≤ 1) →
      ENNReal.ofReal c ≤ volume {y | y ∈ ball (0 : E) (2 * ρ₁) ∧ u y ≤ M} := by
  classical
  obtain ⟨Φ, Ψ, CΦ, B, hCΦ, hΦc, hΨ, hΦB, hΦ0, hΦΨ, hΦ2, hΦM⟩ :=
    exists_barrier d hd hl hlL hσ₀ hρ₁ (by linarith)
  set ω := volume.real (ball (0 : E) 1) with hω_def
  have hω : 0 < ω := volume_real_ball_pos d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ₁1 : ρ₁ ≤ 1 := by linarith
  obtain ⟨Cr, hCr0, hCr⟩ := exists_good_rings d (ε := (1 / 4) ^ d / 2) (by positivity) hρ₁ hρ₁1
  have hB : 0 ≤ B := (hΦB 0).1.trans (hΦB 0).2
  set κ : ℝ := Cr * (32 / 6) ^ 2 * 6 with hκ_def
  have hκ : 0 < κ := by positivity
  set ε₀ : ℝ := min 1 (lam / (28 * κ)) with hε₀_def
  have hε₀ : 0 < ε₀ := lt_min one_pos (by positivity)
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  set a' : ℝ := (κ * ε₀ / lam) ^ d / ω with ha'_def
  set b' : ℝ := (κ * (1 + CΦ) / lam) ^ d / ω * (8 / 3) with hb'_def
  have hb' : 0 < b' := by positivity
  set M : ℝ := B + B / 7 + Cr * ((1 + CΦ) / lam) with hM_def
  refine ⟨ε₀, (1 / 7) ^ d / 2 / b', M, hε₀, by positivity, ?_⟩
  intro σ hσ hσ2 u hu0 hu ⟨xb, hxb, huxb⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  set g : E → ℝ := fun y ↦ u y - Φ y with hg_def
  set Γ := convexEnvelope (ball (0 : E) 3) g with hΓ_def
  have hgc : ContinuousOn g (closedBall 0 1) :=
    (hu.2.1.mono (closedBall_subset_ball (by norm_num))).sub hΦc.continuousOn
  have hg0 : ∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y := fun y _ hy ↦ by
    rw [mem_ball_zero_iff, not_lt] at hy
    simp only [g, hΦ0 y hy, sub_zero]; exact hu0 y
  have hxb1 : xb ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num) hxb
  have hgxb : g xb ≤ -1 := by simp only [g]; linarith [hΦ2 xb hxb]
  set ρs := -g xb / 7 with hρs_def
  have hρs : 1 / 7 ≤ ρs := by rw [hρs_def]; linarith
  have hρsB : ρs ≤ B / 7 := by
    rw [hρs_def]; simp only [g]; linarith [hu0 xb, (hΦB xb).2]
  set S' := {x | x ∈ abpContact g ∧ ∃ ξ : E, ‖ξ‖ ≤ ρs ∧
    ∀ y ∈ ball (0 : E) 3, Γ x + ⟪ξ, y - x⟫ ≤ Γ y}
  have hslopes : closedBall (0 : E) ρs ⊆ subdiff (ball 0 3) Γ S' := by
    intro η hη
    obtain ⟨x, hxF, hsupp⟩ := closedBall_subset_subdiff_abpContact hgc hg0 hxb1
      (by linarith) hη
    exact ⟨x, ⟨hxF.1, η, mem_closedBall_zero_iff.1 hη, hsupp⟩, hsupp⟩
  choose! ξ hξ using fun x (hx : x ∈ S') ↦ hx.2
  set Fx : E → ℝ := fun x ↦ (ε₀ + if ‖x‖ < ρ₁ then CΦ else 0) / lam with hFx_def
  have hFpos : ∀ x, 0 < Fx x := fun x ↦ by
    simp only [Fx]; split_ifs <;> positivity
  have hFle : ∀ x, Fx x ≤ (1 + CΦ) / lam := fun x ↦ by
    simp only [Fx]; gcongr; split_ifs <;> linarith
  have hFM : ∀ x ∈ S', (ε₀ - nonlocalPucciMinus σ lam Lam Φ x) / lam ≤ Fx x := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hΦM σ hσ hσ2 x hx.1.1
    simp only [Fx]
    gcongr
    split_ifs with h
    · linarith
    · linarith [h2 (not_lt.1 h)]
  have hrad : ∀ x ∈ S', ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ / 32 ∧
      (∀ y ∈ ball x (2 * (6 * ρ)), Γ y ≤ Γ x + ⟪ξ x, y - x⟫ +
          Cr * Fx x * (32 / 6) ^ 2 * (6 * ρ) ^ 2) ∧
      ENNReal.ofReal (3 / 8 * ω * ρ ^ d) ≤
        volume {z | z ∈ ball x ρ ∧ u z - Φ z ≤ Γ x + ⟪ξ x, z - x⟫ + Cr * Fx x * ρ ^ 2} :=
    fun x hx ↦ pinched_radius hd hσ0 hσ2 hCr0.le hl hlL hu hu0 hΦc hΨ hΦB hΦ0 hΦΨ hρ₁ hρ₁1
      (fun h F hF h0 hc hi ↦ hCr σ F h hσ0 hσ2 hF h0 hc hi) hx.1 (hξ x hx).2 (hFpos x)
      (hFM x hx)
  choose! ρ hρ using hrad
  obtain ⟨U, hUS, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    S' id ρ ρ₁ (fun x hx ↦ (hρ x hx).2.1.trans (by linarith)) 5 (by norm_num)
  have hmem : ∀ i : U, (i : E) ∈ S' := fun i ↦ hUS i.property
  have hcount : U.Countable := (hdisj.mono fun _ ↦ ball_subset_closedBall).countable_of_isOpen
    (fun _ _ ↦ isOpen_ball) fun b hb ↦ nonempty_ball.2 (hρ b (hUS hb)).1
  have : Countable U := hcount.to_subtype
  -- the covering bound
  have hsum := ofReal_pow_le_tsum_of_cover (by linarith : 0 ≤ ρs) hslopes
    (fun i : U ↦ (i : E)) (fun i ↦ ξ i) (fun i ↦ 6 * ρ i)
    (fun i ↦ Cr * Fx i * (32 / 6) ^ 2)
    (fun i ↦ by have := (hρ i (hmem i)).1; positivity)
    (fun i ↦ ball_subset_ball' (by
      have h1 := (hρ i (hmem i)).2.1
      have h2 := mem_ball_zero_iff.1 (hmem i).1.1
      rw [dist_zero_right]; linarith))
    (fun i ↦ (hξ i (hmem i)).2) (fun i ↦ (hρ i (hmem i)).2.2.1)
    (fun x hx ↦ by
      obtain ⟨b, hb, hsub⟩ := hcov x hx
      refine Set.mem_iUnion.2 ⟨⟨b, hb⟩, ?_⟩
      exact closedBall_subset_ball (by linarith [(hρ b (hUS hb)).1])
        (hsub (mem_closedBall_self (hρ x hx).1.le)))
  -- the target set
  set G := {y | y ∈ ball (0 : E) (2 * ρ₁) ∧ u y ≤ M} with hG_def
  have hGmeas : MeasurableSet G := by
    have hopen : IsOpen (ball (0 : E) (2 * ρ₁) ∩ u ⁻¹' Ioi M) :=
      (hu.2.1.mono (ball_subset_ball (by linarith))).isOpen_inter_preimage isOpen_ball isOpen_Ioi
    convert (measurableSet_ball (x := (0 : E)) (ε := 2 * ρ₁)).diff hopen.measurableSet using 1
    ext y
    change (y ∈ ball (0 : E) (2 * ρ₁) ∧ u y ≤ M) ↔
      y ∈ ball (0 : E) (2 * ρ₁) ∧ ¬(y ∈ ball (0 : E) (2 * ρ₁) ∧ M < u y)
    simp only [and_congr_right_iff]
    intro hy
    simp [hy]
  -- each covering term is controlled by its core
  have hterm : ∀ i : U, ENNReal.ofReal (Cr * Fx i * (32 / 6) ^ 2 * (6 * ρ i)) ^ d ≤
      ENNReal.ofReal a' * volume (ball (i : E) (ρ i)) +
        ENNReal.ofReal b' * volume (ball (i : E) (ρ i) ∩ G) := by
    intro i
    obtain ⟨hρ0, hρle, -, hdens⟩ := hρ i (hmem i)
    have hρ1 : ρ i ≤ 1 := hρle.trans (by linarith)
    have hvol := volume_ball_eq (i : E) hρ0 (d := d)
    rw [← hω_def] at hvol
    have hT : ENNReal.ofReal (Cr * Fx i * (32 / 6) ^ 2 * (6 * ρ i)) ^ d =
        ENNReal.ofReal ((κ * Fx i) ^ d / ω) * volume (ball (i : E) (ρ i)) := by
      rw [hvol, ← ENNReal.ofReal_mul (by have := hFpos i; positivity),
        ← ENNReal.ofReal_pow (by have := hFpos i; positivity)]
      congr 1
      rw [hκ_def]; field_simp; ring_nf
    rw [hT]
    by_cases hx : ‖(i : E)‖ < ρ₁
    · exact abp_measure_estimate_step hl hρ₁' hCΦ hΦB rfl hω hCr0 rfl rfl rfl hb'_def hb' hM_def rfl
        hΓ_def hgxb hρs_def hρsB rfl hξ rfl hFpos hFle hmem rfl hρ0 hρle hdens hρ1 hvol hx
    · -- away from it: `F = ε₀ / λ`
      refine le_add_right (le_of_eq ?_)
      congr 2
      simp only [Fx, ite_eq_right hx, add_zero, ha'_def]; ring_nf
  -- summing over the disjoint cores
  have hdisj' : Pairwise (Function.onFun Disjoint fun i : U ↦ ball (i : E) (ρ i)) :=
    fun i j hij ↦ (hdisj i.property j.property (Subtype.coe_injective.ne hij)).mono
      ball_subset_closedBall
      ball_subset_closedBall
  have hcore : ∑' i : U, volume (ball (i : E) (ρ i)) ≤ volume (ball (0 : E) 2) := by
    rw [← measure_iUnion hdisj' fun _ ↦ measurableSet_ball]
    refine measure_mono (Set.iUnion_subset fun i ↦ ball_subset_ball' ?_)
    have h1 := (hρ i (hmem i)).2.1
    have h2 := mem_ball_zero_iff.1 (hmem i).1.1
    rw [dist_zero_right]; linarith
  have hcoreG : ∑' i : U, volume (ball (i : E) (ρ i) ∩ G) ≤ volume G := by
    rw [← measure_iUnion (fun i j hij ↦ (hdisj' hij).mono inter_subset_left inter_subset_left)
      fun _ ↦ measurableSet_ball.inter hGmeas]
    exact measure_mono (Set.iUnion_subset fun i ↦ inter_subset_right)
  have hmain : ENNReal.ofReal ρs ^ d ≤
      ENNReal.ofReal a' * volume (ball (0 : E) 2) + ENNReal.ofReal b' * volume G := by
    calc ENNReal.ofReal ρs ^ d ≤ _ := hsum
      _ ≤ ∑' i : U, (ENNReal.ofReal a' * volume (ball (i : E) (ρ i)) +
            ENNReal.ofReal b' * volume (ball (i : E) (ρ i) ∩ G)) := tsum_le_tsum hterm
      _ = ENNReal.ofReal a' * ∑' i : U, volume (ball (i : E) (ρ i)) +
            ENNReal.ofReal b' * ∑' i : U, volume (ball (i : E) (ρ i) ∩ G) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr
  -- the first term is small by the choice of `ε₀`
  have hsmall : ENNReal.ofReal a' * volume (ball (0 : E) 2) ≤ ENNReal.ofReal ((1 / 7) ^ d / 2) := by
    have hvol2 := volume_ball_eq (0 : E) (by norm_num : (0 : ℝ) < 2) (d := d)
    rw [← hω_def] at hvol2
    rw [hvol2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hε : 2 * κ * ε₀ / lam ≤ 1 / 14 := by
      have := min_le_right 1 (lam / (28 * κ))
      rw [← hε₀_def] at this
      rw [div_le_iff₀ hl]
      calc 2 * κ * ε₀ ≤ 2 * κ * (lam / (28 * κ)) := by gcongr
        _ = 1 / 14 * lam := by field_simp; ring
    have e : a' * (2 ^ d * ω) = (2 * κ * ε₀ / lam) ^ d := by
      rw [ha'_def, show 2 * κ * ε₀ / lam = 2 * (κ * ε₀ / lam) by ring, mul_pow]
      field_simp
    rw [e]
    calc (2 * κ * ε₀ / lam) ^ d ≤ (1 / 14) ^ d := pow_le_pow_left₀ (by positivity) hε d
      _ = (1 / 7) ^ d * (1 / 2) ^ d := by rw [← mul_pow]; norm_num
      _ ≤ (1 / 7) ^ d * (1 / 2) := by
          gcongr
          calc (1 / 2 : ℝ) ^ d ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
            _ = 1 / 2 := pow_one _
      _ = (1 / 7) ^ d / 2 := by ring
  have hlow : ENNReal.ofReal ((1 / 7) ^ d) ≤ ENNReal.ofReal ρs ^ d := by
    rw [← ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ ρs)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hρs d)
  have h1 : ENNReal.ofReal ((1 / 7) ^ d / 2) + ENNReal.ofReal ((1 / 7) ^ d / 2) ≤
      ENNReal.ofReal ((1 / 7) ^ d / 2) + ENNReal.ofReal b' * volume G := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact hlow.trans (hmain.trans (add_le_add hsmall le_rfl))
  have h2 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h1
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hb').ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hb'.le]
  convert h2 using 2
  field_simp


end EllipticRegularity
