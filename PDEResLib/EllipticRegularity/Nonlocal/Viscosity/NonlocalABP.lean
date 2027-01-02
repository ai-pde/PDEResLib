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
  have hSopen : IsOpen S := by
    simpa [S, Set.preimage, Set.inter_def] using
      hGcont.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := G z))
  have hxS : x ∈ S := by
    refine ⟨hxr (mem_ball_self hr), ?_⟩
    simp only [G]
    rw [inner_sub_right] at hbad
    linarith
  -- a unit normal of a supporting half-space of `S` at `z`
  obtain ⟨n, hn, hnS⟩ : ∃ n : E, ‖n‖ = 1 ∧ ∀ y ∈ S, ⟪n, z⟫ < ⟪n, y⟫ := by
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open (hGc.convex_lt _) hSopen
      (fun h ↦ lt_irrefl _ h.2 : z ∉ S)
    set ν : E := (InnerProductSpace.toDual ℝ E).symm f
    have hfν (y : E) : f y = ⟪ν, y⟫ := InnerProductSpace.toDual_symm_apply.symm
    have hν : 0 < ‖ν‖ := norm_pos_iff.2 fun h0 ↦ by simpa [hfν, h0] using hf x hxS
    refine ⟨‖ν‖⁻¹ • ν, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hν.ne'],
      fun y hy ↦ ?_⟩
    rw [real_inner_smul_left, real_inner_smul_left, ← hfν, ← hfν]
    exact mul_lt_mul_of_pos_left (hf y hy) (inv_pos.2 hν)
  -- the ball `B_{r/4}(c)` lies in the ring and outside the half-space
  set c : E := x - (3 * r / 4) • n
  have hcx : ‖c - x‖ = 3 * r / 4 := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
  have hsub : ball c (r / 4) ⊆
      {y | y ∈ ball x r ∧ r / 2 ≤ ‖y - x‖ ∧ Γ x + ⟪ξ, y - x⟫ + h < Γ y} := by
    intro y hy
    rw [mem_ball_iff_norm] at hy
    have hyx : y ∈ ball x r :=
      mem_ball_iff_norm.2 (by linarith [norm_sub_le_norm_sub_add_norm_sub y c x])
    have hGy : G z ≤ G y := by
      by_contra hlt
      have h1 := hnS y ⟨hxr hyx, not_le.1 hlt⟩
      have h2 := real_inner_le_norm n (y - c)
      have h3 := real_inner_le_norm n (x - z)
      have h4 : ⟪n, c⟫ = ⟪n, x⟫ - 3 * r / 4 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
      rw [hn, one_mul, inner_sub_right] at h2 h3
      rw [mem_ball_iff_norm, norm_sub_rev] at hz
      linarith
    refine ⟨hyx, by linarith [norm_sub_le_norm_sub_add_norm_sub c y x, norm_sub_rev c y], ?_⟩
    simp only [G] at hGy
    rw [inner_sub_right] at hbad ⊢
    linarith
  have := (measure_mono hsub).trans_lt hsmall
  rw [Measure.addHaar_ball_center volume c] at this
  exact lt_irrefl _ this

/-! ### The ring lemma (CS Lemma 7.1) -/

/-- **Chebyshev's inequality on a dyadic ring**, for the kernel integral: the kernel is at least
`r_j^{−d−σ}` on the ring of outer radius `r_j = r₀ 2^{−j}`. -/
theorem ofReal_mul_volume_le_lintegral_dyRing {σ r₀ : ℝ} (hσ : 0 ≤ σ) (hr₀ : 0 < r₀)
    {h : E → ℝ} (h0 : ∀ y, 0 ≤ h y) (hc : ContinuousOn h (ball 0 r₀)) (m : ℝ) (j : ℕ) :
    ENNReal.ofReal (m * (r₀ / 2 ^ j) ^ (-((d : ℝ) + σ))) *
        volume {y | y ∈ dyRing d r₀ j ∧ m < h y} ≤
      ∫⁻ y in dyRing d r₀ j, ENNReal.ofReal (h y * nlKernel d σ y) := by
  have hR := measurableSet_dyRing (d := d) r₀ j
  have hsub : dyRing d r₀ j ⊆ ball (0 : E) r₀ := fun y hy ↦
    mem_ball_zero_iff.2 (hy.2.trans_le (div_le_self hr₀.le (one_le_pow₀ one_le_two)))
  have hS : {y | y ∈ dyRing d r₀ j ∧ m < h y} ⊆
      {y | ENNReal.ofReal (m * (r₀ / 2 ^ j) ^ (-((d : ℝ) + σ))) ≤
        ENNReal.ofReal (h y * nlKernel d σ y)} ∩ dyRing d r₀ j := fun y hy ↦ by
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy.1.1
    exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul hy.2.le (Real.rpow_le_rpow_of_nonpos hy0
      hy.1.2.le (neg_nonpos.2 (by positivity))) (by positivity) (h0 y)), hy.1⟩
  exact (mul_le_mul' le_rfl ((measure_mono hS).trans (Measure.le_restrict_apply _ _))).trans
    (mul_meas_ge_le_lintegral₀ (((hc.mono hsub).aemeasurable hR).mul
      (measurable_nlKernel σ).aemeasurable).ennreal_ofReal _)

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
  refine ⟨2 ^ 15 / (ε * ω * r₀ ^ 2), by positivity, fun σ F h hσ0 hσ2 hF h0 hcont hint ↦ ?_⟩
  set Cr : ℝ := 2 ^ 15 / (ε * ω * r₀ ^ 2) with hCr
  set t : ℝ := 2 - σ with ht_def
  have ht : 0 < t := by linarith
  by_contra hcon
  push Not at hcon
  set I : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ y in dyRing d r₀ j, ENNReal.ofReal (h y * nlKernel d σ y)
  -- a bad ring carries a definite amount of the integral
  have hring (j : ℕ) (hj : ENNReal.ofReal (ε * ω * (r₀ / 2 ^ j) ^ d) ≤
      volume {y | y ∈ dyRing d r₀ j ∧ Cr * F * (r₀ / 2 ^ j) ^ 2 < h y}) :
      ENNReal.ofReal (Cr * F * ε * ω * (r₀ / 2 ^ j) ^ t) ≤ I j := by
    refine le_trans ?_ ((mul_le_mul' le_rfl hj).trans (ofReal_mul_volume_le_lintegral_dyRing hσ0.le
      hr₀ h0 hcont _ j))
    rw [← ENNReal.ofReal_mul (by positivity)]
    set ρ := r₀ / 2 ^ j
    have hρ : 0 < ρ := by positivity
    have e : ρ ^ t = ρ ^ 2 * ρ ^ (-((d : ℝ) + σ)) * ρ ^ d := by
      rw [← Real.rpow_two, ← Real.rpow_natCast, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
      congr 1; ring
    exact ENNReal.ofReal_le_ofReal (by rw [e]; exact le_of_eq (by ring))
  -- sum over the first `K ≈ 1/t` pairs, each of which contains a bad ring
  obtain ⟨K, hKt, hKt'⟩ : ∃ K : ℕ, 1 ≤ t * K ∧ t * K < 1 + t := by
    have h1 := Nat.le_ceil (1 / t)
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / t)
    rw [div_le_iff₀' ht] at h1
    rw [← sub_lt_iff_lt_add, lt_div_iff₀' ht] at h2
    exact ⟨_, h1, by linarith⟩
  have hpair (k : ℕ) (hk : k < K) : ENNReal.ofReal (4 * F) ≤ I k + I (k + 5) := by
    obtain ⟨j, hj, hjbad⟩ := hcon k
    have hjle : j ≤ k + 5 := by rcases hj with rfl | rfl <;> simp
    have hj13 : (2 ^ j : ℝ) ^ t ≤ 2 ^ 13 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hj' : (j : ℝ) ≤ K + 4 := by exact_mod_cast (by omega : j ≤ K + 4)
      push_cast
      nlinarith
    have hrt : r₀ ^ 2 ≤ r₀ ^ t := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hr₀ hr₀1 (by linarith)
    have hlow : 4 * F ≤ Cr * F * ε * ω * (r₀ / 2 ^ j) ^ t := by
      calc 4 * F = Cr * F * ε * ω * (r₀ ^ 2 / 2 ^ 13) := by rw [hCr]; field_simp; norm_num
        _ ≤ _ := by rw [Real.div_rpow hr₀.le (by positivity)]; gcongr
    have := (ENNReal.ofReal_le_ofReal hlow).trans (hring j hjbad)
    rcases hj with rfl | rfl
    · exact this.trans le_self_add
    · exact this.trans le_add_self
  have hsum : (K : ℝ≥0∞) * ENNReal.ofReal (4 * F) ≤
      2 * ∫⁻ y in dyAnnulus d r₀ (K + 5), ENNReal.ofReal (h y * nlKernel d σ y) := by
    rw [lintegral_dyAnnulus hr₀.le]
    calc (K : ℝ≥0∞) * ENNReal.ofReal (4 * F) = ∑ k ∈ Finset.range K, ENNReal.ofReal (4 * F) := by
          simp
      _ ≤ ∑ k ∈ Finset.range K, (I k + I (k + 5)) :=
          Finset.sum_le_sum fun k hk ↦ hpair k (Finset.mem_range.1 hk)
      _ = ∑ k ∈ Finset.range K, I k + ∑ k ∈ Finset.range K, I (5 + k) := by
          rw [Finset.sum_add_distrib]; simp only [add_comm _ 5]
      _ ≤ ∑ j ∈ Finset.range (K + 5), I j + ∑ j ∈ Finset.range (K + 5), I j := by
          refine add_le_add (Finset.sum_le_sum_of_subset (f := I)
            ((Finset.range_subset_range (n := K) (m := K + 5)).2 (by omega))) ?_
          rw [add_comm K 5, Finset.sum_range_add]; exact le_add_self
      _ = 2 * ∑ j ∈ Finset.range (K + 5), I j := (two_mul _).symm
  have : ENNReal.ofReal (4 * F) ≤ ENNReal.ofReal (2 * F) := by
    calc ENNReal.ofReal (4 * F) ≤ ENNReal.ofReal (t * (K * (4 * F))) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal t * (K * ENNReal.ofReal (4 * F)) := by
          rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul (Nat.cast_nonneg K),
            ENNReal.ofReal_natCast]
      _ ≤ _ := mul_le_mul' le_rfl hsum
      _ ≤ 2 * ENNReal.ofReal F := by
          rw [mul_left_comm]; exact mul_le_mul' le_rfl (hint (K + 5))
      _ = ENNReal.ofReal (2 * F) := by rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this]

/-! ### The viscosity inequality at a contact point -/

/-- If `V = Φ + w` near and far in the sense of second differences at `x`, with `δ(w, x, ·) ≥ 0`,
then the kernel integral of `δ(w, x, ·)` is controlled by `𝓜⁻ V(x) − 𝓜⁻ Φ(x)`. -/
theorem lintegral_secondDiff_le_of_nonneg {σ lam Lam : ℝ} (hσ2 : σ ≤ 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {V Φ w : E → ℝ} {x : E}
    (hV : Integrable fun y ↦ pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y)
    (hΦ : Integrable fun y ↦ pucciMinusFn lam Lam (secondDiff Φ x y) * nlKernel d σ y)
    (hVw : ∀ y, secondDiff V x y = secondDiff Φ x y + secondDiff w x y)
    (hw : ∀ y, 0 ≤ secondDiff w x y) :
    ENNReal.ofReal (2 - σ) * ∫⁻ y, ENNReal.ofReal (secondDiff w x y * nlKernel d σ y) ≤
      ENNReal.ofReal
        ((nonlocalPucciMinus σ lam Lam V x - nonlocalPucciMinus σ lam Lam Φ x) / lam) := by
  have hle (y : E) : secondDiff w x y * nlKernel d σ y ≤ lam⁻¹ *
      (pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y -
        pucciMinusFn lam Lam (secondDiff Φ x y) * nlKernel d σ y) := by
    rw [le_inv_mul_iff₀ hl, ← sub_mul, ← mul_assoc, hVw y]
    exact mul_le_mul_of_nonneg_right
      (le_sub_iff_add_le'.2 (pucciMinusFn_add_nonneg hlL _ (hw y))) (nlKernel_nonneg σ y)
  refine (mul_le_mul' le_rfl (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hle y))).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ lam⁻¹ *
      (pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y -
        pucciMinusFn lam Lam (secondDiff Φ x y) * nlKernel d σ y)) ((hV.sub hΦ).const_mul _)
    (.of_forall fun y ↦ (mul_nonneg (hw y) (nlKernel_nonneg σ y)).trans (hle y)),
    ← ENNReal.ofReal_mul (by linarith), integral_const_mul, integral_sub hV hΦ,
    nonlocalPucciMinus_eq, nonlocalPucciMinus_eq]
  exact le_of_eq (by congr 1; ring)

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
  have hσ : 0 ≤ 2 - σ := by linarith
  have hL : 0 < Lam := hl.trans_le hlL
  set g : E → ℝ := fun y ↦ u y - Φ y with hg_def
  set Γ := convexEnvelope (ball (0 : E) 3) g
  obtain ⟨hx1, hΓx, hgx⟩ := hx
  have hx1' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx1
  have hgB : BddBelow (g '' ball 0 3) := ⟨-B, by
    rintro _ ⟨y, -, rfl⟩; simp only [g]; linarith [hu0 y, (hΦB y).2]⟩
  set L : E → ℝ := fun z ↦ Γ x + ⟪ξ, z - x⟫
  have hLg (z : E) (hz : z ∈ ball (0 : E) 3) : L z ≤ g z :=
    (hsupp z hz).trans (convexEnvelope_le hgB hz)
  have hLx : L x = g x := by simpa only [L, sub_self, inner_zero_right, add_zero] using hΓx
  -- the test neighbourhood `N = B_η(x) ⊆ B_1`
  obtain ⟨η, hη, hηK, hηx⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ r₀ / 2 ^ K ∧ η ≤ 1 - ‖x‖ :=
    ⟨_, lt_min (by positivity) (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hN1 : ball x η ⊆ ball 0 1 := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hxN := mem_ball_self (x := x) hη
  set ψ : E → ℝ := fun z ↦ L z + Ψ z
  have hψ : ContDiff ℝ 2 ψ := (contDiff_const.add ((innerSL ℝ ξ).contDiff.comp
    (contDiff_id.sub contDiff_const))).add hΨ
  have htest := hu.2.2 x (ball_subset_ball one_le_two hx1) (ball x η) isOpen_ball hxN
    (hN1.trans (ball_subset_ball one_le_two)) ψ hψ.contDiffOn
    (hψ.continuous.exists_abs_le_ball x η)
    (by simp only [ψ, hLx, ← hΦΨ x hx1, g, sub_add_cancel]) fun z hz ↦ by
      have := hLg z (ball_subset_ball (by norm_num) (hN1 hz))
      simp only [ψ, g, ← hΦΨ z (hN1 hz)] at this ⊢; linarith
  set V := (ball x η).piecewise ψ u
  -- `V = Φ + w` with `w = L` on `N`, `w = g` outside
  set w := (ball x η).piecewise L g
  have hVw : V = fun z ↦ Φ z + w z := by
    funext z
    by_cases hz : z ∈ ball x η
    · simp only [V, w, piecewise_eq_of_mem _ _ _ hz, ψ, hΦΨ z (hN1 hz)]; ring
    · simp only [V, w, piecewise_eq_of_notMem _ _ _ hz, g]; ring
  have hwx : w x = L x := piecewise_eq_of_mem _ _ _ hxN
  have hwL (z : E) (hz : z ∈ ball (0 : E) 3) : L z ≤ w z := by
    by_cases hzN : z ∈ ball x η <;> simp [w, hzN, hLg z hz]
  have hLsum (y : E) : L (x + y) + L (x - y) = 2 * L x := by
    simp only [L, add_sub_cancel_left, sub_self, inner_zero_right, add_zero, sub_sub_cancel_left,
      inner_neg_right]; ring
  have hw0 (y : E) : 0 ≤ secondDiff w x y := by
    rw [secondDiff, hwx]
    by_cases h3 : x + y ∈ ball (0 : E) 3 ∧ x - y ∈ ball (0 : E) 3
    · linarith [hwL _ h3.1, hwL _ h3.2, hLsum y]
    · have hy2 : 2 < ‖y‖ := by
        rw [not_and_or, mem_ball_zero_iff, mem_ball_zero_iff, not_lt, not_lt] at h3
        rcases h3 with h | h
        · linarith [norm_add_le x y]
        · linarith [norm_sub_le x y]
      have hout (z : E) (hz : 1 < ‖z‖) : 0 ≤ w z := by
        have hzN : z ∉ ball x η := fun h ↦ hz.not_gt (mem_ball_zero_iff.1 (hN1 h))
        simpa only [w, piecewise_eq_of_notMem _ _ _ hzN, g, hΦ0 z hz.le, sub_zero] using hu0 z
      have h1 := norm_sub_le (x + y) x
      have h2 := norm_sub_le x (x - y)
      rw [add_sub_cancel_left] at h1
      rw [sub_sub_cancel] at h2
      linarith [hout (x + y) (by linarith), hout (x - y) (by linarith)]
  have hw_low (y : E) (hy : y ∈ dyAnnulus d r₀ K) :
      max (u (x + y) - Φ (x + y) - (Γ x + ⟪ξ, y⟫)) 0 ≤ secondDiff w x y := by
    refine max_le ?_ (hw0 y)
    have hm := hwL (x - y) (mem_ball_zero_iff.2 (by linarith [norm_sub_le x y, hy.2]))
    have hyN : x + y ∉ ball x η := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, not_lt]; exact hηK.trans hy.1
    have hLy : L (x + y) = Γ x + ⟪ξ, y⟫ := by simp only [L, add_sub_cancel_left]
    rw [secondDiff, hwx, show w (x + y) = u (x + y) - Φ (x + y) from
      piecewise_eq_of_notMem _ _ _ hyN]
    linarith [hLsum y]
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.exists_abs_le_ball x η
  have hFΦ := integrable_comp_secondDiff_of_contDiffAt hd hσ0 hσ2 hL.le
    (abs_pucciMinusFn_le hl.le hlL) pucciMinusFn_continuous (integrableWeighted_of_bounded hσ0 hΦc
      fun z ↦ (abs_of_nonneg (hΦB z).1).trans_le (hΦB z).2)
    (hΨ.contDiffAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx1) hΦΨ))
  refine le_trans (mul_le_mul' le_rfl ((setLIntegral_mono' (measurableSet_dyAnnulus r₀ K)
    fun y hy ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw_low y hy)
      (nlKernel_nonneg σ y))).trans (setLIntegral_le_lintegral _ _)))
    ((lintegral_secondDiff_le_of_nonneg hσ2.le hl hlL (integrable_testFn hd hσ0 hσ2 hL.le
      (abs_pucciMinusFn_le hl.le hlL) pucciMinusFn_continuous hu.1 hη hψ.contDiffOn hMψ) hFΦ
      (fun y ↦ by rw [← secondDiff_add, ← hVw]) hw0).trans (ENNReal.ofReal_le_ofReal ?_))
  gcongr

/-! ### Pinching and density at a contact point -/

/-- If the set `{h > m}` takes less than `4^{−d}/2 |B_ρ|` of the dyadic ring of outer radius
`ρ = r₀ 2^{−j}`, then `{h ≤ m}` takes at least `(3/8) |B_ρ|` of it. -/
private theorem le_volume_dyRing_sublevel (hd : 0 < d) {r₀ m : ℝ} (hr₀ : 0 < r₀) {h : E → ℝ}
    {j : ℕ} (hbad : volume {y | y ∈ dyRing d r₀ j ∧ m < h y} <
      ENNReal.ofReal ((1 / 4) ^ d / 2 * volume.real (ball (0 : E) 1) * (r₀ / 2 ^ j) ^ d)) :
    ENNReal.ofReal (3 / 8 * volume.real (ball (0 : E) 1) * (r₀ / 2 ^ j) ^ d) ≤
      volume {y | y ∈ dyRing d r₀ j ∧ h y ≤ m} := by
  set ω := volume.real (ball (0 : E) 1)
  have h4 : (1 / 4 : ℝ) ^ d ≤ 1 / 4 := pow_le_of_le_one (by norm_num) (by norm_num) hd.ne'
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1 / 4 / 2 * ω * (r₀ / 2 ^ j) ^ d))
    ENNReal.ofReal_ne_top ?_
  calc _ = ENNReal.ofReal (ω * (r₀ / 2 ^ j) ^ d / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ volume (dyRing d r₀ j) := volume_dyRing_ge hd hr₀ j
    _ ≤ volume ({y | y ∈ dyRing d r₀ j ∧ h y ≤ m} ∪ {y | y ∈ dyRing d r₀ j ∧ m < h y}) :=
        measure_mono fun y hy ↦ (le_or_gt (h y) m).imp (⟨hy, ·⟩) (⟨hy, ·⟩)
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl
        (hbad.le.trans (ENNReal.ofReal_le_ofReal (by gcongr))))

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
  set g : E → ℝ := fun y ↦ u y - Φ y
  set Γ := convexEnvelope (ball (0 : E) 3) g
  have hx1' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx.1
  set ω := volume.real (ball (0 : E) 1)
  set h : E → ℝ := fun y ↦ max (u (x + y) - Φ (x + y) - (Γ x + ⟪ξ, y⟫)) 0
  have hc : ContinuousOn h (ball 0 r₀) := by
    have hu' : ContinuousOn (fun y ↦ u (x + y)) (ball 0 r₀) :=
      hu.2.1.comp (by fun_prop) fun y hy ↦ by
        rw [mem_ball_zero_iff] at hy ⊢; linarith [norm_add_le x y]
    exact (continuous_id.max continuous_const).comp_continuousOn
      ((hu'.sub (by fun_prop)).sub (by fun_prop))
  obtain ⟨k, hk⟩ := hCr h F hF (fun y ↦ le_max_right _ _) hc fun K ↦ (contact_integral_le hd hσ0 hσ2
    hl hlL hu hu0 hΦc.aestronglyMeasurable hΨ hΦB hΦ0 hΦΨ hx hsupp hr₀ hr₀1 K).trans
    (ENNReal.ofReal_le_ofReal hFx)
  set ρ := r₀ / 2 ^ (k + 5) with hρ_def
  have hρ : 0 < ρ := by positivity
  have hρr : r₀ / 2 ^ k = 32 * ρ := by rw [hρ_def, pow_add]; field_simp; norm_num
  have hr1 : 32 * ρ ≤ r₀ := hρr ▸ div_le_self hr₀.le (one_le_pow₀ one_le_two)
  have hgB : BddBelow (g '' ball 0 3) := ⟨-B, by
    rintro _ ⟨y, -, rfl⟩; simp only [g]; linarith [hu0 y, (hΦB y).2]⟩
  have hball : ball x (32 * ρ) ⊆ ball (0 : E) 3 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hconv := convexOn_convexEnvelope (convex_ball 0 3) hgB
  refine ⟨ρ, hρ, by linarith, fun y hy ↦ ?_, ?_⟩
  · -- pinching from the good ring `k`
    have hbad := hk k (by simp)
    rw [hρr] at hbad
    refine (pinch_of_ring hconv (hconv.continuousOn isOpen_ball) (by positivity) (by positivity)
      hball (h := Cr * F * (32 * ρ) ^ 2) (lt_of_le_of_lt ?_ (hbad.trans_le ?_)) y
      (ball_subset_ball (by linarith) hy)).trans_eq (by ring)
    · refine le_trans (measure_mono (t := (· + -x) ⁻¹'
        {y | y ∈ dyRing d r₀ k ∧ Cr * F * (32 * ρ) ^ 2 < h y}) fun z hz ↦ ?_)
        (measure_preimage_add_right volume (-x) _).le
      obtain ⟨hz1, hz2, hz3⟩ := hz
      rw [mem_preimage, ← sub_eq_add_neg]
      refine ⟨⟨by rwa [pow_succ, ← div_div, hρr], by rwa [hρr, ← mem_ball_iff_norm]⟩,
        lt_of_lt_of_le ?_ (le_max_left _ _)⟩
      have : Γ z ≤ u z - Φ z := convexEnvelope_le hgB (hball hz1)
      rw [add_sub_cancel]
      linarith
    · rw [volume_ball_eq _ (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show 32 * ρ / 4 = 1 / 4 * (32 * ρ) by ring, mul_pow _ (32 * ρ)]
      have : 0 ≤ (1 / 4 : ℝ) ^ d * (32 * ρ) ^ d * ω := by positivity
      linarith
  · -- density from the good ring `k + 5`
    refine (le_volume_dyRing_sublevel hd hr₀ (hk (k + 5) (by simp))).trans (le_trans (measure_mono
      (t := (x + ·) ⁻¹' {z | z ∈ ball x ρ ∧ u z - Φ z ≤ Γ x + ⟪ξ, z - x⟫ + Cr * F * ρ ^ 2})
      fun y hy ↦ ?_) (measure_preimage_add volume x _).le)
    have := (le_max_left _ _).trans hy.2
    refine ⟨by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hy.1.2, ?_⟩
    rw [add_sub_cancel_left]
    linarith

/-- **Covering step of the measure estimate.** Let the slopes of `Γ` at the points of `S ⊆ B_1`
cover `B̄_s`, and let `Γ` be pinched within `A(x) (6ρ(x))²` of a supporting plane on `B_{12ρ(x)}(x)`
at each `x ∈ S`, `ρ(x) ≤ 1/8`. If each `|A(x) 6ρ(x)|^d` is at most
`a |B_{ρ(x)}(x)| + b |B_{ρ(x)}(x) ∩ G|`, then `s^d ≤ a |B_2| + b |G|` (Vitali covering). -/
theorem ofReal_pow_le_of_pinched_balls {Γ : E → ℝ} {S G : Set E} (hS : S ⊆ ball 0 1)
    (hG : MeasurableSet G) {s : ℝ} (hs : 0 ≤ s)
    (hslopes : closedBall (0 : E) s ⊆ subdiff (ball 0 3) Γ S) {ξ : E → E} {ρ A : E → ℝ}
    {a b : ℝ≥0∞} (hρ0 : ∀ x ∈ S, 0 < ρ x) (hρ1 : ∀ x ∈ S, ρ x ≤ 1 / 8)
    (hsupp : ∀ x ∈ S, ∀ y ∈ ball (0 : E) 3, Γ x + ⟪ξ x, y - x⟫ ≤ Γ y)
    (hpinch : ∀ x ∈ S, ∀ y ∈ ball x (2 * (6 * ρ x)),
      Γ y ≤ Γ x + ⟪ξ x, y - x⟫ + A x * (6 * ρ x) ^ 2)
    (hterm : ∀ x ∈ S, ENNReal.ofReal (A x * (6 * ρ x)) ^ d ≤
      a * volume (ball x (ρ x)) + b * volume (ball x (ρ x) ∩ G)) :
    ENNReal.ofReal s ^ d ≤ a * volume (ball (0 : E) 2) + b * volume G := by
  obtain ⟨U, hUS, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    S id ρ (1 / 8) hρ1 5 (by norm_num)
  have hmem (i : U) : (i : E) ∈ S := hUS i.property
  have : Countable U := ((hdisj.mono fun _ ↦ ball_subset_closedBall).countable_of_isOpen
    (fun _ _ ↦ isOpen_ball) fun b hb ↦ nonempty_ball.2 (hρ0 b (hUS hb))).to_subtype
  have hball (i : U) {t : ℝ} (ht : t ≤ 12 * ρ i) : ball (i : E) t ⊆ ball 0 3 :=
    ball_subset_ball' (by
      rw [dist_zero_right]; linarith [hρ1 i (hmem i), mem_ball_zero_iff.1 (hS (hmem i))])
  have hsum := ofReal_pow_le_tsum_of_cover hs hslopes (fun i : U ↦ (i : E)) (fun i ↦ ξ i)
    (fun i ↦ 6 * ρ i) (fun i ↦ A i) (fun i ↦ by linarith [hρ0 i (hmem i)])
    (fun i ↦ hball i (by linarith)) (fun i ↦ hsupp i (hmem i)) (fun i ↦ hpinch i (hmem i))
    fun x hx ↦ by
      obtain ⟨b, hb, hsub⟩ := hcov x hx
      exact Set.mem_iUnion.2 ⟨⟨b, hb⟩, closedBall_subset_ball (by linarith [hρ0 b (hUS hb)])
        (hsub (mem_closedBall_self (hρ0 x hx).le))⟩
  have hdisj' : Pairwise (Function.onFun Disjoint fun i : U ↦ ball (i : E) (ρ i)) :=
    fun i j hij ↦ (hdisj i.property j.property (Subtype.coe_injective.ne hij)).mono
      ball_subset_closedBall ball_subset_closedBall
  calc ENNReal.ofReal s ^ d ≤ _ := hsum
    _ ≤ ∑' i : U, (a * volume (ball (i : E) (ρ i)) + b * volume (ball (i : E) (ρ i) ∩ G)) :=
        tsum_le_tsum fun i ↦ hterm i (hmem i)
    _ = a * volume (⋃ i : U, ball (i : E) (ρ i)) +
          b * volume (⋃ i : U, ball (i : E) (ρ i) ∩ G) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          measure_iUnion hdisj' fun _ ↦ measurableSet_ball, measure_iUnion
            (fun i j hij ↦ (hdisj' hij).mono inter_subset_left inter_subset_left)
            fun _ ↦ measurableSet_ball.inter hG]
    _ ≤ _ := by
        gcongr
        · refine Set.iUnion_subset fun i ↦ ball_subset_ball' ?_
          rw [dist_zero_right]
          linarith [hρ1 i (hmem i), mem_ball_zero_iff.1 (hS (hmem i))]
        · exact Set.iUnion_subset fun i ↦ inter_subset_right

/-- The choice of a small parameter: `t^d |B_2| / |B_1| ≤ 7^{−d} / 2` for `t ≤ 1/28`. -/
private theorem pow_div_mul_two_pow_mul_le (hd : 0 < d) {t ω : ℝ} (hω : 0 < ω) (ht : 0 ≤ t)
    (ht1 : t ≤ 1 / 28) : t ^ d / ω * (2 ^ d * ω) ≤ (1 / 7) ^ d / 2 := by
  calc t ^ d / ω * (2 ^ d * ω) = (2 * t) ^ d := by rw [mul_pow]; field_simp
    _ ≤ (1 / 7 * (1 / 2)) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    _ = (1 / 7) ^ d * (1 / 2) ^ d := mul_pow _ _ _
    _ ≤ (1 / 7) ^ d * (1 / 2) := by
        gcongr; exact pow_le_of_le_one (by norm_num) (by norm_num) hd.ne'
    _ = _ := by ring

/-- Powers of `A r` in terms of the volume of a ball of radius `r`. -/
private theorem ofReal_mul_pow_eq_mul_volume_ball (x : E) {A r : ℝ} (hA : 0 ≤ A)
    (hr : 0 < r) : ENNReal.ofReal (A * r) ^ d =
      ENNReal.ofReal (A ^ d / volume.real (ball (0 : E) 1)) * volume (ball x r) := by
  have hω : 0 < volume.real (ball (0 : E) 1) := volume_real_ball_pos d
  rw [volume_ball_eq x hr, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity), mul_pow]
  congr 1
  field_simp

/-- **The estimate at one contact point**: if `{u − Φ ≤ γ + ⟪ξ, · − x⟫ + h}`, `γ ≤ 0`, `|ξ| ≤ s`,
has density at least `3/8` in `B_ρ(x)`, `x ∈ B_{ρ₁}`, then `(A ρ)^d` is bounded by the measure of
the part of `B_ρ(x)` where `|y| < 2 ρ₁` and `u ≤ B + s + h`. -/
private theorem ofReal_mul_pow_le_mul_volume_inter {u Φ : E → ℝ} {x ξ : E}
    {A T ρ ρ₁ γ s h B M : ℝ} (hA : 0 ≤ A) (hAT : A ≤ T) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρρ : ρ ≤ ρ₁)
    (hx : ‖x‖ < ρ₁) (hγ : γ ≤ 0) (hξ : ‖ξ‖ ≤ s) (hΦ : ∀ z, Φ z ≤ B) (hM : B + s + h ≤ M)
    (hdens : ENNReal.ofReal (3 / 8 * volume.real (ball (0 : E) 1) * ρ ^ d) ≤
      volume {z | z ∈ ball x ρ ∧ u z - Φ z ≤ γ + ⟪ξ, z - x⟫ + h}) :
    ENNReal.ofReal (A * ρ) ^ d ≤
      ENNReal.ofReal (T ^ d / volume.real (ball (0 : E) 1) * (8 / 3)) *
        volume (ball x ρ ∩ {y | y ∈ ball (0 : E) (2 * ρ₁) ∧ u y ≤ M}) := by
  have hω : 0 < volume.real (ball (0 : E) 1) := volume_real_ball_pos d
  have hT : 0 ≤ T := hA.trans hAT
  refine le_trans ?_ (mul_le_mul' le_rfl (hdens.trans (measure_mono ?_)))
  · rw [ofReal_mul_pow_eq_mul_volume_ball x hA hρ, volume_ball_eq x hρ,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ T ^ d / volume.real (ball (0 : E) 1) * (ρ ^ d * volume.real (ball (0 : E) 1)) := by
          gcongr
      _ = _ := by ring
  · rintro z ⟨hz1, hz2⟩
    have hz := mem_ball_iff_norm.1 hz1
    have hξz : ⟪ξ, z - x⟫ ≤ s * 1 := (real_inner_le_norm _ _).trans (mul_le_mul hξ
      (hz.le.trans hρ1) (norm_nonneg _) ((norm_nonneg _).trans hξ))
    exact ⟨hz1, mem_ball_zero_iff.2 (by linarith [norm_sub_norm_le z x]),
      show u z ≤ M by linarith [hΦ z]⟩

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
  obtain ⟨Φ, Ψ, CΦ, B, hCΦ, hΦc, hΨ, hΦB, hΦ0, hΦΨ, hΦ2, hΦM⟩ :=
    exists_barrier d hd hl hlL hσ₀ hρ₁ (by linarith)
  set ω := volume.real (ball (0 : E) 1)
  have hω : 0 < ω := volume_real_ball_pos d
  obtain ⟨Cr, hCr0, hCr⟩ := exists_good_rings d (ε := (1 / 4) ^ d / 2) (by positivity) hρ₁
    (by linarith)
  set κ : ℝ := Cr * (32 / 6) ^ 2 * 6 with hκ_def
  have hκ : 0 < κ := by positivity
  set ε₀ : ℝ := min 1 (lam / (28 * κ))
  have hε₀ : 0 < ε₀ := lt_min one_pos (by positivity)
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  set a' : ℝ := (κ * (ε₀ / lam)) ^ d / ω with ha'_def
  set b' : ℝ := (κ * ((1 + CΦ) / lam)) ^ d / ω * (8 / 3) with hb'_def
  have hb' : 0 < b' := by positivity
  set M : ℝ := B + B / 7 + Cr * ((1 + CΦ) / lam)
  refine ⟨ε₀, (1 / 7) ^ d / 2 / b', M, hε₀, by positivity, ?_⟩
  intro σ hσ hσ2 u hu0 hu ⟨xb, hxb, huxb⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  set g : E → ℝ := fun y ↦ u y - Φ y
  set Γ := convexEnvelope (ball (0 : E) 3) g
  have hgc : ContinuousOn g (closedBall 0 1) :=
    (hu.2.1.mono (closedBall_subset_ball (by norm_num))).sub hΦc.continuousOn
  have hg0 (y : E) (_ : y ∈ ball (0 : E) 3) (hy : y ∉ ball (0 : E) 1) : 0 ≤ g y := by
    rw [mem_ball_zero_iff, not_lt] at hy
    simpa only [g, hΦ0 y hy, sub_zero] using hu0 y
  have hgxb : g xb ≤ -1 := by simp only [g]; linarith [hΦ2 xb hxb]
  set s := -g xb / 7 with hs_def
  have hs : 1 / 7 ≤ s := by rw [hs_def]; linarith
  have hsB : s ≤ B / 7 := by simp only [hs_def, g]; linarith [hu0 xb, (hΦB xb).2]
  -- contact points with a small slope, and the radii of `pinched_radius`
  set S := {x | x ∈ abpContact g ∧ ∃ ξ : E, ‖ξ‖ ≤ s ∧
    ∀ y ∈ ball (0 : E) 3, Γ x + ⟪ξ, y - x⟫ ≤ Γ y}
  have hslopes : closedBall (0 : E) s ⊆ subdiff (ball 0 3) Γ S := fun η hη ↦ by
    obtain ⟨x, hxF, hsupp⟩ := closedBall_subset_subdiff_abpContact hgc hg0
      (ball_subset_ball (by norm_num) hxb) (by linarith) hη
    exact ⟨x, ⟨hxF.1, η, mem_closedBall_zero_iff.1 hη, hsupp⟩, hsupp⟩
  choose! ξ hξ using fun x (hx : x ∈ S) ↦ hx.2
  set F : E → ℝ := fun x ↦ (ε₀ + if ‖x‖ < ρ₁ then CΦ else 0) / lam
  have hF0 (x : E) : 0 < F x := by simp only [F]; split_ifs <;> positivity
  have hFle (x : E) : F x ≤ (1 + CΦ) / lam := by
    simp only [F]; gcongr; split_ifs <;> linarith
  have hFM (x : E) (hx : x ∈ S) : (ε₀ - nonlocalPucciMinus σ lam Lam Φ x) / lam ≤ F x := by
    obtain ⟨h1, h2⟩ := hΦM σ hσ hσ2 x hx.1.1
    simp only [F]
    gcongr
    split_ifs with h
    · linarith
    · linarith [h2 (not_lt.1 h)]
  choose! ρ hρ0 hρ1 hpinch hdens using fun x (hx : x ∈ S) ↦ pinched_radius hd hσ0 hσ2 hCr0.le hl
    hlL hu hu0 hΦc hΨ hΦB hΦ0 hΦΨ hρ₁ (by linarith) (fun h F hF h0 hc hi ↦ hCr σ F h hσ0 hσ2 hF h0
      hc hi) hx.1 (hξ x hx).2 (hF0 x) (hFM x hx)
  set G := {y | y ∈ ball (0 : E) (2 * ρ₁) ∧ u y ≤ M}
  have hG : MeasurableSet G := by
    convert measurableSet_ball.subtype_image ((hu.2.1.mono (ball_subset_ball (by linarith :
      2 * ρ₁ ≤ 2))).domRestrict.measurable (measurableSet_Iic (a := M))) using 1
    ext y; simp [G, and_comm]
  have hterm (x : E) (hx : x ∈ S) : ENNReal.ofReal (Cr * F x * (32 / 6) ^ 2 * (6 * ρ x)) ^ d ≤
      ENNReal.ofReal a' * volume (ball x (ρ x)) +
        ENNReal.ofReal b' * volume (ball x (ρ x) ∩ G) := by
    have h0 := hρ0 x hx
    have hF := hF0 x
    have hρx := hρ1 x hx
    rw [show Cr * F x * (32 / 6) ^ 2 * (6 * ρ x) = κ * F x * ρ x by rw [hκ_def]; ring]
    by_cases hx1 : ‖x‖ < ρ₁
    · -- near the barrier's bad set: use the density of `G`
      have hCF : Cr * F x * ρ x ^ 2 ≤ Cr * ((1 + CΦ) / lam) :=
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0.le (by linarith))).trans
          (mul_le_mul_of_nonneg_left (hFle x) hCr0.le)
      exact le_add_left (ofReal_mul_pow_le_mul_volume_inter (by positivity)
        (mul_le_mul_of_nonneg_left (hFle x) hκ.le) h0 (by linarith) (by linarith) hx1
        (hx.1.2.1.trans_lt hx.1.2.2).le (hξ x hx).1 (fun z ↦ (hΦB z).2)
        (by simp only [M]; linarith) (hdens x hx))
    · -- away from it: `F = ε₀ / λ`
      rw [ofReal_mul_pow_eq_mul_volume_ball x (by positivity) h0, ha'_def]
      simp only [F, hx1, ite_false, add_zero]
      exact le_self_add
  have hmain := ofReal_pow_le_of_pinched_balls (S := S) (fun x hx ↦ hx.1.1) hG (by linarith)
    hslopes hρ0 (fun x hx ↦ (hρ1 x hx).trans (by linarith)) (fun x hx ↦ (hξ x hx).2) hpinch hterm
  -- the first term is small by the choice of `ε₀`
  have hsmall : a' * (2 ^ d * ω) ≤ (1 / 7) ^ d / 2 := by
    refine pow_div_mul_two_pow_mul_le hd hω (by positivity) ?_
    calc _ ≤ κ * (lam / (28 * κ) / lam) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  rw [volume_ball_eq _ two_pos, ← ENNReal.ofReal_mul (by positivity)] at hmain
  have h1 : ENNReal.ofReal ((1 / 7) ^ d / 2) + ENNReal.ofReal ((1 / 7) ^ d / 2) ≤
      ENNReal.ofReal ((1 / 7) ^ d / 2) + ENNReal.ofReal b' * volume G := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
      ENNReal.ofReal_pow (by norm_num)]
    exact le_trans (by gcongr) (hmain.trans (by gcongr))
  have h2 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h1
  rw [ENNReal.ofReal_div_of_pos hb']
  exact ENNReal.div_le_of_le_mul' h2


end EllipticRegularity
