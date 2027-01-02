import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Regularity.MeasureToPointwise
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Regularity.Tail
import PDEResLib.EllipticRegularity.Kinetic.Regularity.Holder

/-!
# Hölder continuity for kinetic equations with jumps

The lower bound for nonnegative supersolutions improves the oscillation by a fixed factor from
`B_{2R}` to `B_{1/2}`. The values for large velocities are not in the smaller interval, so the
iteration keeps the function in intervals whose lengths grow slowly with the velocity. The jumps to
large velocities then change the source only by a small amount.

## Main results

* `exists_holder_of_isJumpSub`: bounded solutions of `(∂ₜ + v · ∇ₓ) f = L f + h` with a bounded
  source are Hölder continuous.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s b q R : ℝ} {g : Phase d → ℝ} {c ℓ : ℝ}

/-! ### Functions with values near an interval -/

/-- The sets `{|t| < 2R, |x| < 2R, |v| < bⁱ 2R}`. -/
private def growthSet (d : ℕ) (b R : ℝ) (i : ℕ) : Set (Phase d) :=
  {y | |y.1| < 2 * R ∧ ‖y.2.1‖ < 2 * R ∧ ‖y.2.2‖ < b ^ i * (2 * R)}

/-- On the set with number `i` the distance of `g` to `c` is at most `(2 qⁱ - 1) ℓ`. In particular
the values on `B_{2R}` lie in `[c - ℓ, c + ℓ]`. -/
private def IsTrapped (b q R : ℝ) (g : Phase d → ℝ) (c ℓ : ℝ) : Prop :=
  ∀ᵐ y, ∀ i : ℕ, y ∈ growthSet d b R i → |g y - c| ≤ (2 * q ^ i - 1) * ℓ

/-- The first set is a ball. -/
private theorem growthSet_zero : growthSet d b R 0 = ball 0 (2 * R) := by
  ext y; simp [growthSet, Prod.norm_def]

/-- The sets contain the points that are reached from `B_R` by jumps of bounded length. -/
private theorem add_jump_mem_growthSet (hb : 1 ≤ b) {z : Phase d} (hz : z ∈ ball 0 R)
    {w : EuclideanSpace ℝ (Fin d)} {i : ℕ} (hw : ‖w‖ < b ^ i * R) :
    z + jump w ∈ growthSet d b R i := by
  have hR := pos_of_mem_ball hz
  rw [mem_ball_zero_iff] at hz
  obtain ⟨h1, h2, h3⟩ := norm_phase_le_iff.1 (le_refl ‖z‖)
  have hbi : R ≤ b ^ i * R := le_mul_of_one_le_left hR.le (one_le_pow₀ hb)
  exact ⟨by simpa [jump] using (by linarith : |z.1| < 2 * R),
    by simpa [jump] using (by linarith : ‖z.2.1‖ < 2 * R),
    (norm_add_le z.2.2 w).trans_lt (by linarith)⟩

/-- Dilations by `τ` map each of the sets for `b = τ⁻¹` into the one before. -/
private theorem mapsTo_scaleMap_growthSet {τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (i : ℕ) :
    MapsTo (scaleMap s 0 τ) (growthSet d τ⁻¹ R (i + 1)) (growthSet d τ⁻¹ R i) := by
  rintro y ⟨ht, hx, hv⟩
  have hp {a : ℝ} (ha : 0 ≤ a) : |τ ^ a| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact Real.rpow_le_one hτ.le hτ1 ha
  rw [pow_succ', mul_assoc, lt_inv_mul_iff₀ hτ] at hv
  simp only [growthSet, scaleMap, zero_kmul, mem_ofPred_eq, abs_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hτ]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) (hp (by positivity))).trans_lt ht,
    (mul_le_of_le_one_left (norm_nonneg _) (hp (by positivity))).trans_lt hx, hv⟩

/-- The values on balls contained in `B_{2R}`. -/
private theorem IsTrapped.ae_ball (h : IsTrapped b q R g c ℓ) {r : ℝ} (hr : r ≤ 2 * R) :
    ∀ᵐ y ∂volume.restrict (ball 0 r), |g y - c| ≤ ℓ :=
  (ae_restrict_iff' measurableSet_ball).2 (h.mono fun y hy hyr ↦
    (hy 0 (growthSet_zero.symm ▸ ball_subset_ball hr hyr)).trans_eq (by ring))

/-- The function `-g` has values near the reflected interval. -/
private theorem IsTrapped.neg (h : IsTrapped b q R g c ℓ) : IsTrapped b q R (-g) (-c) ℓ :=
  h.mono fun y hy i hi ↦ by simpa [abs_sub_comm, neg_add_eq_sub] using hy i hi

/-- Properties that hold almost everywhere are preserved by dilations. -/
private theorem ae_comp_scaleMap {z : Phase d} {r : ℝ} (hr : 0 < r) {P : Phase d → Prop}
    (h : ∀ᵐ y, P y) : ∀ᵐ y, P (scaleMap s z r y) := by
  rw [← Measure.restrict_univ (μ := volume)] at h ⊢
  exact ae_restrict_comp_scaleMap hr (mapsTo_univ _ _) h

/-- **The next scale**: if `g` is trapped and satisfies a better lower bound on `B_{1/2}`, then it
is trapped after scaling, with the length `q⁻¹ ℓ`. -/
private theorem IsTrapped.comp_scaleMap {τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hq : 1 ≤ q) (hℓ : 0 ≤ ℓ) (hR : 1 ≤ R) (hτR : τ ^ min 1 (2 * s) * (2 * R) ≤ 1 / 2)
    (h : IsTrapped τ⁻¹ q R g c ℓ)
    (h' : ∀ᵐ y ∂volume.restrict (ball 0 (1 / 2)), c - ℓ + 2 * (1 - q⁻¹) * ℓ ≤ g y) :
    IsTrapped τ⁻¹ q R (g ∘ scaleMap s 0 τ) (c + (1 - q⁻¹) * ℓ) (q⁻¹ * ℓ) := by
  have hT : MapsTo (scaleMap s (0 : Phase d) τ) (ball 0 (2 * R)) (ball 0 (1 / 2)) :=
    (mapsTo_scaleMap_ball hs hτ hτ1 norm_zero.le _).mono_right
      (ball_subset_ball (by simpa using hτR))
  filter_upwards [ae_comp_scaleMap hτ h, ae_comp_scaleMap hτ ((ae_restrict_iff'
    measurableSet_ball).1 (h'.and (h.ae_ball (by linarith))))] with y h1 h2 i hi
  have hqℓ : q⁻¹ * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ (inv_le_one_of_one_le₀ hq)
  rw [abs_le, comp_apply]
  cases i with
  | zero =>
    obtain ⟨h2, h3⟩ := h2 (hT (growthSet_zero ▸ hi))
    constructor <;> linarith [(abs_le.1 h3).2]
  | succ i =>
    have h1 := abs_le.1 (h1 i (mapsTo_scaleMap_growthSet hs hτ hτ1 i hi))
    have e : (2 * q ^ (i + 1) - 1) * (q⁻¹ * ℓ) = (2 * q ^ i - q⁻¹) * ℓ := by
      rw [pow_succ]; field_simp
    constructor <;> linarith

/-! ### Oscillation decay -/

/-- The choice of the rate of decay. -/
private theorem exists_rate {t : ℝ} (ht : t < 1) (C : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ q : ℝ, 1 < q ∧ q * t < 1 ∧ 2 * (q - 1) * C * (1 - q * t)⁻¹ ≤ δ ∧ 2 * (1 - q⁻¹) ≤ ε := by
  have h0 : 1 - 1 * t ≠ 0 := by linarith
  have h1 : ContinuousAt (fun q : ℝ ↦ q * t) 1 := by fun_prop
  have h2 : ContinuousAt (fun q : ℝ ↦ 2 * (q - 1) * C * (1 - q * t)⁻¹) 1 := by
    fun_prop (disch := assumption)
  have h3 : ContinuousAt (fun q : ℝ ↦ 2 * (1 - q⁻¹)) 1 := by fun_prop (disch := norm_num)
  exact (((h1.eventually_lt_const (by simpa using ht)).and ((h2.eventually_le_const
    (by simpa using hδ)).and (h3.eventually_le_const (by simpa using hε)))).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi 1))).exists.imp fun q h ↦ ⟨h.2, h.1⟩

/-- The jumps from `B_R` into the set where the normalised function is negative. -/
private theorem IsTrapped.ae_integral_le {lam Lam : ℝ}
    {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsTrapped b q R g c ℓ) (hℓ : 0 < ℓ)
    (hR : 0 < R) (hb : 1 < b) (hq : 1 ≤ q) (hqb : q * b ^ (-2 * s) < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) : ∀ᵐ z ∂volume.restrict (ball 0 R),
      ∫ w, max (-(ℓ⁻¹ * (g (z + jump w) - c + ℓ))) 0 * K z w ≤
        2 * (q - 1) * (Lam * R ^ (-2 * s)) * (1 - q * b ^ (-2 * s))⁻¹ := by
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [Measure.ae_ae_of_ae_prod (quasiMeasurePreserving_add_jump.ae h)] with z hz hzR
  refine hK.integral_mul_le_of_growth hLam (ball_subset_velocityBall le_rfl hzR) hR hb hq hqb
    (fun w ↦ le_max_right _ _) (hz.mono fun w hw j hj ↦ max_le ?_ ?_)
  · rw [← mul_neg, inv_mul_le_iff₀ hℓ]
    linarith [(abs_le.1 (hw j (add_jump_mem_growthSet hb.le hzR hj))).1]
  · linarith [one_le_pow₀ hq (n := j)]

/-- The equation of the positive part of the normalised function. -/
private theorem IsTrapped.isJumpSub_neg_max_zero {lam Lam σ δ : ℝ}
    {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsTrapped b q R g c ℓ) (hs : 0 < s)
    (hs1 : s < 1) (hℓ : 0 < ℓ) (hR : 0 < R) (hb : 1 < b) (hq : 1 ≤ q) (hqb : q * b ^ (-2 * s) < 1)
    (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K)
    (hg : IsJumpSub s K (ball 0 R) (-g) fun _ ↦ σ)
    (hδ : 2 * (q - 1) * (Lam * R ^ (-2 * s)) * (1 - q * b ^ (-2 * s))⁻¹ ≤ δ) :
    IsJumpSub s K (ball 0 R) (-fun z ↦ max (ℓ⁻¹ * (g z - c + ℓ)) 0) fun _ ↦ ℓ⁻¹ * σ + δ := by
  have hU := ball_subset_velocityBall (d := d) (le_refl R)
  have h1 : IsJumpSub s K (ball 0 R) (-fun z ↦ ℓ⁻¹ * (g z - c + ℓ)) fun _ ↦ ℓ⁻¹ * σ := by
    convert (hg.sub_const hs hs1 hLam hK isOpen_ball hU (ℓ - c)).const_smul hs hs1 hLam hK
      isOpen_ball hU (inv_nonneg.2 hℓ.le) using 1
    funext z
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  exact h1.neg_max_zero hs hs1 hLam hK isOpen_ball hU
    ((h.ae_ball (by linarith)).mono fun z hz ↦
      mul_nonneg (by positivity) (by linarith [(abs_le.1 hz).1]))
    ((h.ae_integral_le hℓ hR hb hq hqb hLam hK).mono fun z hz ↦ hz.trans hδ)

/-- **From measure to a pointwise bound** for small sources. -/
private theorem exists_ae_le_of_source_le (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) : ∃ R θ δ : ℝ, 10 ≤ R ∧ 0 < θ ∧ 0 < δ ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (u : Phase d → ℝ) (κ : ℝ),
      IsJumpKernel s lam Lam R K → 0 ≤ κ → κ ≤ δ → IsJumpSub s K (ball 0 R) (-u) (fun _ ↦ κ) →
      (∀ᵐ z, 0 ≤ u z) → ENNReal.ofReal (1 / 2) * volume (pastCylinder d) ≤
        volume {z ∈ pastCylinder d | 1 ≤ u z} →
      ∀ᵐ z ∂volume.restrict (ball 0 (1 / 2)), θ ≤ u z := by
  obtain ⟨R, θ, A, hR, hθ, -, hA, h⟩ := exists_ae_le_of_half_measure_le d hs hs1 hlam hLam
  refine ⟨R, θ / 2, min 1 (θ / (2 * A)), hR, by positivity, by positivity,
    fun K u κ hK hκ hκδ hu hu0 hm ↦ (h K u κ hK hκ (hκδ.trans (min_le_left _ _)) hu hu0 hm).mono
      fun z hz ↦ ?_⟩
  linarith [(le_div_iff₀' (by positivity)).1 (hκδ.trans (min_le_right _ _))]

/-- **The lower bound is improved** if `g` is in the upper half of the interval on half of the set
of earlier times. -/
private theorem exists_ae_add_le (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) :
    ∃ R τ q δ : ℝ, 10 ≤ R ∧ 0 < τ ∧ τ < 1 ∧ 1 < q ∧ τ ^ (2 * s) ≤ q⁻¹ ∧
      τ ^ min 1 (2 * s) * (2 * R) ≤ 1 / 2 ∧ 0 < δ ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (g : Phase d → ℝ) (c ℓ σ : ℝ),
      IsJumpKernel s lam Lam R K → 0 ≤ σ → 0 ≤ ℓ → σ ≤ δ * ℓ →
      IsJumpSub s K (ball 0 R) (-g) (fun _ ↦ σ) → IsTrapped τ⁻¹ q R g c ℓ →
      ENNReal.ofReal (1 / 2) * volume (pastCylinder d) ≤
        volume {z ∈ pastCylinder d | c - g z ≤ 0} →
      ∀ᵐ z ∂volume.restrict (ball 0 (1 / 2)), c - ℓ + 2 * (1 - q⁻¹) * ℓ ≤ g z := by
  obtain ⟨R, θ, δ, hR, hθ, hδ, hMP⟩ := exists_ae_le_of_source_le d hs hs1 hlam hLam
  obtain ⟨τ, hτ, hτ1, hτR⟩ := exists_rpow_mul_le (by positivity : 0 < min 1 (2 * s)) (2 * R)
    one_half_pos
  replace hτ1 : τ < 1 := hτ1.lt_of_ne (by rintro rfl; rw [Real.one_rpow] at hτR; linarith)
  have e : τ⁻¹ ^ (-2 * s) = τ ^ (2 * s) := by simp [Real.inv_rpow hτ.le, Real.rpow_neg hτ.le]
  obtain ⟨q, hq1, hqt, hqδ, hqθ⟩ := exists_rate (e ▸ Real.rpow_lt_one hτ.le hτ1 (by positivity))
    (Lam * R ^ (-2 * s)) hθ (half_pos hδ)
  refine ⟨R, τ, q, δ / 2, hR, hτ, hτ1, hq1, (le_inv_mul_iff₀ (by positivity)).2 (e ▸ hqt).le
    |>.trans_eq (mul_one _), hτR, half_pos hδ, fun K g c ℓ σ hK hσ hℓ hσℓ hg ht hm ↦ ?_⟩
  rcases hℓ.eq_or_lt with rfl | hℓ
  · exact (ht.ae_ball (by linarith)).mono fun y hy ↦ by linarith [(abs_le.1 hy).1]
  have h := ht.isJumpSub_neg_max_zero hs hs1 hℓ (by linarith) (one_lt_inv_iff₀.2 ⟨hτ, hτ1⟩) hq1.le
    hqt hLam hK hg hqδ
  filter_upwards [hMP K _ _ hK (by positivity) (by linarith [(inv_mul_le_iff₀' hℓ).2 hσℓ]) h
    (.of_forall fun z ↦ le_max_right _ _) (hm.trans (measure_mono fun z hz ↦ ⟨hz.1,
      le_max_of_le_left ((le_inv_mul_iff₀ hℓ).2 (by linarith [hz.2]))⟩))] with z hz
  have h1 := (le_inv_mul_iff₀ hℓ).1 ((le_max_iff.1 hz).resolve_right hθ.not_ge)
  linarith [mul_le_mul_of_nonneg_left hqθ hℓ.le]

/-- **One step of oscillation decay.** -/
private theorem exists_decay_step (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) :
    ∃ R τ q δ : ℝ, 10 ≤ R ∧ 0 < τ ∧ τ < 1 ∧ 1 < q ∧ τ ^ (2 * s) ≤ q⁻¹ ∧ 0 < δ ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (g : Phase d → ℝ) (c ℓ σ : ℝ),
      IsJumpKernel s lam Lam R K → 0 ≤ σ → 0 ≤ ℓ → σ ≤ δ * ℓ →
      IsJumpSub s K (ball 0 R) g (fun _ ↦ σ) → IsJumpSub s K (ball 0 R) (-g) (fun _ ↦ σ) →
      IsTrapped τ⁻¹ q R g c ℓ → ∃ c', IsTrapped τ⁻¹ q R (g ∘ scaleMap s 0 τ) c' (q⁻¹ * ℓ) := by
  obtain ⟨R, τ, q, δ, hR, hτ, hτ1, hq, hτq, hτR, hδ, hstep⟩ := exists_ae_add_le d hs hs1 hlam hLam
  refine ⟨R, τ, q, δ, hR, hτ, hτ1, hq, hτq, hδ, fun K g c ℓ σ hK hσ hℓ hσℓ hg hg' ht ↦ ?_⟩
  have hT {g : Phase d → ℝ} {c : ℝ} (ht : IsTrapped τ⁻¹ q R g c ℓ) :=
    ht.comp_scaleMap hs hτ hτ1.le hq.le hℓ (by linarith) hτR
  rcases le_measure_nonpos_or_le_measure_neg_nonpos volume le_rfl (pastCylinder d)
    (fun z ↦ c - g z) with hm | hm
  · exact ⟨_, hT ht (hstep K g c ℓ σ hK hσ hℓ hσℓ hg' ht hm)⟩
  · have h := (hT ht.neg (hstep K (-g) (-c) ℓ σ hK hσ hℓ hσℓ (by rwa [neg_neg]) ht.neg
      (by simpa [neg_add_eq_sub] using hm))).neg
    rw [Pi.neg_comp, neg_neg] at h
    exact ⟨_, h⟩

/-- **One step of oscillation decay** around a point `z` at the scale `ρ`. -/
private theorem exists_decay_step_scaleMap (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) :
    ∃ R τ q δ : ℝ, 10 ≤ R ∧ 0 < τ ∧ τ < 1 ∧ 1 < q ∧ τ ^ (2 * s) ≤ q⁻¹ ∧ 0 < δ ∧
      ∀ (R₀ : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f : Phase d → ℝ) (A c ℓ ρ : ℝ)
      (z : Phase d), IsJumpKernel s lam Lam R₀ K → 0 ≤ A → 0 ≤ ℓ → ρ ^ (2 * s) * A ≤ δ * ℓ →
      IsJumpSub s K (ball 0 R₀) f (fun _ ↦ A) → IsJumpSub s K (ball 0 R₀) (-f) (fun _ ↦ A) →
      0 < ρ → ρ ≤ 1 → ‖z.2.2‖ + ρ * R ≤ R₀ → MapsTo (scaleMap s z ρ) (ball 0 R) (ball 0 R₀) →
      IsTrapped τ⁻¹ q R (f ∘ scaleMap s z ρ) c ℓ →
      ∃ c', IsTrapped τ⁻¹ q R (f ∘ scaleMap s z (ρ * τ)) c' (q⁻¹ * ℓ) := by
  obtain ⟨R, τ, q, δ, hR, hτ, hτ1, hq, hτq, hδ, hstep⟩ := exists_decay_step d hs hs1 hlam hLam
  refine ⟨R, τ, q, δ, hR, hτ, hτ1, hq, hτq, hδ,
    fun R₀ K f A c ℓ ρ z hK hA hℓ hAℓ h h' hρ hρ1 hzR hU hc ↦ ?_⟩
  have hT {f : Phase d → ℝ} (h : IsJumpSub s K (ball 0 R₀) f fun _ ↦ A) :=
    h.comp_scaleMap hs hs1 hLam hK isOpen_ball (ball_subset_velocityBall le_rfl) hρ hρ1 hU
  have e : (f ∘ scaleMap s z ρ) ∘ scaleMap s 0 τ = f ∘ scaleMap s z (ρ * τ) :=
    funext fun y ↦ congrArg f (scaleMap_scaleMap_zero z hρ.le hτ.le y)
  exact e ▸ hstep _ _ c ℓ _ (hK.scaledKernel hs hs1 hLam hρ hρ1 hzR) (by positivity) hℓ
    hAℓ (hT h) (hT h') hc

/-- **Geometric decay of the oscillation** of a bounded solution around a point `z`. -/
private theorem exists_oscillation_decay (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) :
    ∃ R τ η δ : ℝ, 10 ≤ R ∧ 0 < τ ∧ τ < 1 ∧ 0 < η ∧ η < 1 ∧ 0 < δ ∧
      ∀ (R₀ : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f : Phase d → ℝ) (A N r : ℝ)
      (z : Phase d), IsJumpKernel s lam Lam R₀ K → 0 ≤ A → 0 ≤ N → A ≤ δ * N → (∀ᵐ z, |f z| ≤ N) →
      IsJumpSub s K (ball 0 R₀) f (fun _ ↦ A) → IsJumpSub s K (ball 0 R₀) (-f) (fun _ ↦ A) →
      0 < r → r ≤ 1 → ‖z.2.2‖ + r * R ≤ R₀ →
      (∀ ρ, 0 < ρ → ρ ≤ r → MapsTo (scaleMap s z ρ) (ball 0 R) (ball 0 R₀)) →
      ∀ k : ℕ, ∃ c, ∀ᵐ y ∂volume.restrict (ball 0 R),
        |f (scaleMap s z (r * τ ^ k) y) - c| ≤ η ^ k * N := by
  obtain ⟨R, τ, q, δ, hR, hτ, hτ1, hq, hτq, hδ, hstep⟩ :=
    exists_decay_step_scaleMap d hs hs1 hlam hLam
  refine ⟨R, τ, q⁻¹, δ, hR, hτ, hτ1, by positivity, inv_lt_one_of_one_lt₀ hq, hδ,
    fun R₀ K f A N r z hK hA hN hAN hf h h' hr hr1 hzR hU ↦ ?_⟩
  suffices key : ∀ k : ℕ, ∃ c, IsTrapped τ⁻¹ q R (f ∘ scaleMap s z (r * τ ^ k)) c (q⁻¹ ^ k * N) from
    fun k ↦ (key k).imp fun c hc ↦ hc.ae_ball (by linarith)
  intro k
  induction k with
  | zero =>
    refine ⟨0, (ae_comp_scaleMap (s := s) (z := z) hr hf).mono fun y hy i _ ↦ ?_⟩
    simpa using hy.trans (le_mul_of_one_le_left hN (by linarith [one_le_pow₀ hq.le (n := i)]))
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hρ : 0 < r * τ ^ k := by positivity
    have hρr : r * τ ^ k ≤ r := mul_le_of_le_one_right hr.le (pow_le_one₀ hτ.le hτ1.le)
    have hp : (r * τ ^ k) ^ (2 * s) ≤ q⁻¹ ^ k := by
      rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_pow_comm hτ.le]
      exact (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hr.le hr1
        (by positivity))).trans (pow_le_pow_left₀ (by positivity) hτq k)
    rw [pow_succ τ, ← mul_assoc, pow_succ' q⁻¹, mul_assoc q⁻¹]
    exact hstep R₀ K f A c _ _ z hK hA (by positivity)
      ((mul_le_mul hp hAN hA (by positivity)).trans_eq (mul_left_comm _ _ _)) h h' hρ
      (hρr.trans hr1) (le_trans (by gcongr) hzR) (hU _ hρ hρr) hc

/-- Dilations at points of `B_{R/4}` with a small factor map a given ball into `B_R`. -/
private theorem exists_mapsTo_scaleMap_ball (d : ℕ) {s R R₁ : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hR₁ : 0 < R₁) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ z ∈ ball (0 : Phase d) (R / 4),
      ‖z.2.2‖ + t * R₁ ≤ R ∧
        ∀ ρ, 0 < ρ → ρ ≤ t → MapsTo (scaleMap s z ρ) (ball 0 R₁) (ball 0 R) := by
  obtain ⟨t, ht, ht1, htR⟩ := exists_rpow_mul_le (by positivity : 0 < min 1 (2 * s))
    ((1 + R) * R₁) (by positivity : 0 < R / 4)
  refine ⟨t, ht, ht1, fun z hz ↦ ?_⟩
  have hz := mem_ball_zero_iff.1 hz
  refine ⟨?_, fun ρ hρ hρt ↦
    (mapsTo_scaleMap_ball (M := R) hs hρ (hρt.trans ht1) (by linarith) R₁).mono_right
      (ball_subset_ball' ?_)⟩
  · have h1 : t * R₁ ≤ t ^ min 1 (2 * s) * ((1 + R) * R₁) := by
      gcongr
      · simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 (min_le_left 1 (2 * s))
      · exact le_mul_of_one_le_left hR₁.le (by linarith)
    linarith [(norm_phase_le_iff.1 (le_refl ‖z‖)).2.2]
  · have h1 : ρ ^ min 1 (2 * s) * ((1 + R) * R₁) ≤ t ^ min 1 (2 * s) * ((1 + R) * R₁) := by gcongr
    linarith [dist_zero_right z]

/-- **Oscillation on balls**: near the origin, a bounded solution is within `C ϱ^α` of a constant on
every small ball of radius `ϱ`. -/
private theorem exists_ae_abs_sub_le (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) {R : ℝ} (hR : 0 < R) :
    ∃ α C ϱ δ : ℝ, 0 < α ∧ 0 < C ∧ 0 < ϱ ∧ 0 < δ ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f : Phase d → ℝ) (A N : ℝ),
      IsJumpKernel s lam Lam R K → 0 ≤ A → 0 ≤ N → A ≤ δ * N → (∀ᵐ z, |f z| ≤ N) →
      IsJumpSub s K (ball 0 R) f (fun _ ↦ A) → IsJumpSub s K (ball 0 R) (-f) (fun _ ↦ A) →
      ∀ z ∈ ball 0 (R / 4), ∀ r, 0 < r → r ≤ ϱ →
        ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball z r), |f y - c| ≤ C * N * r ^ α := by
  obtain ⟨R₁, τ, η, δ, hR₁, hτ, hτ1, hη, hη1, hδ, hdecay⟩ :=
    exists_oscillation_decay d hs hs1 hlam hLam
  obtain ⟨α, C, hα, hC, hgeo⟩ := exists_ae_abs_sub_le_of_geometric (X := Phase d)
    (by positivity : 0 < τ ^ (1 + 2 * s)) (Real.rpow_lt_one hτ.le hτ1 (by positivity)) hη hη1
  obtain ⟨t, ht, ht1, hT⟩ := exists_mapsTo_scaleMap_ball d hs hR (by linarith : 0 < R₁)
  set ϱ := t ^ (1 + 2 * s) * (R₁ / (1 + R)) with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  refine ⟨α, C * (2 / ϱ ^ α), ϱ, δ, hα, by positivity, hϱ0, hδ,
    fun K f A N hK hA hN hAN hf h h' z hz r hr hrϱ ↦ ?_⟩
  refine (hgeo (μ := volume) f (ball z) ϱ (2 * N) hϱ0 (by positivity)
    (fun _ _ ↦ ball_subset_ball) (fun k ↦ ?_) r hr hrϱ).imp fun c hc ↦ hc.mono fun y hy ↦
      hy.trans_eq (by rw [Real.div_rpow hr.le hϱ0.le]; ring)
  obtain ⟨c, hc⟩ := hdecay R K f A N t z hK hA hN hAN hf h h' ht ht1 (hT z hz).1 (hT z hz).2 k
  have hp : t * τ ^ k ≤ 1 :=
    (mul_le_of_le_one_right ht.le (pow_le_one₀ hτ.le hτ1.le)).trans ht1
  refine ⟨c - η ^ k * N, c + η ^ k * N, by linarith, (ae_restrict_of_comp_scaleMap (s := s)
    (z := z) (P := fun y ↦ |f y - c| ≤ η ^ k * N) (by positivity) ?_ hc).mono fun y hy ↦ by
      rw [abs_le] at hy; constructor <;> linarith⟩
  rw [show (τ ^ (1 + 2 * s)) ^ k * ϱ = (t * τ ^ k) ^ (1 + 2 * s) * (R₁ / (1 + R)) by
    rw [hϱ, Real.mul_rpow ht.le (by positivity), Real.rpow_pow_comm hτ.le]; ring]
  exact preimage_scaleMap_ball_subset hs (by positivity) hp
    (by linarith [mem_ball_zero_iff.1 hz]) R₁

/-- **Hölder continuity**: if `f` is bounded and `f` and `-f` are subsolutions with a source that is
at most `A`, then `f` has a Hölder continuous representative. -/
theorem exists_holder_of_isJumpSub (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) {R : ℝ} (hR : 0 < R) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f : Phase d → ℝ) (A M : ℝ),
      IsJumpKernel s lam Lam R K → 0 ≤ A → (∀ᵐ z, |f z| ≤ M) →
      IsJumpSub s K (ball 0 R) f (fun _ ↦ A) → IsJumpSub s K (ball 0 R) (-f) (fun _ ↦ A) →
      ∃ u : Phase d → ℝ, f =ᵐ[volume.restrict (ball 0 (R / 4))] u ∧
        ∀ y ∈ ball 0 (R / 4), ∀ z ∈ ball 0 (R / 4), |u y - u z| ≤ C * (M + A) * dist y z ^ α := by
  obtain ⟨α, C, ϱ, δ, hα, hC, hϱ, hδ, hosc⟩ := exists_ae_abs_sub_le d hs hs1 hlam hLam hR
  refine ⟨α, 2 * (C + 1 / ϱ ^ α) * 3 ^ α * (1 + 1 / δ), hα, by positivity,
    fun K f A M hK hA hM h h' ↦ ?_⟩
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le (G := kinetic d) (ae_restrict_of_ae hM)
  have hfN : ∀ᵐ z, |f z| ≤ (1 + 1 / δ) * (M + A) := hM.mono fun z hz ↦
    hz.trans ((le_add_of_nonneg_right hA).trans (le_mul_of_one_le_left (by positivity)
      (by simp [hδ.le])))
  have hAN : A ≤ δ * ((1 + 1 / δ) * (M + A)) := by
    rw [show δ * ((1 + 1 / δ) * (M + A)) = δ * (M + A) + M + A by field_simp; ring]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨u, hu, huh⟩ := exists_holderOnWith_of_oscillation_decay (μ := volume) isOpen_ball
    (by positivity) (by positivity) hα hϱ (ae_restrict_of_ae hfN)
    (hosc K f A _ hK hA (by positivity) hAN hfN h h')
  exact ⟨u, hu, fun y hy z hz ↦ (huh y hy z hz).trans_eq (by ring)⟩

end EllipticRegularity.Kinetic.Nonlocal
