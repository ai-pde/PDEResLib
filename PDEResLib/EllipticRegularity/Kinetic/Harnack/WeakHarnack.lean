import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Harnack
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.LocalMaximum
import PDEResLib.EllipticRegularity.Kinetic.Harnack.LowerBound

/-!
# The weak Harnack inequality for kinetic equations

Let `h ≥ 0` be a supersolution. If `h` is not everywhere at least `1` near the origin, then the sets
`{h > M₀ Mᵏ}` are small in a ball of earlier times, and their measure decays geometrically on the
balls `V_k` of radius `(1 + 2⁻ᵏ)/4`. Indeed, a cylinder in which `{h > M₀ M^{k+1}}` has density
above `δ` is followed by a cylinder in which `h > M₀ Mᵏ`. By the induction hypothesis its radius is
at most a small multiple of `2⁻ᵏ`, so the later cylinder lies in `V_k`, and the covering
lemma with a time delay gives the factor `30^{4d+2} δ`. The decay of the measures gives a bound of
`∫ h^ε`.

## Main results

* `exists_weakHarnack_of_isEllipticSub_neg`: the **weak Harnack inequality**.

## References

* J. Guerand, C. Mouhot, *Quantitative De Giorgi methods in kinetic theory*, J. Éc. polytech. Math.
  9 (2022), Section 4.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- The point `(-11/2, 0, 0)`, the centre of a ball of earlier times. -/
def pastCenter (d : ℕ) : Phase d :=
  (-11 / 2, 0, 0)

/-- A ball around `pastCenter d` lies in the unit cylinder around `(-5, 0, 0)`. -/
private theorem ball_pastCenter_subset_cyl (d : ℕ) :
    ball (pastCenter d) (1 / 2) ⊆ cyl (-5, 0, 0) 1 := by
  intro z hz
  simp only [pastCenter, mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff, Prod.fst_sub,
    Prod.snd_sub, sub_zero, Real.norm_eq_abs, abs_lt] at hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  exact mem_cyl.2 ⟨by linarith, by linarith, by simpa using h3.trans (by norm_num),
    by simpa using h4.trans (by norm_num)⟩

/-- A ball around `pastCenter d` lies in every ball of radius at least six around the origin. -/
theorem ball_pastCenter_subset_ball (d : ℕ) {R : ℝ} (hR : 6 ≤ R) :
    ball (pastCenter d) (1 / 2) ⊆ ball 0 R :=
  ball_subset_ball' (le_trans (by rw [dist_zero_right]; norm_num [pastCenter, Prod.norm_def]) hR)

/-- The scaling around the later point of a small cylinder `Q_r(w)` with a point `q` of bounded size
sends a large ball to a small ball around `q`. -/
private theorem mapsTo_kinetic_map_freeFlow {R : ℝ} (hR : 10 ≤ R) {w q : Phase d} {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1 / 20) (hq : q ∈ cyl w r) (hq6 : ‖q‖ ≤ 6) :
    MapsTo ((kinetic d).map (freeFlow w (5 * r ^ 2)) r) (ball 0 R) (ball q (36 * R * r)) := by
  set z := freeFlow w (5 * r ^ 2)
  obtain ⟨p, rfl⟩ := (kinetic d).surjective_map z r hr q
  have hp : ‖p‖ ≤ 10 := by
    obtain ⟨h1, h2, h3, h4⟩ := (kinetic_map_freeFlow_mem_cyl w hr 5 1 p).1 (by simpa using hq)
    exact norm_phase_le_iff.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have h1 := (dist_kinetic_map_le hr.le (by linarith) z p).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))
  have h2 : ‖z‖ ≤ ‖(kinetic d).map z r p‖ + dist ((kinetic d).map z r p) z := by
    rw [dist_eq_norm, norm_sub_rev]
    exact norm_le_norm_add_norm_sub' _ _
  have hz : ‖z‖ ≤ 17 := by nlinarith [norm_nonneg z]
  refine (mapsTo_kinetic_map_ball hr (by linarith) hz R).mono_right (ball_subset_ball' ?_)
  rw [dist_comm]
  nlinarith

/-- The balls `V_k` of radius `(1 + 2⁻ᵏ)/4` of earlier times. -/
private def pastBall (d k : ℕ) : Set (Phase d) :=
  ball (pastCenter d) (1 / 4 + (1 / 2) ^ (k + 2))

/-- The balls `V_k` lie in `V_0`. -/
private theorem pastBall_subset (d k : ℕ) : pastBall d k ⊆ ball (pastCenter d) (1 / 2) := by
  refine ball_subset_ball ?_
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [pow_add]
  linarith

/-- The scaling around the later point of a small cylinder which meets `V_{k+1}` sends a large ball
to a subset of `V_k`. -/
private theorem mapsTo_pastBall {R : ℝ} (hR : 10 ≤ R) {w : Phase d} {r : ℝ} (hr : 0 < r) {k : ℕ}
    (hrk : r < (288 * R)⁻¹ * (1 / 2) ^ k) (hw : (cyl w r ∩ pastBall d (k + 1)).Nonempty) :
    MapsTo ((kinetic d).map (freeFlow w (5 * r ^ 2)) r) (ball 0 R) (pastBall d k) := by
  obtain ⟨q, hqw, hqV⟩ := hw
  have hR0 : 0 < R := by linarith
  have hk : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [lt_inv_mul_iff₀ (by positivity)] at hrk
  have hq := mem_ball_zero_iff.1 (ball_pastCenter_subset_ball d le_rfl (pastBall_subset d _ hqV))
  refine (mapsTo_kinetic_map_freeFlow hR hr (by nlinarith) hqw hq.le).mono_right
    (ball_subset_ball' ?_)
  have h1 := mem_ball.1 hqV
  rw [show k + 1 + 2 = k + 3 from rfl, pow_add] at h1
  rw [pow_add]
  linarith

/-- **One step of the decay.** If `{s < h} ∩ V_k` is small, and if a density of `{t ≤ h}` above
`60^{-(4d+2)}` in a cylinder implies `s < h` on the following cylinder, then the bound of the
measure of `{t < h} ∩ V_{k+1}` is smaller by the factor `2^{-(4d+2)}`. -/
private theorem volume_lt_inter_pastBall_le {R : ℝ} (hR : 10 ≤ R) {h : Phase d → ℝ}
    (hh : Measurable h) {s t : ℝ} (hst : s ≤ t) (k : ℕ)
    (hlow : ∀ (w : Phase d) (r : ℝ), 0 < r → r ≤ 1 →
      MapsTo ((kinetic d).map (freeFlow w (5 * r ^ 2)) r) (ball 0 R) (ball 0 R) →
      ENNReal.ofReal ((1 / 60) ^ (4 * d + 2)) * volume (cyl w r) ≤
        volume ({z | t ≤ h z} ∩ cyl w r) →
      ∀ᵐ z ∂volume.restrict (cyl (freeFlow w (5 * r ^ 2)) (r / 2)), s < h z)
    (hk : volume ({z | s < h z} ∩ pastBall d k) ≤ ENNReal.ofReal ((1 / 60) ^ (4 * d + 2)) *
      volume (cyl (0 : Phase d) ((288 * R)⁻¹ * (1 / 2) ^ k))) :
    volume ({z | t < h z} ∩ pastBall d (k + 1)) ≤ ENNReal.ofReal ((1 / 60) ^ (4 * d + 2)) *
      volume (cyl (0 : Phase d) ((288 * R)⁻¹ * (1 / 2) ^ (k + 1))) := by
  set δ : ℝ := (1 / 60) ^ (4 * d + 2)
  have hδ : 0 < δ := by positivity
  set c : ℝ := (288 * R)⁻¹ * (1 / 2) ^ k with hc
  have hc0 : 0 < c := by positivity
  have hV : pastBall d (k + 1) ⊆ pastBall d k := ball_subset_ball
    (by gcongr _ + ?_; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia))
  have hEF : {z | t < h z} ∩ pastBall d (k + 1) ⊆ {z | s < h z} ∩ pastBall d k :=
    inter_subset_inter (fun z hz ↦ hst.trans_lt hz) hV
  have key := volume_le_mul_of_forall_cyl (E := {z | t < h z} ∩ pastBall d (k + 1))
    (F := {z | s < h z} ∩ pastBall d k) ((measurableSet_lt measurable_const hh).inter
      measurableSet_ball) (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono
        inter_subset_right)) hδ (pow_lt_one₀ (by norm_num) (by norm_num) (by lia))
      fun w r hr hw ↦ ?_
  · have e : ENNReal.ofReal δ * 30 ^ (4 * d + 2) = ENNReal.ofReal ((1 / 2) ^ (4 * d + 2)) := by
      rw [← ENNReal.ofReal_ofNat 30, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul hδ.le,
        ← mul_pow]
      norm_num
    refine key.trans ((mul_le_mul_right hk _).trans_eq ?_)
    rw [show (288 * R)⁻¹ * (1 / 2) ^ (k + 1) = 1 / 2 * c by rw [hc]; ring,
      volume_cyl_mul 0 0 (by norm_num) hc0, e, mul_left_comm]
  have hrc : r < c := lt_of_volume_cyl_lt hr hc0 (lt_of_mul_lt_mul_left'
    (hw.trans_le ((measure_mono (inter_subset_left.trans hEF)).trans hk)))
  obtain ⟨q, ⟨-, hqV⟩, hqw⟩ := nonempty_of_measure_ne_zero (bot_le.trans_lt hw).ne'
  have hT := mapsTo_pastBall hR hr hrc ⟨q, hqw, hqV⟩
  have hc1 : c ≤ 1 := (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
    (by linarith))).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hl := hlow w r hr (hrc.le.trans hc1) (hT.mono_right ((pastBall_subset d k).trans
    (ball_pastCenter_subset_ball d (by linarith))))
    (hw.le.trans (measure_mono (inter_subset_inter_left _ fun z hz ↦
      (le_of_lt hz.1 : t ≤ h z))))
  filter_upwards [(ae_restrict_iff' (measurableSet_cyl _ _)).1 hl] with z hz hzw
  obtain ⟨p, rfl⟩ := (kinetic d).surjective_map (freeFlow w (5 * r ^ 2)) r hr z
  exact ⟨hz hzw, hT (ball_subset_ball (by linarith) (preimage_kinetic_map_cyl_subset _ hr hzw))⟩

/-- **Geometric decay of the level sets.** If a nonnegative supersolution with a small source is not
almost everywhere at least `1` on `Q_{1/2}`, then the measure of `{h > M₀ Mᵏ}` in the ball `V_k` of
earlier times decays like `2^{-(4d+2)k}`. -/
private theorem exists_volume_lt_le_pow (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ R M₀ M δ : ℝ, 10 ≤ R ∧ 0 < M₀ ∧ 1 < M ∧ 0 < δ ∧ ∀ (h : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ), 0 ≤ A → A ≤ δ → Measurable h →
      IsEllipticSub (ball 0 R) lam Lam (-h) H S (fun _ ↦ A) → (∀ z, 0 ≤ h z) →
      (¬∀ᵐ z ∂volume.restrict (cyl 0 (1 / 2)), 1 ≤ h z) → ∀ k : ℕ,
      volume ({z | M₀ * M ^ k < h z} ∩ pastBall d k) ≤ ENNReal.ofReal ((1 / 60) ^ (4 * d + 2)) *
        volume (cyl (0 : Phase d) ((288 * R)⁻¹ * (1 / 2) ^ k)) := by
  obtain ⟨R, hR, hlow⟩ := exists_cyl_freeFlow_ae_le d hlam hLam
  have hR0 : 0 < (288 * R)⁻¹ := by positivity
  obtain ⟨θ₀, δ₀, hθ₀, hθ₀1, hδ₀, hlow₀⟩ := hlow ((1 / 60 * (288 * R)⁻¹) ^ (4 * d + 2))
    (by positivity)
  obtain ⟨θ, δ, hθ, hθ1, hδ, hlow⟩ := hlow ((1 / 60) ^ (4 * d + 2)) (by positivity)
  have hM : 1 < 2 / θ := (one_lt_div hθ).2 (by linarith)
  have hM₀ : 1 ≤ θ₀⁻¹ := one_le_inv_iff₀.2 ⟨hθ₀, hθ₀1.le⟩
  refine ⟨R, θ₀⁻¹, 2 / θ, min δ₀ δ, hR, by positivity, hM, by positivity,
    fun h H S A hA hAδ hm hh h0 hnot k ↦ ?_⟩
  have ht (k : ℕ) : 1 ≤ θ₀⁻¹ * (2 / θ) ^ k := one_le_mul_of_one_le_of_one_le hM₀
    (one_le_pow₀ hM.le)
  induction k with
  | zero =>
    contrapose! hnot
    have h1 := hlow₀ _ h H S A θ₀⁻¹ (-5, 0, 0) 1 hA (by positivity) ((hAδ.trans
      (min_le_left _ _)).trans (le_mul_of_one_le_right hδ₀.le hM₀)) hh (.of_forall h0) one_pos
      le_rfl (by simp [freeFlow, kinetic, MapsTo]) ?_
    · simpa [freeFlow, hθ₀.ne', Prod.mk_zero_zero] using h1
    · refine le_trans ?_ (hnot.le.trans (measure_mono (inter_subset_inter (fun z hz ↦ ?_)
        ((pastBall_subset d 0).trans (ball_pastCenter_subset_cyl d)))))
      · rw [pow_zero, mul_one, ← mul_one (288 * R)⁻¹, volume_cyl_mul 0 (-5, 0, 0) hR0 one_pos,
          mul_one, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
      · simpa using (le_of_lt hz : θ₀⁻¹ * (2 / θ) ^ 0 ≤ h z)
  | succ k ih =>
    refine volume_lt_inter_pastBall_le hR hm (by gcongr; exacts [hM.le, k.le_succ]) k
      (fun w r hr hr1 hT hv ↦ ?_) ih
    refine (hlow _ h H S A _ w r hA (by positivity) ((hAδ.trans (min_le_right _ _)).trans
      (le_mul_of_one_le_right hδ.le (ht (k + 1)))) hh (.of_forall h0) hr hr1 hT hv).mono
      fun z hz ↦ lt_of_lt_of_le ?_ hz
    have : θ * (θ₀⁻¹ * (2 / θ) ^ (k + 1)) = 2 * (θ₀⁻¹ * (2 / θ) ^ k) := by
      rw [pow_succ]
      field_simp
    linarith [ht k]

/-- The norm `(∫ u^ε)^{1/ε}` is homogeneous. -/
private theorem lintegral_const_mul_rpow {α : Type*} [MeasurableSpace α] (μ : Measure α) {u : α → ℝ}
    (hu : ∀ y, 0 ≤ u y) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    (∫⁻ y, ENNReal.ofReal ((c * u y) ^ ε) ∂μ) ^ (1 / ε) =
      ENNReal.ofReal c * (∫⁻ y, ENNReal.ofReal (u y ^ ε) ∂μ) ^ (1 / ε) := by
  simp only [Real.mul_rpow hc (hu _), ENNReal.ofReal_mul (Real.rpow_nonneg hc ε)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hc,
    mul_one_div_cancel hε.ne', Real.rpow_one]

/-- **The normalized estimate**: the integral of a power over a ball of earlier times is bounded if
the supersolution is not almost everywhere at least `1` on `Q_{1/2}`. -/
private theorem exists_setLIntegral_rpow_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ R ε K δ : ℝ, 10 ≤ R ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < K ∧ 0 < δ ∧ ∀ (h : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ), 0 ≤ A → A ≤ δ → Measurable h →
      IsEllipticSub (ball 0 R) lam Lam (-h) H S (fun _ ↦ A) → (∀ z, 0 ≤ h z) →
      (¬∀ᵐ z ∂volume.restrict (cyl 0 (1 / 2)), 1 ≤ h z) →
      (∫⁻ y in ball (pastCenter d) (1 / 4), ENNReal.ofReal (h y ^ ε)) ^ (1 / ε) ≤
        ENNReal.ofReal K := by
  obtain ⟨R, M₀, M, δ, hR, hM₀, hM, hδ, hdec⟩ := exists_volume_lt_le_pow d hlam hLam
  set V := ball (pastCenter d) (1 / 4)
  have hV0 : volume V ≠ 0 := (measure_ball_pos _ _ (by norm_num)).ne'
  have hVt : volume V ≠ ⊤ := measure_ball_lt_top.ne
  have hR0 : 0 < (288 * R)⁻¹ := by positivity
  set C := (volume (cyl (0 : Phase d) (288 * R)⁻¹) / volume V).toReal
  have hCV : volume (cyl (0 : Phase d) (288 * R)⁻¹) = ENNReal.ofReal C * volume V := by
    rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (volume_cyl_lt_top _ hR0).ne hV0),
      ENNReal.div_mul_cancel hV0 hVt]
  obtain ⟨ε, K, hε, hε1, hK, hcake⟩ := exists_setLIntegral_rpow_le_of_measure_gt_pow_le
    (μ := (volume : Measure (Phase d))) hM (r := (1 / 2) ^ (4 * d + 2)) (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by lia)) (le_max_left 1 C)
  refine ⟨R, ε, M₀ * (K * (volume V).toReal) ^ (1 / ε), δ, hR, hε, hε1,
    mul_pos hM₀ (Real.rpow_pos_of_pos (mul_pos hK (ENNReal.toReal_pos hV0 hVt)) _), hδ,
    fun h H S A hA hAδ hm hh h0 hnot ↦ ?_⟩
  have h1 (y) : 0 ≤ h y / M₀ := div_nonneg (h0 y) hM₀.le
  have key := hcake V (fun y ↦ h y / M₀) measurableSet_ball (hm.div_const M₀) (fun y _ ↦ h1 y)
    fun k ↦ ?_
  · have e := lintegral_const_mul_rpow (volume.restrict V) h1 hM₀.le hε
    simp only [mul_div_cancel₀ _ hM₀.ne'] at e
    rw [e, ENNReal.ofReal_mul hM₀.le, ← ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by positivity), ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal hVt]
    gcongr
  · have hsub : {y | y ∈ V ∧ M ^ k < h y / M₀} ⊆ {z | M₀ * M ^ k < h z} ∩ pastBall d k :=
      fun y hy ↦ ⟨(lt_div_iff₀' hM₀).1 hy.2,
        ball_subset_ball (le_add_of_nonneg_right (by positivity)) hy.1⟩
    refine (measure_mono hsub).trans ((hdec h H S A hA hAδ hm hh h0 hnot k).trans ?_)
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2
      (pow_le_one₀ (by norm_num) (by norm_num)))).trans ?_
    rw [mul_comm (288 * R)⁻¹, volume_cyl_mul 0 0 (by positivity) hR0, hCV, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← pow_mul, mul_comm k, pow_mul, mul_comm _ C]
    gcongr
    exact le_max_right _ _

/-- **From an alternative for every level to a pointwise bound**: if, for every `τ` with `A ≤ δ τ`,
either `X ≤ K τ` or `h ≥ τ` almost everywhere, then `X ≤ 2 K (1 + 1/δ) (h + A)` almost
everywhere. -/
private theorem ae_le_of_forall_le_or {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}
    (h0 : ∀ z, 0 ≤ h z) {X : ℝ≥0∞} {K δ A : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hX : ∀ τ, 0 < τ → A ≤ δ * τ → X ≤ ENNReal.ofReal (K * τ) ∨ ∀ᵐ z ∂μ, τ ≤ h z) :
    ∀ᵐ z ∂μ, X ≤ ENNReal.ofReal (2 * K * (1 + 1 / δ) * (h z + A)) := by
  have hq : ∀ᵐ z ∂μ, ∀ q : ℚ, 0 < (q : ℝ) → A ≤ δ * q → X ≤ ENNReal.ofReal (K * q) ∨ q ≤ h z := by
    refine ae_all_iff.2 fun q ↦ ?_
    by_cases hq : 0 < (q : ℝ) ∧ A ≤ δ * q
    · rcases hX q hq.1 hq.2 with h1 | h1
      · exact .of_forall fun z _ _ ↦ .inl h1
      · exact h1.mono fun z hz _ _ ↦ .inr hz
    · exact .of_forall fun z h1 h2 ↦ absurd ⟨h1, h2⟩ hq
  filter_upwards [hq] with z hz
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (h0 z) hA]
  refine le_ofReal_mul_add_of_forall_pos (by positivity) hδ fun τ hτ h1 h2 ↦ ?_
  rw [ENNReal.ofReal_le_ofReal_iff hτ.le] at h1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show τ < 2 * τ by linarith)
  have h3 := (hz q (hτ.trans hq1) (h2.trans (by gcongr))).resolve_right (by linarith)
  exact h3.trans (ENNReal.ofReal_le_ofReal (by nlinarith))

/-- **The weak Harnack inequality** for nonnegative supersolutions: the mean of a small power over a
ball of earlier times is bounded by the values on `Q_{1/2}` and the bound of the source. -/
theorem exists_weakHarnack_of_isEllipticSub_neg (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ R ε C : ℝ, 10 ≤ R ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ (h : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ), 0 ≤ A →
      IsEllipticSub (ball 0 R) lam Lam (-h) H S (fun _ ↦ A) →
      (∀ᵐ z ∂volume.restrict (ball 0 R), 0 ≤ h z) → ∀ᵐ z ∂volume.restrict (cyl 0 (1 / 2)),
        (∫⁻ y in ball (pastCenter d) (1 / 4), ENNReal.ofReal (h y ^ ε)) ^ (1 / ε) ≤
          ENNReal.ofReal (C * (h z + A)) := by
  obtain ⟨R, ε, K, δ, hR, hε, hε1, hK, hδ, hmain⟩ := exists_setLIntegral_rpow_le d hlam hLam
  refine ⟨R, ε, 2 * K * (1 + 1 / δ), hR, hε, hε1, by positivity, fun h H S A hA hh h0 ↦ ?_⟩
  -- a measurable and nonnegative representative
  have hm : AEMeasurable h (volume.restrict (ball 0 R)) := by
    simpa using (hh.sub.aestronglyMeasurable isOpen_ball).aemeasurable.neg
  set u : Phase d → ℝ := fun z ↦ max (hm.mk h z) 0
  have hu : h =ᵐ[volume.restrict (ball 0 R)] u := by
    filter_upwards [hm.ae_eq_mk, h0] with z h1 h2
    simp [u, ← h1, h2]
  have hV : ball (pastCenter d) (1 / 4) ⊆ ball 0 R :=
    (ball_subset_ball (by norm_num)).trans (ball_pastCenter_subset_ball d (by linarith))
  have hint : ∫⁻ y in ball (pastCenter d) (1 / 4), ENNReal.ofReal (h y ^ ε) =
      ∫⁻ y in ball (pastCenter d) (1 / 4), ENNReal.ofReal (u y ^ ε) :=
    lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hV hu).mono fun y hy ↦ by
      simp only [hy])
  have hu0 (z) : 0 ≤ u z := le_max_right _ _
  have key := ae_le_of_forall_le_or (μ := volume.restrict (cyl 0 (1 / 2))) hu0
    (X := (∫⁻ y in ball (pastCenter d) (1 / 4), ENNReal.ofReal (u y ^ ε)) ^ (1 / ε)) hK hδ hA
    fun τ hτ hAτ ↦ or_iff_not_imp_right.2 fun hnot ↦ ?_
  · rw [hint]
    filter_upwards [key, ae_restrict_of_ae_restrict_of_subset
      (cyl_zero_half_subset_ball d (by linarith)) hu] with z h1 h2
    rwa [h2]
  have hs : IsEllipticSub (ball 0 R) lam Lam (-u) H S (fun _ ↦ A) := ⟨hh.sub.congr hu.neg, hh.flux⟩
  have h1 := hs.const_mul_add (inv_nonneg.2 hτ.le) 0
  have h2 := hmain (fun z ↦ τ⁻¹ * u z) _ _ _ (by positivity) ((inv_mul_le_iff₀' hτ).2 hAτ)
    ((hm.measurable_mk.max measurable_const).const_mul _) (by convert h1 using 2; simp)
    (fun z ↦ mul_nonneg (inv_nonneg.2 hτ.le) (hu0 z)) ?_
  · rwa [lintegral_const_mul_rpow _ hu0 (inv_nonneg.2 hτ.le) hε, ENNReal.ofReal_inv_of_pos hτ,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hτ).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hτ.le, mul_comm] at h2
  · simpa [le_inv_mul_iff₀ hτ] using hnot

end EllipticRegularity.Kinetic
