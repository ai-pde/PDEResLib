import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.Subsolutions

/-!
# Supersolutions that are negative far away

A function that is nonnegative near a ball, but may be negative for large velocities, can be
replaced by its positive part: the source changes by the jumps into the set where it is negative.

## Main results

* `IsJumpKernel.integral_mul_le_of_growth`: the jumps into a function of slow growth.
* `IsJumpSub.sub_of_ae_eq_zero`: changes of a subsolution outside the domain.
* `IsJumpSub.neg_max_zero`: the equation of the positive part.
* `IsJumpSub.sub_const`: constants can be subtracted from subsolutions.
-/

open MeasureTheory Set Filter Topology Metric Function PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
  {U : Set (Phase d)} {f h u : Phase d → ℝ}

/-- A number that is at most `aⱼ` for every `j` outside a set of indices is at most the sum of the
increments of `a` over this set. -/
private theorem ofReal_le_tsum_ite {a : ℕ → ℝ} (ha : Monotone a) (h0 : a 0 = 0) {P : ℕ → Prop}
    [DecidablePred P] (hP : ∃ j, ¬P j) {m : ℝ} (hm : ∀ j, ¬P j → m ≤ a j) :
    ENNReal.ofReal m ≤ ∑' j, if P j then ENNReal.ofReal (a (j + 1) - a j) else 0 := by
  refine le_trans ?_ (sum_le_tsum (Finset.range (Nat.find hP)))
  rw [Finset.sum_congr rfl fun j hj ↦
      ite_eq_left (not_not.1 (Nat.find_min hP (Finset.mem_range.1 hj))),
    ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sub_nonneg.2 (ha j.le_succ), Finset.sum_range_sub, h0,
    sub_zero]
  exact ENNReal.ofReal_le_ofReal (hm _ (Nat.find_spec hP))

/-- A function of slow growth is dominated by a series of indicator functions. -/
private theorem ofReal_mul_le_tsum {b q : ℝ} (hb : 1 < b) (hq : 1 ≤ q) (hR : 0 < R) {m : ℝ}
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : ∀ w, 0 ≤ k w) {w : EuclideanSpace ℝ (Fin d)}
    (hm : ∀ j : ℕ, ‖w‖ < b ^ j * R → m ≤ 2 * (q ^ j - 1)) :
    ENNReal.ofReal (m * k w) ≤ ∑' j : ℕ, ENNReal.ofReal (2 * (q - 1) * q ^ j) *
      {w | b ^ j * R ≤ ‖w‖}.indicator (fun w ↦ ENNReal.ofReal (k w)) w := by
  classical
  have h := ofReal_le_tsum_ite (a := fun j ↦ 2 * (q ^ j - 1)) (P := fun j ↦ b ^ j * R ≤ ‖w‖)
    (fun i j h ↦ by have := pow_le_pow_right₀ hq h; dsimp only; linarith) (by simp)
    ((pow_unbounded_of_one_lt (‖w‖ / R) hb).imp fun _ h ↦ not_le.2 ((div_lt_iff₀ hR).1 h))
    fun j hj ↦ hm j (not_le.1 hj)
  rw [ENNReal.ofReal_mul' (hk w)]
  refine (mul_le_mul_left h _).trans_eq ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun j ↦ ?_
  simp only [indicator_apply, mem_ofPred_eq, mul_ite, ite_mul, mul_zero, zero_mul, pow_succ]
  ring_nf

/-- **Jumps into a function of slow growth**, as a lower integral. -/
private theorem IsJumpKernel.lintegral_mul_le_of_growth (hK : IsJumpKernel s lam Lam R K)
    (hLam : 0 ≤ Lam) {z : Phase d} (hz : z ∈ velocityBall d R) (hR : 0 < R)
    {b q : ℝ} (hb : 1 < b) (hq : 1 ≤ q) (hqb : q * b ^ (-2 * s) < 1)
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ∀ᵐ w, ∀ j : ℕ, ‖w‖ < b ^ j * R → m w ≤ 2 * (q ^ j - 1)) :
    ∫⁻ w, ENNReal.ofReal (m w * K z w) ≤
      ENNReal.ofReal (2 * (q - 1) * (Lam * R ^ (-2 * s)) * (1 - q * b ^ (-2 * s))⁻¹) := by
  have hq1 : 0 ≤ q - 1 := sub_nonneg.2 hq
  have hS (j : ℕ) : MeasurableSet {w : EuclideanSpace ℝ (Fin d) | b ^ j * R ≤ ‖w‖} :=
    measurableSet_le measurable_const measurable_norm
  have hKm : Measurable fun w ↦ ENNReal.ofReal (K z w) :=
    (hK.measurable.comp measurable_prodMk_left).ennreal_ofReal
  refine (lintegral_mono_ae (hm.mono fun w hw ↦ ofReal_mul_le_tsum hb hq hR (hK.nonneg z) hw)).trans
    ?_
  rw [lintegral_tsum fun j ↦ ((hKm.indicator (hS j)).const_mul _).aemeasurable,
    ← tsum_geometric_of_lt_one (by positivity) hqb, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ by positivity) ((summable_geometric_of_lt_one (by positivity) hqb).mul_left _)]
  refine tsum_le_tsum fun j ↦ ?_
  rw [lintegral_const_mul _ (hKm.indicator (hS j)), lintegral_indicator (hS j)]
  refine (mul_le_mul_right (hK.tail_le z hz _ (by positivity)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hR.le,
    ← Real.rpow_pow_comm (by positivity)]
  ring_nf

/-- **Jumps into a function of slow growth**: if `0 ≤ m`, and `m ≤ 2 (qʲ - 1)` on the balls of radii
`bʲ R`, then `∫ m K(z, ·)` is of the order of `q - 1`. -/
theorem IsJumpKernel.integral_mul_le_of_growth (hK : IsJumpKernel s lam Lam R K)
    (hLam : 0 ≤ Lam) {z : Phase d} (hz : z ∈ velocityBall d R) (hR : 0 < R)
    {b q : ℝ} (hb : 1 < b) (hq : 1 ≤ q) (hqb : q * b ^ (-2 * s) < 1)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (h0 : ∀ w, 0 ≤ m w)
    (hm : ∀ᵐ w, ∀ j : ℕ, ‖w‖ < b ^ j * R → m w ≤ 2 * (q ^ j - 1)) :
    ∫ w, m w * K z w ≤
      2 * (q - 1) * (Lam * R ^ (-2 * s)) * (1 - q * b ^ (-2 * s))⁻¹ := by
  have hp : 0 ≤ 2 * (q - 1) * (Lam * R ^ (-2 * s)) * (1 - q * b ^ (-2 * s))⁻¹ :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (inv_nonneg.2 (by linarith))
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal hp ?_))
  simp_rw [Real.norm_of_nonneg (mul_nonneg (h0 _) (hK.nonneg z _))]
  exact hK.lintegral_mul_le_of_growth hLam hz hR hb hq hqb hm

/-- A property that holds almost everywhere on `U`, and off the support of a test function on `U`,
holds almost everywhere. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.ae_of_ae_restrict {φ : Phase d → ℝ}
    (hφ : IsTest U φ) (hU : IsOpen U) {P : Phase d → Prop} (h : ∀ᵐ z ∂volume.restrict U, P z)
    (h' : ∀ z ∉ tsupport φ, P z) : ∀ᵐ z, P z :=
  ae_of_ae_restrict_of_ae_restrict_compl U h (ae_restrict_of_forall_mem hU.measurableSet.compl
    fun z hz ↦ h' z (mt (hφ.tsupport_subset ·) hz))

/-- **Changes of a subsolution outside `U`**: if `g = 0` on `U`, then the source of `f - g` is
larger than that of `f` by a bound of the jumps into `g`. -/
theorem IsJumpSub.sub_of_ae_eq_zero (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R) {κ : ℝ}
    (hf : IsJumpSub s K U f h) {g : Phase d → ℝ} (hg : HasLocalVelocityEnergy s U g)
    (hg0 : ∀ z, 0 ≤ g z) (h0 : ∀ᵐ z ∂volume.restrict U, g z = 0)
    (ht : ∀ᵐ z ∂volume.restrict U, ∫ w, g (z + jump w) * K z w ≤ κ) :
    IsJumpSub s K U (f - g) fun z ↦ h z + κ := by
  have e : f - g = f + (-1 : ℝ) • g := by simp [sub_eq_add_neg]
  refine ⟨e ▸ hf.energy.add (hg.const_smul _), fun k hk hkc ↦ (hf.memLp_source k hk hkc).add
    (memLp_restrict_of_continuousOn hkc continuousOn_const), fun φ hφ hφ0 ↦ ?_⟩
  have hE := hφ.isEnergyTest hs hs1
  have hφi := hE.integrable.const_mul κ
  have h1 : ∫ z, (f - g) z * transport φ z = ∫ z, f z * transport φ z :=
    integral_congr_ae (hφ.ae_of_ae_restrict hU (h0.mono fun z hz ↦ by simp [hz]) fun z hz ↦ by
      simp [transport_of_notMem_tsupport hz])
  have h2 : ∫ z, (∫ w, g (z + jump w) * K z w) * φ z ≤ ∫ z, κ * φ z :=
    integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg (integral_nonneg fun w ↦
      mul_nonneg (hg0 _) (hK.nonneg z w)) (hφ0 z)) hφi
      (hφ.ae_of_ae_restrict hU (ht.mono fun z hz ↦ mul_le_mul_of_nonneg_right hz (hφ0 z))
        fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz])
  simp only [add_mul]
  rw [h1, e, jumpForm_add_left hs hs1 hLam hK hU hUR hf.energy (hg.const_smul _) hE,
    jumpForm_const_smul_left hs hs1 hLam hK hU hUR hg _ hE,
    jumpForm_eq_of_ae_eq_zero hs hs1 hLam hK hU hUR hg h0 hE,
    integral_add (hf.integrable_source_mul hφ) hφi]
  linarith [hf.le φ hφ hφ0]

/-- **The positive part of a supersolution** that is nonnegative on `U`. The source increases by a
bound of the jumps into the set where the function is negative. -/
theorem IsJumpSub.neg_max_zero (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R) {κ κ' : ℝ}
    (hu : IsJumpSub s K U (-u) fun _ ↦ κ) (h0 : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (ht : ∀ᵐ z ∂volume.restrict U, ∫ w, max (-u (z + jump w)) 0 * K z w ≤ κ') :
    IsJumpSub s K U (-fun z ↦ max (u z) 0) fun _ ↦ κ + κ' := by
  convert hu.sub_of_ae_eq_zero hs hs1 hLam hK hU hUR (g := fun z ↦ max (-u z) 0)
    (hu.energy.comp hs hs1 hU (LipschitzWith.id.max_const 0)) (fun _ ↦ le_max_right _ _)
    (h0.mono fun z hz ↦ by simpa using hz) ht using 1
  funext z
  rcases le_total 0 (u z) with h | h <;> simp [h]

/-- Constants can be subtracted from subsolutions. -/
theorem IsJumpSub.sub_const (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hf : IsJumpSub s K U f h) (c : ℝ) : IsJumpSub s K U (f - fun _ ↦ c) h := by
  have e (z : Phase d) (w) : velocitySecondDiff (fun _ ↦ c) z w = 0 := by
    simp only [velocitySecondDiff]; ring
  refine (hf.sub hs hs1 hLam hK hU hUR (φ := fun _ ↦ c) contDiff_const (M := |c|) (N := 0)
    (fun _ ↦ le_rfl) fun z w ↦ by simp [e]).congr_ae .rfl (.of_eq ?_)
  funext z
  simp [jumpOperator, e, transport]

end EllipticRegularity.Kinetic.Nonlocal
