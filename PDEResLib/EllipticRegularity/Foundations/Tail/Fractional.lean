import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.EllipticRegularity.Foundations.Tail.Tail
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# The fractional tail

On Euclidean balls, the tail of Di Castro–Kuusi–Palatucci,

  `Tail(v; z, r) = r^{2s} ∫_{ℝᵈ ∖ B_r(z)} |v(y)| |y − z|^{−d−2s} dy`,

is a `TailFunctional` with decay exponent `σ = 2s` (`exists_fractionalTail`, `s > 0`): monotone,
homogeneous and subadditive by definition; `Tail(1) = c_{d,s}`; scale invariant by the change of
variables `y = z + r w`; the dyadic decomposition integrates over the annuli
`B_{2^{j+1} r}(z) ∖ B_{2^j r}(z)`; recentring compares `|y − z|` with `|y|` outside `B_1(0)`.

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Local behavior of fractional p-minimizers*, Ann. Inst. H.
  Poincaré Anal. Non Linéaire 33 (2016).
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

/-- The fractional tail `r^{2s} ∫_{ℝᵈ ∖ B_r(z)} |v(y)| |y − z|^{−d−2s} dy`. -/
def fractionalTail (d : ℕ) (s : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ENNReal :=
  ENNReal.ofReal (r ^ (2 * s)) *
    ∫⁻ y in (ball z r)ᶜ, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s)))

/-- The unnormalised tail integral `∫_{ℝᵈ ∖ B_a(z)} |v(y)| |y − z|^{−d−2s} dy`. -/
def tailIntegral (d : ℕ) (s : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (a : ℝ) : ENNReal :=
  ∫⁻ y in (ball z a)ᶜ, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s)))

variable {d : ℕ} {s : ℝ}

/-- `Tail(v; z, r) = r^{2s} · ∫_{ℝᵈ ∖ B_r(z)} |v| |y − z|^{−d−2s}`. -/
theorem fractionalTail_eq (v : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (r : ℝ) : fractionalTail d s v z r = ENNReal.ofReal (r ^ (2 * s)) * tailIntegral d s v z r :=
  rfl

/-- The kernel `y ↦ |y − z|^{−d−2s}` is measurable. -/
theorem measurable_tailKernel (z : EuclideanSpace ℝ (Fin d)) :
    Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s))) := by
  fun_prop

/-- Monotonicity: `|v| ≤ |w|` gives `Tail(v) ≤ Tail(w)`. -/
theorem fractionalTail_mono {v w : EuclideanSpace ℝ (Fin d) → ℝ} (h : ∀ y, |v y| ≤ |w y|)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : fractionalTail d s v z r ≤ fractionalTail d s w z r :=
  by
  unfold fractionalTail
  gcongr with y
  simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (h y)

/-- Homogeneity: `Tail(a v) = |a| Tail(v)`. -/
theorem fractionalTail_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    fractionalTail d s (fun y ↦ a * v y) z r = ‖a‖ₑ * fractionalTail d s v z r := by
  simp only [fractionalTail, eNorm_mul, mul_assoc]
  rw [lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]

/-- Subadditivity in a measurable summand: `Tail(v + w) ≤ Tail(v) + Tail(w)`. -/
theorem fractionalTail_add_le (v : EuclideanSpace ℝ (Fin d) → ℝ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEMeasurable w) (z : EuclideanSpace ℝ (Fin d))
    (r : ℝ) :
    fractionalTail d s (v + w) z r ≤ fractionalTail d s v z r + fractionalTail d s w z r := by
  simp only [fractionalTail, ← mul_add]
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ ∫⁻ y in (ball z r)ᶜ, (‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s))) +
          ‖w y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s)))) :=
        lintegral_mono fun y ↦ by rw [← add_mul]; gcongr; exact eNorm_add_le _ _
    _ = _ := lintegral_add_right' _ (hw.eNorm.mul (measurable_tailKernel z).aemeasurable).restrict

/-- Change of variables `y = z + r w`:
`r^{−d} ∫_{ℝᵈ ∖ B_{rρ}(z)} |v(y)| |y − z|^{−d−2s} dy`
`= r^{−d−2s} ∫_{ℝᵈ ∖ B_ρ} |v(z + r w)| |w|^{−d−2s} dw`. -/
theorem tailIntegral_comp_affine (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    ENNReal.ofReal |(r ^ d)⁻¹| * tailIntegral d s v z (r * ρ) =
      ENNReal.ofReal (r ^ (-((d : ℝ) + 2 * s))) *
        tailIntegral d s (fun w ↦ v (z + r • w)) 0 ρ := by
  have hpre : (fun y ↦ z + r • y) ⁻¹' (ball z (r * ρ))ᶜ = (ball 0 ρ)ᶜ := by
    rw [Set.preimage_compl, ← preimage_affine_ball z 0 hr, smul_zero, add_zero]
  rw [tailIntegral, tailIntegral, setLIntegral_eq_comp_affine _ z hr, hpre, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w ↦ ?_
  rw [add_sub_cancel_left, sub_zero, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), ENNReal.ofReal_mul (by positivity), mul_left_comm]

/-- **Scale invariance**: `Tail(v(z + r ·); 0, ρ) = Tail(v; z, r ρ)`. -/
theorem fractionalTail_scale (v : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    fractionalTail d s (fun w ↦ v (z + r • w)) 0 ρ = fractionalTail d s v z (r * ρ) := by
  have hrd : 0 < r ^ d := pow_pos hr d
  have h1 : ENNReal.ofReal ((r * ρ) ^ (2 * s)) =
      ENNReal.ofReal (ρ ^ (2 * s) * (r ^ (2 * s) * r ^ d)) * ENNReal.ofReal |(r ^ d)⁻¹| := by
    rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity), Real.mul_rpow hr.le hρ]
    field_simp
  have h2 : r ^ (2 * s) * r ^ d * r ^ (-((d : ℝ) + 2 * s)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr]
    rw [add_comm (2 * s), add_neg_cancel, Real.rpow_zero]
  rw [fractionalTail_eq, fractionalTail_eq, h1, mul_assoc, tailIntegral_comp_affine v z hr,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, h2, mul_one]

/-- `Tail(1; 0, 1) = ∫_{|y| ≥ 1} |y|^{−d−2s} dy` is finite for `s > 0`. -/
theorem fractionalTail_one_lt_top (hs : 0 < s) :
    fractionalTail d s (fun _ ↦ 1) 0 1 < ⊤ := by
  rw [fractionalTail_eq, Real.one_rpow, ENNReal.ofReal_one, one_mul, tailIntegral]
  refine (setLIntegral_congr_fun measurableSet_ball.compl fun y hy ↦ ?_).trans_lt
    (PDEResLib.lintegral_compl_ball_norm_rpow_lt_top volume (b := -((d : ℝ) + 2 * s))
      (by rw [finrank_euclideanSpace_fin]; linarith) one_pos)
  have hy1 : 1 ≤ ‖y‖ := by simpa using hy
  rw [eNorm_one, one_mul, sub_zero, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (by linarith)]

/-- `Tail(1; z, r) = Tail(1; 0, 1)` for `r > 0`, by scale invariance. -/
theorem fractionalTail_one_eq (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    fractionalTail d s (fun _ ↦ 1) z r = fractionalTail d s (fun _ ↦ 1) 0 1 := by
  simpa using (fractionalTail_scale (s := s) (fun _ ↦ 1) z hr zero_le_one).symm

/-- A bound `|v| ≤ M` a.e. on a ball of positive radius forces `M ≥ 0`. -/
theorem nonneg_of_ae_abs_le_euclideanBall {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hR : 0 < R)
    (h : ∀ᵐ y ∂volume.restrict (ball z R), |v y| ≤ M) : 0 ≤ M := by
  have := ae_restrict_neBot.2 (measure_ball_pos volume z hR).ne'
  obtain ⟨y, hy⟩ := h.exists
  exact (abs_nonneg _).trans hy

/-- **The tail integral split at a ball.** If `|v| ≤ M` a.e. on a ball `B`, then
`∫_{ℝᵈ ∖ B_a(z)} ≤ M a^{−q} |B| + ∫_{ℝᵈ ∖ B}` for the integrands `|v(y)| |y − z|^{−q}`, `q ≥ 0`. -/
theorem setLIntegral_compl_ball_le {q : ℝ} (hq : 0 ≤ q) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) {a R M : ℝ} (ha : 0 < a) (hR : 0 < R)
    (h : ∀ᵐ y ∂volume.restrict (ball x R), |v y| ≤ M) :
    ∫⁻ y in (ball z a)ᶜ, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q)) ≤
      ENNReal.ofReal (M * a ^ (-q) * (R ^ d *
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)) +
          ∫⁻ y in (ball x R)ᶜ, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q)) := by
  have hM := nonneg_of_ae_abs_le_euclideanBall hR h
  have hsub : (ball z a)ᶜ ⊆ (ball x R \ ball z a) ∪ (ball x R)ᶜ := fun y hy ↦
    (em (y ∈ ball x R)).imp (⟨·, hy⟩) id
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  gcongr
  calc _ ≤ ∫⁻ _ in ball x R \ ball z a, ENNReal.ofReal (M * a ^ (-q)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset h,
          ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy hyA
        have hay : a ≤ ‖y - z‖ := by simpa [dist_eq_norm] using hyA.2
        rw [ENNReal.ofReal_mul hM, Real.eNorm_eq_ofReal_abs]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hy)
          (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ha hay (by linarith)))
    _ ≤ ENNReal.ofReal (M * a ^ (-q)) * volume (ball x R) := by
        rw [setLIntegral_const]
        gcongr
        exact Set.sdiff_subset
    _ = _ := by
        rw [Measure.addHaar_ball_of_pos _ _ hR, finrank_euclideanSpace_fin,
          ENNReal.ofReal_mul (p := M * a ^ (-q)) (by positivity),
          ENNReal.ofReal_mul (p := R ^ d) (by positivity),
          ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- **One dyadic annulus**: if `|v| ≤ M` a.e. on `B_{2a}(z)`, then
`∫_{ℝᵈ ∖ B_a(z)} ≤ 2^d |B_1| M a^{−2s} + ∫_{ℝᵈ ∖ B_{2a}(z)}`
(integrands `|v(y)| |y − z|^{−d−2s}`). -/
theorem tailIntegral_le_annulus (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) {a M : ℝ} (ha : 0 < a)
    (h : ∀ᵐ y ∂volume.restrict (ball z (2 * a)), |v y| ≤ M) :
    tailIntegral d s v z a ≤
      ENNReal.ofReal (2 ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * M *
        a ^ (-(2 * s))) + tailIntegral d s v z (2 * a) := by
  refine (setLIntegral_compl_ball_le (by positivity) v z z ha (by positivity) h).trans_eq ?_
  have : a ^ (-((d : ℝ) + 2 * s)) * a ^ d = a ^ (-(2 * s)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    ring_nf
  rw [← this, tailIntegral]
  ring_nf

/-- **Iterated annuli**: if `|v| ≤ M_j` a.e. on `B_{2^{j+1} r}(z)` for `j < k`, then
`∫_{ℝᵈ ∖ B_r(z)} ≤ Σ_{j<k} 2^d |B_1| M_j (2^j r)^{−2s} + ∫_{ℝᵈ ∖ B_{2^k r}(z)}`. -/
theorem tailIntegral_le_dyadic (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (M : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, ∀ᵐ y ∂volume.restrict (ball z (2 ^ (j + 1) * r)), |v y| ≤ M j) :
    tailIntegral d s v z r ≤ ∑ j ∈ Finset.range k,
      ENNReal.ofReal (2 ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * M j *
        (2 ^ j * r) ^ (-(2 * s))) + tailIntegral d s v z (2 ^ k * r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ∀ᵐ y ∂volume.restrict (ball z (2 * (2 ^ k * r))), |v y| ≤ M k := by
      rw [← mul_assoc, ← pow_succ']; exact h k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ, add_assoc, pow_succ', mul_assoc (2 : ℝ)]
    exact (ih fun j hj ↦ h j (by omega)).trans
      (add_le_add le_rfl (tailIntegral_le_annulus hs v z (by positivity) hk))

/-- `r^{2s} = 2^{−2sn} (2^n r)^{2s}`. -/
theorem rpow_two_mul_eq_two_pow_mul (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    r ^ (2 * s) = (2 : ℝ) ^ (-(2 * s * n)) * (2 ^ n * r) ^ (2 * s) := by
  rw [Real.mul_rpow (by positivity) hr, ← Real.rpow_natCast_mul (by norm_num), ← mul_assoc,
    ← Real.rpow_add (by norm_num), mul_comm (n : ℝ), neg_add_cancel, Real.rpow_zero, one_mul]

/-- **Dyadic decomposition** of the fractional tail, for any `C ≥ 2^d (1 + |B_1|)`. -/
theorem fractionalTail_decomp (hs : 0 ≤ s) {C : ℝ}
    (hC : 2 ^ d * (1 + (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) ≤ C)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (k : ℕ) (M : ℕ → ℝ)
    (h : ∀ j < k, ∀ᵐ y ∂volume.restrict (ball z (2 ^ (j + 1) * r)), |v y| ≤ M j) :
    fractionalTail d s v z r ≤
      ENNReal.ofReal (C * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(2 * s * j)) * M j) +
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(2 * s * k))) * fractionalTail d s v z (2 ^ k * r) := by
  set V := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have hC1 : 1 ≤ C := by nlinarith
  have hCV : 2 ^ d * V ≤ C := by linarith
  have hM (j) (hj : j ∈ Finset.range k) : 0 ≤ (2 : ℝ) ^ (-(2 * s * j)) * M j :=
    mul_nonneg (by positivity)
      (nonneg_of_ae_abs_le_euclideanBall (by positivity) (h j (Finset.mem_range.1 hj)))
  have hneg (n : ℕ) : r ^ (2 * s) * (2 ^ n * r) ^ (-(2 * s)) = (2 : ℝ) ^ (-(2 * s * n)) := by
    rw [rpow_two_mul_eq_two_pow_mul s hr.le n, mul_assoc, ← Real.rpow_add (by positivity)]
    simp
  rw [fractionalTail_eq, fractionalTail_eq]
  calc _ ≤ ENNReal.ofReal (r ^ (2 * s)) * (∑ j ∈ Finset.range k,
        ENNReal.ofReal (2 ^ d * V * M j * (2 ^ j * r) ^ (-(2 * s))) +
          tailIntegral d s v z (2 ^ k * r)) :=
        mul_le_mul' le_rfl (tailIntegral_le_dyadic hs v z hr M k h)
    _ = ∑ j ∈ Finset.range k, ENNReal.ofReal (2 ^ d * V * ((2 : ℝ) ^ (-(2 * s * j)) * M j)) +
          ENNReal.ofReal ((2 : ℝ) ^ (-(2 * s * k))) *
            (ENNReal.ofReal ((2 ^ k * r) ^ (2 * s)) * tailIntegral d s v z (2 ^ k * r)) := by
        rw [mul_add, Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← rpow_two_mul_eq_two_pow_mul s hr.le k]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← hneg j]
        ring_nf
    _ ≤ _ := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j hj ↦
          mul_nonneg (zero_le_one.trans hC1) (hM j hj)]
        gcongr with j hj
        · exact hM j hj
        · exact le_mul_of_one_le_left (by positivity) hC1

/-- **Recentring**: for `|z| < 1/2` and `|v| ≤ M` a.e. on `B_1(0)`,
`Tail(v; z, 1/2) ≤ C M + C Tail(v; 0, 1)` for any `C ≥ 2^{d+2s} (1 + |B_1|)`: on `B_1 ∖ B_{1/2}(z)`
use `|v| ≤ M`, `|y − z| ≥ 1/2`; outside `B_1`, `|y − z| ≥ |y|/2`. -/
theorem fractionalTail_recenter (hs : 0 ≤ s) {C : ℝ}
    (hC : (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
      (1 + (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) ≤ C)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ ball 0 (1 / 2))
    {M : ℝ} (h : ∀ᵐ y ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1), |v y| ≤ M) :
    fractionalTail d s v z (1 / 2) ≤
      ENNReal.ofReal (C * M) + ENNReal.ofReal C * fractionalTail d s v 0 1 := by
  set V := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  set q : ℝ := (d : ℝ) + 2 * s
  have hq : 0 ≤ q := by positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hM := nonneg_of_ae_abs_le_euclideanBall one_pos h
  have hz' : ‖z‖ < 1 / 2 := by simpa using hz
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  have hCV : 2 ^ q * V ≤ C := by linarith
  have hCq : 2 ^ q ≤ C := by linarith [mul_nonneg h2q.le hV]
  have hfar : ∀ y ∈ (ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
      ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q)) ≤
      ENNReal.ofReal (2 ^ q) * (‖v y‖ₑ * ENNReal.ofReal (‖y - 0‖ ^ (-q))) := by
    intro y hy
    have hy1 : 1 ≤ ‖y‖ := by simpa using hy
    rw [mul_left_comm, sub_zero, ← ENNReal.ofReal_mul h2q.le]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc ‖y - z‖ ^ (-q) ≤ (2⁻¹ * ‖y‖) ^ (-q) := Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith [norm_sub_norm_le y z]) (by linarith)
      _ = 2 ^ q * ‖y‖ ^ (-q) := by
          rw [Real.mul_rpow (by norm_num) (norm_nonneg _), Real.rpow_neg_eq_inv_rpow, inv_inv]
  rw [fractionalTail_eq, fractionalTail_eq, Real.one_rpow, ENNReal.ofReal_one, one_mul]
  calc _ ≤ tailIntegral d s v z (1 / 2) := mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2
          (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)))
    _ ≤ ENNReal.ofReal (M * (1 / 2) ^ (-q) * (1 ^ d * V)) +
          ∫⁻ y in (ball 0 1)ᶜ, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q)) :=
        setLIntegral_compl_ball_le hq v z 0 one_half_pos one_pos h
    _ ≤ ENNReal.ofReal (C * M) + ENNReal.ofReal (2 ^ q) * tailIntegral d s v 0 1 := by
        rw [tailIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, one_div,
          Real.rpow_neg_eq_inv_rpow, inv_inv]
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_)
          (setLIntegral_mono' measurableSet_ball.compl hfar)
        rw [one_pow, one_mul]
        linarith [mul_le_mul_of_nonneg_right hCV hM]
    _ ≤ _ := by gcongr

/-- **The fractional tail is a tail functional** with decay exponent `2s`. -/
theorem exists_fractionalTail (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ T : TailFunctional (euclidean d), T.σ = 2 * s ∧ T.tail = fractionalTail d s := by
  set V := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  set C₀ : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s) * (1 + V)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC₀ : 0 < C₀ := by positivity
  have hdec : 2 ^ d * (1 + V) ≤ C₀ + (fractionalTail d s (fun _ ↦ 1) 0 1).toReal := by
    have : (2 : ℝ) ^ d ≤ 2 ^ ((d : ℝ) + 2 * s) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1 + V)
    linarith [ENNReal.toReal_nonneg (a := fractionalTail d s (fun _ ↦ 1) 0 1)]
  refine ⟨{
    tail := fractionalTail d s
    σ := 2 * s
    C := C₀ + (fractionalTail d s (fun _ ↦ 1) 0 1).toReal
    σ_pos := by positivity
    C_pos := by positivity
    mono := fun v w z r h ↦ fractionalTail_mono h z r
    smul := fun a v z r ↦ fractionalTail_smul a v z r
    add_le := fun v w z r hw ↦ fractionalTail_add_le v hw z r
    const_le := fun z r hr ↦ by
      rw [fractionalTail_one_eq z hr]
      exact (ENNReal.le_ofReal_iff_toReal_le (fractionalTail_one_lt_top hs).ne
        (by positivity)).2 (le_add_of_nonneg_left hC₀.le)
    scale := fun v z r ρ hr hρ ↦ fractionalTail_scale v z hr hρ.le
    decomp := fun v z r k M hr h ↦ fractionalTail_decomp hs.le hdec v z hr k M h
    recenter := fun v z hz M h ↦ fractionalTail_recenter hs.le
      (le_add_of_nonneg_right ENNReal.toReal_nonneg) v hz h }, rfl, rfl⟩

end EllipticRegularity
