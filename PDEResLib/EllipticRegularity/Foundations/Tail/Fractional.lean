import PDEResLib.EllipticRegularity.Foundations.Tail.Tail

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
  let g : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft z)
  have hg : MeasurableEmbedding g := g.measurableEmbedding
  have hmap : Measure.map g volume = ENNReal.ofReal |(r ^ d)⁻¹| • volume := by
    have : (g : _ → _) = (z + ·) ∘ (r • ·) := rfl
    rw [this, ← Measure.map_map (measurable_const_add z) (measurable_const_smul r),
      Measure.map_addHaar_smul _ hr.ne', Measure.map_smul _ (measurable_const_add z).aemeasurable,
      map_add_left_eq_self,
      finrank_euclideanSpace_fin]
  have hpre : g ⁻¹' (ball z (r * ρ))ᶜ = (ball 0 ρ)ᶜ := by
    ext w
    simp [g, dist_eq_norm, norm_smul, abs_of_pos hr, mul_le_mul_iff_of_pos_left hr]
  rw [tailIntegral, tailIntegral, ← smul_eq_mul (a := ENNReal.ofReal |(r ^ d)⁻¹|),
    ← lintegral_smul_measure, ← Measure.restrict_smul, ← hmap,
    hg.restrict_map, hg.lintegral_map, hpre, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_ball.compl fun w _ ↦ ?_
  simp only [g, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addLeft,
    add_sub_cancel_left, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.mul_rpow hr.le (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  ring

/-- **Scale invariance**: `Tail(v(z + r ·); 0, ρ) = Tail(v; z, r ρ)`. -/
theorem fractionalTail_scale (v : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    fractionalTail d s (fun w ↦ v (z + r • w)) 0 ρ = fractionalTail d s v z (r * ρ) := by
  have hrd : (0 : ℝ) < r ^ d := pow_pos hr d
  have hpow : r ^ (2 * s) * r ^ d * r ^ (-((d : ℝ) + 2 * s)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr]
    ring_nf
    exact Real.rpow_zero r
  rw [fractionalTail_eq, fractionalTail_eq]
  calc ENNReal.ofReal (ρ ^ (2 * s)) * tailIntegral d s (fun w ↦ v (z + r • w)) 0 ρ
      = ENNReal.ofReal (ρ ^ (2 * s) * (r ^ (2 * s) * r ^ d)) *
          (ENNReal.ofReal (r ^ (-((d : ℝ) + 2 * s))) *
            tailIntegral d s (fun w ↦ v (z + r • w)) 0 ρ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, hpow, mul_one]
    _ = ENNReal.ofReal (ρ ^ (2 * s) * (r ^ (2 * s) * r ^ d)) *
          (ENNReal.ofReal |(r ^ d)⁻¹| * tailIntegral d s v z (r * ρ)) := by
        rw [tailIntegral_comp_affine v z hr]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (inv_pos.2 hrd),
          Real.mul_rpow hr.le hρ, mul_assoc, mul_assoc, mul_inv_cancel₀ hrd.ne', mul_one,
          mul_comm (ρ ^ _)]

/-- `Tail(1; 0, 1) = ∫_{|y| ≥ 1} |y|^{−d−2s} dy` is finite for `s > 0`: on `|y| ≥ 1`,
`|y|^{−d−2s} ≤ 2^{d+2s} (1 + |y|)^{−d−2s}`, which is integrable. -/
theorem fractionalTail_one_lt_top (hs : 0 < s) :
    fractionalTail d s (fun _ ↦ 1) 0 1 < ⊤ := by
  set q : ℝ := (d : ℝ) + 2 * s with hq_def
  have hq : 0 ≤ q := by positivity
  have hle : ∀ y ∈ (ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
      ‖(1 : ℝ)‖ₑ * ENNReal.ofReal (‖y - 0‖ ^ (-q)) ≤
        ENNReal.ofReal (2 ^ q) * ENNReal.ofReal ((1 + ‖y‖) ^ (-q)) := by
    intro y hy
    have hy1 : 1 ≤ ‖y‖ := by simpa using hy
    rw [eNorm_one, one_mul, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖y‖ ^ (-q) = 2 ^ q * (2 * ‖y‖) ^ (-q) := by
          rw [Real.mul_rpow (by norm_num) (norm_nonneg _), ← mul_assoc,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ 2 ^ q * (1 + ‖y‖) ^ (-q) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
            (by positivity)
  rw [fractionalTail_eq, Real.one_rpow, ENNReal.ofReal_one, one_mul, tailIntegral]
  calc _ ≤ ∫⁻ y in (ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
        ENNReal.ofReal (2 ^ q) * ENNReal.ofReal ((1 + ‖y‖) ^ (-q)) :=
        setLIntegral_mono' measurableSet_ball.compl hle
    _ ≤ ∫⁻ y, ENNReal.ofReal (2 ^ q) * ENNReal.ofReal ((1 + ‖y‖) ^ (-q)) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 ^ q) *
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖y‖) ^ (-q)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (finite_integral_one_add_norm (by simp only [finrank_euclideanSpace_fin, q]; linarith))

/-- `Tail(1; z, r) = Tail(1; 0, 1)` for `r > 0`, by scale invariance. -/
theorem fractionalTail_one_eq (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    fractionalTail d s (fun _ ↦ 1) z r = fractionalTail d s (fun _ ↦ 1) 0 1 := by
  simpa using (fractionalTail_scale (s := s) (fun _ ↦ 1) z hr zero_le_one).symm

/-- A bound `|v| ≤ M` a.e. on a ball of positive radius forces `M ≥ 0`. -/
theorem nonneg_of_ae_abs_le_euclideanBall {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hR : 0 < R)
    (h : ∀ᵐ y ∂volume.restrict (ball z R), |v y| ≤ M) : 0 ≤ M := by
  have : (ae (volume.restrict (ball z R))).NeBot :=
    ae_neBot.2 (by simpa [Measure.restrict_eq_zero] using (measure_ball_pos volume z hR).ne')
  obtain ⟨y, hy⟩ := h.exists
  exact (abs_nonneg _).trans hy

/-- **One dyadic annulus**: if `|v| ≤ M` a.e. on `B_{2a}(z)`, then
`∫_{ℝᵈ ∖ B_a(z)} ≤ 2^d |B_1| M a^{−2s} + ∫_{ℝᵈ ∖ B_{2a}(z)}`
(integrands `|v(y)| |y − z|^{−d−2s}`). -/
theorem tailIntegral_le_annulus (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) {a M : ℝ} (ha : 0 < a)
    (h : ∀ᵐ y ∂volume.restrict (ball z (2 * a)), |v y| ≤ M) :
    tailIntegral d s v z a ≤
      ENNReal.ofReal (2 ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * M *
        a ^ (-(2 * s))) + tailIntegral d s v z (2 * a) := by
  have hM := nonneg_of_ae_abs_le_euclideanBall (by positivity) h
  set p : ℝ := -((d : ℝ) + 2 * s) with hp_def
  have hp : p ≤ 0 := by rw [hp_def]; have := d.cast_nonneg (α := ℝ); linarith
  set A := ball z (2 * a) \ ball z a
  have hsub : (ball z a)ᶜ ⊆ A ∪ (ball z (2 * a))ᶜ := by
    intro y hy
    by_cases h' : y ∈ ball z (2 * a)
    exacts [Or.inl ⟨h', hy⟩, Or.inr h']
  have hA : ∀ᵐ y ∂volume.restrict A, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ p) ≤
      ENNReal.ofReal (M * a ^ p) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset h,
      ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy hyA
    have hay : a ≤ ‖y - z‖ := by simpa [A, dist_eq_norm] using hyA.2
    rw [ENNReal.ofReal_mul hM, Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hy)
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ha hay hp))
  have hreal : M * a ^ p * ((2 * a) ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) =
      2 ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * M * a ^ (-(2 * s)) := by
    have : a ^ p * a ^ d = a ^ (-(2 * s)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ha, hp_def]; ring_nf
    rw [mul_pow, ← this]; ring
  unfold tailIntegral
  calc _ ≤ ∫⁻ y, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ p)
          ∂(volume.restrict A + volume.restrict (ball z (2 * a))ᶜ) :=
        lintegral_mono' ((Measure.restrict_mono hsub le_rfl).trans (Measure.restrict_union_le _ _))
          le_rfl
    _ = (∫⁻ y in A, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ p)) +
          ∫⁻ y in (ball z (2 * a))ᶜ, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ p) :=
        lintegral_add_measure _ _ _
    _ ≤ _ := by
        gcongr
        calc _ ≤ ∫⁻ _ in A, ENNReal.ofReal (M * a ^ p) := lintegral_mono_ae hA
          _ = ENNReal.ofReal (M * a ^ p) * volume A := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (M * a ^ p) * volume (ball z (2 * a)) := by
              gcongr; exact Set.sdiff_subset
          _ = _ := by
              rw [Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace_fin,
                ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)).ne,
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hreal,
                ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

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
    ← Real.rpow_add (by norm_num)]
  ring_nf
  simp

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
  have hC1 : 1 ≤ C := le_trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (by linarith)) hC
  have hCV : 2 ^ d * V ≤ C := by
    have := pow_pos (two_pos (α := ℝ)) d
    rw [mul_add, mul_one] at hC; linarith
  have hM : ∀ j ∈ Finset.range k, 0 ≤ M j := fun j hj ↦
    nonneg_of_ae_abs_le_euclideanBall (by positivity) (h j (Finset.mem_range.1 hj))
  have hneg : ∀ n : ℕ, r ^ (2 * s) * (2 ^ n * r) ^ (-(2 * s)) = (2 : ℝ) ^ (-(2 * s * n)) := by
    intro n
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
        gcongr ?_ + ENNReal.ofReal ?_ * _
        · rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j hj ↦ by
            have := hM j hj; positivity]
          refine Finset.sum_le_sum fun j hj ↦ ENNReal.ofReal_le_ofReal ?_
          have := hM j hj
          exact mul_le_mul_of_nonneg_right hCV (by positivity)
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
  have hB : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  set V := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  set q : ℝ := (d : ℝ) + 2 * s with hq_def
  have hq : 0 ≤ q := by positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hM := nonneg_of_ae_abs_le_euclideanBall one_pos h
  have hz' : ‖z‖ < 1 / 2 := by simpa using hz
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  have hCV : 2 ^ q * V ≤ C := by rw [mul_add, mul_one] at hC; linarith
  have hCq : 2 ^ q ≤ C := by rw [mul_add, mul_one] at hC; nlinarith
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) 1
  set S := (ball z (1 / 2))ᶜ
  have hsub : S ⊆ (B ∩ S) ∪ Bᶜ := fun y hy ↦ by
    by_cases hyB : y ∈ B
    exacts [Or.inl ⟨hyB, hy⟩, Or.inr hyB]
  have hnear : ∀ᵐ y ∂volume.restrict (B ∩ S),
      ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q)) ≤ ENNReal.ofReal (M * 2 ^ q) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left h,
      ae_restrict_mem (measurableSet_ball.inter measurableSet_ball.compl)] with y hy hyS
    have hyz : 1 / 2 ≤ ‖y - z‖ := by simpa [S, dist_eq_norm] using hyS.2
    rw [ENNReal.ofReal_mul hM, Real.eNorm_eq_ofReal_abs]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal hy) (ENNReal.ofReal_le_ofReal ?_)
    calc ‖y - z‖ ^ (-q) ≤ (1 / 2) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hyz (by linarith)
      _ = 2 ^ q := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have hfar : ∀ y ∈ Bᶜ, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q)) ≤
      ENNReal.ofReal (2 ^ q) * (‖v y‖ₑ * ENNReal.ofReal (‖y - 0‖ ^ (-q))) := by
    intro y hy
    have hy1 : 1 ≤ ‖y‖ := by simpa [B] using hy
    have hyz : ‖y‖ / 2 ≤ ‖y - z‖ := by have := norm_sub_norm_le y z; linarith
    rw [mul_left_comm, sub_zero, ← ENNReal.ofReal_mul h2q.le]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc ‖y - z‖ ^ (-q) ≤ (‖y‖ / 2) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hyz (by linarith)
      _ = 2 ^ q * ‖y‖ ^ (-q) := by
          rw [Real.div_rpow (norm_nonneg _) (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul, mul_comm]
  rw [fractionalTail_eq, fractionalTail_eq, Real.one_rpow, ENNReal.ofReal_one, one_mul,
    tailIntegral, tailIntegral]
  calc _ ≤ ∫⁻ y in S, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q)) :=
        mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2
          (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)))
    _ ≤ ∫⁻ y, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q))
          ∂(volume.restrict (B ∩ S) + volume.restrict Bᶜ) :=
        lintegral_mono' ((Measure.restrict_mono hsub le_rfl).trans (Measure.restrict_union_le _ _))
          le_rfl
    _ = (∫⁻ y in B ∩ S, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q))) +
          ∫⁻ y in Bᶜ, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-q)) := lintegral_add_measure _ _ _
    _ ≤ ENNReal.ofReal (M * 2 ^ q) * volume (B ∩ S) +
          ∫⁻ y in Bᶜ, ENNReal.ofReal (2 ^ q) * (‖v y‖ₑ * ENNReal.ofReal (‖y - 0‖ ^ (-q))) :=
        add_le_add ((lintegral_mono_ae hnear).trans_eq (setLIntegral_const _ _))
          (setLIntegral_mono' measurableSet_ball.compl hfar)
    _ ≤ ENNReal.ofReal (M * 2 ^ q) * ENNReal.ofReal V + ENNReal.ofReal (2 ^ q) *
          ∫⁻ y in Bᶜ, ‖v y‖ₑ * ENNReal.ofReal (‖y - 0‖ ^ (-q)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hB]
        gcongr
        exact Set.inter_subset_left
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact add_le_add
          (ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hCV hM]))
          (mul_le_mul' (ENNReal.ofReal_le_ofReal hCq) le_rfl)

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
