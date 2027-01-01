import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.Testing

/-!
# Parabolic fractional De Giorgi classes

For `w = (u − k)₊`, balls `B_ρ(x₀) ⊂ B_r(x₀) ⊆ Ω` and times `a ≤ b` with `[a, b] ⊆ I`:

  `∫_{B_ρ} w(b)² + μ ∫_a^b ([w]²_{H^s(B_ρ)} + ∫_{B_ρ} w(x) ∫ (k − u)₊(y) |x − y|^{−d−2s} dy dx) dt
     ≤ ∫_{B_r} w(a)² + H ∫_a^b (r^{2(1−s)}/(r−ρ)² ∫_{B_r} w²
          + (r/(r−ρ))^{d+2s} r^{−2s} ∫_{B_r} w · Tail(w; x₀, r)) dt`.

The constant in front of the initial energy is `1`. This is what propagates bounds of the measure of
level sets forward in time.

## Main results

* `MemPFDGPlus`, `MemPFDGMinus`: the classes.
* `IsParabolicNonlocalSub.memPFDGPlus`: subsolutions of `∂ₜu + L_{K(t)} u ≤ 0` are in the class.

## References

* L. Caffarelli, C. H. Chan, A. Vasseur, *Regularity theory for parabolic nonlinear integral
  operators*, J. Amer. Math. Soc. 24 (2011).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A μ H : ℝ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The upper parabolic fractional De Giorgi class** on `I × Ω`. -/
def MemPFDGPlus (s μ H : ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  ∀ x₀ r, ball x₀ r ⊆ Ω → ∀ ρ, 0 < ρ → ρ < r → ∀ k a b : ℝ, a ≤ b → Icc a b ⊆ I →
    (∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u b x - k) 0 ^ 2)) + ENNReal.ofReal μ *
        (∫⁻ t in Icc a b, (gagliardoBall s (fun x ↦ max (u t x - k) 0) x₀ ρ +
          fdgGoodTerm s (u t) k x₀ ρ)) ≤
      (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u a x - k) 0 ^ 2)) +
        ENNReal.ofReal H * ∫⁻ t in Icc a b, fdgLowerTerms s (u t) k x₀ ρ r

/-- **The lower parabolic fractional De Giorgi class**: `−u` is in the upper class. -/
def MemPFDGMinus (s μ H : ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  MemPFDGPlus s μ H I Ω fun t x ↦ -u t x

/-- The classes are monotone in the domain. -/
theorem MemPFDGPlus.mono {I' : Set ℝ} {Ω' : Set E} (h : MemPFDGPlus s μ H I Ω u) (hI : I' ⊆ I)
    (hΩ : Ω' ⊆ Ω) : MemPFDGPlus s μ H I' Ω' u :=
  fun x₀ r hr ρ hρ hρr k a b hab hab' ↦ h x₀ r (hr.trans hΩ) ρ hρ hρr k a b hab (hab'.trans hI)

/-- The class depends only on the function. -/
theorem MemPFDGPlus.congr {v : ℝ → E → ℝ} (h : MemPFDGPlus s μ H I Ω u)
    (huv : ∀ t x, u t x = v t x) : MemPFDGPlus s μ H I Ω v := by
  obtain rfl : u = v := funext₂ huv
  exact h

/-- The backward time intervals `[t₀ − r^{2s}, t₀]` increase with `r`. -/
theorem Icc_sub_rpow_subset (hs : 0 < s) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (t₀ : ℝ) :
    Icc (t₀ - r ^ (2 * s)) t₀ ⊆ Icc (t₀ - R ^ (2 * s)) t₀ :=
  Icc_subset_Icc_left (by gcongr)

/-- The interval `[t₀ + λ a, t₀ + λ b]` is the image of `[a, b]`. -/
theorem image_time_affine_Icc {l : ℝ} (hl : 0 < l) (t₀ a b : ℝ) :
    (fun τ ↦ t₀ + l * τ) '' Icc a b = Icc (t₀ + l * a) (t₀ + l * b) := by
  have h1 : (fun τ ↦ t₀ + l * τ) = (fun x ↦ t₀ + x) ∘ fun τ ↦ l * τ := rfl
  rw [h1, image_comp, image_mul_left_Icc' hl, image_const_add_Icc]

/-- **Change of variables in time**: `∫_{t₀ + λ a}^{t₀ + λ b} F = λ ∫_a^b F(t₀ + λ τ) dτ`. -/
theorem setLIntegral_Icc_eq_comp_affine (F : ℝ → ℝ≥0∞) (t₀ : ℝ) {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    ∫⁻ t in Icc (t₀ + l * a) (t₀ + l * b), F t =
      ENNReal.ofReal l * ∫⁻ τ in Icc a b, F (t₀ + l * τ) := by
  have hinj : Function.Injective fun τ ↦ t₀ + l * τ := fun x y h ↦ by simpa [hl.ne'] using h
  have h := setLIntegral_comp_affine volume t₀ hl ((fun τ ↦ t₀ + l * τ) '' Icc a b) F
  simp only [smul_eq_mul, Module.finrank_self, Nat.cast_one] at h
  rw [preimage_image_eq _ hinj, image_time_affine_Icc hl] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hl.le, Real.rpow_neg_one, mul_inv_cancel₀ hl.ne',
    ENNReal.ofReal_one, one_mul]

/-- Change of variables in time for properties which hold almost everywhere, on a set `J` of times
which is mapped into `I`. -/
theorem ae_restrict_comp_affine {P : ℝ → Prop} (t₀ : ℝ) {l : ℝ} (hl : 0 < l) {J : Set ℝ}
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hJI : ∀ τ ∈ J, t₀ + l * τ ∈ I)
    (h : ∀ᵐ t ∂volume.restrict I, P t) : ∀ᵐ τ ∂volume.restrict J, P (t₀ + l * τ) := by
  rw [ae_restrict_iff' hI] at h
  rw [ae_restrict_iff' hJ]
  have hq := (measurePreserving_add_left volume t₀).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume hl.ne')
  exact (hq.ae h).mono fun τ h1 hτ ↦ h1 (hJI τ hτ)

/-- Change of variables in time for properties which hold almost everywhere. -/
theorem ae_restrict_Icc_comp_affine {P : ℝ → Prop} (t₀ : ℝ) {l : ℝ} (hl : 0 < l) {a b : ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Icc (t₀ + l * a) (t₀ + l * b)), P t) :
    ∀ᵐ τ ∂volume.restrict (Icc a b), P (t₀ + l * τ) :=
  ae_restrict_comp_affine t₀ hl measurableSet_Icc measurableSet_Icc
    (fun _ hτ ↦ image_time_affine_Icc hl t₀ a b ▸ mem_image_of_mem _ hτ) h

/-- **Rescaling**: if `u` is in the class on `I × Ω`, then `(τ, y) ↦ u(t₀ + r^{2s} τ, z + r y)` is
in the class with the same constants, on sets which are mapped into `I` and `Ω`. -/
theorem MemPFDGPlus.comp_affine {r : ℝ} (hr : 0 < r) (t₀ : ℝ) (z : E)
    (h : MemPFDGPlus s μ H I Ω u) {I' : Set ℝ} {Ω' : Set E}
    (hI : ∀ τ ∈ I', t₀ + r ^ (2 * s) * τ ∈ I) (hΩ : ∀ y ∈ Ω', z + r • y ∈ Ω) :
    MemPFDGPlus s μ H I' Ω' fun τ y ↦ u (t₀ + r ^ (2 * s) * τ) (z + r • y) := by
  intro x₀ R hR ρ hρ hρR k a b hab hab'
  have hl : 0 < r ^ (2 * s) := by positivity
  have hball : ball (z + r • x₀) (r * R) ⊆ Ω := by
    have h1 := smul_ball hr.ne' x₀ R
    rw [Real.norm_of_nonneg hr.le] at h1
    rw [← vadd_eq_add, ← Metric.vadd_ball, ← h1]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hΩ y (hR hy)
  have hsub : Icc (t₀ + r ^ (2 * s) * a) (t₀ + r ^ (2 * s) * b) ⊆ I := by
    rw [← image_time_affine_Icc hl]
    rintro _ ⟨τ, hτ, rfl⟩
    exact hI τ (hab' hτ)
  have hmain := h (z + r • x₀) (r * R) hball (r * ρ) (mul_pos hr hρ)
    (mul_lt_mul_of_pos_left hρR hr) k _ _ (by gcongr) hsub
  simp only [gagliardoBall_comp_affine s _ z x₀ hr, fdgGoodTerm_comp_affine s _ k z x₀ hr,
    fdgLowerTerms_comp_affine s _ k z x₀ hr hρ hρR, ← mul_add] at hmain
  rw [setLIntegral_ball_eq_comp_affine _ z x₀ hr, setLIntegral_ball_eq_comp_affine _ z x₀ hr,
    setLIntegral_Icc_eq_comp_affine _ t₀ hl, setLIntegral_Icc_eq_comp_affine _ t₀ hl,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc (ENNReal.ofReal (r ^ (2 * s))), ← mul_assoc (ENNReal.ofReal (r ^ (2 * s))),
    ← ENNReal.ofReal_mul hl.le, ← Real.rpow_add hr, add_sub_cancel, Real.rpow_natCast,
    mul_left_comm (ENNReal.ofReal μ), mul_left_comm (ENNReal.ofReal H), ← mul_add, ← mul_add]
    at hmain
  exact (ENNReal.mul_le_mul_iff_right (by simp [hr]) ENNReal.ofReal_ne_top).1 hmain

/-- Translations in time preserve the class. -/
theorem MemPFDGPlus.comp_add_time (h : MemPFDGPlus s μ H I Ω u) (t₀ : ℝ) {I' : Set ℝ}
    (hI : ∀ τ ∈ I', t₀ + τ ∈ I) : MemPFDGPlus s μ H I' Ω fun τ ↦ u (t₀ + τ) := by
  simpa only [Real.one_rpow, one_mul, one_smul, zero_add] using
    h.comp_affine one_pos t₀ 0 (I' := I') (Ω' := Ω) (by simpa using hI) (by simp)

/-- **Increasing affine maps** preserve the class. -/
theorem MemPFDGPlus.affine (h : MemPFDGPlus s μ H I Ω u) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MemPFDGPlus s μ H I Ω fun t x ↦ a * u t x + b := by
  intro x₀ r hr ρ hρ hρr k t₁ t₂ ht hI
  have hmain := h x₀ r hr ρ hρ hρr ((k - b) / a) t₁ t₂ ht hI
  simp only [setLIntegral_sq_max_affine_sub _ ha, gagliardoBall_max_affine_sub s _ ha,
    fdgGoodTerm_affine s _ ha, fdgLowerTerms_affine s _ ha, ← mul_add]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top,
    mul_left_comm (ENNReal.ofReal μ), mul_left_comm (ENNReal.ofReal H), ← mul_add, ← mul_add]
  exact mul_le_mul' le_rfl hmain

/-- The integral of `η² w²` is at most the integral of `w²` over the larger ball. -/
private theorem ofReal_integral_cutoff_sq_le {η w : E → ℝ} {x₀ : E} {r : ℝ}
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hη : ∀ x ∉ ball x₀ r, η x = 0) :
    ENNReal.ofReal (∫ x, η x ^ 2 * w x ^ 2) ≤ ∫⁻ x in ball x₀ r, ENNReal.ofReal (w x ^ 2) := by
  refine (ofReal_integral_le_lintegral _).trans ?_
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ ball x₀ r
  · rw [indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (hη0 x) (hη1 x)))
  · simp [hη x hx]

/-- The integral of `w²` over the smaller ball is at most the integral of `η² w²`. -/
private theorem setLIntegral_sq_le_ofReal_integral_cutoff {η w : E → ℝ} {x₀ : E} {ρ : ℝ}
    (hη : ∀ x ∈ ball x₀ ρ, η x = 1) (hi : Integrable fun x ↦ η x ^ 2 * w x ^ 2) :
    ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (w x ^ 2) ≤ ENNReal.ofReal (∫ x, η x ^ 2 * w x ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ by positivity)]
  refine (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  rw [hη x hx, one_pow, one_mul]

/-- **Weak subsolutions are in the upper parabolic De Giorgi class** on balls of radius at most
`R₀`. For symmetric kernels the constants do not depend on `R₀`. -/
theorem IsParabolicNonlocalSub.memPFDGPlus (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsParabolicNonlocalKernel s lam Lam A K) {z : E} {R R₀ : ℝ} (hR : R ≤ R₀)
    (hu : IsParabolicNonlocalSub s I (ball z R) K 0 u) :
    MemPFDGPlus s (lam / 2) (lam / 2 * caccioppoliConst d s lam Lam A R₀) I (ball z R) u := by
  intro x₀ r hr ρ hρ hρr k a b hab hI
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨t₀, hKt⟩ := hK.kernel.exists
  have hlam := hKt.lam_pos
  have hr0 : 0 < r := hρ.trans hρr
  have hrR : r ≤ R := by
    have h := Metric.diam_mono hr isBounded_ball
    rw [Metric.diam_ball_eq _ hr0.le,
      Metric.diam_ball_eq _ (pos_of_mem_ball (hr (mem_ball_self hr0))).le] at h
    linarith
  obtain ⟨η, hη⟩ := exists_isCaccioppoliCutoff x₀ hρr
  obtain ⟨hη1, hη2, hη3⟩ := hη.sq
  have hmid : closedBall x₀ ((r + ρ) / 2) ⊆ ball z R :=
    (closedBall_subset_ball (by linarith)).trans hr
  have hv := hu.1.max_sub hs k
  have hP := hu.integral_sq_posPart_add_le hd hs hs1 hK isOpen_ball hη1 hη2 (hη3.trans hmid)
    (fun x ↦ sq_nonneg _) hab hI k
  have hE := hu.1.integrableOn_nonlocalForm_cutoff hd hs hs1 hK isOpen_ball hv hη1 hη2
    (hη3.trans hmid) hab hI
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hE] at hP
  set e : ℝ → ℝ := fun t ↦ nonlocalForm (K t) (u t) fun x ↦ η x ^ 2 * max (u t x - k) 0
  -- the slices
  have hslice : ∀ᵐ t ∂volume.restrict (Icc a b),
      ENNReal.ofReal (lam / 2) * (gagliardoBall s (fun x ↦ max (u t x - k) 0) x₀ ρ +
        fdgGoodTerm s (u t) k x₀ ρ) + 2 * ENNReal.ofReal (-e t) ≤
      ENNReal.ofReal (lam / 2 * caccioppoliConst d s lam Lam A R₀) *
        fdgLowerTerms s (u t) k x₀ ρ r + 2 * ENNReal.ofReal (e t) := by
    filter_upwards [hu.1.ae_hasLocalEnergy (C := closedBall x₀ ((r + (r + ρ) / 2) / 2))
      ((closedBall_subset_ball (by linarith)).trans hr) (isCompact_closedBall _ _) hI,
      ae_restrict_of_ae hK.kernel] with t h1 h2
    refine (h1.caccioppoli_form hd hs hs1 h2 isOpen_interior hρ hρr
      ((closedBall_subset_ball (by linarith)).trans ball_subset_interior_closedBall) hη k).trans
      (add_le_add_left ((caccioppoli_terms_le hs.le hs1 hlam (hlam.le.trans (hKt.le hd))
        h2.drift_nonneg hρ hρr (hrR.trans hR) _ x₀ _ _).trans_eq ?_) _)
    rw [ENNReal.ofReal_mul (half_pos hlam).le, mul_assoc (ENNReal.ofReal (lam / 2))]
    rfl
  -- integration in time
  have hint := lintegral_mono_ae hslice
  rw [lintegral_add_right' (g := fun t ↦ 2 * ENNReal.ofReal (-e t)) _
      (hE.neg.aemeasurable.ennreal_ofReal.const_mul 2),
    lintegral_add_right' _ (hE.aemeasurable.ennreal_ofReal.const_mul 2)] at hint
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top] at hint
  have hJ : ∫⁻ t in Icc a b, ENNReal.ofReal (-e t) ≠ ⊤ := hE.neg.lintegral_lt_top.ne
  have hJ' : ∫⁻ t in Icc a b, ENNReal.ofReal (e t) ≠ ⊤ := hE.lintegral_lt_top.ne
  set J := ∫⁻ t in Icc a b, ENNReal.ofReal (-e t)
  set J' := ∫⁻ t in Icc a b, ENNReal.ofReal (e t)
  have hX : ENNReal.ofReal (∫ x, η x ^ 2 * max (u b x - k) 0 ^ 2) + 2 * J' ≤
      ENNReal.ofReal (∫ x, η x ^ 2 * max (u a x - k) 0 ^ 2) + 2 * J := by
    have h1 (c : ℝ) : 0 ≤ ∫ x, η x ^ 2 * max (u c x - k) 0 ^ 2 := by positivity
    rw [← ENNReal.ofReal_toReal (a := 2 * J) (by finiteness),
      ← ENNReal.ofReal_toReal (a := 2 * J') (by finiteness), ← ENNReal.ofReal_add (h1 _)
      ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (h1 _) ENNReal.toReal_nonneg]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hXa := ofReal_integral_cutoff_sq_le (w := fun x ↦ max (u a x - k) 0) (r := r) hη.nonneg
    hη.le_one fun x hx ↦ hη.eq_zero x fun h ↦ hx (ball_subset_ball (by linarith) h)
  have hi := (memLp_cutoff_mul (M := 1) hη.lipschitz.continuous
    (fun x ↦ abs_le.2 ⟨by linarith [hη.nonneg x], hη.le_one x⟩) measurableSet_closedBall
    (fun x hx ↦ hη.eq_zero x fun h ↦ hx (ball_subset_closedBall h))
    (hv.memLp _ hmid (isCompact_closedBall _ _) b (hI (right_mem_Icc.2 hab)))).1.integrable_sq
  simp only [mul_pow] at hi
  refine (ENNReal.add_le_add_iff_right (a := 2 * J + 2 * J') (by finiteness)).1 ?_
  convert add_le_add ((add_le_add_left (setLIntegral_sq_le_ofReal_integral_cutoff hη.eq_one hi)
    _).trans (hX.trans (add_le_add_left hXa _))) hint using 1 <;> ring

end EllipticRegularity
