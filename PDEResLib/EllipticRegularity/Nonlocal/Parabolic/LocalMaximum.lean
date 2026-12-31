import PDEResLib.EllipticRegularity.Elliptic.Euclidean.LocalMaximum
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.LocalBound
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.WeakHarnack

/-!
# The local maximum principle for the parabolic nonlocal equation

Let `u` be a weak subsolution of `∂ₜu + L_{K(t)} u ≤ N` in `[t₀ − R^{2s}, t₀] × B_R(x₀)`. Then

  `u ≤ C (∫_{t₀ − R^{2s}}^{t₀} M(u(τ)) dτ + N R^{2s})` on `[t₀ − R^{2s}/2, t₀] × B_{R/2}(x₀)`,

where `M` is the total mass, the integral of `u₊(y) max(R, |y − x₀|)^{−d−2s}`
(`exists_le_integral_totalMass`). The long-range part enters only through its integral in time.

The restriction of `u` to a ball minus the integral in time of the far mass is a subsolution with
right-hand side `0`, and its tails are bounded by the supremum of `u` in the ball. The estimate for
the De Giorgi class makes the factor in front of this supremum small, and the supremum is absorbed.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal Interval

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Local boundedness with the far mass integrated in time**: here `T` bounds only the tails of
the restriction of `u₊` to `B_r(x₀)`. -/
theorem exists_le_add_integral_farMass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {lam Lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ → E → E → ℝ) (x₀ : E) (t₀ r N : ℝ) (Ω : Set E) (u : ℝ → E → ℝ),
      IsParabolicNonlocalKernel s lam Lam A K → 0 < r → r ≤ R₀ → ball x₀ r ⊆ Ω → 0 ≤ N →
      IsParabolicNonlocalSub s (Icc (t₀ - (r / 2) ^ (2 * s)) t₀) Ω K (fun _ _ ↦ N) u →
      ∀ T k : ℝ, 0 ≤ T → 0 < k → δ * T ≤ k →
      (∀ᵐ t ∂volume.restrict (Icc (t₀ - (r / 2) ^ (2 * s)) t₀),
        fractionalTail d s ((ball x₀ r).indicator fun x ↦ max (u t x) 0) x₀ (r / 4) ≤
          ENNReal.ofReal T) →
      ENNReal.ofReal C * (∫⁻ t in Icc (t₀ - (r / 2) ^ (2 * s)) t₀, ∫⁻ x in ball x₀ (r / 2),
        ENNReal.ofReal (max (u t x) 0 ^ 2)) ≤
          ENNReal.ofReal ((r / 2) ^ (2 * s) * (r / 2) ^ d * k ^ 2) →
      ∀ t ∈ Icc (t₀ - (r / 2) ^ (2 * s) / 2) t₀, ∀ᵐ x ∂volume.restrict (ball x₀ (r / 4)),
        u t x ≤ k + Lam * 2 ^ ((d : ℝ) + 2 * s) *
          (∫ τ in (t₀ - (r / 2) ^ (2 * s))..t₀, farMass s x₀ r (u τ)) + N * (r / 2) ^ (2 * s) := by
  have hR₀' : 0 ≤ max R₀ 0 := le_max_right _ _
  have hH := caccioppoliConst_nonneg (d := d) hs1 hlam hLam hA hR₀'
  obtain ⟨C, hC, h⟩ := exists_localBound_of_memPFDGPlus (d := d) hd hs hs1 (half_pos hlam)
    (mul_nonneg (half_pos hlam).le hH) hδ hδ1
  refine ⟨C, hC, fun K x₀ t₀ r N Ω u hK hr hrR hΩ hN hu T k hT hk hTk htail hI t ht ↦ ?_⟩
  have hl : 0 < (r / 2) ^ (2 * s) := by positivity
  set a := t₀ - (r / 2) ^ (2 * s) with ha
  have hat : a ≤ t₀ := sub_le_self _ hl.le
  set C₁ : ℝ := Lam * 2 ^ ((d : ℝ) + 2 * s) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hsub : ball x₀ (r / 2) ⊆ ball x₀ r := ball_subset_ball (by linarith)
  -- the integral in time of the far mass
  have hi := ((hu.1.integrableOn_farMass hs Subset.rfl x₀ hr).const_mul C₁).add
    (integrable_const N)
  set p : ℝ → ℝ := (Icc a t₀).indicator fun τ ↦ C₁ * farMass s x₀ r (u τ) + N with hp
  have hpi : Integrable p := (integrable_indicator_iff measurableSet_Icc).2 hi
  have hp0 : ∀ τ, 0 ≤ p τ := indicator_nonneg fun τ _ ↦
    add_nonneg (mul_nonneg hC₁0 (farMass_nonneg _ _ _ _)) hN
  set Q : ℝ → ℝ := fun τ ↦ ∫ σ in a..τ, p σ with hQ
  have hint : ∀ b c, IntervalIntegrable p volume b c := fun b c ↦ hpi.intervalIntegrable
  have hQ0 : ∀ τ ∈ Icc a t₀, 0 ≤ Q τ := fun τ hτ ↦
    intervalIntegral.integral_nonneg hτ.1 fun σ _ ↦ hp0 σ
  -- the auxiliary subsolution
  set v : ℝ → E → ℝ := fun τ x ↦ (ball x₀ r).indicator (u τ) x - Q τ with hv
  have hneg := hu.neg
  have h1 := hneg.indicator_ball hs hK hr hΩ (p₀ := fun _ ↦ -N) (p := fun τ ↦ -p τ)
    (fun b c _ ↦ continuousOn_const.integrableOn_Icc) (fun b c _ ↦ hpi.neg.integrableOn) (by
      filter_upwards [hneg.1.ae_integrableWeighted Subset.rfl, ae_restrict_mem measurableSet_Icc]
        with τ h3 h4
      rw [farGain_eq hs lam Lam h3 x₀ hr, hp, indicator_of_mem h4]
      simp only [neg_neg]
      have : 0 ≤ lam * (3 / 2) ^ (-((d : ℝ) + 2 * s)) * farMass s x₀ r fun x ↦ -u τ x :=
        mul_nonneg (by positivity) (farMass_nonneg _ _ _ _)
      linarith)
  have h2 : IsParabolicNonlocalSuper s (Icc a t₀) (ball x₀ (r / 2)) K 0 fun τ x ↦ -v τ x := by
    have h3 := h1.sub_primitive hs (P := fun τ ↦ -Q τ)
      (intervalIntegral.continuous_primitive hint a).neg fun b c _ _ ↦ by
        rw [intervalIntegral.integral_neg]
        simp only [hQ]
        rw [← intervalIntegral.integral_interval_sub_left (hint a c) (hint a b)]
        ring
    have e : (fun (τ : ℝ) (x : E) ↦ -v τ x) =
        fun τ x ↦ (ball x₀ r).indicator (fun x ↦ -u τ x) x - -Q τ := by
      funext τ x
      simp only [hv]
      by_cases hx : x ∈ ball x₀ r
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        ring
    rw [e]
    exact h3
  have h3 : IsParabolicNonlocalSub s (Icc a t₀) (ball x₀ (r / 2)) K 0 v := by
    have h4 := h2.neg
    have e1 : (fun (t : ℝ) (x : E) ↦ -(0 : ℝ → E → ℝ) t x) = 0 := by
      funext t x
      simp
    simp only [neg_neg] at h4
    exact e1 ▸ h4
  have hP := h3.memPFDGPlus hd hs hs1 hK (by linarith [le_max_left R₀ 0] : r / 2 ≤ max R₀ 0)
  have hvu : ∀ τ ∈ Icc a t₀, ∀ x, max (v τ x) 0 ≤ (ball x₀ r).indicator (fun x ↦ max (u τ x) 0) x
    := by
    intro τ hτ x
    have h4 := hQ0 τ hτ
    simp only [hv]
    by_cases hx : x ∈ ball x₀ r
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact max_le_max (by linarith) le_rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, max_eq_right (by linarith)]
  have hmain := h x₀ t₀ (r / 2) (half_pos hr) v h3.1.measurable hP T k hT hk hTk
    (by
      rw [show r / 2 / 2 = r / 4 by ring]
      filter_upwards [htail, ae_restrict_mem measurableSet_Icc] with τ h4 h5
      refine (fractionalTail_mono (fun x ↦ ?_) _ _).trans h4
      rw [abs_of_nonneg (le_max_right _ _)]
      exact (hvu τ h5 x).trans (le_abs_self _))
    (by
      refine le_trans (mul_le_mul' le_rfl ?_) hI
      refine setLIntegral_mono' measurableSet_Icc fun τ hτ ↦ ?_
      refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      have h4 := hvu τ hτ x
      rw [indicator_of_mem (hsub hx)] at h4
      exact pow_le_pow_left₀ (le_max_right _ _) h4 2) t ht
  have htI : t ∈ Icc a t₀ := ⟨by rw [ha]; linarith [ht.1], ht.2⟩
  have hQt : Q t ≤ C₁ * (∫ τ in a..t₀, farMass s x₀ r (u τ)) + N * (r / 2) ^ (2 * s) := by
    calc Q t ≤ ∫ τ in a..t₀, p τ :=
          intervalIntegral.integral_mono_interval le_rfl htI.1 htI.2 (.of_forall hp0) (hint a t₀)
      _ = ∫ τ in a..t₀, (C₁ * farMass s x₀ r (u τ) + N) := by
          refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
          rw [uIcc_of_le hat] at hσ
          exact indicator_of_mem hσ _
      _ = _ := by
          rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, ha]
          · ring
          · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hat).2
              ((hu.1.integrableOn_farMass hs Subset.rfl x₀ hr).const_mul C₁)
          · exact intervalIntegrable_const
  rw [show r / 2 / 2 = r / 4 by ring] at hmain
  filter_upwards [hmain, ae_restrict_mem measurableSet_ball] with x hx hxb
  simp only [hv, indicator_of_mem (ball_subset_ball (by linarith : r / 4 ≤ r) hxb)] at hx
  linarith

/-- An almost everywhere bound with an arbitrary error. -/
theorem ae_le_of_forall_pos_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {c : ℝ} (h : ∀ η, 0 < η → ∀ᵐ x ∂μ, f x ≤ c + η) : ∀ᵐ x ∂μ, f x ≤ c := by
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)] with x hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  linarith [hx n]

/-- **Absorption of the supremum in one cylinder**: if `u ≤ m` on the large cylinder, then on the
small one `u` is at most `m/2` plus the integral of `u₊`, the far mass and the right-hand side. -/
theorem exists_le_half_add (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {lam Lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) (R₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ → E → E → ℝ) (x₀ : E) (t₀ r N : ℝ) (Ω : Set E) (u : ℝ → E → ℝ),
      IsParabolicNonlocalKernel s lam Lam A K → 0 < r → r ≤ R₀ → ball x₀ r ⊆ Ω → 0 ≤ N →
      IsParabolicNonlocalSub s (Icc (t₀ - (r / 2) ^ (2 * s)) t₀) Ω K (fun _ _ ↦ N) u →
      ∀ m J : ℝ, 0 ≤ m → 0 ≤ J →
      (∀ t ∈ Icc (t₀ - (r / 2) ^ (2 * s)) t₀, ∀ᵐ x ∂volume.restrict (ball x₀ r), u t x ≤ m) →
      (∫⁻ t in Icc (t₀ - (r / 2) ^ (2 * s)) t₀, ∫⁻ x in ball x₀ (r / 2),
        ENNReal.ofReal (max (u t x) 0)) ≤ ENNReal.ofReal J →
      ∀ t ∈ Icc (t₀ - (r / 2) ^ (2 * s) / 2) t₀, ∀ᵐ x ∂volume.restrict (ball x₀ (r / 4)),
        u t x ≤ 1 / 2 * m + C * ((r / 2) ^ (-((d : ℝ) + 2 * s)) * J) +
          Lam * 2 ^ ((d : ℝ) + 2 * s) *
            (∫ τ in (t₀ - (r / 2) ^ (2 * s))..t₀, farMass s x₀ r (u τ)) + N * (r / 2) ^ (2 * s) :=
            by
  obtain ⟨D, hD⟩ : ∃ D, D = (fractionalTail d s (fun _ ↦ 1) 0 1).toReal := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact ENNReal.toReal_nonneg
  have hDe : ENNReal.ofReal D = fractionalTail d s (fun _ ↦ 1) 0 1 := by
    rw [hD, ENNReal.ofReal_toReal (fractionalTail_one_lt_top hs).ne]
  obtain ⟨C, hC, h⟩ := exists_le_add_integral_farMass (d := d) hd hs hs1 hlam hA hLam R₀
    (δ := 1 / (2 * D + 1)) (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  refine ⟨C, hC, fun K x₀ t₀ r N Ω u hK hr hrR hΩ hN hu m J hm hJ hum huJ t ht ↦ ?_⟩
  have hsub : ball x₀ (r / 2) ⊆ ball x₀ r := ball_subset_ball (by linarith)
  have hr2 : 0 < r / 2 := by positivity
  have hP : 0 < (r / 2) ^ (-((d : ℝ) + 2 * s)) := by positivity
  have hPP : (r / 2) ^ (2 * s) * (r / 2) ^ d * (r / 2) ^ (-((d : ℝ) + 2 * s)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr2, ← Real.rpow_add hr2]
    ring_nf
    exact Real.rpow_zero _
  refine ae_le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k, k = 1 / 2 * m + C * ((r / 2) ^ (-((d : ℝ) + 2 * s)) * J) + η := ⟨_, rfl⟩
  have hk1 : 0 ≤ C * ((r / 2) ^ (-((d : ℝ) + 2 * s)) * J) := by positivity
  have hk0 : 0 < k := by rw [hk]; positivity
  have hmain := h K x₀ t₀ r N Ω u hK hr hrR hΩ hN hu (D * m) k (by positivity) hk0
    (by
      have h1 : 1 / (2 * D + 1) * (D * m) ≤ 1 / 2 * m := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        nlinarith
      rw [hk]
      linarith)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      calc fractionalTail d s ((ball x₀ r).indicator fun x ↦ max (u τ x) 0) x₀ (r / 4)
          ≤ fractionalTail d s (fun _ ↦ m * 1) x₀ (r / 4) := by
            refine fractionalTail_mono_ae ?_ _ _
            filter_upwards [(ae_restrict_iff' measurableSet_ball).1 (hum τ hτ)] with x hx
            rw [mul_one, abs_of_nonneg hm]
            by_cases hxr : x ∈ ball x₀ r
            · rw [indicator_of_mem hxr, abs_of_nonneg (le_max_right _ _)]
              exact max_le (hx hxr) hm
            · rw [indicator_of_notMem hxr, abs_zero]
              exact hm
        _ = ENNReal.ofReal (D * m) := by
            rw [fractionalTail_smul, fractionalTail_one_eq x₀ (by positivity), ← hDe,
              Real.eNorm_of_nonneg hm, ← ENNReal.ofReal_mul hm, mul_comm])
    (by
      have h1 : ∫⁻ t in Icc (t₀ - (r / 2) ^ (2 * s)) t₀, ∫⁻ x in ball x₀ (r / 2),
          ENNReal.ofReal (max (u t x) 0 ^ 2) ≤ ENNReal.ofReal m * ENNReal.ofReal J := by
        refine le_trans ?_ (mul_le_mul' le_rfl huJ)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Icc fun τ hτ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hum τ hτ)] with x hx
        rw [← ENNReal.ofReal_mul hm, sq]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (max_le hx hm) (le_max_right _ _))
      refine (mul_le_mul' le_rfl h1).trans ?_
      rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_mul hC.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : m * (C * ((r / 2) ^ (-((d : ℝ) + 2 * s)) * J)) ≤ k ^ 2 := by
        rw [hk]
        nlinarith [mul_nonneg hm hk1, mul_nonneg hm hη.le, mul_nonneg hk1 hη.le,
          sq_nonneg (1 / 2 * m - C * ((r / 2) ^ (-((d : ℝ) + 2 * s)) * J))]
      calc C * (m * J) = (r / 2) ^ (2 * s) * (r / 2) ^ d * (r / 2) ^ (-((d : ℝ) + 2 * s)) *
            (C * (m * J)) := by rw [hPP, one_mul]
        _ = (r / 2) ^ (2 * s) * (r / 2) ^ d *
            (m * (C * ((r / 2) ^ (-((d : ℝ) + 2 * s)) * J))) := by ring
        _ ≤ _ := by gcongr) t ht
  filter_upwards [hmain] with x hx
  rw [hk] at hx
  linarith

/-- The integral of `u₊` over a subset of `B_R(x₀)` in terms of the total mass. -/
theorem setLIntegral_posPart_le_totalMass (hs : 0 < s) {v : E → ℝ}
    (hv : IntegrableWeighted (2 * s) v) {x₀ : E} {R : ℝ} (hR : 0 < R) {B : Set E}
    (hB : B ⊆ ball x₀ R) : ∫⁻ x in B, ENNReal.ofReal (max (v x) 0) ≤
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * totalMass s x₀ R v) := by
  have hi := hv.integrable_totalMass hs x₀ hR
  have hP : 0 < R ^ ((d : ℝ) + 2 * s) := by positivity
  rw [totalMass, ENNReal.ofReal_mul hP.le, ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun y ↦ by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ x in B, ENNReal.ofReal (max (v x) 0)
      ≤ ∫⁻ x in ball x₀ R, ENNReal.ofReal (max (v x) 0) := lintegral_mono_set hB
    _ ≤ ∫⁻ x in ball x₀ R, ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
          ENNReal.ofReal (max (v x) 0 * max R ‖x - x₀‖ ^ (-((d : ℝ) + 2 * s))) := by
        refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
        rw [← ENNReal.ofReal_mul hP.le]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have h1 : ‖x - x₀‖ ≤ R := by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le
        rw [max_eq_left h1, mul_left_comm,
          ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The far mass at a point of `B_R(x₀)` in terms of the total mass. -/
theorem farMass_le_totalMass (hs : 0 < s) {v : E → ℝ} (hv : IntegrableWeighted (2 * s) v)
    {x₀ x : E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hx : x ∈ ball x₀ R) :
    farMass s x r v ≤ (2 * R / r) ^ ((d : ℝ) + 2 * s) * totalMass s x₀ R v := by
  have hR : 0 < R := hr.trans_le hrR
  have hq : 0 < (d : ℝ) + 2 * s := by positivity
  have hi := hv.integrable_totalMass hs x₀ hR
  rw [farMass, totalMass, ← integral_const_mul]
  refine le_trans (setIntegral_mono_on (hv.integrableOn_farMass hs x hr)
    (hi.const_mul ((2 * R / r) ^ ((d : ℝ) + 2 * s))).integrableOn measurableSet_ball.compl
    fun y hy ↦ ?_) (setIntegral_le_integral (hi.const_mul _) (.of_forall fun y ↦ by positivity))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
  have h1 : r ≤ ‖y - x‖ := by rw [← dist_eq_norm]; exact not_lt.1 hy
  have h2 : 0 < ‖y - x‖ := hr.trans_le h1
  have hm : 0 < max R ‖y - x₀‖ := lt_max_of_lt_left hR
  have h3 : max R ‖y - x₀‖ ≤ 2 * R / r * ‖y - x‖ := by
    have h4 : R ≤ R / r * ‖y - x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      gcongr
    have h5 : ‖y - x‖ ≤ R / r * ‖y - x‖ :=
      le_mul_of_one_le_left h2.le ((one_le_div hr).2 hrR)
    have h6 : ‖y - x₀‖ ≤ ‖y - x‖ + R := by
      have h7 := dist_triangle y x x₀
      rw [dist_eq_norm, dist_eq_norm y x] at h7
      linarith [mem_ball.1 hx]
    have e : 2 * R / r * ‖y - x‖ = R / r * ‖y - x‖ + R / r * ‖y - x‖ := by ring
    rw [e]
    exact max_le (by linarith [h2.le.trans h5]) (by linarith)
  calc ‖y - x‖ ^ (-((d : ℝ) + 2 * s))
      = (2 * R / r) ^ ((d : ℝ) + 2 * s) * (2 * R / r * ‖y - x‖) ^ (-((d : ℝ) + 2 * s)) := by
        rw [Real.mul_rpow (by positivity) h2.le, ← mul_assoc, ← Real.rpow_add (by positivity),
          add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := by
        gcongr ?_ * ?_
        exact Real.rpow_le_rpow_of_nonpos hm h3 (by linarith)

/-- The radii `r = R τ^β` with `β = max(1, 1/(2s))`: both `r ≤ τ R` and `r^{2s} ≤ τ R^{2s}`. -/
theorem mul_rpow_max_le (hs : 0 < s) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    0 < R * τ ^ max 1 (1 / (2 * s)) ∧ R * τ ^ max 1 (1 / (2 * s)) ≤ τ * R ∧
      (R * τ ^ max 1 (1 / (2 * s)) / 2) ^ (2 * s) ≤ τ * R ^ (2 * s) := by
  have h0 : 0 < R * τ ^ max 1 (1 / (2 * s)) := by positivity
  refine ⟨h0, ?_, ?_⟩
  · have : τ ^ max 1 (1 / (2 * s)) ≤ τ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (le_max_left _ _)
    rw [Real.rpow_one] at this
    nlinarith
  · calc (R * τ ^ max 1 (1 / (2 * s)) / 2) ^ (2 * s)
        ≤ (R * τ ^ max 1 (1 / (2 * s))) ^ (2 * s) := by gcongr; linarith
      _ = R ^ (2 * s) * τ ^ (max 1 (1 / (2 * s)) * (2 * s)) := by
          rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul hτ.le]
      _ ≤ R ^ (2 * s) * τ ^ (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hτ hτ1 ?_) (by positivity)
          have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / (2 * s)))
            (by positivity : 0 ≤ 2 * s)
          rwa [one_div_mul_cancel (by positivity)] at h1
      _ = τ * R ^ (2 * s) := by rw [Real.rpow_one, mul_comm]

/-- The integral in time of the far mass at a point of `B_R(x₀)`. -/
theorem HasParabolicEnergy.integral_farMass_le (hs : 0 < s) {Ω : Set E} {u : ℝ → E → ℝ} {T₀ T₁ : ℝ}
    (hu : HasParabolicEnergy s (Icc T₀ T₁) Ω u) {a b : ℝ} (ha : T₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T₁)
    {x₀ x : E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hx : x ∈ ball x₀ R) :
    ∫ τ in a..b, farMass s x r (u τ) ≤
      (2 * R / r) ^ ((d : ℝ) + 2 * s) * ∫ τ in T₀..T₁, totalMass s x₀ R (u τ) := by
  have hR : 0 < R := hr.trans_le hrR
  have hI : Icc a b ⊆ Icc T₀ T₁ := Icc_subset_Icc ha hb
  have h0 : T₀ ≤ T₁ := ha.trans (hab.trans hb)
  have h1 : ∫ τ in a..b, farMass s x r (u τ) ≤
      ∫ τ in a..b, (2 * R / r) ^ ((d : ℝ) + 2 * s) * totalMass s x₀ R (u τ) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine integral_mono_ae (hu.integrableOn_farMass hs hI x hr)
      ((hu.integrableOn_totalMass hs hI x₀ hR).const_mul _) ?_
    filter_upwards [hu.ae_integrableWeighted hI] with τ hτ
    exact farMass_le_totalMass hs hτ hr hrR hx
  rw [intervalIntegral.integral_const_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact intervalIntegral.integral_mono_interval ha hab hb
    (.of_forall fun τ ↦ totalMass_nonneg hR.le _ _ _)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h0).2
      (hu.integrableOn_totalMass hs Subset.rfl x₀ hR))

/-- **Qualitative local boundedness** of subsolutions. -/
theorem IsParabolicNonlocalSub.exists_locally_bounded (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    {lam Lam A : ℝ} (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) {K : ℝ → E → E → ℝ} {x₀ : E}
    {t₀ R N : ℝ} {Ω : Set E} {u : ℝ → E → ℝ} (hK : IsParabolicNonlocalKernel s lam Lam A K)
    (hR : 0 < R) (hΩ : ball x₀ R ⊆ Ω) (hN : 0 ≤ N)
    (hu : IsParabolicNonlocalSub s (Icc (t₀ - R ^ (2 * s)) t₀) Ω K (fun _ _ ↦ N) u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (t₀ - 3 / 4 * R ^ (2 * s)) t₀,
      ∀ᵐ x ∂volume.restrict (ball x₀ (3 / 4 * R)), u t x ≤ M := by
  obtain ⟨C, hC, h⟩ := exists_le_add_integral_farMass (d := d) hd hs hs1 hlam hA hLam R
    (δ := 1) one_pos le_rfl
  have hl : 0 < R ^ (2 * s) := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = R * (1 / 8) ^ max 1 (1 / (2 * s)) := ⟨_, rfl⟩
  obtain ⟨hr0, hrR, hrs⟩ := mul_rpow_max_le hs hR (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  rw [← hr] at hr0 hrR hrs
  set B := closedBall x₀ (7 / 8 * R) with hB
  have hBΩ : B ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hΩ
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBfin : volume B ≠ ⊤ := hBc.measure_lt_top.ne
  obtain ⟨m₂, hm₂⟩ := (isCompact_Icc.bddAbove_image (hu.1.continuousOn_setIntegral_sq hBΩ hBc))
  have hm₂' : ∀ τ ∈ Icc (t₀ - R ^ (2 * s)) t₀, ∫ x in B, u τ x ^ 2 ≤ m₂ := fun τ hτ ↦
    hm₂ (mem_image_of_mem _ hτ)
  have hm₂0 : 0 ≤ m₂ := (integral_nonneg fun x ↦ sq_nonneg _).trans
    (hm₂' t₀ ⟨sub_le_self _ hl.le, le_rfl⟩)
  have hsq : ∀ τ ∈ Icc (t₀ - R ^ (2 * s)) t₀,
      ∫⁻ x in B, ENNReal.ofReal (u τ x ^ 2) ≤ ENNReal.ofReal m₂ := fun τ hτ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hu.1.memLp B hBΩ hBc τ hτ).integrable_sq
      (.of_forall fun x ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hm₂' τ hτ)
  obtain ⟨T, hT⟩ : ∃ T, T = (r / 4) ^ (2 * s) * (r / 4) ^ (-((d : ℝ) + 2 * s)) *
    ((volume B).toReal + m₂) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y, Y = C * m₂ / (r / 2) ^ d := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  set X := ∫ τ in (t₀ - R ^ (2 * s))..t₀, totalMass s x₀ R (u τ) with hX
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg (sub_le_self _ hl.le) fun τ _ ↦
    totalMass_nonneg hR.le _ _ _
  refine ⟨T + 1 + Y + Lam * 2 ^ ((d : ℝ) + 2 * s) * ((2 * R / r) ^ ((d : ℝ) + 2 * s) * X) +
    N * (r / 2) ^ (2 * s), by positivity, fun t ht ↦ ?_⟩
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦ ⟨r / 4, by positivity, ?_⟩
  have hI : Icc (t - (r / 2) ^ (2 * s)) t ⊆ Icc (t₀ - R ^ (2 * s)) t₀ :=
    Icc_subset_Icc (by linarith [ht.1]) ht.2
  have hl2 : 0 < (r / 2) ^ (2 * s) := by positivity
  have hzB : ball z r ⊆ B := fun y hy ↦ by
    have := dist_triangle y z x₀
    rw [mem_ball] at hy hz
    rw [hB, mem_closedBall]
    linarith
  have hmain := h K z t r N Ω u hK hr0 (by linarith) (hzB.trans hBΩ) hN (hu.mono hI Subset.rfl) T
    (T + 1 + Y) hT0 (by positivity) (by linarith)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [fractionalTail, hT, mul_assoc, ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' le_rfl ?_
      calc ∫⁻ y in (ball z (r / 4))ᶜ, ‖(ball z r).indicator (fun x ↦ max (u τ x) 0) y‖ₑ *
            ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s)))
          ≤ ∫⁻ y in (ball z (r / 4))ᶜ, ENNReal.ofReal ((r / 4) ^ (-((d : ℝ) + 2 * s))) *
              B.indicator (fun y ↦ 1 + ENNReal.ofReal (u τ y ^ 2)) y := by
            refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
            by_cases hyr : y ∈ ball z r
            · have h1 : r / 4 ≤ ‖y - z‖ := by rw [← dist_eq_norm]; exact not_lt.1 hy
              rw [indicator_of_mem hyr, indicator_of_mem (hzB hyr), mul_comm]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by
                  have : 0 ≤ (d : ℝ) + 2 * s := by positivity
                  linarith))) ?_
              rw [Real.eNorm_of_nonneg (le_max_right _ _), ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
              refine ENNReal.ofReal_le_ofReal (max_le ?_ (by positivity))
              nlinarith [sq_nonneg (u τ y - 1 / 2)]
            · rw [indicator_of_notMem hyr, eNorm_zero, zero_mul]
              exact zero_le
        _ ≤ ENNReal.ofReal ((r / 4) ^ (-((d : ℝ) + 2 * s))) *
              ∫⁻ y in B, (1 + ENNReal.ofReal (u τ y ^ 2)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_))
            exact lintegral_indicator hBc.measurableSet _
        _ ≤ _ := by
            rw [ENNReal.ofReal_mul (by positivity), lintegral_add_left measurable_const,
              setLIntegral_one, ENNReal.ofReal_add ENNReal.toReal_nonneg hm₂0,
              ENNReal.ofReal_toReal hBfin]
            exact mul_le_mul' le_rfl (add_le_add le_rfl (hsq τ (hI hτ))))
    (by
      calc ENNReal.ofReal C * (∫⁻ τ in Icc (t - (r / 2) ^ (2 * s)) t, ∫⁻ x in ball z (r / 2),
            ENNReal.ofReal (max (u τ x) 0 ^ 2))
          ≤ ENNReal.ofReal C * ∫⁻ _ in Icc (t - (r / 2) ^ (2 * s)) t, ENNReal.ofReal m₂ := by
            refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc fun τ hτ ↦ ?_)
            refine le_trans ?_ (hsq τ (hI hτ))
            refine (lintegral_mono_set ((ball_subset_ball (by linarith)).trans hzB)).trans
              (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_)
            rw [← sq_abs (u τ x)]
            exact pow_le_pow_left₀ (le_max_right _ _)
              (max_le (le_abs_self _) (abs_nonneg _)) 2
        _ = ENNReal.ofReal ((r / 2) ^ (2 * s) * (C * m₂)) := by
            rw [setLIntegral_const, Real.volume_Icc, sub_sub_cancel, ← ENNReal.ofReal_mul hm₂0,
              ← ENNReal.ofReal_mul hC.le]
            ring_nf
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : C * m₂ = (r / 2) ^ d * Y := by rw [hY]; field_simp
            rw [h1, mul_assoc]
            gcongr
            nlinarith [mul_nonneg hT0 hY0]) t ⟨by linarith, le_rfl⟩
  have hfar := hu.1.integral_farMass_le hs (a := t - (r / 2) ^ (2 * s)) (b := t)
    (by linarith [ht.1]) (sub_le_self _ (by positivity)) ht.2 (x₀ := x₀) (x := z) (R := R) hr0
    (by linarith) (ball_subset_ball (by linarith) hz)
  filter_upwards [hmain] with x hx
  refine hx.trans ?_
  gcongr

/-- **The local maximum principle**: a subsolution for `N` in `[t₀ − R^{2s}, t₀] × B_R(x₀)` is
bounded from above on `[t₀ − R^{2s}/2, t₀] × B_{R/2}(x₀)` by a multiple of the integral in time of
the total mass and of `N R^{2s}`. -/
theorem exists_le_integral_totalMass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {lam Lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) (R₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ → E → E → ℝ) (x₀ : E) (t₀ R N : ℝ) (Ω : Set E) (u : ℝ → E → ℝ),
      IsParabolicNonlocalKernel s lam Lam A K → 0 < R → R ≤ R₀ → ball x₀ R ⊆ Ω → 0 ≤ N →
      IsParabolicNonlocalSub s (Icc (t₀ - R ^ (2 * s)) t₀) Ω K (fun _ _ ↦ N) u →
      ∀ t ∈ Icc (t₀ - R ^ (2 * s) / 2) t₀, ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
        u t x ≤ C * ((∫ τ in (t₀ - R ^ (2 * s))..t₀, totalMass s x₀ R (u τ)) +
          N * R ^ (2 * s)) := by
  obtain ⟨C₁, hC₁, h⟩ := exists_le_half_add (d := d) hd hs hs1 hlam hA hLam R₀
  obtain ⟨β, hβ⟩ : ∃ β, β = max 1 (1 / (2 * s)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; exact lt_max_of_lt_left one_pos
  obtain ⟨q, hq⟩ : ∃ q, q = (d : ℝ) + 2 * s := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = (C₁ + Lam * 2 ^ q) * 2 ^ q := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  obtain ⟨C₃, hC₃, habs⟩ := le_of_le_mul_add (ϑ := 1 / 2) (γ := β * q) (by norm_num) (by norm_num)
    (by positivity)
  refine ⟨C₃ * (C₂ * (1 / 4) ^ (-(β * q)) + 1), by positivity,
    fun K x₀ t₀ R N Ω u hK hR hRR hΩ hN hu ↦ ?_⟩
  have hl : 0 < R ^ (2 * s) := by positivity
  set X := ∫ τ in (t₀ - R ^ (2 * s))..t₀, totalMass s x₀ R (u τ) with hX
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg (sub_le_self _ hl.le) fun τ _ ↦
    totalMass_nonneg hR.le _ _ _
  -- the least bounds on the cylinders `[t₀ − σ R^{2s}, t₀] × B_{σR}`
  set S : ℝ → Set ℝ := fun σ ↦ {m | 0 ≤ m ∧ ∀ t ∈ Icc (t₀ - σ * R ^ (2 * s)) t₀,
    ∀ᵐ x ∂volume.restrict (ball x₀ (σ * R)), u t x ≤ m} with hS
  have hSb : ∀ σ, BddBelow (S σ) := fun σ ↦ ⟨0, fun m hm ↦ hm.1⟩
  obtain ⟨M, hM0, hM⟩ := hu.exists_locally_bounded hd hs hs1 hlam hA hLam hK hR hΩ hN
  have hMS : ∀ σ ≤ 3 / 4, M ∈ S σ := fun σ hσ ↦ ⟨hM0, fun t ht ↦
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by gcongr))
      (hM t ⟨(by have := mul_le_mul_of_nonneg_right hσ hl.le; linarith [ht.1]), ht.2⟩)⟩
  have hinf : ∀ σ ≤ 3 / 4, sInf (S σ) ∈ S σ := fun σ hσ ↦ by
    refine ⟨Real.sInf_nonneg fun m hm ↦ hm.1, fun t ht ↦ ae_le_of_forall_pos_le_add fun η hη ↦ ?_⟩
    obtain ⟨m, hm, hmη⟩ := exists_lt_of_csInf_lt ⟨M, hMS σ hσ⟩ (lt_add_of_pos_right (sInf (S σ)) hη)
    exact (hm.2 t ht).mono fun x hx ↦ hx.trans hmη.le
  have hrec : ∀ σ σ', 1 / 2 ≤ σ → σ < σ' → σ' ≤ 3 / 4 → sInf (S σ) ≤
      1 / 2 * sInf (S σ') + C₂ * X * (σ' - σ) ^ (-(β * q)) + N * R ^ (2 * s) := by
    intro σ σ' hσ hσσ hσ'
    have hδ : 0 < σ' - σ := sub_pos.2 hσσ
    obtain ⟨hm0, hm⟩ := hinf σ' hσ'
    obtain ⟨r, hr⟩ : ∃ r, r = R * (σ' - σ) ^ max 1 (1 / (2 * s)) := ⟨_, rfl⟩
    obtain ⟨hr0, hrR, hrs⟩ := mul_rpow_max_le hs hR hδ (by linarith)
    rw [← hr] at hr0 hrR hrs
    have hrR' : r ≤ R := hrR.trans (by nlinarith)
    refine csInf_le (hSb σ) ⟨by positivity, fun t ht ↦ ?_⟩
    refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦ ⟨r / 4, by positivity, ?_⟩
    have hl2 : 0 < (r / 2) ^ (2 * s) := by positivity
    have hlow : t₀ - σ' * R ^ (2 * s) ≤ t - (r / 2) ^ (2 * s) := by
      have e : σ' * R ^ (2 * s) = σ * R ^ (2 * s) + (σ' - σ) * R ^ (2 * s) := by ring
      linarith [ht.1]
    have hσ'l : σ' * R ^ (2 * s) ≤ R ^ (2 * s) := mul_le_of_le_one_left hl.le (by linarith)
    have hI : Icc (t - (r / 2) ^ (2 * s)) t ⊆ Icc (t₀ - R ^ (2 * s)) t₀ :=
      Icc_subset_Icc (by linarith) ht.2
    have hzσ : ball z r ⊆ ball x₀ (σ' * R) := ball_subset_ball' (by
      rw [mem_ball] at hz
      have e : σ' * R = σ * R + (σ' - σ) * R := by ring
      linarith)
    have hσR : σ' * R ≤ R := mul_le_of_le_one_left hR.le (by linarith)
    have hzR : ball z r ⊆ ball x₀ R := hzσ.trans (ball_subset_ball hσR)
    have hP : 0 < R ^ q := by positivity
    have hJ : ∫⁻ τ in Icc (t - (r / 2) ^ (2 * s)) t, ∫⁻ x in ball z (r / 2),
        ENNReal.ofReal (max (u τ x) 0) ≤ ENNReal.ofReal (R ^ q * X) := by
      have hiX := hu.1.integrableOn_totalMass hs Subset.rfl x₀ hR
      calc _ ≤ ∫⁻ τ in Icc (t - (r / 2) ^ (2 * s)) t,
            ENNReal.ofReal (R ^ q * totalMass s x₀ R (u τ)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hu.1.ae_integrableWeighted hI] with τ hτ
            rw [hq]
            exact setLIntegral_posPart_le_totalMass hs hτ hR
              ((ball_subset_ball (by linarith)).trans hzR)
        _ ≤ ∫⁻ τ in Icc (t₀ - R ^ (2 * s)) t₀,
            ENNReal.ofReal (R ^ q * totalMass s x₀ R (u τ)) := lintegral_mono_set hI
        _ = _ := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hiX.const_mul _) (.of_forall fun τ ↦
              mul_nonneg hP.le (totalMass_nonneg hR.le _ _ _)), integral_const_mul, hX,
              intervalIntegral.integral_of_le (sub_le_self _ hl.le), integral_Icc_eq_integral_Ioc]
    have hmain := h K z t r N Ω u hK hr0 (hrR'.trans hRR) (hzR.trans hΩ) hN (hu.mono hI Subset.rfl)
      (sInf (S σ')) (R ^ q * X) hm0 (by positivity)
      (fun τ hτ ↦ ae_restrict_of_ae_restrict_of_subset hzσ
        (hm τ ⟨hlow.trans hτ.1, hτ.2.trans ht.2⟩)) hJ t ⟨by linarith, le_rfl⟩
    have hfar := hu.1.integral_farMass_le hs (a := t - (r / 2) ^ (2 * s)) (b := t)
      (by linarith) (sub_le_self _ hl2.le) ht.2 (x₀ := x₀) (x := z) (R := R) hr0 hrR'
      (hzR (mem_ball_self hr0))
    rw [← hq] at hmain hfar
    have e1 : (2 * R / r) ^ q = 2 ^ q * (σ' - σ) ^ (-(β * q)) := by
      have : 2 * R / r = 2 * (σ' - σ) ^ (-β) := by
        rw [hr, ← hβ, Real.rpow_neg hδ.le]
        field_simp
      rw [this, Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul hδ.le, neg_mul]
    have e2 : (r / 2) ^ (-q) * (R ^ q * X) = 2 ^ q * (σ' - σ) ^ (-(β * q)) * X := by
      rw [← e1, ← mul_assoc, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
        ← Real.mul_rpow (by positivity) hR.le]
      congr 2
      field_simp
    rw [e2] at hmain
    rw [e1] at hfar
    have h4 : N * (r / 2) ^ (2 * s) ≤ N * R ^ (2 * s) := by
      refine mul_le_mul_of_nonneg_left (hrs.trans ?_) hN
      exact mul_le_of_le_one_left hl.le (by linarith)
    have h5 : 0 ≤ Lam * 2 ^ q := by positivity
    filter_upwards [hmain] with x hx
    have h6 := mul_le_mul_of_nonneg_left hfar h5
    rw [hC₂]
    linarith
  have hfin := habs (fun σ ↦ sInf (S σ)) (1 / 2) (3 / 4) (C₂ * X) (N * R ^ (2 * s)) (by norm_num)
    (by positivity) (by positivity) (fun σ hσ ↦ (hinf σ hσ.2).1)
    ⟨M, by rintro _ ⟨σ, hσ, rfl⟩; exact csInf_le (hSb σ) (hMS σ hσ.2)⟩ hrec
  intro t ht
  filter_upwards [(by simpa only [one_div_mul_eq_div] using (hinf (1 / 2) (by norm_num)).2 :
    ∀ t ∈ Icc (t₀ - R ^ (2 * s) / 2) t₀, ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
      u t x ≤ sInf (S (1 / 2))) t ht] with x hx
  refine hx.trans (hfin.trans ?_)
  rw [show (3 : ℝ) / 4 - 1 / 2 = 1 / 4 by norm_num, mul_assoc C₃]
  refine mul_le_mul_of_nonneg_left ?_ hC₃.le
  have h7 : 0 ≤ C₂ * (1 / 4 : ℝ) ^ (-(β * q)) * (N * R ^ (2 * s)) := by positivity
  linarith

end EllipticRegularity
