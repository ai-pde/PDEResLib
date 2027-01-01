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

/-- **The far mass absorbed by a function of time**: for a subsolution `u` with the right-hand side
`N`, the restriction of `u` to `B_r(x₀)` minus a primitive of the far mass is a subsolution in
`B_{r/2}(x₀)` with the right-hand side `0`. -/
private theorem IsParabolicNonlocalSub.indicator_ball_sub_primitive (hs : 0 < s) {lam Lam A : ℝ}
    (hlam : 0 < lam) {K : ℝ → E → E → ℝ} (hK : IsParabolicNonlocalKernel s lam Lam A K) {x₀ : E}
    {a b r N : ℝ} (hr : 0 < r) {Ω : Set E} (hΩ : ball x₀ r ⊆ Ω) {u : ℝ → E → ℝ}
    (hu : IsParabolicNonlocalSub s (Icc a b) Ω K (fun _ _ ↦ N) u) {p : ℝ → ℝ} (hpi : Integrable p)
    (hp : ∀ τ ∈ Icc a b, p τ = Lam * 2 ^ ((d : ℝ) + 2 * s) * farMass s x₀ r (u τ) + N) :
    IsParabolicNonlocalSub s (Icc a b) (ball x₀ (r / 2)) K 0
      fun τ x ↦ (ball x₀ r).indicator (u τ) x - ∫ σ in a..τ, p σ := by
  have hint (b c : ℝ) : IntervalIntegrable p volume b c := hpi.intervalIntegrable
  have h1 := hu.neg.indicator_ball hs hK hr hΩ (p₀ := fun _ ↦ -N) (p := fun τ ↦ -p τ)
    (fun b c _ ↦ continuousOn_const.integrableOn_Icc) (fun b c _ ↦ hpi.neg.integrableOn) (by
      filter_upwards [hu.neg.1.ae_integrableWeighted Subset.rfl, ae_restrict_mem measurableSet_Icc]
        with τ h3 h4
      rw [farGain_eq hs lam Lam h3 x₀ hr, hp τ h4]
      simp only [neg_neg]
      have : 0 ≤ lam * (3 / 2) ^ (-((d : ℝ) + 2 * s)) * farMass s x₀ r fun x ↦ -u τ x :=
        mul_nonneg (by positivity) (farMass_nonneg _ _ _ _)
      linarith)
  have h2 := (h1.sub_primitive hs (P := fun τ ↦ -∫ σ in a..τ, p σ)
    (intervalIntegral.continuous_primitive hint a).neg fun b c _ _ ↦ by
      rw [intervalIntegral.integral_neg,
        ← intervalIntegral.integral_interval_sub_left (hint a c) (hint a b)]
      ring).neg_of_zero
  convert h2 using 3 with τ x
  rw [sub_neg_eq_add, neg_add', ← Pi.neg_apply, ← indicator_neg']
  simp only [Pi.neg_def, neg_neg]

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
  have hH := caccioppoliConst_nonneg (d := d) hs1 hlam hLam hA (le_max_right R₀ 0)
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
  -- the auxiliary subsolution
  set v : ℝ → E → ℝ := fun τ x ↦ (ball x₀ r).indicator (u τ) x - Q τ with hv
  have h3 : IsParabolicNonlocalSub s (Icc a t₀) (ball x₀ (r / 2)) K 0 v :=
    hu.indicator_ball_sub_primitive hs hlam hK hr hΩ hpi fun τ hτ ↦ indicator_of_mem hτ _
  have hP := h3.memPFDGPlus hd hs hs1 hK (by linarith [le_max_left R₀ 0] : r / 2 ≤ max R₀ 0)
  have hvu (τ : ℝ) (hτ : τ ∈ Icc a t₀) (x : E) :
      max (v τ x) 0 ≤ (ball x₀ r).indicator (fun x ↦ max (u τ x) 0) x := by
    have h4 : 0 ≤ Q τ := intervalIntegral.integral_nonneg hτ.1 fun σ _ ↦ hp0 σ
    by_cases hx : x ∈ ball x₀ r
    · simpa only [hv, indicator_of_mem hx] using max_le_max (by linarith) le_rfl
    · simpa only [hv, indicator_of_notMem hx, zero_sub] using max_le (by linarith) le_rfl
  have hmain := h x₀ t₀ (r / 2) (half_pos hr) v h3.1.measurable hP T k hT hk hTk
    (by
      rw [show r / 2 / 2 = r / 4 by ring]
      filter_upwards [htail, ae_restrict_mem measurableSet_Icc] with τ h4 h5
      exact (fractionalTail_mono (fun x ↦ abs_le_abs_of_nonneg (le_max_right _ _) (hvu τ h5 x))
        _ _).trans h4)
    (le_trans (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc fun τ hτ ↦
      setLIntegral_mono' measurableSet_ball fun x hx ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (le_max_right _ _) ((hvu τ hτ x).trans_eq
          (indicator_of_mem (hsub hx) _)) 2))) hI) t ht
  have htI : t ∈ Icc a t₀ := ⟨by rw [ha]; linarith [ht.1], ht.2⟩
  have hQt : Q t ≤ C₁ * (∫ τ in a..t₀, farMass s x₀ r (u τ)) + N * (r / 2) ^ (2 * s) := by
    calc Q t ≤ ∫ τ in a..t₀, p τ :=
          intervalIntegral.integral_mono_interval le_rfl htI.1 htI.2 (.of_forall hp0)
            hpi.intervalIntegrable
      _ = ∫ τ in a..t₀, (C₁ * farMass s x₀ r (u τ) + N) :=
          intervalIntegral_indicator_Icc hat le_rfl _
      _ = _ := by
          rw [intervalIntegral.integral_add
            ((hu.1.intervalIntegrable_farMass hs hat Subset.rfl x₀ hr).const_mul C₁)
            intervalIntegrable_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, ha]
          ring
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

/-- The tail of `v₊` restricted to `B_r(x₀)` for `v ≤ m` in this ball. -/
private theorem fractionalTail_indicator_posPart_le (hs : 0 < s) {v : E → ℝ} {x₀ : E} {r ρ m : ℝ}
    (hρ : 0 < ρ) (hm : 0 ≤ m) (hv : ∀ᵐ x ∂volume.restrict (ball x₀ r), v x ≤ m) :
    fractionalTail d s ((ball x₀ r).indicator fun x ↦ max (v x) 0) x₀ ρ ≤
      ENNReal.ofReal ((fractionalTail d s (fun _ ↦ 1) 0 1).toReal * m) := by
  calc _ ≤ fractionalTail d s (fun _ ↦ m * 1) x₀ ρ := by
        refine fractionalTail_mono_ae ?_ _ _
        filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hv] with x hx
        rw [mul_one, abs_of_nonneg hm, abs_of_nonneg (indicator_nonneg (by simp) _)]
        exact indicator_apply_le' (fun h ↦ max_le (hx h) hm) fun _ ↦ hm
    _ = _ := by
        rw [fractionalTail_smul, fractionalTail_one_eq x₀ hρ, Real.eNorm_of_nonneg hm,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (fractionalTail_one_lt_top hs).ne, mul_comm]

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
  set D := (fractionalTail d s (fun _ ↦ 1) 0 1).toReal
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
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
  set Y := C * ((r / 2) ^ (-((d : ℝ) + 2 * s)) * J) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hmain := h K x₀ t₀ r N Ω u hK hr hrR hΩ hN hu (D * m) (1 / 2 * m + Y + η) (by positivity)
    (by positivity)
    (by
      have h1 : 1 / (2 * D + 1) * (D * m) ≤ 1 / 2 * m := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact fractionalTail_indicator_posPart_le hs (by positivity) hm (hum τ hτ))
    (by
      refine (mul_le_mul' le_rfl (setLIntegral_posPart_sq_le measurableSet_Icc hm (fun τ hτ ↦
        ae_restrict_of_ae_restrict_of_subset hsub (hum τ hτ)) huJ)).trans ?_
      rw [← ENNReal.ofReal_mul hC.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : m * Y ≤ (1 / 2 * m + Y + η) ^ 2 := by
        nlinarith [mul_nonneg hm hY0, mul_nonneg hm hη.le, mul_nonneg hY0 hη.le,
          sq_nonneg (1 / 2 * m - Y)]
      calc C * (m * J) = (r / 2) ^ (2 * s) * (r / 2) ^ d * (m * Y) := by
            rw [hY]
            linear_combination -(C * (m * J)) * hPP
        _ ≤ _ := by gcongr) t ht
  filter_upwards [hmain] with x hx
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
  refine (lintegral_mono_set hB).trans ((setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans
    (setLIntegral_le_lintegral _ _))
  rw [← ENNReal.ofReal_mul hP.le, max_eq_left (mem_ball_iff_norm.1 hx).le, mul_left_comm,
    ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, mul_one]

/-- The far mass at a point of `B_R(x₀)` in terms of the total mass. -/
theorem farMass_le_totalMass (hs : 0 < s) {v : E → ℝ} (hv : IntegrableWeighted (2 * s) v)
    {x₀ x : E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hx : x ∈ ball x₀ R) :
    farMass s x r v ≤ (2 * R / r) ^ ((d : ℝ) + 2 * s) * totalMass s x₀ R v := by
  have hR : 0 < R := hr.trans_le hrR
  have hi := (hv.integrable_totalMass hs x₀ hR).const_mul ((2 * R / r) ^ ((d : ℝ) + 2 * s))
  rw [farMass, totalMass, ← integral_const_mul]
  refine le_trans (setIntegral_mono_on (hv.integrableOn_farMass hs x hr) hi.integrableOn
    measurableSet_ball.compl fun y hy ↦ ?_)
    (setIntegral_le_integral hi (.of_forall fun y ↦ by positivity))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
  have h1 : r ≤ ‖y - x‖ := by rw [← dist_eq_norm]; exact not_lt.1 hy
  have h2 : 0 < ‖y - x‖ := hr.trans_le h1
  refine rpow_neg_le_of_le_mul (lt_max_of_lt_left hR) h2 (by positivity) (by positivity) ?_
  have h4 : R ≤ R / r * ‖y - x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    gcongr
  have h5 : ‖y - x‖ ≤ R / r * ‖y - x‖ := le_mul_of_one_le_left h2.le ((one_le_div hr).2 hrR)
  have h6 := dist_triangle y x x₀
  rw [dist_eq_norm, dist_eq_norm y x] at h6
  have h7 := mem_ball.1 hx
  rw [mul_div_assoc, two_mul, add_mul]
  exact max_le (by linarith) (by linarith)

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
  calc _ ≤ ∫ τ in a..b, (2 * R / r) ^ ((d : ℝ) + 2 * s) * totalMass s x₀ R (u τ) := by
        refine intervalIntegral.integral_mono_ae_restrict hab
          (hu.intervalIntegrable_farMass hs hab hI x hr)
          ((hu.intervalIntegrable_totalMass hs hab hI x₀ hR).const_mul _) ?_
        filter_upwards [hu.ae_integrableWeighted hI] with τ hτ
        exact farMass_le_totalMass hs hτ hr hrR hx
    _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ha hab hb
          (.of_forall fun τ ↦ totalMass_nonneg hR.le _ _ _) (hu.intervalIntegrable_totalMass hs
            (ha.trans (hab.trans hb)) Subset.rfl x₀ hR)) (by positivity)

/-- A crude bound of the tail of `v₊` restricted to a ball, by the integral of `v²`. -/
private theorem fractionalTail_indicator_posPart_le_sq {v : E → ℝ} {z : E} {r ρ m : ℝ} (hs : 0 < s)
    (hρ : 0 < ρ) (hm : 0 ≤ m) {B : Set E} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤)
    (hzB : ball z r ⊆ B) (hv : ∫⁻ x in B, ENNReal.ofReal (v x ^ 2) ≤ ENNReal.ofReal m) :
    fractionalTail d s ((ball z r).indicator fun x ↦ max (v x) 0) z ρ ≤
      ENNReal.ofReal (ρ ^ (2 * s) * ρ ^ (-((d : ℝ) + 2 * s)) * ((volume B).toReal + m)) := by
  rw [fractionalTail, mul_assoc, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ?_
  calc ∫⁻ y in (ball z ρ)ᶜ, ‖(ball z r).indicator (fun x ↦ max (v x) 0) y‖ₑ *
        ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s)))
      ≤ ∫⁻ y in (ball z ρ)ᶜ, ENNReal.ofReal (ρ ^ (-((d : ℝ) + 2 * s))) *
          B.indicator (fun y ↦ 1 + ENNReal.ofReal (v y ^ 2)) y := by
        refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
        by_cases hyr : y ∈ ball z r
        · have h1 : ρ ≤ ‖y - z‖ := by rw [← dist_eq_norm]; exact not_lt.1 hy
          rw [indicator_of_mem hyr, indicator_of_mem (hzB hyr), mul_comm]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hρ h1 (neg_nonpos.2 (by positivity)))) ?_
          rw [Real.eNorm_of_nonneg (le_max_right _ _), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (max_le ?_ (by positivity))
          nlinarith [sq_nonneg (v y - 1 / 2)]
        · rw [indicator_of_notMem hyr, eNorm_zero, zero_mul]
          exact zero_le
    _ ≤ ENNReal.ofReal (ρ ^ (-((d : ℝ) + 2 * s))) * ∫⁻ y in B, (1 + ENNReal.ofReal (v y ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hB]
        exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity), lintegral_add_left measurable_const,
          setLIntegral_one, ENNReal.ofReal_add ENNReal.toReal_nonneg hm, ENNReal.ofReal_toReal hBf]
        exact mul_le_mul' le_rfl (add_le_add le_rfl hv)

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
  obtain ⟨hr0, hrR, hrs⟩ := mul_rpow_max_le hs hR (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  set r := R * (1 / 8) ^ max 1 (1 / (2 * s))
  set B := closedBall x₀ (7 / 8 * R)
  have hBΩ : B ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hΩ
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBfin : volume B ≠ ⊤ := hBc.measure_lt_top.ne
  obtain ⟨m₂, hm₂⟩ := (isCompact_Icc.bddAbove_image (hu.1.continuousOn_setIntegral_sq hBΩ hBc))
  have hm₂0 : 0 ≤ m₂ := (integral_nonneg fun x ↦ sq_nonneg (u t₀ x)).trans
    (hm₂ (mem_image_of_mem _ ⟨sub_le_self _ hl.le, le_rfl⟩))
  have hsq : ∀ τ ∈ Icc (t₀ - R ^ (2 * s)) t₀,
      ∫⁻ x in B, ENNReal.ofReal (u τ x ^ 2) ≤ ENNReal.ofReal m₂ := fun τ hτ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hu.1.memLp B hBΩ hBc τ hτ).integrable_sq
      (.of_forall fun x ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hm₂ (mem_image_of_mem _ hτ))
  set T := (r / 4) ^ (2 * s) * (r / 4) ^ (-((d : ℝ) + 2 * s)) * ((volume B).toReal + m₂)
  have hT0 : 0 ≤ T := by positivity
  set Y := C * m₂ / (r / 2) ^ d with hY
  have hY0 : 0 ≤ Y := by positivity
  set X := ∫ τ in (t₀ - R ^ (2 * s))..t₀, totalMass s x₀ R (u τ) with hX
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg (sub_le_self _ hl.le) fun τ _ ↦
    totalMass_nonneg hR.le _ _ _
  refine ⟨T + 1 + Y + Lam * 2 ^ ((d : ℝ) + 2 * s) * ((2 * R / r) ^ ((d : ℝ) + 2 * s) * X) +
    N * (r / 2) ^ (2 * s), by positivity, fun t ht ↦ ?_⟩
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦ ⟨r / 4, by positivity, ?_⟩
  have hI : Icc (t - (r / 2) ^ (2 * s)) t ⊆ Icc (t₀ - R ^ (2 * s)) t₀ :=
    Icc_subset_Icc (by linarith [ht.1]) ht.2
  have hl2 : 0 < (r / 2) ^ (2 * s) := by positivity
  have hzB : ball z r ⊆ B := (ball_subset_ball' (by linarith [mem_ball.1 hz])).trans
    ball_subset_closedBall
  have hmain := h K z t r N Ω u hK hr0 (by linarith) (hzB.trans hBΩ) hN (hu.mono hI Subset.rfl) T
    (T + 1 + Y) hT0 (by positivity) (by linarith)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact fractionalTail_indicator_posPart_le_sq hs (by positivity) hm₂0 hBc.measurableSet hBfin
        hzB (hsq τ (hI hτ)))
    (by
      refine (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc fun τ hτ ↦
        ((lintegral_mono_set ((ball_subset_ball (by linarith)).trans hzB)).trans
          (lintegral_mono fun x ↦ ofReal_posPart_sq_le _)).trans (hsq τ (hI hτ)))).trans ?_
      rw [setLIntegral_const, Real.volume_Icc, sub_sub_cancel, ← ENNReal.ofReal_mul hm₂0,
        ← ENNReal.ofReal_mul hC.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show C * (m₂ * (r / 2) ^ (2 * s)) = (r / 2) ^ (2 * s) * (r / 2) ^ d * Y by
        rw [hY]; field_simp]
      gcongr
      nlinarith [mul_nonneg hT0 hY0]) t ⟨by linarith, le_rfl⟩
  have hfar := hu.1.integral_farMass_le hs (a := t - (r / 2) ^ (2 * s)) (b := t)
    (by linarith [ht.1]) (sub_le_self _ (by positivity)) ht.2 (x₀ := x₀) (x := z) (R := R) hr0
    (by linarith) (ball_subset_ball (by linarith) hz)
  filter_upwards [hmain] with x hx
  refine hx.trans ?_
  gcongr

/-- **Absorption for bounds**: let `P σ m` state that `m` is an upper bound at the radius `σ`. If a
bound `m` at the radius `σ'` gives the bound `ϑ m + A (σ' − σ)^{−γ} + B` at the smaller radius `σ`,
then `C (A (R₀ − ρ₀)^{−γ} + B)` is a bound at the radius `ρ₀`. This is `le_of_le_mul_add` for the
least bounds. -/
private theorem exists_bound_of_absorption {ϑ γ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℝ → ℝ → Prop) (ρ₀ R₀ A B M : ℝ), ρ₀ < R₀ → 0 ≤ A → 0 ≤ B → 0 ≤ M →
      (∀ σ ∈ Icc ρ₀ R₀, P σ M) → (∀ σ m, (∀ η, 0 < η → ∃ m' ≤ m + η, P σ m') → P σ m) →
      (∀ σ σ', ρ₀ ≤ σ → σ < σ' → σ' ≤ R₀ → ∀ m, 0 ≤ m → P σ' m →
        P σ (ϑ * m + A * (σ' - σ) ^ (-γ) + B)) → P ρ₀ (C * (A * (R₀ - ρ₀) ^ (-γ) + B)) := by
  obtain ⟨C, hC, h⟩ := le_of_le_mul_add hϑ0 hϑ1 hγ
  refine ⟨C, hC, fun P ρ₀ R₀ A B M hρ hA hB hM0 hM hcl hrec ↦ ?_⟩
  set S : ℝ → Set ℝ := fun σ ↦ {m | 0 ≤ m ∧ P σ m}
  have hS (σ : ℝ) : BddBelow (S σ) := ⟨0, fun m hm ↦ hm.1⟩
  have hinf : ∀ σ ∈ Icc ρ₀ R₀, 0 ≤ sInf (S σ) ∧ P σ (sInf (S σ)) := fun σ hσ ↦
    ⟨Real.sInf_nonneg fun m hm ↦ hm.1, hcl _ _ fun η hη ↦ by
      obtain ⟨m, hm, hmη⟩ := exists_lt_of_csInf_lt (s := S σ) ⟨M, hM0, hM σ hσ⟩
        (lt_add_of_pos_right _ hη)
      exact ⟨m, hmη.le, hm.2⟩⟩
  have hfin := h (fun σ ↦ sInf (S σ)) ρ₀ R₀ A B hρ hA hB (fun σ hσ ↦ (hinf σ hσ).1)
    ⟨M, by rintro _ ⟨σ, hσ, rfl⟩; exact csInf_le (hS σ) ⟨hM0, hM σ hσ⟩⟩ fun σ σ' h1 h2 h3 ↦ by
      obtain ⟨h4, h5⟩ := hinf σ' ⟨h1.trans h2.le, h3⟩
      have := sub_pos.2 h2
      exact csInf_le (hS σ) ⟨by positivity, hrec σ σ' h1 h2 h3 _ h4 h5⟩
  exact hcl _ _ fun η hη ↦ ⟨_, by linarith, (hinf ρ₀ (left_mem_Icc.2 hρ.le)).2⟩

/-- The integral of `u₊` over a cylinder in terms of the integral in time of the total mass. -/
private theorem HasParabolicEnergy.lintegral_posPart_le_totalMass (hs : 0 < s) {Ω : Set E}
    {u : ℝ → E → ℝ} {T₀ T₁ : ℝ} (hu : HasParabolicEnergy s (Icc T₀ T₁) Ω u) (hT : T₀ ≤ T₁)
    {a b : ℝ} (hI : Icc a b ⊆ Icc T₀ T₁) {x₀ : E} {R : ℝ} (hR : 0 < R) {B : Set E}
    (hB : B ⊆ ball x₀ R) : ∫⁻ τ in Icc a b, ∫⁻ x in B, ENNReal.ofReal (max (u τ x) 0) ≤
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * ∫ τ in T₀..T₁, totalMass s x₀ R (u τ)) := by
  calc _ ≤ ∫⁻ τ in Icc a b, ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * totalMass s x₀ R (u τ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hu.ae_integrableWeighted hI] with τ hτ
        exact setLIntegral_posPart_le_totalMass hs hτ hR hB
    _ ≤ ∫⁻ τ in Icc T₀ T₁, ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * totalMass s x₀ R (u τ)) :=
        lintegral_mono_set hI
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((hu.integrableOn_totalMass hs Subset.rfl x₀ hR).const_mul _) (.of_forall fun τ ↦
            mul_nonneg (by positivity) (totalMass_nonneg hR.le _ _ _)), integral_const_mul,
          intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]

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
  set β := max 1 (1 / (2 * s)) with hβ
  have hβ0 : 0 < β := lt_max_of_lt_left one_pos
  set q := (d : ℝ) + 2 * s with hq
  have hq0 : 0 < q := by positivity
  set C₂ := (C₁ + Lam * 2 ^ q) * 2 ^ q with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  obtain ⟨C₃, hC₃, habs⟩ := exists_bound_of_absorption (ϑ := 1 / 2) (γ := β * q) (by norm_num)
    (by norm_num) (by positivity)
  refine ⟨C₃ * (C₂ * (1 / 4) ^ (-(β * q)) + 1), by positivity,
    fun K x₀ t₀ R N Ω u hK hR hRR hΩ hN hu ↦ ?_⟩
  have hl : 0 < R ^ (2 * s) := by positivity
  set X := ∫ τ in (t₀ - R ^ (2 * s))..t₀, totalMass s x₀ R (u τ) with hX
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg (sub_le_self _ hl.le) fun τ _ ↦
    totalMass_nonneg hR.le _ _ _
  obtain ⟨M, hM0, hM⟩ := hu.exists_locally_bounded hd hs hs1 hlam hA hLam hK hR hΩ hN
  -- the bounds on the cylinders `[t₀ − σ R^{2s}, t₀] × B_{σR}`
  have hfin := habs (fun σ m ↦ ∀ t ∈ Icc (t₀ - σ * R ^ (2 * s)) t₀,
      ∀ᵐ x ∂volume.restrict (ball x₀ (σ * R)), u t x ≤ m) (1 / 2) (3 / 4) (C₂ * X)
    (N * R ^ (2 * s)) M (by norm_num) (by positivity) (by positivity) hM0
    (fun σ hσ t ht ↦ ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by gcongr; exact hσ.2))
      (hM t ⟨(by have := mul_le_mul_of_nonneg_right hσ.2 hl.le; linarith [ht.1]), ht.2⟩))
    (fun σ m hm t ht ↦ ae_le_of_forall_pos_le_add fun η hη ↦ by
      obtain ⟨m', h1, h2⟩ := hm η hη
      exact (h2 t ht).mono fun x hx ↦ hx.trans h1) ?_
  · intro t ht
    have h2 := hfin t (by rwa [one_div_mul_eq_div])
    rw [one_div_mul_eq_div] at h2
    refine h2.mono fun x hx ↦ hx.trans ?_
    rw [show (3 : ℝ) / 4 - 1 / 2 = 1 / 4 by norm_num, mul_assoc C₃]
    refine mul_le_mul_of_nonneg_left ?_ hC₃.le
    have h1 : 0 ≤ C₂ * (1 / 4 : ℝ) ^ (-(β * q)) * (N * R ^ (2 * s)) := by positivity
    linarith
  intro σ σ' hσ hσσ hσ' m hm0 hm t ht
  have hδ : 0 < σ' - σ := sub_pos.2 hσσ
  obtain ⟨hr0, hrR, hrs⟩ := mul_rpow_max_le hs hR hδ (by linarith)
  rw [← hβ] at hr0 hrR hrs
  set r := R * (σ' - σ) ^ β with hr
  have hrR' : r ≤ R := hrR.trans (by nlinarith)
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦ ⟨r / 4, by positivity, ?_⟩
  have hl2 : 0 < (r / 2) ^ (2 * s) := by positivity
  have hlow : t₀ - σ' * R ^ (2 * s) ≤ t - (r / 2) ^ (2 * s) := by linarith [ht.1]
  have hσ'l : σ' * R ^ (2 * s) ≤ R ^ (2 * s) := mul_le_of_le_one_left hl.le (by linarith)
  have hI : Icc (t - (r / 2) ^ (2 * s)) t ⊆ Icc (t₀ - R ^ (2 * s)) t₀ :=
    Icc_subset_Icc (by linarith) ht.2
  have hzσ : ball z r ⊆ ball x₀ (σ' * R) := ball_subset_ball' (by linarith [mem_ball.1 hz])
  have hzR : ball z r ⊆ ball x₀ R :=
    hzσ.trans (ball_subset_ball (mul_le_of_le_one_left hR.le (by linarith)))
  have hmain := h K z t r N Ω u hK hr0 (hrR'.trans hRR) (hzR.trans hΩ) hN (hu.mono hI Subset.rfl)
    m (R ^ q * X) hm0 (by positivity)
    (fun τ hτ ↦ ae_restrict_of_ae_restrict_of_subset hzσ
      (hm τ ⟨hlow.trans hτ.1, hτ.2.trans ht.2⟩))
    (hu.1.lintegral_posPart_le_totalMass hs (sub_le_self _ hl.le) hI hR
      ((ball_subset_ball (by linarith)).trans hzR)) t ⟨by linarith, le_rfl⟩
  have hfar := hu.1.integral_farMass_le hs (a := t - (r / 2) ^ (2 * s)) (b := t)
    (by linarith) (sub_le_self _ hl2.le) ht.2 (x₀ := x₀) (x := z) (R := R) hr0 hrR'
    (hzR (mem_ball_self hr0))
  rw [← hq] at hfar
  have e1 : (2 * R / r) ^ q = 2 ^ q * (σ' - σ) ^ (-(β * q)) := by
    have : 2 * R / r = 2 * (σ' - σ) ^ (-β) := by
      rw [hr, Real.rpow_neg hδ.le]
      field_simp
    rw [this, Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul hδ.le, neg_mul]
  have e2 : (r / 2) ^ (-q) * (R ^ q * X) = 2 ^ q * (σ' - σ) ^ (-(β * q)) * X := by
    rw [← e1, ← mul_assoc, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) hR.le]
    congr 2
    field_simp
  rw [e2] at hmain
  rw [e1] at hfar
  have h4 : N * (r / 2) ^ (2 * s) ≤ N * R ^ (2 * s) := mul_le_mul_of_nonneg_left (hrs.trans
    (mul_le_of_le_one_left hl.le (by linarith))) hN
  filter_upwards [hmain] with x hx
  linarith [mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ Lam * 2 ^ q)]

end EllipticRegularity
