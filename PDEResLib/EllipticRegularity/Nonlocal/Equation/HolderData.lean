import PDEResLib.EllipticRegularity.Nonlocal.Energy.OscillationDecay
import PDEResLib.EllipticRegularity.Nonlocal.Equation.Harnack

/-!
# Interior regularity for nonlocal equations with a right side

Weak solutions of `L_K u = f` with `f ∈ L^q`, `q ≥ 2`, `q > d/(2s)`, are locally bounded and Hölder
continuous. The kernel need not be symmetric.

## Main results

* `exists_mem_fdgClass_ae_abs_sub_le`: on every ball a solution is within `C R^{2s − d/q} ‖f‖_q` of
  a function of the fractional De Giorgi class.
* `exists_ae_abs_le_of_isNonlocalWeakSol_of_memLp`: **local boundedness**.
* `exists_holder_representative_of_isNonlocalWeakSol_of_memLp`: **Hölder continuity**.

## References

* M. Kassmann, M. Weidner, *Nonlocal operators related to nonsymmetric forms I: Hölder estimates*,
  Math. Ann. 393 (2025).
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Removal of the right side**: on every ball a weak solution of `L_K u = f` is within
`C R^{2s − d/q} ‖f‖_q` of a function of the fractional De Giorgi class. -/
theorem exists_mem_fdgClass_ae_abs_sub_le (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1) (hlam : 0 < lam)
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hqd : d / q.toReal < 2 * s) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (Lam A : ℝ) (K : E → E → ℝ), IsNonlocalKernel s lam Lam A K →
      ∀ (Ω : Set E) (f u : E → ℝ), IsNonlocalWeakSol s Ω K f u →
      ∀ (z : E) (R : ℝ), 0 < R → A * R ^ (2 * s) ≤ κ → closedBall z R ⊆ Ω → ∀ F : ℝ, 0 ≤ F →
      MemLp f q (volume.restrict (ball z R)) →
      eLpNorm f q (volume.restrict (ball z R)) ≤ ENNReal.ofReal F →
      ∃ v ∈ fdgClass (d := d) s (caccioppoliConstSmall d s lam Lam κ) z R,
        ∀ᵐ y : E, |u y - v y| ≤ C * F * R ^ (2 * s - d / q.toReal) := by
  obtain ⟨κ, C, hκ, hC, H⟩ := exists_potential (d := d) hd hs hlam hq hqd
  refine ⟨κ, C, hκ, hC, fun Lam A K hK Ω f u hu z R hR hA hRΩ F hF hf hfF ↦ ?_⟩
  obtain ⟨h, hhD, hhe, hhb⟩ := H Lam A K hK z R hR hA f F hF hf hfF
  have hhl := hhD.toHasGlobalEnergy.hasLocalEnergy hs.1 Ω
  have hBΩ : ball z R ⊆ Ω := ball_subset_closedBall.trans hRΩ
  have hloc : HasLocalEnergy s Ω (u - h) := hu.1.sub hhl
  have hm := hloc.weighted.aestronglyMeasurable
  have he := hm.ae_eq_mk
  -- the difference solves the equation without right side
  have hform : ∀ φ, IsNonlocalTest s (ball z R) φ → nonlocalForm K (hm.mk (u - h)) φ = 0 :=
    fun φ hφ ↦ by
      have h1 := (hloc.mono hBΩ).nonlocalForm_add_left hs.1 hK (hhl.mono hBΩ) isOpen_ball hφ
      rw [sub_add_cancel, hhe φ hφ.isDirichletTest, hu.2 φ (hφ.mono hBΩ)] at h1
      rw [← nonlocalForm_congr_ae_left he]
      linarith
  have hw : HasLocalEnergy s (ball z R) (hm.mk (u - h)) := (hloc.congr_ae he).mono hBΩ
  have hconst := caccioppoliConst_le_small (d := d) (Lam := Lam) hlam hA
  refine ⟨hm.mk (u - h), ⟨hm.stronglyMeasurable_mk.measurable,
    (hloc.congr_ae he).setLIntegral_sq_lt_top hRΩ, ?_, ?_⟩, ?_⟩
  · exact (IsNonlocalWeakSub.memFDGPlus hd hs.1 hs.2 hK le_rfl
      ⟨hw, fun φ hφ _ ↦ by simp [hform φ hφ]⟩).mono_const hconst
  · exact MemFDGPlus.mono_const (IsNonlocalWeakSub.memFDGPlus hd hs.1 hs.2 hK le_rfl
      ⟨hw.neg, fun φ hφ _ ↦ by simp [nonlocalForm_neg_left, hform φ hφ]⟩) hconst
  · filter_upwards [he, hhb] with y h1 h2
    rwa [← h1, Pi.sub_apply, sub_sub_cancel]

/-- **Local boundedness of weak solutions** of `L_K u = f`, `f ∈ L^q`, `q ≥ 2`, `q > d/(2s)`:
`|u| ≤ C ((⨍_{B_R} u²)^{1/2} + Tail(u; z, R/2) + R^{2s − d/q} ‖f‖_{L^q(B_R)})` a.e. on
`B_{R/2}(z)`. -/
theorem exists_ae_abs_le_of_isNonlocalWeakSol_of_memLp (hd : 0 < d) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) {q : ℝ≥0∞} (hq : 2 ≤ q) (hqd : d / q.toReal < 2 * s) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (A : ℝ) (K : E → E → ℝ), IsNonlocalKernel s lam Lam A K →
      ∀ (Ω : Set E) (f u : E → ℝ), IsNonlocalWeakSol s Ω K f u →
      ∀ (z : E) (R : ℝ), 0 < R → A * R ^ (2 * s) ≤ κ → closedBall z R ⊆ Ω → ∀ F : ℝ, 0 ≤ F →
      MemLp f q (volume.restrict (ball z R)) →
      eLpNorm f q (volume.restrict (ball z R)) ≤ ENNReal.ofReal F →
      ∀ᵐ y ∂volume.restrict (ball z (R / 2)),
        |u y| ≤ C * (localNonlocalNorm s u z R + F * R ^ (2 * s - d / q.toReal)) := by
  obtain ⟨T, -, hT⟩ := exists_fractionalTail d hs.1
  have hTC := T.C_pos
  obtain ⟨κ, C₀, hκ, hC₀, H⟩ := exists_mem_fdgClass_ae_abs_sub_le (d := d) hd hs hlam hq hqd
  obtain ⟨C₁, hC₁, h₁⟩ := ae_abs_le_of_mem_fdgClass (d := d) hd hs.1 hs.2
    (caccioppoliConstSmall_nonneg (d := d) hs.2 hlam hLam hκ.le)
  refine ⟨κ, C₁ * (2 + (2 + T.C) * C₀) + C₀, hκ, by positivity,
    fun A K hK Ω f u hu z R hR hA hRΩ F hF hf hfF ↦ ?_⟩
  obtain ⟨v, hv, huv⟩ := H Lam A K hK Ω f u hu z R hR hA hRΩ F hF hf hfF
  obtain ⟨n1, n2⟩ := hu.1.le_localNonlocalNorm hs.1 hR hRΩ
  have hN := localNonlocalNorm_nonneg s u z R
  set N := localNonlocalNorm s u z R
  set X := F * R ^ (2 * s - d / q.toReal)
  have hX : 0 ≤ X := by positivity
  rw [mul_assoc] at huv
  set m := C₀ * X
  have hm : 0 ≤ m := by positivity
  have hvu : ∀ᵐ y : E, |v y| ≤ |u y| + m := huv.mono fun y hy ↦ by
    have h1 := abs_sub (u y) (u y - v y)
    rw [sub_sub_cancel] at h1
    linarith
  have hav : (⨍⁻ x in ball z R, ENNReal.ofReal (v x ^ 2) ∂volume) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * N + (2 + T.C) * m) := by
    have h1 : ⨍⁻ x in ball z R, ENNReal.ofReal (u x ^ 2) ∂volume ≤ ENNReal.ofReal (N ^ 2) := by
      have h2 := ENNReal.rpow_le_rpow n1 zero_le_two
      rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hN zero_le_two, Real.rpow_two] at h2
      exact h2
    have h3 : ⨍⁻ x in ball z R, ENNReal.ofReal (v x ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * N ^ 2 + 2 * m ^ 2) := by
      calc ⨍⁻ x in ball z R, ENNReal.ofReal (v x ^ 2) ∂volume
          ≤ ⨍⁻ x in ball z R, (ENNReal.ofReal 2 * ENNReal.ofReal (u x ^ 2) +
              ENNReal.ofReal (2 * m ^ 2)) ∂volume := by
            rw [setLAverage_eq, setLAverage_eq]
            refine ENNReal.div_le_div_right (lintegral_mono_ae
              ((ae_restrict_of_ae hvu).mono fun x hx ↦ ?_)) _
            rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h4 := pow_le_pow_left₀ (abs_nonneg _) hx 2
            rw [sq_abs] at h4
            nlinarith [sq_nonneg (|u x| - m), sq_abs (u x)]
        _ = ENNReal.ofReal 2 * (⨍⁻ x in ball z R, ENNReal.ofReal (u x ^ 2) ∂volume) +
              ENNReal.ofReal (2 * m ^ 2) := by
            have hV0 : volume (ball z R) ≠ 0 := (measure_ball_pos _ _ hR).ne'
            have hVt : volume (ball z R) ≠ ⊤ := measure_ball_lt_top.ne
            rw [setLAverage_eq, setLAverage_eq, lintegral_add_right _ measurable_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const,
              ENNReal.add_div, mul_div_assoc, ENNReal.mul_div_cancel_right hV0 hVt]
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (N ^ 2) + ENNReal.ofReal (2 * m ^ 2) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
    refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have h5 : 2 * N + 2 * m ≤ 2 * N + (2 + T.C) * m := by nlinarith
    have h6 := pow_le_pow_left₀ (by positivity) h5 2
    nlinarith [mul_nonneg hN hm, sq_nonneg N, sq_nonneg m]
  have htail : fractionalTail d s v z (R / 2) ≤ ENNReal.ofReal (2 * N + (2 + T.C) * m) := by
    refine (fractionalTail_mono_ae (v := fun y ↦ |u y| + m) (hvu.mono fun y hy ↦ ?_)
      z (R / 2)).trans ?_
    · rwa [abs_of_nonneg (by positivity : 0 ≤ |u y| + m)]
    · rw [← hT] at n2 ⊢
      refine (T.tail_le_of_abs_le zero_le_one hm (u := u) (fun y ↦ ?_) z
        (by positivity)).trans ?_
      · rw [abs_of_nonneg (by positivity : 0 ≤ |u y| + m), one_mul]
      · rw [ENNReal.ofReal_one, one_mul]
        refine (add_le_add n2 le_rfl).trans ?_
        rw [← ENNReal.ofReal_add hN (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  filter_upwards [h₁ z R hR v hv _ (by positivity) hav htail, ae_restrict_of_ae huv] with y h2 h3
  have h4 : |u y| ≤ |u y - v y| + |v y| := by simpa using abs_add_le (u y - v y) (v y)
  have h5 : 0 ≤ C₁ * (2 + T.C) * C₀ * N := by positivity
  have h6 : 0 ≤ C₀ * N := by positivity
  have h7 : 0 ≤ C₁ * X := by positivity
  have h8 : C₁ * (2 * N + (2 + T.C) * m) = 2 * C₁ * N + C₁ * (2 + T.C) * C₀ * X := by
    simp only [m]
    ring
  linarith

/-- The tail at centres in `B_{R/2}(x)`: if `|u| ≤ M` on `B_R(x)`, then
`Tail(u; z, R/2) ≤ C (M + Tail(u; x, R))`. -/
theorem exists_fractionalTail_recenter_le (d : ℕ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (x z : EuclideanSpace ℝ (Fin d))
      (R M N : ℝ), 0 < R → z ∈ ball x (R / 2) → 0 ≤ M → 0 ≤ N →
      (∀ᵐ y ∂volume.restrict (ball x R), |u y| ≤ M) →
      fractionalTail d s u x R ≤ ENNReal.ofReal N →
      fractionalTail d s u z (R / 2) ≤ ENNReal.ofReal (C * (M + N)) := by
  obtain ⟨T, -, hT⟩ := exists_fractionalTail d hs
  have hTC := T.C_pos
  refine ⟨T.C, hTC, fun u x z R M N hR hz hM hN hu hN' ↦ ?_⟩
  set z' := R⁻¹ • (z - x)
  have hzz : x + R • z' = z := by
    simp only [z']
    rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
  have hz' : z' ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR,
      ← dist_eq_norm]
    linarith [mem_ball.1 hz]
  have h1 := T.recenter (fun y ↦ u (x + R • y)) z' hz' M
    ((ae_restrict_cyl_iff (G := euclidean d) hR one_pos (P := fun y ↦ |u y| ≤ M)).1
      (by rwa [mul_one]))
  rw [hT] at h1
  have h2 : fractionalTail d s (fun y ↦ u (x + R • y)) z' (1 / 2) =
      fractionalTail d s u z (R / 2) := by
    rw [fractionalTail_comp_affine u x z' hR (by norm_num), hzz, ← div_eq_mul_one_div]
  have h3 : fractionalTail d s (fun y ↦ u (x + R • y)) (euclidean d).origin 1 =
      fractionalTail d s u x R := by
    have := fractionalTail_scale (s := s) u x hR zero_le_one
    rwa [mul_one] at this
  rw [h2, h3] at h1
  refine h1.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hN')).trans ?_)
  rw [← ENNReal.ofReal_mul hTC.le, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]

/-- **Hölder continuity of weak solutions** of `L_K u = f`, `f ∈ L^q`, `q ≥ 2`, `q > d/(2s)`: `u` is
a.e. equal on `B_{R/4}(x)` to a function `v` with
`|v(y) − v(y')| ≤ C (|y − y'|/R)^β ((⨍_{B_R} u²)^{1/2} + Tail(u; x, R/2) + R^{2s − d/q} ‖f‖_q)`. -/
theorem exists_holder_representative_of_isNonlocalWeakSol_of_memLp (hd : 0 < d)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hlam : 0 < lam) (hLam : 0 ≤ Lam) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hqd : d / q.toReal < 2 * s) :
    ∃ κ β C : ℝ, 0 < κ ∧ 0 < β ∧ 0 < C ∧ ∀ (A : ℝ) (K : E → E → ℝ),
      IsNonlocalKernel s lam Lam A K →
      ∀ (Ω : Set E) (f u : E → ℝ), IsNonlocalWeakSol s Ω K f u →
      ∀ (x : E) (R : ℝ), 0 < R → A * R ^ (2 * s) ≤ κ → closedBall x R ⊆ Ω → ∀ F : ℝ, 0 ≤ F →
      MemLp f q (volume.restrict (ball x R)) →
      eLpNorm f q (volume.restrict (ball x R)) ≤ ENNReal.ofReal F →
      ∃ v : E → ℝ, u =ᵐ[volume.restrict (ball x (R / 4))] v ∧
        ∀ y ∈ ball x (R / 4), ∀ y' ∈ ball x (R / 4), |v y - v y'| ≤
          C * (dist y y' / R) ^ β *
            (localNonlocalNorm s u x R + F * R ^ (2 * s - d / q.toReal)) := by
  set γ := 2 * s - d / q.toReal
  have hγ : 0 < γ := sub_pos.2 hqd
  obtain ⟨κ₁, C₁, hκ₁, hC₁, hbd⟩ :=
    exists_ae_abs_le_of_isNonlocalWeakSol_of_memLp (d := d) hd hs hlam hLam hq hqd
  obtain ⟨κ, C₀, hκ, hC₀, H⟩ := exists_mem_fdgClass_ae_abs_sub_le (d := d) hd hs hlam hq hqd
  obtain ⟨C₂, hC₂, hrec⟩ := exists_fractionalTail_recenter_le d hs.1
  obtain ⟨β, C₃, hβ, hC₃, hdec⟩ := exists_osc_decay_of_forall_exists_mem_fdgClass (d := d) hd hs.1
    hs.2 (caccioppoliConstSmall_nonneg (d := d) (Lam := Lam) hs.2 hlam hLam hκ.le) hγ
  set c := C₃ * (C₁ + C₂ * (C₁ + 1) + C₀)
  refine ⟨min κ₁ κ, β, 2 * (c + C₁) * 3 ^ β * 4 ^ β, lt_min hκ₁ hκ, hβ, by positivity,
    fun A K hK Ω f u hu x R hR hA hRΩ F hF hf hfF ↦ ?_⟩
  have hA0 := hK.drift_nonneg
  have hbdu := hbd A K hK Ω f u hu x R hR (hA.trans (min_le_left _ _)) hRΩ F hF hf hfF
  obtain ⟨-, n2⟩ := hu.1.le_localNonlocalNorm hs.1 hR hRΩ
  have hN := localNonlocalNorm_nonneg s u x R
  set N := localNonlocalNorm s u x R
  set X := F * R ^ γ
  have hX : 0 ≤ X := by positivity
  set Y := N + X
  have hY : 0 ≤ Y := by positivity
  have hR4 : 0 < R / 4 := by positivity
  have hsub4 : ∀ z ∈ ball x (R / 4), ball z (R / 4) ⊆ ball x (R / 2) := fun z hz ↦
    ball_subset_ball' (by linarith [mem_ball.1 hz])
  have hosc : ∀ z ∈ ball x (R / 4), ∀ r, 0 < r → r ≤ R / 4 →
      ∃ a : ℝ, ∀ᵐ y ∂volume.restrict (ball z r), |u y - a| ≤ c * Y / (R / 4) ^ β * r ^ β := by
    intro z hz r hr hrR
    have h1 : TailOscLe s u z (R / 4) ((C₁ + C₂ * (C₁ + 1)) * Y) := by
      refine ⟨0, ?_, ?_⟩
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub4 z hz) hbdu] with y hy
        rw [sub_zero]
        refine hy.trans ?_
        have : 0 ≤ C₂ * (C₁ + 1) * Y := by positivity
        linarith
      · simp only [sub_zero]
        have h2 := hrec u x z (R / 2) (C₁ * Y) N (by positivity)
          (by rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num]) (by positivity) hN hbdu n2
        rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h2
        refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
        have h3 : 0 ≤ C₁ * Y := by positivity
        have h4 : C₂ * (C₁ * Y + N) ≤ C₂ * (C₁ * Y + Y) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₂.le
          simp only [Y]
          linarith
        linarith
    have happ : ∀ ρ, 0 < ρ → ρ ≤ R / 4 →
        ∃ v ∈ fdgClass (d := d) s (caccioppoliConstSmall d s lam Lam κ) z ρ,
          ∀ᵐ y, |u y - v y| ≤ C₀ * Y * (ρ / (R / 4)) ^ γ := fun ρ hρ hρR ↦ by
      have hzR : closedBall z ρ ⊆ ball x R := fun y hy ↦ by
        rw [mem_ball]
        linarith [dist_triangle y z x, mem_ball.1 hz, mem_closedBall.1 hy]
      have hzR' := ball_subset_closedBall.trans hzR
      have hle : volume.restrict (ball z ρ) ≤ volume.restrict (ball x R) :=
        Measure.restrict_mono hzR' le_rfl
      obtain ⟨v, hv, huv⟩ := H Lam A K hK Ω f u hu z ρ hρ (by
          refine le_trans ?_ (hA.trans (min_le_right _ _))
          have := hs.1
          gcongr
          linarith) (hzR.trans (ball_subset_closedBall.trans hRΩ)) F hF (hf.mono_measure hle)
        ((eLpNorm_mono_measure f hle).trans hfF)
      refine ⟨v, hv, huv.mono fun y hy ↦ hy.trans ?_⟩
      have h5 : ρ ^ γ = (R / 4) ^ γ * (ρ / (R / 4)) ^ γ := by
        rw [← Real.mul_rpow hR4.le (by positivity)]
        congr 1
        field_simp
      have h6 : (R / 4) ^ γ ≤ R ^ γ := Real.rpow_le_rpow hR4.le (by linarith) hγ.le
      calc C₀ * F * ρ ^ γ = C₀ * (F * (R / 4) ^ γ) * (ρ / (R / 4)) ^ γ := by rw [h5]; ring
        _ ≤ C₀ * (F * R ^ γ) * (ρ / (R / 4)) ^ γ := by gcongr
        _ ≤ C₀ * Y * (ρ / (R / 4)) ^ γ := by
          gcongr
          simp only [Y]
          linarith
    obtain ⟨a, ha⟩ := hdec u z (R / 4) _ (C₀ * Y) hR4 (by positivity) (by positivity) h1 happ r hr
      hrR
    refine ⟨a, ha.mono fun y hy ↦ hy.trans (le_of_eq ?_)⟩
    rw [Real.div_rpow hr.le hR4.le]
    simp only [c]
    ring
  obtain ⟨v, huv, hv⟩ := exists_holderOnWith_of_oscillation_decay (μ := volume)
    (U := ball x (R / 4)) isOpen_ball (u := u) (M := C₁ * Y) (K := c * Y / (R / 4) ^ β)
    (by positivity) (by positivity) hβ hR4
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hbdu) hosc
  refine ⟨v, huv, fun y hy y' hy' ↦ (hv y hy y' hy').trans (le_of_eq ?_)⟩
  rw [Real.div_rpow dist_nonneg hR.le, Real.div_rpow hR.le (by norm_num)]
  field_simp

end EllipticRegularity
