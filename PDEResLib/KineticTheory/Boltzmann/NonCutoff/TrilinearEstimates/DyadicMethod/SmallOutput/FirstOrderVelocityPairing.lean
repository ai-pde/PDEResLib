import PDEResLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialLp
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungInequality
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.ScaledMomentumTransfer

/-!
# Singular first-order velocity pairing

This is the velocity bound applied after the azimuthal cancellation in
He, Lemma 2.2. The squared singularity is a Riesz potential of order one.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The `L²` norm of a nonnegative function as an integral. -/
private theorem eLpNorm_two_eq_lintegral_ennreal {μ : Measure (Vel 3)}
    {f : Vel 3 → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, f x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two]

/-- The singular first-order term pairs the weighted kinetic profile and
the partner input in (L²), with the differentiated test function in (L⁶). -/
theorem lintegral_lintegral_firstOrder_velocity_pairing_le
    {A G H J : Vel 3 → ℝ≥0∞} (hA : Measurable A) (hG : Measurable G)
    (hH : Measurable H) (hJ : Measurable J) :
    ∫⁻ v : Vel 3, ∫⁻ vs : Vel 3,
      A (v - vs) * ‖v - vs‖ₑ ^ (-1 : ℝ) * G vs * H v * J v ≤
      (rieszPotentialConst (volume : Measure (Vel 3)) 1 2) ^ (1 / 2 : ℝ) *
        eLpNorm A 2 volume * eLpNorm G 2 volume * eLpNorm H 2 volume *
        eLpNorm J 6 volume := by
  let V := Vel 3
  let μ : Measure V := volume
  let ν := μ.prod μ
  let w (x : V × V) := G x.2 * H x.1
  let a (x : V × V) := A (x.1 - x.2)
  let j (x : V × V) := ‖x.1 - x.2‖ₑ ^ (-1 : ℝ) * J x.1
  have hw : Measurable w := (hG.comp measurable_snd).mul (hH.comp measurable_fst)
  have ha : Measurable a := hA.comp (measurable_fst.sub measurable_snd)
  have hj : Measurable j :=
    ((measurable_fst.sub measurable_snd).eNorm.pow_const _).mul (hJ.comp measurable_fst)
  have hcs := Inequalities.lintegral_mul_mul_le (μ := ν)
    hw.aemeasurable ha.aemeasurable hj.aemeasurable
  have hleft : (∫⁻ x, w x * a x ^ (2 : ℝ) ∂ν) ≤
      (∫⁻ z, A z ^ (2 : ℝ) ∂μ) * (eLpNorm G 2 μ * eLpNorm H 2 μ) := by
    rw [lintegral_prod (fun x ↦ w x * a x ^ (2 : ℝ)) (hw.mul (ha.pow_const _)).aemeasurable]
    let U (v : V) := ∫⁻ z, A z ^ (2 : ℝ) * G (v - z) ∂μ
    have hU : Measurable U :=
      (((hA.pow_const _).comp measurable_snd).mul
        (hG.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
    have he (v : V) :
        (∫⁻ vs, w (v, vs) * a (v, vs) ^ (2 : ℝ) ∂μ) = U v * H v := by
      have hi := lintegral_sub_left_eq_self (μ := μ)
        (fun z ↦ A z ^ (2 : ℝ) * G (v - z)) v
      simp only [sub_sub_cancel] at hi
      have hm : Measurable (fun vs ↦ A (v - vs) ^ (2 : ℝ) * G vs) :=
        ((hA.comp (measurable_const.sub measurable_id)).pow_const _).mul hG
      calc
        _ = ∫⁻ vs, (A (v - vs) ^ (2 : ℝ) * G vs) * H v ∂μ := by
          congr 1
          funext vs
          dsimp [w, a]
          ac_rfl
        _ = _ := by rw [lintegral_mul_const _ hm, hi]
    simp_rw [he]
    have hY := YoungConvolution.lintegral_rpow_lintegral_mul_le μ
      (hA.pow_const (2 : ℝ)).aemeasurable hG.aemeasurable
      (p := 2) (r := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change (∫⁻ x, U x ^ (2 : ℝ) ∂μ) ≤ _ at hY
    simp only [div_one, ENNReal.rpow_one, div_self (by norm_num : (2 : ℝ) ≠ 0)] at hY
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hU.aemeasurable hH.aemeasurable).trans ?_
    simp only [eLpNorm_two_eq_lintegral_ennreal hG.aestronglyMeasurable,
      eLpNorm_two_eq_lintegral_ennreal hH.aestronglyMeasurable,
      ← ENNReal.rpow_two]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hY (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (le_refl ((∫⁻ v, H v ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)))).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
    ac_rfl
  have hdim : Module.finrank ℝ V = 3 := by simp [V, Vel]
  have hright : (∫⁻ x, w x * j x ^ (2 : ℝ) ∂ν) ≤
      rieszPotentialConst μ 1 2 * eLpNorm G 2 μ * eLpNorm H 2 μ *
        eLpNorm J 6 μ ^ (2 : ℝ) := by
    rw [lintegral_prod (fun x ↦ w x * j x ^ (2 : ℝ)) (hw.mul (hj.pow_const _)).aemeasurable]
    have he (v vs : V) : w (v, vs) * j (v, vs) ^ (2 : ℝ) =
        (H v * J v ^ (2 : ℝ)) * ‖v - vs‖ₑ ^ (-2 : ℝ) * G vs := by
      dsimp [w, j]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
      ac_rfl
    simp_rw [he]
    have hh := lintegral_lintegral_mul_rpow_mul_le (μ := μ) (α := 1) (p := 2)
      (r := 6 / 5) (by norm_num) (by rw [hdim]; norm_num)
      (by norm_num) (by norm_num) (by rw [hdim]; norm_num)
      hG.aemeasurable (hH.mul (hJ.pow_const (2 : ℝ))).aemeasurable
    rw [hdim] at hh
    norm_num at hh ⊢
    refine hh.trans ?_
    have hc : Real.HolderConjugate (5 / 3) (5 / 2) := by
      rw [Real.holderConjugate_iff]
      norm_num
    have hp := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
      (f := fun v ↦ H v ^ (6 / 5 : ℝ)) (g := fun v ↦ J v ^ (12 / 5 : ℝ))
      (hH.pow_const (6 / 5 : ℝ)).aemeasurable (hJ.pow_const (12 / 5 : ℝ)).aemeasurable
    simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at hp
    norm_num at hp
    have hp' : (∫⁻ v, (H v * J v ^ (2 : ℝ)) ^ (6 / 5 : ℝ) ∂μ) ^
        (5 / 6 : ℝ) ≤ eLpNorm H 2 μ * eLpNorm J 6 μ ^ (2 : ℝ) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6 / 5),
        ← ENNReal.rpow_mul]
      simp only [eLpNorm_two_eq_lintegral_ennreal hH.aestronglyMeasurable, ← ENNReal.rpow_two,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (6 : ℝ≥0∞) ≠ 0)
          (by simp : (6 : ℝ≥0∞) ≠ ⊤) hJ.aestronglyMeasurable,
        ENNReal.toReal_ofNat, eNorm_eq_self, ← ENNReal.rpow_mul]
      norm_num
      refine (ENNReal.rpow_le_rpow hp (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num
      rfl
    have hg : (∫⁻ v, G v ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm G 2 μ :=
      (eLpNorm_two_eq_lintegral_ennreal hG.aestronglyMeasurable).symm
    rw [hg, mul_assoc (rieszPotentialConst μ 1 2 * eLpNorm G 2 μ)]
    exact mul_le_mul' (le_refl (rieszPotentialConst μ 1 2 * eLpNorm G 2 μ))
      (by simpa only [ENNReal.rpow_two] using hp')
  have hsplit : (∫⁻ x, w x * (a x * j x) ∂ν) =
      ∫⁻ v, ∫⁻ vs, A (v - vs) * ‖v - vs‖ₑ ^ (-1 : ℝ) * G vs * H v * J v := by
    rw [lintegral_prod (fun x ↦ w x * (a x * j x)) (hw.mul (ha.mul hj)).aemeasurable]
    congr 1
    funext v
    congr 1
    funext vs
    dsimp [w, a, j]
    ac_rfl
  rw [← hsplit]
  refine hcs.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hleft (by norm_num))
    (ENNReal.rpow_le_rpow hright (by norm_num))).trans_eq ?_)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    eLpNorm_two_eq_lintegral_ennreal hA.aestronglyMeasurable,
    eLpNorm_two_eq_lintegral_ennreal hG.aestronglyMeasurable,
    eLpNorm_two_eq_lintegral_ennreal hH.aestronglyMeasurable, ← ENNReal.rpow_mul]
  norm_num
  have hquarter (x : ℝ≥0∞) : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / 4) (1 / 4) (by norm_num) (by norm_num)]
    norm_num
  rw [← hquarter (∫⁻ v, G v ^ (2 : ℕ)), ← hquarter (∫⁻ v, H v ^ (2 : ℕ))]
  let a₂ := (∫⁻ z, A z ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)
  let g₂ := (∫⁻ z, G z ^ (2 : ℕ) ∂μ) ^ (1 / 4 : ℝ)
  let h₂ := (∫⁻ z, H z ^ (2 : ℕ) ∂μ) ^ (1 / 4 : ℝ)
  let R := rieszPotentialConst μ 1 2 ^ (1 / 2 : ℝ)
  let J₆ := eLpNorm J 6 μ
  change a₂ * (g₂ * h₂) * (R * g₂ * h₂ * J₆) = R * a₂ * (g₂ * g₂) * (h₂ * h₂) * J₆
  ac_rfl

/-- The angularly integrated first-order coefficient has the same
velocity bound, uniformly in its displacement scale. -/
theorem HasAngularTailBound.lintegral_lintegral_scaledMomentumTransfer_mul_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hs : s < 1) {ψ : ℝ → ℝ} {M R r : ℝ} (hψ : ∀ x, |ψ x| ≤ M)
    (hsupp : ∀ x, R < x → ψ x = 0) (hR : 0 < R) (hr : 0 < r)
    {A G H J : Vel 3 → ℝ≥0∞} (hA : Measurable A) (hG : Measurable G)
    (hH : Measurable H) (hJ : Measurable J) :
    ∫⁻ v : Vel 3, ∫⁻ vs : Vel 3,
      A (v - vs) * ‖scaledMomentumTransfer K s ψ r (v - vs)‖ₑ * G vs * H v * J v ≤
      ENNReal.ofReal (M * C * angularMomentConst 3 s * R ^ (2 - 2 * s)) *
        ((rieszPotentialConst (volume : Measure (Vel 3)) 1 2) ^ (1 / 2 : ℝ) *
          eLpNorm A 2 volume * eLpNorm G 2 volume * eLpNorm H 2 volume *
          eLpNorm J 6 volume) := by
  let D := ENNReal.ofReal (M * C * angularMomentConst 3 s * R ^ (2 - 2 * s))
  have hD : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ 0)
  have hC := angularMomentConst_nonneg (d := 3) hs
  let F (v vs : Vel 3) := A (v - vs) * ‖v - vs‖ₑ ^ (-1 : ℝ) * G vs * H v * J v
  have hpoint (z : Vel 3) : ‖scaledMomentumTransfer K s ψ r z‖ₑ ≤ D * ‖z‖ₑ ^ (-1 : ℝ) := by
    by_cases hz : z = 0
    · simp [hz, scaledMomentumTransfer]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hh := norm_scaledMomentumTransfer_le h (by decide) hs hψ hsupp hR hr z
    rw [← ofReal_norm, ← ofReal_norm z, ENNReal.ofReal_rpow_of_pos hpos,
      Real.rpow_neg_one, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hh
  calc
    _ ≤ ∫⁻ v, ∫⁻ vs, D * F v vs := by
      refine lintegral_mono fun v ↦ lintegral_mono fun vs ↦ ?_
      dsimp only [F]
      calc
        _ ≤ A (v - vs) * (D * ‖v - vs‖ₑ ^ (-1 : ℝ)) * G vs * H v * J v := by
          gcongr
          exact hpoint _
        _ = _ := by ac_rfl
    _ = D * ∫⁻ v, ∫⁻ vs, F v vs := by
      simp_rw [lintegral_const_mul' D _ hD]
    _ ≤ _ := mul_le_mul' (le_refl D)
      (lintegral_lintegral_firstOrder_velocity_pairing_le hA hG hH hJ)

/-- With a bounded kinetic coefficient, splitting the inverse-speed
kernel at a radius pairs the partner input in (L^1). The near part
uses the bounded derivative and the far part uses its (L^2) norm. -/
theorem lintegral_lintegral_firstOrder_velocity_pairing_le_one
    {A G H J : Vel 3 → ℝ≥0∞} (hG : Measurable G)
    (hH : Measurable H) (hJ : Measurable J)
    {M : ℝ≥0∞} (hA : ∀ z, A z ≤ M) {r : ℝ} (hr : 0 < r) :
    ∫⁻ v : Vel 3, ∫⁻ vs : Vel 3,
      A (v - vs) * ‖v - vs‖ₑ ^ (-1 : ℝ) * G vs * H v * J v ≤
      M * eLpNorm G 1 volume * eLpNorm H 2 volume *
        ((ENNReal.ofReal (3 * r) * volume (ball (0 : Vel 3) 1)) ^ (1 / 2 : ℝ) *
          eLpNorm J ∞ volume + ENNReal.ofReal r⁻¹ * eLpNorm J 2 volume) := by
  let μ : Measure (Vel 3) := volume
  let k (z : Vel 3) := ‖z‖ₑ ^ (-1 : ℝ)
  let near := (ball (0 : Vel 3) r).indicator k
  let far := (ball (0 : Vel 3) r)ᶜ.indicator k
  let Q := (ENNReal.ofReal (3 * r) * μ (ball 0 1)) ^ (1 / 2 : ℝ)
  let R := ENNReal.ofReal r⁻¹
  have hk : Measurable k := measurable_eNorm.pow_const _
  have hn : Measurable near := hk.indicator measurableSet_ball
  have hfar : ∀ z : Vel 3, far z ≤ R := by
    intro z
    by_cases hz : z ∈ ball (0 : Vel 3) r
    · simp [far, Set.indicator_of_notMem (show z ∉ (ball (0 : Vel 3) r)ᶜ from fun h ↦ h hz)]
    · have hn : r ≤ ‖z‖ := le_of_not_gt fun h ↦ hz (mem_ball_zero_iff.mpr h)
      dsimp only [far]
      rw [Set.indicator_of_mem (show z ∈ (ball (0 : Vel 3) r)ᶜ from hz)]
      change ‖z‖ₑ ^ (-1 : ℝ) ≤ ENNReal.ofReal r⁻¹
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hr.trans_le hn), Real.rpow_neg_one]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hr hn)
  have hnear (vs : Vel 3) : (∫⁻ v, near (v - vs) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Q := by
    rw [lintegral_sub_right_eq_self (fun z ↦ near z ^ (2 : ℝ)) vs]
    have he : (fun z ↦ near z ^ (2 : ℝ)) =
        (ball (0 : Vel 3) r).indicator fun z ↦ ‖z‖ₑ ^ (-2 : ℝ) := by
      funext z
      by_cases hz : z ∈ ball (0 : Vel 3) r
      · simp only [near, Set.indicator_of_mem hz, k, ← ENNReal.rpow_mul]
        norm_num
      · simp [near, Set.indicator_of_notMem hz]
    rw [he, lintegral_indicator measurableSet_ball]
    have heq := lintegral_ball_norm_rpow μ (b := -2)
      (by norm_num [finrank_euclideanSpace_fin]) hr
    rw [finrank_euclideanSpace_fin] at heq
    dsimp only [Q]
    rw [heq]
    norm_num
  have hsplit (v vs : Vel 3) : k (v - vs) ≤ near (v - vs) + R := by
    have he : near (v - vs) + far (v - vs) = k (v - vs) := by
      by_cases hz : v - vs ∈ ball (0 : Vel 3) r <;> simp [near, far, hz]
    exact he ▸ add_le_add_right (hfar _) _
  have hpoint (vs : Vel 3) : (∫⁻ v, k (v - vs) * (H v * J v) ∂μ) ≤
      eLpNorm H 2 μ * (Q * eLpNorm J ∞ μ + R * eLpNorm J 2 μ) := by
    have hv : Measurable (fun v ↦ near (v - vs)) := hn.comp (measurable_id.sub_const vs)
    have hJtop : ∀ᵐ v ∂μ, J v ≤ eLpNorm J ∞ μ := by
      simpa only [eLpNorm_exponent_top hJ.aestronglyMeasurable, eNorm_eq_self] using
        (ae_le_eLpNormEssSup (f := J) (μ := μ))
    let Cj := eLpNorm J ∞ μ
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hv.aemeasurable hH.aemeasurable
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hH.aemeasurable hJ.aemeasurable
    simp only [eLpNorm_two_eq_lintegral_ennreal hH.aestronglyMeasurable,
      eLpNorm_two_eq_lintegral_ennreal hJ.aestronglyMeasurable,
      ← ENNReal.rpow_two] at *
    rw [hnear vs] at h1
    calc
      _ ≤ ∫⁻ v, (near (v - vs) * H v) * Cj + R * (H v * J v) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hJtop] with v hv'
        calc
          _ ≤ (near (v - vs) + R) * (H v * J v) := mul_le_mul_left (hsplit v vs) _
          _ ≤ _ := by
            rw [add_mul, ← mul_assoc (near _) (H v)]
            exact add_le_add (mul_le_mul_right hv' _) le_rfl
      _ ≤ _ := by
        have hLH : Measurable (fun v : Vel 3 ↦ near (v - vs) * H v) := hv.mul hH
        have hL : Measurable (fun v : Vel 3 ↦ near (v - vs) * H v * Cj) :=
          hLH.mul measurable_const
        have hHJ : Measurable (fun v : Vel 3 ↦ H v * J v) := hH.mul hJ
        rw [lintegral_add_left hL, lintegral_mul_const _ hLH, lintegral_const_mul _ hHJ]
        refine (add_le_add (mul_le_mul_left h1 _) (mul_le_mul_right h2 _)).trans_eq ?_
        rw [mul_add]
        dsimp only [Cj]
        congr 1 <;> ac_rfl
  have hm : Measurable (fun x : Vel 3 × Vel 3 ↦ k (x.1 - x.2) * (H x.1 * J x.1) * G x.2) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).mul
      ((hH.mul hJ).comp measurable_fst)).mul (hG.comp measurable_snd)
  calc
    _ ≤ ∫⁻ v, ∫⁻ vs, M * (k (v - vs) * (H v * J v) * G vs) ∂μ ∂μ := by
      refine lintegral_mono fun v ↦ lintegral_mono fun vs ↦ ?_
      exact (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (hA _) _) _) _) _
        ).trans_eq (by ac_rfl)
    _ ≤ _ := by
      rw [lintegral_lintegral_swap (measurable_const.mul hm).aemeasurable]
      have hcut (vs : Vel 3) :
          (∫⁻ v, M * (k (v - vs) * (H v * J v) * G vs) ∂μ) =
            M * (∫⁻ v, k (v - vs) * (H v * J v) ∂μ) * G vs := by
        have hv : Measurable (fun v : Vel 3 ↦ k (v - vs) * (H v * J v)) :=
          (hk.comp (measurable_id.sub_const vs)).mul (hH.mul hJ)
        have hv' : Measurable (fun v : Vel 3 ↦ k (v - vs) * (H v * J v) * G vs) :=
          hv.mul measurable_const
        rw [lintegral_const_mul _ hv', lintegral_mul_const _ hv, mul_assoc]
      simp_rw [hcut]
      refine (lintegral_mono
        fun vs ↦ mul_le_mul_left (mul_le_mul_right (hpoint vs) _) _).trans_eq ?_
      rw [lintegral_const_mul _ hG, eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable]
      simp only [eNorm_eq_self]
      dsimp only [Q, R]
      ac_rfl

end KineticTheory.Boltzmann.NonCutoff
