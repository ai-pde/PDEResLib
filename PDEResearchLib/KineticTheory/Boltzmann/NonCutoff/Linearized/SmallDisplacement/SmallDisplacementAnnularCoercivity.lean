import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacementAnnularLoss
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacementTail

/-! # Control of perturbations supported at high velocity by the annular collision form -/

open MeasureTheory Metric Set PDEResLib Filter
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- The annular squared test is controlled by the collision test difference and an outgoing
contribution on the displacement window. -/
private theorem annular_sq_le_difference_add_outgoing (q θ₀ R : ℝ) (hR : 1 ≤ R)
    {g : Vel d → ℝ} (hg : Measurable g) (hs : ∀ v : Vel d, ‖v‖ ≤ 4 * R + 1 → g v = 0) :
    (∫⁻ x : Z, (if ‖x.1.2‖ ≤ 1 then
        ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2) else 0)
      ∂displacementWindowMeasure q θ₀ R (4 * R)) ≤
      2 * (∫⁻ x : Z, ENNReal.ofReal (linearizedDifference g x ^ 2)
        ∂displacementWindowMeasure q θ₀ R (4 * R)) +
      2 * (∫⁻ x : Z, (if ‖x.1.2‖ ≤ 1 then
        ENNReal.ofReal (perturbationTest g (collisionPair x).2 ^ 2) else 0)
      ∂displacementWindowMeasure q θ₀ R (4 * R)) := by
  let W := displacementWindowDensity (d := d) q θ₀ R (4 * R)
  let μ : Measure Z := (volume.prod volume).prod (sphereMeasure d)
  let ν := displacementWindowMeasure (d := d) q θ₀ R (4 * R)
  let test (p : Vel d × Vel d) := perturbationTest g p
  let P (x : Z) := ENNReal.ofReal (linearizedDifference g x ^ 2)
  let A (x : Z) := if ‖x.1.2‖ ≤ 1 then ENNReal.ofReal (test (collisionPair x).1 ^ 2) else 0
  let C (x : Z) := if ‖x.1.2‖ ≤ 1 then ENNReal.ofReal (test (collisionPair x).2 ^ 2) else 0
  have hw : Measurable W := measurable_displacementWindowDensity _ _ _ _
  have ht : Measurable test := by
    have hm : Measurable (fun v : Vel d => Real.sqrt (stdMaxwellian d v)) :=
      continuous_maxwellian.sqrt.measurable
    exact (hm.comp measurable_snd).mul (hg.comp measurable_fst)
  have hc : Measurable (collisionPair (d := d)) := continuous_collisionPair.measurable
  have hA : Measurable A := Measurable.ite
    (measurableSet_le continuous_fst.snd.norm.measurable measurable_const)
    (((ht.comp hc.fst).pow_const 2).ennreal_ofReal) measurable_const
  have hC : Measurable C := Measurable.ite
    (measurableSet_le continuous_fst.snd.norm.measurable measurable_const)
    (((ht.comp hc.snd).pow_const 2).ennreal_ofReal) measurable_const
  have hP : Measurable P :=
    ((((ht.comp hc.snd).add (ht.comp (measurable_swap.comp hc.snd))).sub
      ((ht.comp hc.fst).add (ht.comp (measurable_swap.comp hc.fst)))).pow_const 2).ennreal_ofReal
  change (∫⁻ x, A x ∂ν) ≤ 2 * (∫⁻ x, P x ∂ν) + 2 * (∫⁻ x, C x ∂ν)
  have hsum : (∫⁻ x, 2 * P x + 2 * C x ∂ν) =
      2 * (∫⁻ x, P x ∂ν) + 2 * (∫⁻ x, C x ∂ν) := by
    rw [lintegral_add_left (show Measurable (fun x => 2 * P x) from measurable_const.mul hP)
      (fun x => 2 * C x), lintegral_const_mul 2 hP, lintegral_const_mul 2 hC]
  rw [← hsum]
  have heA : (∫⁻ x, A x ∂ν) = ∫⁻ x, W x * A x ∂μ :=
    lintegral_withDensity_eq_lintegral_mul _ hw hA
  have hePC : (∫⁻ x, 2 * P x + 2 * C x ∂ν) =
      ∫⁻ x, W x * (2 * P x + 2 * C x) ∂μ :=
    lintegral_withDensity_eq_lintegral_mul _ hw
      ((measurable_const.mul hP).add (measurable_const.mul hC))
  rw [heA, hePC]
  apply lintegral_mono
  rintro ⟨⟨v, vs⟩, σ⟩
  dsimp only []
  by_cases hz : ‖postVel v vs σ - v‖ ≤ 4 * R
  · apply mul_le_mul_right
    by_cases hvs : ‖vs‖ ≤ 1
    · have hvs' : ‖postVelStar v vs σ‖ ≤ 4 * R + 1 := by
        have hb := norm_le_insert' (postVelStar v vs σ) vs
        rw [postVelStar_sub_self, norm_neg] at hb
        linarith
      have he : linearizedDifference g ((v, vs), σ) =
          test (collisionPair ((v, vs), σ)).2 - test (collisionPair ((v, vs), σ)).1 := by
        have h_in : g vs = 0 := hs _ (by linarith)
        have h_out : g (postVelStar v vs σ) = 0 := hs _ hvs'
        simp [linearizedDifference, test, perturbationTest, collisionPair, h_in, h_out]
      simp only [A, C, P, hvs, if_true, he]
      let a := test (collisionPair ((v, vs), σ)).1
      let b := test (collisionPair ((v, vs), σ)).2
      change ENNReal.ofReal (a ^ 2) ≤
        2 * ENNReal.ofReal ((b - a) ^ 2) + 2 * ENNReal.ofReal (b ^ 2)
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - 2 * b)])
    · simp [A, hvs]
  · have hW : W ((v, vs), σ) = 0 := by
      unfold W displacementWindowDensity
      exact if_neg fun h => hz h.2.2.2
    rw [hW, zero_mul, zero_mul]

/-- A sufficiently large displacement window controls the full weighted norm of
perturbations vanishing on the ball used to localize the collision partners. -/
theorem exists_annular_collisionDifference_coercive (hd : 2 ≤ d) {p : ℝ}
    (hp : -(d : ℝ) < p) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ T : ℝ, ∃ k : ℝ≥0∞, 0 < k ∧ k ≠ ⊤ ∧
      ∀ {u : Vel d → ℝ}, Measurable u → (∫⁻ v, ENNReal.ofReal (u v ^ 2)) ≠ ⊤ →
        (∀ v, ‖v‖ ≤ T → u v = 0) →
        k * (∫⁻ v, ENNReal.ofReal (u v ^ 2)) ≤
          ∫⁻ x : Z, ENNReal.ofReal (linearizedDifference (removeVelocityWeight p u) x ^ 2)
            ∂displacementWindowMeasure (p + (d - 1 : ℕ)) θ₀ R (4 * R) := by
  obtain ⟨c, hc, hct, hfreq⟩ := exists_displacementWindow_incoming_frequency_ge hd p
  obtain ⟨C, hCt, htail⟩ := exists_displacementWindow_outgoing_sq_gaussian_le hd hp
  let M := 2 * C * ENNReal.ofReal ((4 : ℝ) ^ (d - 1))
  have hM : M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hCt) ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun R : ℝ => M.toReal * Real.exp (-(1 / 4 * (R - 1) ^ 2)))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun R : ℝ => R - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id
    have hsq := (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp hsub
    have hscale := Filter.Tendsto.const_mul_atTop (by norm_num : 0 < (1 / 4 : ℝ)) hsq
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hscale)).const_mul M.toReal
  have hc' : 0 < c / 2 := ENNReal.div_pos hc.ne' (by norm_num)
  have hct' : c / 2 ≠ ⊤ := ENNReal.div_ne_top hct (by norm_num)
  have hx := (hlim.eventually_lt_const (ENNReal.toReal_pos hc'.ne' hct')).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨R, hRsmall, hR⟩ := hx.exists
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have heps : M * ENNReal.ofReal (Real.exp (-(1 / 4 * (R - 1) ^ 2))) ≤ c / 2 := by
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_toReal hct']
    exact ENNReal.ofReal_le_ofReal hRsmall.le
  let T := max (max 2 (1 + 6 * R / min θ₀ 1)) (4 * R + 1)
  let S := ENNReal.ofReal (R ^ (d - 1))
  let L := (c / 2) * S
  have hSt : S ≠ ⊤ := ENNReal.ofReal_ne_top
  have hL : L ≠ ⊤ := ENNReal.mul_ne_top hct' hSt
  have hLpos : 0 < L := ENNReal.mul_pos hc'.ne'
    (ENNReal.ofReal_pos.mpr (pow_pos hRpos _)).ne'
  refine ⟨R, hR, T, L / 2, ENNReal.div_pos hLpos.ne' (by norm_num),
    ENNReal.div_ne_top hL (by norm_num), fun {u} hu hu₂ hsu => ?_⟩
  let I := ∫⁻ v, ENNReal.ofReal (u v ^ 2)
  let g := removeVelocityWeight p u
  let q := p + ((d - 1 : ℕ) : ℝ)
  let μ := displacementWindowMeasure (d := d) q θ₀ R (4 * R)
  let A := ∫⁻ x : Z, (if ‖x.1.2‖ ≤ 1 then
      ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2) else 0) ∂μ
  let B := ∫⁻ x : Z, (if ‖x.1.2‖ ≤ 1 then
      ENNReal.ofReal (perturbationTest g (collisionPair x).2 ^ 2) else 0) ∂μ
  let E := ∫⁻ x : Z, ENNReal.ofReal (linearizedDifference g x ^ 2) ∂μ
  have hg : Measurable g := measurable_removeVelocityWeight p hu
  have hlo : c * S * I ≤ A := by
    let U : Set (Vel d) := {vs | ‖vs‖ ≤ 1}
    have hU : MeasurableSet U := measurableSet_le continuous_norm.measurable measurable_const
    change c * S * I ≤ ∫⁻ x : Z, (if x.1.2 ∈ U then
      ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2) else 0) ∂μ
    rw [lintegral_displacementWindow_incoming_sq_partner q θ₀ R _ hg hU]
    unfold I
    rw [← lintegral_const_mul _ ((hu.pow_const 2).ennreal_ofReal)]
    apply lintegral_mono
    intro v
    by_cases hv : max 2 (1 + 6 * R / min θ₀ 1) ≤ ‖v‖
    · have hf := mul_le_mul_left (hfreq hθ₀ hRpos v hv) (ENNReal.ofReal (g v ^ 2))
      rw [mul_assoc, ofReal_sq_removeVelocityWeight] at hf
      exact hf
    · have hzero := hsu v ((le_of_not_ge hv).trans (le_max_left _ _))
      dsimp only
      simp [hzero]
  have hhi : 2 * B ≤ L * I := by
    have hb := mul_le_mul_right (htail θ₀ R (4 * R) hR (by positivity) hu) 2
    refine hb.trans ?_
    have hh := mul_le_mul_left (mul_le_mul_left heps S) I
    refine Eq.trans_le ?_ hh
    dsimp only [M, S, I]
    rw [mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ) ^ (d - 1) * R ^ (d - 1)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ) ^ (d - 1))]
    ac_rfl
  have hsum : A ≤ 2 * E + 2 * B :=
    annular_sq_le_difference_add_outgoing q θ₀ R hR hg
      (fun v hv => by unfold g removeVelocityWeight; rw [hsu v (hv.trans (le_max_right _ _)),
        mul_zero])
  have hcL : L + L = c * S := by
    rw [← add_mul, ← two_mul, mul_comm (2 : ℝ≥0∞), ENNReal.div_mul_cancel
      (by norm_num) (by norm_num)]
  have hh : L * I + L * I ≤ 2 * E + L * I := by
    rw [← add_mul, hcL]
    exact hlo.trans (hsum.trans (add_le_add_right hhi _))
  have habs := ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top hL hu₂) hh
  change L / 2 * I ≤ E
  rw [div_eq_mul_inv, mul_right_comm L, ← div_eq_mul_inv]
  exact (ENNReal.div_le_iff' (y := 2) (by norm_num) (by norm_num)).2 habs

/-- The full annular collision difference is bounded on the conjugated velocity space.
All four squares have the same integral by pre/post exchange and particle relabeling. -/
theorem exists_annular_collisionDifference_le (hd : 2 ≤ d) {p : ℝ}
    (hp : -(d : ℝ) < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (θ₀ lo hi : ℝ), 0 < hi →
      ∀ {u : Vel d → ℝ}, Measurable u →
      (∫⁻ x : Z, ENNReal.ofReal (linearizedDifference (removeVelocityWeight p u) x ^ 2)
        ∂displacementWindowMeasure (p + (d - 1 : ℕ)) θ₀ lo hi) ≤
        C * ENNReal.ofReal (hi ^ (d - 1)) * ∫⁻ v, ENNReal.ofReal (u v ^ 2) := by
  obtain ⟨C, hC, hfreq⟩ := exists_displacementWindow_tail_frequency_le hd hp
  refine ⟨16 * C, ENNReal.mul_ne_top (by norm_num) hC, fun θ₀ lo hi hhi u hu => ?_⟩
  let g := removeVelocityWeight p u
  let q := p + ((d - 1 : ℕ) : ℝ)
  let μ := displacementWindowMeasure (d := d) q θ₀ lo hi
  let A (x : Z) := ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2)
  let B (x : Z) := ENNReal.ofReal (perturbationTest g (collisionPair x).1.swap ^ 2)
  let G (x : Z) := ENNReal.ofReal (perturbationTest g (collisionPair x).2 ^ 2)
  let H (x : Z) := ENNReal.ofReal (perturbationTest g (collisionPair x).2.swap ^ 2)
  have hg : Measurable g := measurable_removeVelocityWeight p hu
  have htest : Measurable (fun y : Vel d × Vel d =>
      ENNReal.ofReal (perturbationTest g y ^ 2)) := by
    have hm : Measurable (fun v : Vel d => Real.sqrt (stdMaxwellian d v)) :=
      continuous_maxwellian.sqrt.measurable
    exact (((hm.comp measurable_snd).mul (hg.comp measurable_fst)).pow_const 2).ennreal_ofReal
  have hm := continuous_collisionPair (d := d) |>.measurable
  have hA : Measurable A := htest.comp hm.fst
  have hB : Measurable B := htest.comp (measurable_swap.comp hm.fst)
  have hG : Measurable G := htest.comp hm.snd
  have hH : Measurable H := htest.comp (measurable_swap.comp hm.snd)
  have hEqB : (∫⁻ x, B x ∂μ) = ∫⁻ x, A x ∂μ := by
    have he (x : Z) : B x = A (exchangeParticleLabels x) := by
      unfold B A
      rw [collisionPair_exchangeParticleLabels]
    simp_rw [he]
    exact (measurePreserving_exchangeParticleLabels_window q θ₀ lo hi).lintegral_comp hA
  have hEqG : (∫⁻ x, G x ∂μ) = ∫⁻ x, A x ∂μ :=
    (lintegral_displacementWindow_swap q θ₀ lo hi (htest.comp measurable_fst)).symm
  have hEqH : (∫⁻ x, H x ∂μ) = ∫⁻ x, B x ∂μ :=
    (lintegral_displacementWindow_swap q θ₀ lo hi
      (htest.comp (measurable_swap.comp measurable_fst))).symm
  have hDiag : (∫⁻ x, A x ∂μ) ≤
      C * ENNReal.ofReal (hi ^ (d - 1)) * ∫⁻ v, ENNReal.ofReal (u v ^ 2) := by
    have he := lintegral_displacementWindow_incoming_sq_partner (d := d)
      q θ₀ lo hi hg (S := univ) MeasurableSet.univ
    simp only [mem_univ, if_true] at he
    change (∫⁻ x : Z, ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2)
      ∂displacementWindowMeasure q θ₀ lo hi) ≤ _
    rw [he, ← lintegral_const_mul _ ((hu.pow_const 2).ennreal_ofReal)]
    apply lintegral_mono
    intro v
    have hf := mul_le_mul_left (hfreq θ₀ lo hi 0 hhi le_rfl v) (ENNReal.ofReal (g v ^ 2))
    simp only [norm_nonneg, if_true, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, neg_zero,
      Real.exp_zero, mul_one] at hf
    rw [mul_assoc, ofReal_sq_removeVelocityWeight] at hf
    exact hf
  have hpoint (x : Z) : ENNReal.ofReal (linearizedDifference g x ^ 2) ≤
      4 * (A x + B x + G x + H x) := by
    let a := perturbationTest g (collisionPair x).1
    let b := perturbationTest g (collisionPair x).1.swap
    let c := perturbationTest g (collisionPair x).2
    let e := perturbationTest g (collisionPair x).2.swap
    change ENNReal.ofReal ((c + e - (a + b)) ^ 2) ≤
      4 * (ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (b ^ 2) +
        ENNReal.ofReal (c ^ 2) + ENNReal.ofReal (e ^ 2))
    rw [← ENNReal.ofReal_add (sq_nonneg a) (sq_nonneg b),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg c),
      ← ENNReal.ofReal_add (by positivity) (sq_nonneg e),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
    exact ENNReal.ofReal_le_ofReal (by
      nlinarith [sq_nonneg (a - b), sq_nonneg (c - e), sq_nonneg (a + b + c + e)])
  refine (lintegral_mono hpoint).trans ?_
  change (∫⁻ x, 4 * (A x + B x + G x + H x) ∂μ) ≤ _
  rw [lintegral_const_mul 4 (show Measurable (fun x => A x + B x + G x + H x) from
      ((hA.add hB).add hG).add hH),
    lintegral_add_left (show Measurable (fun x => A x + B x + G x) from
      (hA.add hB).add hG) H,
    lintegral_add_left (show Measurable (fun x => A x + B x) from hA.add hB) G,
    lintegral_add_left hA B, hEqH, hEqB, hEqG]
  calc
    _ = 16 * (∫⁻ x, A x ∂μ) := by ring
    _ ≤ _ := by
      rw [mul_assoc 16 C, mul_assoc 16 (C * _)]
      exact mul_le_mul_right hDiag _

/-- The annular form controls the high-velocity part of an arbitrary conjugated L²
input, with an error supported in the complementary ball. -/
theorem exists_annular_collisionDifference_tail_control (hd : 2 ≤ d) {p : ℝ}
    (hp : -(d : ℝ) < p) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ T : ℝ, ∃ c C : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ C ≠ ⊤ ∧
      ∀ {u : Vel d → ℝ}, Measurable u → (∫⁻ v, ENNReal.ofReal (u v ^ 2)) ≠ ⊤ →
      c * (∫⁻ v in {v : Vel d | T < ‖v‖}, ENNReal.ofReal (u v ^ 2)) ≤
        2 * (∫⁻ x : Z, ENNReal.ofReal (linearizedDifference (removeVelocityWeight p u) x ^ 2)
          ∂displacementWindowMeasure (p + (d - 1 : ℕ)) θ₀ R (4 * R)) +
        C * (∫⁻ v in {v : Vel d | ‖v‖ ≤ T}, ENNReal.ofReal (u v ^ 2)) := by
  obtain ⟨R, hR, T, c, hc, hct, hcoerc⟩ := exists_annular_collisionDifference_coercive hd hp hθ₀
  obtain ⟨C, hCt, hupper⟩ := exists_annular_collisionDifference_le hd hp
  let Q := C * ENNReal.ofReal ((4 * R) ^ (d - 1))
  have hRt : 0 < 4 * R := by linarith
  refine ⟨R, hR, T, c, 2 * Q, hc, hct,
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top),
    fun {u} hu hu₂ => ?_⟩
  let L : Set (Vel d) := {v | ‖v‖ ≤ T}
  let l := L.indicator u
  let h := Lᶜ.indicator u
  let μ := displacementWindowMeasure (d := d) (p + (d - 1 : ℕ)) θ₀ R (4 * R)
  have hL : MeasurableSet L := measurableSet_le continuous_norm.measurable measurable_const
  have hl : Measurable l := hu.indicator hL
  have hh : Measurable h := hu.indicator hL.compl
  have hsq (S : Set (Vel d)) (v : Vel d) :
      ENNReal.ofReal ((S.indicator u v) ^ 2) =
        S.indicator (fun v => ENNReal.ofReal (u v ^ 2)) v := by
    by_cases hv : v ∈ S <;> simp [hv]
  have hl₂ : (∫⁻ v, ENNReal.ofReal (l v ^ 2)) = ∫⁻ v in L, ENNReal.ofReal (u v ^ 2) := by
    simp_rw [l, hsq, lintegral_indicator hL]
  have hh₂ : (∫⁻ v, ENNReal.ofReal (h v ^ 2)) = ∫⁻ v in Lᶜ, ENNReal.ofReal (u v ^ 2) := by
    simp_rw [h, hsq, lintegral_indicator hL.compl]
  have hfin : (∫⁻ v, ENNReal.ofReal (h v ^ 2)) ≠ ⊤ := by
    rw [hh₂]
    exact ne_top_of_le_ne_top hu₂ (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hvanish (v : Vel d) (hv : ‖v‖ ≤ T) : h v = 0 :=
    indicator_of_notMem (show v ∉ Lᶜ from fun hn => hn hv) _
  have hCo := hcoerc hh hfin hvanish
  rw [hh₂] at hCo
  have hLcompl : Lᶜ = {v : Vel d | T < ‖v‖} := by ext v; simp [L, not_le]
  rw [hLcompl] at hCo
  refine hCo.trans ?_
  let D (w : Vel d → ℝ) (x : Z) := linearizedDifference (removeVelocityWeight p w) x
  have hD {w : Vel d → ℝ} (hw : Measurable w) :
      Measurable (fun x : Z => ENNReal.ofReal (D w x ^ 2)) := by
    let f := removeVelocityWeight p w
    have hf := measurable_removeVelocityWeight p hw
    have hμ : Measurable (fun v : Vel d => Real.sqrt (stdMaxwellian d v)) :=
      continuous_maxwellian.sqrt.measurable
    have htest : Measurable (perturbationTest f) :=
      (hμ.comp measurable_snd).mul (hf.comp measurable_fst)
    have hm := continuous_collisionPair (d := d) |>.measurable
    exact ((((htest.comp hm.snd).add (htest.comp (measurable_swap.comp hm.snd))).sub
      ((htest.comp hm.fst).add (htest.comp (measurable_swap.comp hm.fst)))).pow_const
        2).ennreal_ofReal
  have he (v : Vel d) : h v = u v - l v := by
    by_cases hv : v ∈ L <;> simp [h, l, hv]
  have hpoint (x : Z) : ENNReal.ofReal (D h x ^ 2) ≤
      2 * ENNReal.ofReal (D u x ^ 2) + 2 * ENNReal.ofReal (D l x ^ 2) := by
    let a := D u x
    let b := D l x
    have hlin : D h x = a - b := by
      simp only [a, b, D, linearizedDifference, perturbationTest, removeVelocityWeight, he]
      ring
    rw [hlin]
    change ENNReal.ofReal ((a - b) ^ 2) ≤
      2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a + b)])
  refine (lintegral_mono (μ := μ) hpoint).trans ?_
  rw [lintegral_add_left (show Measurable (fun x => 2 * ENNReal.ofReal (D u x ^ 2)) from
      measurable_const.mul (hD hu)) (fun x => 2 * ENNReal.ofReal (D l x ^ 2)),
    lintegral_const_mul 2 (hD hu), lintegral_const_mul 2 (hD hl)]
  have hBound := mul_le_mul_right (hupper θ₀ R (4 * R) hRt hl) 2
  rw [hl₂, ← mul_assoc] at hBound
  exact add_le_add_right hBound _

end KineticTheory.Boltzmann
