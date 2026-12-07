import PDEResearchLib.Toolkit.ODE.AbsolutelyContinuous
import PDEResearchLib.Toolkit.FunctionalAnalysis.DualityExistence

/-! # Backward energy estimates for the viscous duality argument in AMSY §7 -/

open MeasureTheory Set Filter
open scoped Interval ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `0 ≤ u` and `0 ≤ v`, then the absolute value of `Real.exp (-u) - Real.exp (-v)` is bounded
above by the absolute value of `u - v`. -/
private theorem abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]
    exact this hv hu (le_of_not_ge huv)
  have h₁ : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have h₂ := Real.add_one_le_exp (-(v - u))
  have h₃ : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h₄ : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonpos (sub_nonpos.mpr huv), h₄]
  nlinarith [Real.exp_pos (-u)]

/-- AMSY (7.6), from the differential inequality for a terminal-zero test.
The time-dependent energy loss is integrable and appears only through its
integral in the constant. -/
theorem backward_viscous_energy_le {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    {E r D P : ℝ → ℝ} (hE : AbsolutelyContinuousOnInterval E 0 T) (hET : E T = 0)
    (hr : IntervalIntegrable r volume 0 T) (hD : IntervalIntegrable D volume 0 T)
    (hP : IntervalIntegrable P volume 0 T)
    (hE₀ : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hr₀ : ∀ t ∈ Icc 0 T, 0 ≤ r t) (hD₀ : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hP₀ : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (hdiff : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      -deriv E t + κ * D t ≤ r t * E t + 2 * P t) :
    ∀ t ∈ Icc 0 T, E t + κ * (∫ τ in t..T, D τ) ≤
      2 * Real.exp (∫ τ in 0..T, r τ) * (∫ τ in t..T, P τ) := by
  let B (s : ℝ) := (∫ τ in 0..T, r τ) - ∫ τ in 0..s, r τ
  let W (s : ℝ) := Real.exp (-B s)
  have hB : AbsolutelyContinuousOnInterval B 0 T :=
    (contDiff_const (𝕜 := ℝ) (c := ∫ τ in (0 : ℝ)..T, r τ) (n := 1)).absolutelyContinuousOnInterval
      0 T |>.sub
      (hr.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hmono (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      B t ≤ B s := by
    have hsI := hr.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs))
    have htI := hr.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht))
    have he := intervalIntegral.integral_add_adjacent_intervals hsI htI
    have hn := intervalIntegral.integral_nonneg (μ := volume) hst fun x hx =>
      hr₀ x ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
    dsimp [B]
    linarith
  have hB₀ (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ B s := by
    have h := hmono s T hs ⟨hT, le_rfl⟩ hs.2
    simpa only [B, sub_self] using h
  have hW : AbsolutelyContinuousOnInterval W 0 T := by
    refine hB.of_dist_le_mul zero_le_one fun x hx y hy => ?_
    rw [uIcc_of_le hT] at hx hy
    rw [Real.dist_eq, Real.dist_eq, one_mul]
    exact abs_exp_neg_sub_le (hB₀ x hx) (hB₀ y hy)
  have hWderiv : ∀ᵐ x, x ∈ uIcc (0 : ℝ) T → HasDerivAt W (W x * r x) x := by
    filter_upwards [hr.ae_hasDerivAt_integral] with x hx hxI
    simpa only [W, B, Pi.neg_apply, Pi.sub_apply, zero_sub, neg_neg] using
      ((hasDerivAt_const x (∫ τ in (0 : ℝ)..T, r τ)).sub (hx hxI 0 left_mem_uIcc)).neg.exp
  intro t ht
  have hsub : uIcc t T ⊆ uIcc 0 T :=
    uIcc_subset_uIcc (Icc_subset_uIcc ht) right_mem_uIcc
  have hWE := (hW.fun_mul hE).mono hsub
  have hD' := hD.mono_set hsub
  have hP' := hP.mono_set hsub
  have hQ := (hD'.const_mul (κ * W 0)).sub (hP'.const_mul 2)
  have hI := intervalIntegral.integral_mono_ae_restrict ht.2 hQ hWE.intervalIntegrable_deriv
    (f := fun x => (κ * W 0) * D x - 2 * P x) ?_
  · rw [hWE.integral_deriv_eq_sub, intervalIntegral.integral_sub
      (hD'.const_mul _) (hP'.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hET, mul_zero, zero_sub] at hI
    have he : W 0 * E t ≤ W t * E t :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by
        linarith [hmono 0 t ⟨le_rfl, hT⟩ ht ht.1])) (hE₀ t ht)
    have hb : W 0 * (E t + κ * ∫ x in t..T, D x) ≤ 2 * ∫ x in t..T, P x := by
      nlinarith only [hI, he]
    rw [show 2 * Real.exp (∫ τ in 0..T, r τ) * (∫ τ in t..T, P τ) =
      (2 * ∫ τ in t..T, P τ) / W 0 by
      rw [div_eq_mul_inv]
      simp only [W, B, intervalIntegral.integral_same, sub_zero, Real.exp_neg, inv_inv]
      ring]
    exact (le_div_iff₀ (Real.exp_pos (-B 0))).2 ((mul_comm _ _).le.trans hb)
  · have hdiff' : ∀ᵐ x ∂volume.restrict (Icc t T),
        -deriv E x + κ * D x ≤ r x * E x + 2 * P x :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc ht.1 le_rfl) le_rfl) hdiff
    filter_upwards [hdiff', ae_restrict_of_ae hWderiv, ae_restrict_of_ae hE.ae_differentiableAt,
      ae_restrict_mem measurableSet_Icc] with x hx hd hEd hxI
    have hxT : x ∈ Icc 0 T := ⟨ht.1.trans hxI.1, hxI.2⟩
    have hxU : x ∈ uIcc (0 : ℝ) T := by rwa [uIcc_of_le hT]
    have hd' := ((hd hxU).mul (hEd hxU).hasDerivAt).deriv
    change deriv (fun i => W i * E i) x = _ at hd'
    rw [hd']
    have hW₀ : W 0 ≤ W x := Real.exp_le_exp.2 (by
      linarith [hmono 0 x ⟨le_rfl, hT⟩ hxT hxT.1])
    have hWx : W x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr (hB₀ x hxT))
    have hmul := mul_le_mul_of_nonneg_left hx (Real.exp_pos (-B x)).le
    change W x * (-deriv E x + κ * D x) ≤ W x * (r x * E x + 2 * P x) at hmul
    nlinarith only [hmul, mul_le_mul_of_nonneg_right hW₀ (mul_nonneg hκ (hD₀ x hxT)),
      mul_le_mul_of_nonneg_right hWx (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (hP₀ x hxT))]

/-- AMSY (7.7) and (7.8), using the energy-space norm of the adjoint image. -/
theorem backward_viscous_energy_L1 {T κ C : ℝ} (hT : 0 ≤ T) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    {u D q : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T))
    (hu₀ : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hD₀ : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hq₀ : ∀ t ∈ Icc 0 T, 0 ≤ q t)
    (hq : IntervalIntegrable q volume 0 T)
    (hE : ∀ t ∈ Icc 0 T, u t ^ 2 + κ * (∫ τ in t..T, D τ) ≤
      C * (∫ τ in t..T, u τ * q τ)) :
    (∀ t ∈ Icc 0 T, u t ≤ C * ∫ τ in 0..T, q τ) ∧
      κ * (∫ τ in 0..T, D τ) ≤ (C * ∫ τ in 0..T, q τ) ^ 2 := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hu
  let Q := ∫ τ in 0..T, q τ
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ τ in t..T, u τ * q τ) ≤ u s * Q := by
    have hsub := uIcc_subset_uIcc (Icc_subset_uIcc ht) (right_mem_uIcc (a := 0) (b := T))
    have hq' := hq.mono_set hsub
    have hpu : IntervalIntegrable (fun τ => u τ * q τ) volume t T := by
      simpa only [mul_comm] using hq'.mul_continuousOn (hu.mono (by
        rw [uIcc_of_le hT] at hsub
        exact hsub))
    rw [← intervalIntegral.integral_const_mul]
    have hle := intervalIntegral.integral_mono_on ht.2 hpu (hq'.const_mul (u s)) fun x hx =>
      mul_le_mul_of_nonneg_right (hmax ⟨ht.1.trans hx.1, hx.2⟩)
        (hq₀ x ⟨ht.1.trans hx.1, hx.2⟩)
    have hqt := hq.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
    have hqτ := intervalIntegral.integral_nonneg (μ := volume) ht.1 fun x hx =>
      hq₀ x ⟨hx.1, hx.2.trans ht.2⟩
    rw [intervalIntegral.integral_const_mul] at hle
    rw [intervalIntegral.integral_const_mul]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (hu₀ s hs))
    have he := intervalIntegral.integral_add_adjacent_intervals hqt hq'
    change (∫ x in 0..t, q x) + (∫ x in t..T, q x) = Q at he
    linarith
  have hs' : u s ^ 2 ≤ C * (u s * Q) := by
    have hDs := intervalIntegral.integral_nonneg (μ := volume) hs.2 fun x hx =>
      hD₀ x ⟨hs.1.trans hx.1, hx.2⟩
    linarith [hE s hs, mul_nonneg hκ hDs, mul_le_mul_of_nonneg_left (hbound s hs) hC]
  have hQ := intervalIntegral.integral_nonneg (μ := volume) hT fun x hx => hq₀ x ⟨hx.1, hx.2⟩
  have hus : u s ≤ C * Q := by
    by_contra! hn
    have hpos : 0 < u s := (mul_nonneg hC hQ).trans_lt hn
    nlinarith [mul_lt_mul_of_pos_left hn hpos]
  refine ⟨fun t ht => (hmax ht).trans hus, ?_⟩
  have h₀ := hE 0 ⟨le_rfl, hT⟩
  have h₁ := mul_le_mul_of_nonneg_left (hbound 0 ⟨le_rfl, hT⟩) hC
  have h₂ := mul_le_mul_of_nonneg_right hus (mul_nonneg hC hQ)
  nlinarith only [h₀, h₁, h₂, sq_nonneg (u 0)]

/-- AMSY (7.9) with the Young inequality constant for retaining half of
the viscous dissipation on the left. -/
theorem backward_viscous_energy_L2 {T κ C : ℝ} (hκ : 0 < κ)
    {E D q : ℝ → ℝ} (hD₀ : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hD : IntervalIntegrable D volume 0 T)
    (hq : IntervalIntegrable (fun τ => q τ ^ 2) volume 0 T)
    (hp : IntervalIntegrable (fun τ => √(D τ) * q τ) volume 0 T)
    (hE : ∀ t ∈ Icc 0 T, E t + κ * (∫ τ in t..T, D τ) ≤
      C * (∫ τ in t..T, √(D τ) * q τ)) :
    ∀ t ∈ Icc 0 T, E t + κ / 2 * (∫ τ in t..T, D τ) ≤
      C ^ 2 / (2 * κ) * (∫ τ in t..T, q τ ^ 2) := by
  intro t ht
  have hs := uIcc_subset_uIcc (Icc_subset_uIcc ht) (right_mem_uIcc (a := 0) (b := T))
  have hD' := hD.mono_set hs
  have hq' := hq.mono_set hs
  have hp' := hp.mono_set hs
  have h := intervalIntegral.integral_mono_on ht.2 (hp'.const_mul C)
    ((hD'.const_mul (κ / 2)).add (hq'.const_mul (C ^ 2 / (2 * κ)))) fun x hx => ?_
  · rw [intervalIntegral.integral_add (hD'.const_mul _) (hq'.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    linarith only [h, hE t ht]
  · have hxD := Real.sq_sqrt (hD₀ x ⟨ht.1.trans hx.1, hx.2⟩)
    change C * (√(D x) * q x) ≤ κ / 2 * D x + C ^ 2 / (2 * κ) * q x ^ 2
    apply le_of_mul_le_mul_left _ (show 0 < 2 * κ by positivity)
    field_simp
    nlinarith only [sq_nonneg (κ * √(D x) - C * q x),
      congrArg (fun a : ℝ => κ ^ 2 * a) hxD]

end KineticTheory.Boltzmann.AMSY
