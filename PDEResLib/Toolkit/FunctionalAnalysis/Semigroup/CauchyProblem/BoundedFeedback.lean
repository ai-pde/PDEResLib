import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Inhomogeneous

/-!
# Volterra equations with bounded feedback and weighted Duhamel bounds

For a `C₀`-semigroup `S` on a complex Banach space `X`:

* `C0Semigroup.exists_feedbackVolterra`, `C0Semigroup.eqOn_feedbackVolterra`: for `S`
  contractive, `B` bounded and `F` integrable on `[0, T]`, the Volterra equation
  `u t = ∫₀ᵗ S (t − r) (F r − B (u r)) dr` has a unique continuous solution;
* `C0Semigroup.feedbackVolterra_fixed_of_commutes`: a real-linear symmetry commuting with `S` and
  `B` and fixing `F` fixes the solution;
* `C0Semigroup.exp_mul_norm_projected_duhamel_le`: if `‖P S(r)‖ ≤ 2 e^{−κ r}`, the Duhamel term of a
  source with `e^{λ r} ‖f r‖ ≤ B`, `λ < κ`, satisfies
  `e^{λ t} ‖P ∫₀ᵗ S(t − r) A f(r) dr‖ ≤ 2 ‖A‖ B⁺ / (κ − λ)`, uniformly in `t`;
* `C0Semigroup.norm_mild_le_of_decay`: the case `P = 1`, `λ = 0` for `S.mild`.
-/

open MeasureTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace C0Semigroup

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### Volterra equations with bounded feedback -/

/-- **Volterra equation with bounded feedback**: for a contraction semigroup `S`, a bounded
operator `B` and an integrable source `F` on `[0, T]`, the equation
`u t = ∫₀ᵗ S (t − r) (F r − B (u r)) dr` has a continuous solution (Picard iteration). -/
theorem exists_feedbackVolterra (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    (B : X →L[ℂ] X) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → X} (hF : IntegrableOn F (Icc 0 T)) :
    ∃ u : ℝ → X, ContinuousOn u (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r ↦ S (t - r) (F r - B (u r))) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - B (u r)) := by
  let S₀ (t : ℝ) := (S (max t 0)).restrictScalars ℝ
  have hSc : Continuous fun p : ℝ × X ↦ S₀ p.1 p.2 := by
    refine S.continuousOn_uncurry.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd) ?_
    exact fun p ↦ ⟨le_max_right p.1 0, mem_univ p.2⟩
  have hS₀ (t) : ‖S₀ t‖ ≤ 1 := by
    simpa only [S₀, ContinuousLinearMap.norm_restrictScalars, zero_mul, Real.exp_zero, mul_one]
      using hS (max t 0) (le_max_right t 0)
  let w (t : ℝ) := ∫ r in (0 : ℝ)..t, S₀ (t - r) (F r)
  have hw : ContinuousOn w (Icc 0 T) :=
    Duhamel.TimeDependent.continuousOn_duhamelForcing S₀ hSc hS₀ hF
  have hLip (a b : X) : ‖-B a - -B b‖ ≤ ‖B‖ * ‖a - b‖ := by
    rw [neg_sub_neg, ← _root_.map_sub, norm_sub_rev a b]
    exact B.le_opNorm _
  obtain ⟨u, hu, hInt, hEq⟩ := Duhamel.TimeDependent.exists_mildSolution_td hT S₀ hSc
    (fun _ z ↦ -B z) ((B.continuous.comp continuous_snd).neg)
    (fun _ ↦ hLip) w hw hS₀ (norm_nonneg B)
  refine ⟨u, hu.continuousOn, fun t ht ↦ ?_⟩
  have hForcing := Duhamel.TimeDependent.intervalIntegrable_forcing_integrand S₀ hSc hS₀ hF ht
  have hcongr (r : ℝ) (hr : r ∈ Icc 0 t) :
      S₀ (t - r) (F r) + S₀ (t - r) (-B (u r)) = S (t - r) (F r - B (u r)) := by
    rw [← _root_.map_add]
    change S (max (t - r) 0) (F r + -B (u r)) = _
    rw [max_eq_left (sub_nonneg.mpr hr.2)]
    exact congrArg (S (t - r)) (sub_eq_add_neg _ _).symm
  have hII := hForcing.add (hInt t ht)
  refine ⟨hII.congr ?_, ?_⟩
  · intro r hr
    exact hcongr r (by simpa only [uIcc_of_le ht.1] using uIoc_subset_uIcc hr)
  · rw [hEq t ht, ← intervalIntegral.integral_add hForcing (hInt t ht)]
    exact intervalIntegral.integral_congr fun r hr ↦ hcongr r (by simpa [uIcc_of_le ht.1] using hr)

omit [CompleteSpace X] in
/-- Uniqueness of the continuous solution of the Volterra equation with bounded feedback
`u t = ∫₀ᵗ S (t − r) (F r − B (u r)) dr` (Grönwall). -/
theorem eqOn_feedbackVolterra (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    (B : X →L[ℂ] X) {T : ℝ} {F u v : ℝ → X}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hU : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r ↦ S (t - r) (F r - B (u r))) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - B (u r)))
    (hV : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r ↦ S (t - r) (F r - B (v r))) volume 0 t ∧
        v t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - B (v r))) :
    EqOn u v (Icc 0 T) := by
  let S₀ (t : ℝ) := (S (max t 0)).restrictScalars ℝ
  have hS₀ (t : ℝ) : ‖S₀ t‖ ≤ 1 := by
    simpa only [S₀, ContinuousLinearMap.norm_restrictScalars, zero_mul, Real.exp_zero, mul_one]
      using hS (max t 0) (le_max_right t 0)
  let N (r : ℝ) (z : X) := F r - B z
  have hN (r : ℝ) (a b : X) : ‖N r a - N r b‖ ≤ ‖B‖ * ‖a - b‖ := by
    change ‖(F r - B a) - (F r - B b)‖ ≤ _
    rw [show (F r - B a) - (F r - B b) = -(B a - B b) by abel, norm_neg, ← _root_.map_sub]
    exact B.le_opNorm _
  have he {z : ℝ → X} {t r : ℝ} (h : 0 ≤ t) (hr : r ∈ uIcc 0 t) :
      S (t - r) (F r - B (z r)) = S₀ (t - r) (N r (z r)) := by
    rw [uIcc_of_le h] at hr
    change _ = S (max (t - r) 0) (F r - B (z r))
    rw [max_eq_left (sub_nonneg.mpr hr.2)]
  have hLift {z : ℝ → X}
      (hz : ∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r ↦ S (t - r) (F r - B (z r))) volume 0 t ∧
          z t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - B (z r))) :
      ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r ↦ S₀ (t - r) (N r (z r))) volume 0 t ∧
        z t = 0 + ∫ r in (0 : ℝ)..t, S₀ (t - r) (N r (z r)) := by
    intro t ht
    exact ⟨(hz t ht).1.congr fun _ hr ↦ he ht.1 (uIoc_subset_uIcc hr),
      (hz t ht).2.trans ((intervalIntegral.integral_congr fun _ ↦ he ht.1).trans
        (zero_add _).symm)⟩
  exact Duhamel.TimeDependent.eqOn_of_eq_add_integral (norm_nonneg B) S₀ hS₀ N hN
    (fun _ ↦ 0) hu hv (fun t ht ↦ (hLift hU t ht).1) (fun t ht ↦ (hLift hV t ht).1)
    (fun t ht ↦ (hLift hU t ht).2) (fun t ht ↦ (hLift hV t ht).2)

/-- A continuous real-linear symmetry `J` that commutes with the semigroup and the bounded
feedback fixes the solution of the Volterra equation when it fixes the source. -/
theorem feedbackVolterra_fixed_of_commutes (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    (C : X →L[ℂ] X) (J : X →L[ℝ] X)
    (hS' : ∀ r ≥ 0, ∀ z, J (S r z) = S r (J z))
    (hC : ∀ z, J (C z) = C (J z)) {T : ℝ} {F u : ℝ → X}
    (hu : ContinuousOn u (Icc 0 T))
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), J (F t) = F t)
    (h : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r ↦ S (t - r) (F r - C (u r))) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - C (u r))) :
    ∀ t ∈ Icc 0 T, J (u t) = u t := by
  let v (t : ℝ) := J (u t)
  have hv : ContinuousOn v (Icc 0 T) := J.continuous.comp_continuousOn hu
  have hV (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun r ↦ S (t - r) (F r - C (v r))) volume 0 t ∧
        v t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - C (v r)) := by
    let p (r : ℝ) := S (t - r) (F r - C (u r))
    let q (r : ℝ) := S (t - r) (F r - C (v r))
    have he : (fun r ↦ J (p r)) =ᵐ[volume.restrict (Ioo 0 t)] q := by
      have hr := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hF
      filter_upwards [hr, ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr' hi
      change J (S (t - r) (F r - C (u r))) = S (t - r) (F r - C (J (u r)))
      rw [hS' _ (sub_nonneg.mpr hi.2.le), _root_.map_sub, hC, hr']
    have hI : IntervalIntegrable p volume 0 t := (h t ht).1
    have hJ : IntervalIntegrable (fun r ↦ J (p r)) volume 0 t :=
      ⟨J.integrable_comp hI.1, J.integrable_comp hI.2⟩
    have he' : (fun r ↦ J (p r)) =ᵐ[volume.restrict (uIoc 0 t)] q := by
      simpa only [uIoc_of_le ht.1, restrict_Ioo_eq_restrict_Ioc] using he
    refine ⟨hJ.congr_ae he', ?_⟩
    calc
      J (u t) = J (∫ r in (0 : ℝ)..t, p r) := congrArg J (h t ht).2
      _ = ∫ r in (0 : ℝ)..t, J (p r) := (J.intervalIntegral_comp_comm hI).symm
      _ = _ := intervalIntegral.integral_congr_ae_restrict he'
  exact eqOn_feedbackVolterra S hS C hv hu hV h

/-! ### Weighted bounds of Duhamel terms -/

/-- The integral of a decaying exponential is at most `1 / a`. -/
private theorem integral_decaying_exponential_le {a t : ℝ} (ha : 0 < a) :
    (∫ r in (0 : ℝ)..t, Real.exp (-a * (t - r))) ≤ a⁻¹ := by
  have h (r : ℝ) : HasDerivAt (fun z ↦ Real.exp (-a * (t - z)) / a)
      (Real.exp (-a * (t - r))) r := by
    have h₁ := (((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (-a)).exp.div_const a
    refine h₁.congr_deriv ?_
    change Real.exp (-a * (t - r)) * (-a * (0 - 1)) / a = _
    rw [show -a * (0 - 1) = a by ring, mul_div_cancel_right₀ _ ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ h r)
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).intervalIntegrable 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero, one_div]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le ha.le)

/-- **Weighted bound of a projected Duhamel term**: if `‖P S(r)‖ ≤ 2 e^{−κ r}` and
`e^{λ r} ‖f r‖ ≤ B` with `λ < κ`, then `e^{λ t} ‖P ∫₀ᵗ S(t − r) A f(r) dr‖ ≤ 2 ‖A‖ B⁺ / (κ − λ)`,
uniformly in `t`. -/
theorem exp_mul_norm_projected_duhamel_le
    (S : C0Semigroup ℂ X) (P : X →L[ℂ] X) (A : Y →L[ℂ] X)
    {rate lam t B : ℝ} (ht : 0 ≤ t) (hlam : lam < rate)
    (hS : ∀ r ≥ 0, ‖P.comp (S r)‖ ≤ 2 * Real.exp (-rate * r))
    (f : ℝ → Y)
    (hB : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (lam * r) * ‖f r‖ ≤ B)
    (hi : IntervalIntegrable (fun r ↦ S (t - r) (A (f r))) volume 0 t) :
    Real.exp (lam * t) * ‖P (∫ r in (0 : ℝ)..t, S (t - r) (A (f r)))‖ ≤
      2 * ‖A‖ * max 0 B / (rate - lam) := by
  let H (r : ℝ) := P (S (t - r) (A (f r)))
  let C := 2 * ‖A‖ * max 0 B
  let d := rate - lam
  have hd : 0 < d := sub_pos.mpr hlam
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [← P.intervalIntegral_comp_comm hi, ← Real.norm_of_nonneg (Real.exp_pos _).le,
    ← norm_smul, ← intervalIntegral.integral_smul]
  have hmajor : IntervalIntegrable (fun r ↦ C * Real.exp (-d * (t - r))) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
  refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_ hmajor).trans ?_
  · apply (ae_restrict_iff' measurableSet_Ioc).1
    filter_upwards [hB, ae_restrict_mem measurableSet_Ioc] with r hBr hr
    have h := (P.comp (S (t - r))).le_of_opNorm_le (hS _ (sub_nonneg.mpr hr.2)) (A (f r))
    change ‖H r‖ ≤ _ at h
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    change Real.exp (lam * t) * ‖H r‖ ≤ _
    calc
      _ ≤ Real.exp (lam * t) * (2 * Real.exp (-rate * (t - r)) * (‖A‖ * ‖f r‖)) :=
        mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_left (A.le_opNorm (f r)) (by positivity)))
          (Real.exp_pos _).le
      _ = (2 * ‖A‖ * (Real.exp (lam * r) * ‖f r‖)) * Real.exp (-d * (t - r)) := by
        have hex : Real.exp (lam * t) * Real.exp (-rate * (t - r)) =
            Real.exp (lam * r) * Real.exp (-d * (t - r)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          dsimp [d]
          ring
        calc
          _ = 2 * ‖A‖ * (Real.exp (lam * t) * Real.exp (-rate * (t - r))) * ‖f r‖ := by ring
          _ = _ := by rw [hex]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hBr.trans (le_max_right _ _)) (by positivity))
        (Real.exp_pos _).le
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_decaying_exponential_le hd) hC).trans_eq
      (div_eq_mul_inv C d).symm

/-- A decay bound `‖S t‖ ≤ e^{−κ t}` controls the Duhamel term of a bounded source:
`‖∫₀ᵗ S(t − r) A f(r) dr‖ ≤ 2 ‖A‖ B⁺ / κ`. -/
theorem norm_mild_le_of_decay
    (S : C0Semigroup ℂ X) (A : Y →L[ℂ] X) {rate t B : ℝ} (ht : 0 ≤ t) (hRate : 0 < rate)
    (hS : S.IsBound 1 (-rate)) (f : ℝ → Y)
    (hB : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖f r‖ ≤ B)
    (hi : IntervalIntegrable (fun r ↦ S (t - r) (A (f r))) volume 0 t) :
    ‖S.mild 0 (fun r ↦ A (f r)) t‖ ≤ 2 * ‖A‖ * max 0 B / rate := by
  have hP : ∀ r ≥ 0, ‖(1 : X →L[ℂ] X).comp (S r)‖ ≤ 2 * Real.exp (-rate * r) := by
    intro r hr
    have hh := hS r hr
    have he : (1 : X →L[ℂ] X).comp (S r) = S r := by ext x; simp
    rw [he]
    rw [one_mul] at hh
    exact hh.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  have hB' : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (0 * r) * ‖f r‖ ≤ B := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using hB
  have h := exp_mul_norm_projected_duhamel_le S (1 : X →L[ℂ] X) A ht hRate hP f hB' hi
  simpa only [mild, _root_.map_zero, zero_add, zero_mul, Real.exp_zero, one_mul,
    sub_zero, one_apply_eq_self] using h

end C0Semigroup
