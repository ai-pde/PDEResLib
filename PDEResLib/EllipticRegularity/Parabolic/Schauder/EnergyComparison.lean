import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Data.Splitting
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Class
import PDEResLib.EllipticRegularity.Parabolic.Energy.Boundedness
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Energy estimates and frozen coefficients on backward cylinders

The equation is `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` on a backward cylinder `Q_R(z)`, with square
integrable data. All estimates are in `L²` and scale invariant. The size of the data is
`‖F‖ + R ‖f‖`, in `L²(Q_R(z))`.

## Main results

* `MemL2H1.ae_deriv_eq_zero`: the spatial differential vanishes where the function vanishes.
* `exists_isWeakSolution_energy_le`: a particular solution with an energy bound by the data.
* `exists_eLpNorm_deriv_le`: the **Caccioppoli inequality** with data.
* `IsWeakSolution.change_coeff`: the equation with other coefficients.
* `exists_parabolic_comparison`: the **comparison with frozen coefficients**.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **The spatial differential vanishes on the zero set** of a function in `L²(H¹)`. -/
theorem MemL2H1.ae_deriv_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {T₀ T₁ : ℝ} {Ω : Opens E}
    {u : ℝ × E → ℝ} {Du : ℝ × E → E →L[ℝ] ℝ} (h : MemL2H1 T₀ T₁ Ω u Du) :
    ∀ᵐ z ∂volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E)), u z = 0 → Du z = 0 := by
  have hum := h.memLp.aestronglyMeasurable
  have hDum := h.memLp_deriv.aestronglyMeasurable
  rw [restrict_timeCylinder] at hum hDum ⊢
  have h0 := nullMeasurableSet_eq_fun hum.aemeasurable (g := fun _ ↦ (0 : ℝ)) aemeasurable_const
  have h0' := nullMeasurableSet_eq_fun hDum.norm.aemeasurable (g := fun _ ↦ (0 : ℝ))
    aemeasurable_const
  have h1 := h0.compl.union h0'
  have e : {z | u z = 0}ᶜ ∪ {z | ‖Du z‖ = 0} = {z | u z = 0 → Du z = 0} := by
    ext z
    simp [imp_iff_not_or]
  rw [e] at h1
  exact ae_prod_of_ae_ae h1 (h.hasWeakFDeriv.mono fun t ht ↦ ht.ae_eq_zero_of_eq 0)

/-- The square of an `L²` norm as an integral. -/
private theorem toReal_eLpNorm_sq {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {ν : Measure X} {g : X → G} (hg : MemLp g 2 ν) :
    (eLpNorm g 2 ν).toReal ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂ν := by
  rw [L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hg,
    Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)]

/-- A bound of the integral of the square gives a bound of the `L²` norm. -/
private theorem eLpNorm_le_of_integral_sq_le {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] {ν : Measure X} {g : X → G} (hg : MemLp g 2 ν) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫ x, ‖g x‖ ^ 2 ∂ν ≤ c ^ 2) : eLpNorm g 2 ν ≤ ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ hc)
  rwa [toReal_eLpNorm_sq hg]

/-! ### The particular solution -/

/-- The energy bounds on the whole space with initial value zero. -/
private theorem integral_sq_le_of_hasInitialValue_zero {T₀ T₁ lam Lam B : ℝ}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b F : ℝ × (𝔼 d) → 𝔼 d} {f v : ℝ × (𝔼 d) → ℝ}
    {Dv : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} (hT : T₀ < T₁) (hv : IsWeakSolution T₀ T₁ ⊤ A b f F v Dv)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b)
    (hf : MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF : MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) (hi : HasInitialValue T₀ T₁ ⊤ v 0)
    {κ : ℝ} (hκ : 2 * B ^ 2 / lam * (T₁ - T₀) ≤ κ) :
    ∫ z in Ioo T₀ T₁ ×ˢ univ, v z ^ 2 ≤ 2 * (T₁ - T₀) * Real.exp κ *
      (4 / lam * (∫ z in Ioo T₀ T₁ ×ˢ univ, ‖F z‖ ^ 2) +
        2 * (T₁ - T₀) * Real.exp κ * ∫ z in Ioo T₀ T₁ ×ˢ univ, f z ^ 2) ∧
    lam * ∫ z in Ioo T₀ T₁ ×ˢ univ, ‖Dv z‖ ^ 2 ≤ 2 * (1 + κ * Real.exp κ) *
      (4 / lam * (∫ z in Ioo T₀ T₁ ×ˢ univ, ‖F z‖ ^ 2) +
        2 * (T₁ - T₀) * Real.exp κ * ∫ z in Ioo T₀ T₁ ×ˢ univ, f z ^ 2) := by
  have hlam := hA.lam_pos
  have hT' : 0 < T₁ - T₀ := sub_pos.2 hT
  set Q := (Ioo T₀ T₁ ×ˢ univ : Set (ℝ × 𝔼 d)) with hQ
  have hQm : MeasurableSet Q := measurableSet_Ioo.prod MeasurableSet.univ
  set K := 2 * B ^ 2 / lam * (T₁ - T₀) with hK
  have hK0 : 0 ≤ K := by positivity
  have hκ0 : 0 ≤ κ := hK0.trans hκ
  have hE : Real.exp K ≤ Real.exp κ := Real.exp_le_exp.2 hκ
  set e := Real.exp κ with he
  have he0 : 0 < e := Real.exp_pos κ
  have hi' : HasInitialValue T₀ T₁ ⊤ (-v) 0 := by simpa using hi.neg
  have h1 := hv.isWeakSubsolution.truncation_bounds hT hA hf hF hi le_rfl
  have h2 := hv.neg.isWeakSubsolution.truncation_bounds hT hA hf.neg hF.neg hi' le_rfl
  set S₁ := ∫ z in Q, energySource lam 0 f v F z with hS₁
  set S₂ := ∫ z in Q, energySource lam 0 (-f) (-v) (-F) z with hS₂
  have hS₁0 : 0 ≤ S₁ := integral_nonneg fun z ↦ energySource_nonneg hlam z
  have hS₂0 : 0 ≤ S₂ := integral_nonneg fun z ↦ energySource_nonneg hlam z
  -- the slices
  have hslice : ∀ {w : ℝ × (𝔼 d) → ℝ} {S₀ : ℝ}, 0 ≤ S₀ →
      IntegrableOn (fun z ↦ max (w z - 0) 0 ^ 2) Q →
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∫ x, max (w (t, x) - 0) 0 ^ 2 ≤ S₀ * Real.exp K) →
      ∫ z in Q, max (w z - 0) 0 ^ 2 ≤ (T₁ - T₀) * (S₀ * e) := fun {w S₀} hS₀ hw h ↦ by
    obtain ⟨h3, h4⟩ := setIntegral_prod_univ hw
    rw [h4]
    refine (integral_mono_ae h3 (integrable_const (S₀ * e)) (h.mono fun t ht ↦
      ht.trans (mul_le_mul_of_nonneg_left hE hS₀))).trans_eq ?_
    simp [hT.le]
  have hv2 : IntegrableOn (fun z ↦ v z ^ 2) Q := hv.1.memLp.integrable_sq
  have i1 : IntegrableOn (fun z ↦ max (v z - 0) 0 ^ 2) Q :=
    (hv.1.posPart_sub_of_nonneg le_rfl).memLp.integrable_sq
  have i2 : IntegrableOn (fun z ↦ max ((-v) z - 0) 0 ^ 2) Q :=
    (hv.1.neg.posPart_sub_of_nonneg le_rfl).memLp.integrable_sq
  have j1 : IntegrableOn (fun z ↦ ‖{z | 0 < v z}.indicator Dv z‖ ^ 2) Q :=
    (hv.1.posPart_sub_of_nonneg le_rfl).memLp_deriv.norm.integrable_sq
  have j2 : IntegrableOn (fun z ↦ ‖{z | 0 < (-v) z}.indicator (-Dv) z‖ ^ 2) Q :=
    (hv.1.neg.posPart_sub_of_nonneg le_rfl).memLp_deriv.norm.integrable_sq
  have hsplit : ∀ y : ℝ, y ^ 2 = max (y - 0) 0 ^ 2 + max (-y - 0) 0 ^ 2 := fun y ↦ by
    rcases le_total y 0 with h | h
    · rw [sub_zero, sub_zero, max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      ring
    · rw [sub_zero, sub_zero, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
      ring
  set Y := ∫ z in Q, v z ^ 2 with hY
  have hYS : Y ≤ (T₁ - T₀) * e * (S₁ + S₂) := by
    have h3 : Y = (∫ z in Q, max (v z - 0) 0 ^ 2) + ∫ z in Q, max ((-v) z - 0) 0 ^ 2 := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (.of_forall fun z ↦ hsplit (v z))
    rw [h3]
    refine (add_le_add (hslice hS₁0 i1 h1.1) (hslice hS₂0 i2 h2.1)).trans_eq ?_
    ring
  -- the sources
  set s := 2 * (T₁ - T₀) * e with hs
  have hs0 : 0 < s := by positivity
  set G := 4 / lam * (∫ z in Q, ‖F z‖ ^ 2) + s * ∫ z in Q, f z ^ 2 with hG
  have hF2 : IntegrableOn (fun z ↦ ‖F z‖ ^ 2) Q := hF.norm.integrable_sq
  have hf2 : IntegrableOn (fun z ↦ f z ^ 2) Q := hf.integrable_sq
  have hSS : S₁ + S₂ ≤ G + Y / s := by
    have k1 := integrableOn_energySource (lam := lam) hv.1 le_rfl hf hF
    have k2 := integrableOn_energySource (lam := lam) hv.1.neg le_rfl hf.neg hF.neg
    have h3 : G + Y / s = ∫ z in Q, (4 / lam * ‖F z‖ ^ 2 + s * f z ^ 2 + v z ^ 2 / s) := by
      rw [integral_add (f := fun z ↦ 4 / lam * ‖F z‖ ^ 2 + s * f z ^ 2)
        ((hF2.const_mul _).add (hf2.const_mul _)) (hv2.div_const _),
        integral_add (hF2.const_mul _) (hf2.const_mul _), integral_const_mul, integral_const_mul,
        integral_div]
    rw [h3, ← integral_add k1 k2]
    refine integral_mono (k1.add k2) (((hF2.const_mul _).add (hf2.const_mul _)).add
      (hv2.div_const _)) fun z ↦ ?_
    have h4 : ∀ U : Set (ℝ × 𝔼 d), U.indicator (fun z ↦ ‖F z‖ ^ 2) z ≤ ‖F z‖ ^ 2 := fun U ↦
      indicator_le_self' (fun _ _ ↦ sq_nonneg _) z
    have h5 : max (v z - 0) 0 + max (-v z - 0) 0 = |v z| := by
      rw [sub_zero, sub_zero, max_comm (v z), max_comm (-v z)]
      rcases le_total (v z) 0 with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonneg.2 h), abs_of_nonpos h, zero_add]
      · rw [max_eq_right h, max_eq_left (neg_nonpos.2 h), abs_of_nonneg h, add_zero]
    have h6 : 2 * (|f z| * |v z|) ≤ s * f z ^ 2 + v z ^ 2 / s := by
      have h7 : 0 ≤ (s * |f z| - |v z|) ^ 2 / s := by positivity
      have h8 : (s * |f z| - |v z|) ^ 2 / s =
          s * f z ^ 2 + v z ^ 2 / s - 2 * (|f z| * |v z|) := by
        rw [← sq_abs (f z), ← sq_abs (v z)]
        field_simp
        ring
      linarith
    simp only [energySource, Pi.neg_apply, norm_neg, abs_neg]
    calc 2 / lam * {z | 0 < v z}.indicator (fun z ↦ ‖F z‖ ^ 2) z +
          2 * (|f z| * max (v z - 0) 0) +
          (2 / lam * {z | 0 < -v z}.indicator (fun z ↦ ‖F z‖ ^ 2) z +
            2 * (|f z| * max (-v z - 0) 0)) ≤
          2 / lam * ‖F z‖ ^ 2 + 2 * (|f z| * max (v z - 0) 0) +
            (2 / lam * ‖F z‖ ^ 2 + 2 * (|f z| * max (-v z - 0) 0)) := by
          gcongr
          · exact h4 _
          · exact h4 _
      _ = 4 / lam * ‖F z‖ ^ 2 + 2 * (|f z| * |v z|) := by
          rw [← h5]
          ring
      _ ≤ _ := by linarith
  have hYG : Y ≤ s * G := by
    have h3 : (T₁ - T₀) * e * (Y / s) = Y / 2 := by
      rw [hs]
      field_simp
    have h4 : (T₁ - T₀) * e * (S₁ + S₂) ≤ (T₁ - T₀) * e * (G + Y / s) := by gcongr
    have h5 : s * G = 2 * ((T₁ - T₀) * e * G) := by rw [hs]; ring
    rw [mul_add _ G, h3] at h4
    linarith
  have hSG : S₁ + S₂ ≤ 2 * G := by
    have h3 : Y / s ≤ G := (div_le_iff₀ hs0).2 (by linarith)
    linarith
  refine ⟨hYG, ?_⟩
  -- the gradient
  have h3 : ∫ z in Q, ‖Dv z‖ ^ 2 = (∫ z in Q, ‖{z | 0 < v z}.indicator Dv z‖ ^ 2) +
      ∫ z in Q, ‖{z | 0 < (-v) z}.indicator (-Dv) z‖ ^ 2 := by
    rw [← integral_add j1 j2]
    refine integral_congr_ae ?_
    filter_upwards [hv.1.ae_deriv_eq_zero] with z hz
    rcases lt_trichotomy (v z) 0 with h | h | h
    · rw [indicator_of_notMem (show z ∉ {z | 0 < v z} from h.not_gt),
        indicator_of_mem (show z ∈ {z | 0 < (-v) z} from neg_pos.2 h)]
      simp
    · simp [hz h, indicator]
    · rw [indicator_of_mem (show z ∈ {z | 0 < v z} from h),
        indicator_of_notMem (show z ∉ {z | 0 < (-v) z} from (neg_neg_of_pos h).not_gt)]
      simp
  rw [h3, mul_add]
  have h4 : 1 + K * Real.exp K ≤ 1 + κ * e := by gcongr
  calc _ ≤ S₁ * (1 + K * Real.exp K) + S₂ * (1 + K * Real.exp K) := add_le_add h1.2 h2.2
    _ = (S₁ + S₂) * (1 + K * Real.exp K) := by ring
    _ ≤ 2 * G * (1 + κ * e) := by gcongr
    _ = _ := by ring

/-- **The particular solution with energy bounds**: the equation on `Q_R(z)` with square integrable
data has a weak solution `g` with `‖g‖ ≤ C R T` and `‖Dg‖ ≤ C T` in `L²(Q_R(z))`, where
`T = ‖F‖ + R ‖f‖`. -/
theorem exists_isWeakSolution_energy_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b F : ℝ × (𝔼 d) → 𝔼 d) (f : ℝ × (𝔼 d) → ℝ) (Lam B : ℝ), 0 < R →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → MemLp f 2 (volume.restrict (cylinder z R)) →
      MemLp F 2 (volume.restrict (cylinder z R)) →
      ∃ g Dg, IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b f F g Dg ∧
        eLpNorm g 2 (volume.restrict (cylinder z R)) ≤ ENNReal.ofReal (C * R) *
          (eLpNorm F 2 (volume.restrict (cylinder z R)) +
            ENNReal.ofReal R * eLpNorm f 2 (volume.restrict (cylinder z R))) ∧
        eLpNorm Dg 2 (volume.restrict (cylinder z R)) ≤ ENNReal.ofReal C *
          (eLpNorm F 2 (volume.restrict (cylinder z R)) +
            ENNReal.ofReal R * eLpNorm f 2 (volume.restrict (cylinder z R))) := by
  set k := 2 * κ ^ 2 / lam with hk
  have hk0 : 0 ≤ k := by positivity
  set e := Real.exp k with he
  have he0 : 0 < e := Real.exp_pos k
  set M := 4 / lam + 2 * e with hM
  have hM0 : 0 < M := by positivity
  set C := √(2 * e * M) + √(2 * (1 + k * e) * M / lam) with hC
  refine ⟨C, by positivity, fun z R A b F f Lam B hR hA hκ hf hF ↦ ?_⟩
  have hB := hA.bound_nonneg
  rw [restrict_cylinder] at hf hF ⊢
  set T₀ := z.1 - R ^ 2 with hT₀
  have hT : T₀ < z.1 := sub_lt_self _ (pow_pos hR 2)
  have hTR : z.1 - T₀ = R ^ 2 := sub_sub_cancel _ _
  set Q := timeCylinder T₀ z.1 (openBall z.2 R) with hQ
  have hQs : (Q : Set (ℝ × 𝔼 d)) ⊆ Ioo T₀ z.1 ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  have hm : MeasurableSet (Q : Set (ℝ × 𝔼 d)) := Q.isOpen.measurableSet
  have hr := restrict_strip_restrict (T₀ := T₀) (T₁ := z.1) (Ω := openBall z.2 R)
  obtain ⟨A', b', g, Dg, hA', hg, hi, hgQ⟩ := exists_isWeakSolution_extension hR hA hf hF
  have hf' : MemLp ((Q : Set (ℝ × 𝔼 d)).indicator f) 2 (volume.restrict (Ioo T₀ z.1 ×ˢ univ)) :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (by rwa [hr])
  have hF' : MemLp ((Q : Set (ℝ × 𝔼 d)).indicator F) 2 (volume.restrict (Ioo T₀ z.1 ×ˢ univ)) :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (by rwa [hr])
  have hkB : 2 * B ^ 2 / lam * (z.1 - T₀) ≤ k := by
    calc 2 * B ^ 2 / lam * (z.1 - T₀) = 2 * (B * R) ^ 2 / lam := by rw [hTR]; ring
      _ ≤ _ := by rw [hk]; gcongr
  obtain ⟨h1, h2⟩ := integral_sq_le_of_hasInitialValue_zero hT hg hA' hf' hF' hi hkB
  set a := (eLpNorm F 2 (volume.restrict (Q : Set (ℝ × 𝔼 d)))).toReal with ha
  set c := (eLpNorm f 2 (volume.restrict (Q : Set (ℝ × 𝔼 d)))).toReal with hc
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have e1 : ∫ y in Ioo T₀ z.1 ×ˢ univ, ‖(Q : Set (ℝ × 𝔼 d)).indicator F y‖ ^ 2 = a ^ 2 := by
    rw [← toReal_eLpNorm_sq hF', eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet, hr]
  have e2 : ∫ y in Ioo T₀ z.1 ×ˢ univ, (Q : Set (ℝ × 𝔼 d)).indicator f y ^ 2 = c ^ 2 := by
    have h3 := toReal_eLpNorm_sq hf'
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet, hr] at h3
    simpa only [Real.norm_eq_abs, sq_abs] using h3.symm
  rw [e1, e2, hTR] at h1 h2
  have hG : 4 / lam * a ^ 2 + 2 * R ^ 2 * e * c ^ 2 ≤ M * (a + R * c) ^ 2 := by
    have h3 : a ^ 2 ≤ (a + R * c) ^ 2 := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    have h4 : (R * c) ^ 2 ≤ (a + R * c) ^ 2 := by
      gcongr
      exact le_add_of_nonneg_left ha0
    calc 4 / lam * a ^ 2 + 2 * R ^ 2 * e * c ^ 2 = 4 / lam * a ^ 2 + 2 * e * (R * c) ^ 2 := by ring
      _ ≤ 4 / lam * (a + R * c) ^ 2 + 2 * e * (a + R * c) ^ 2 := by gcongr
      _ = _ := by rw [hM]; ring
  have hT' : eLpNorm F 2 (volume.restrict (Q : Set (ℝ × 𝔼 d))) + ENNReal.ofReal R *
      eLpNorm f 2 (volume.restrict (Q : Set (ℝ × 𝔼 d))) = ENNReal.ofReal (a + R * c) := by
    rw [ENNReal.ofReal_add ha0 (by positivity), ENNReal.ofReal_mul hR.le, ha, hc,
      ENNReal.ofReal_toReal hF.eLpNorm_ne_top, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  have hmono := Measure.restrict_mono hQs (le_refl (volume : Measure (ℝ × 𝔼 d)))
  refine ⟨g, Dg, hgQ, ?_, ?_⟩
  · rw [hT', ← ENNReal.ofReal_mul (by positivity)]
    refine (eLpNorm_mono_measure g hmono).trans
      (eLpNorm_le_of_integral_sq_le hg.1.memLp (by positivity) ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    calc _ ≤ 2 * R ^ 2 * e * (M * (a + R * c) ^ 2) := h1.trans (by gcongr)
      _ = √(2 * e * M) ^ 2 * R ^ 2 * (a + R * c) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          ring
      _ ≤ C ^ 2 * R ^ 2 * (a + R * c) ^ 2 := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · rw [hT', ← ENNReal.ofReal_mul (by positivity)]
    refine (eLpNorm_mono_measure Dg hmono).trans
      (eLpNorm_le_of_integral_sq_le hg.1.memLp_deriv (by positivity) ?_)
    refine le_of_mul_le_mul_left (a := lam) ?_ hlam
    calc _ ≤ 2 * (1 + k * e) * (M * (a + R * c) ^ 2) := h2.trans (by gcongr)
      _ = lam * (√(2 * (1 + k * e) * M / lam) ^ 2 * (a + R * c) ^ 2) := by
          rw [Real.sq_sqrt (by positivity)]
          field_simp
      _ ≤ lam * (C ^ 2 * (a + R * c) ^ 2) := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
      _ = _ := by ring

/-! ### The Caccioppoli inequality -/

/-- The square of an `L²` norm as an integral with values in `[0, ∞]`. -/
theorem eLpNorm_two_sq {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {g : X → G} {ν : Measure X} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g 2 ν ^ 2 = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := ν) (p := 2) two_ne_zero hg
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h
  rw [h]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The Caccioppoli inequality on the set where a subsolution is positive. -/
private theorem exists_lintegral_deriv_pos_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b : ℝ × (𝔼 d) → 𝔼 d) (u : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (B : ℝ),
      0 < R → Measurable u →
      IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → ENNReal.ofReal (R ^ 2) *
        ∫⁻ y in cylinder z (R / 2) ∩ {y | 0 < u y}, ENNReal.ofReal (‖Du y‖ ^ 2) ≤
          ENNReal.ofReal C * ∫⁻ y in cylinder z R, ENNReal.ofReal (‖u y‖ ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := exists_memPDGPlus_of_isWeakSubsolution d
  set γ := pdgConst C₀ lam Lam κ with hγ
  have hγ0 : 0 ≤ γ := pdgConst_nonneg hlam
  set s := gradScale lam with hs
  have hs0 : 0 < s := gradScale_pos hlam
  refine ⟨4 / (3 * s ^ 2) * (1 + 3 * γ), by positivity,
    fun z R A b u Du B hR hum hu hA hκ ↦ ?_⟩
  set P := {y : ℝ × 𝔼 d | 0 < u y} with hP
  set I := ∫⁻ y in cylinder z R, ENNReal.ofReal (‖u y‖ ^ 2) with hI
  set L := ∫⁻ y in cylinder z (R / 2) ∩ P, ENNReal.ofReal (‖Du y‖ ^ 2) with hL
  have hmax : ∀ y : ℝ, max (y - 0) 0 ^ 2 ≤ ‖y‖ ^ 2 := fun y ↦ by
    rw [sub_zero]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self y) (abs_nonneg y)) 2
  have hγR : γ * (R - R / 2) ^ (-2 : ℝ) = 4 * γ / R ^ 2 := by
    rw [sub_half, Real.rpow_neg (by positivity), Real.rpow_ofNat]
    field_simp
    ring
  have h1 : ∀ᵐ t ∂volume.restrict (Ioc (z.1 - R ^ 2) z.1),
      ∫⁻ y in Ioc t z.1 ×ˢ ball z.2 (R / 2) ∩ P, ENNReal.ofReal ((s * ‖Du y‖) ^ 2) ≤
        (∫⁻ x in ball z.2 R, ENNReal.ofReal (‖u (t, x)‖ ^ 2)) +
          ENNReal.ofReal (4 * γ / R ^ 2) * I := by
    filter_upwards [hC₀ hlam Lam B κ z R A b u Du hR hum hu hA hκ z.2 R Subset.rfl (R / 2)
      (by positivity) (by linarith) 0, ae_restrict_mem measurableSet_Ioc] with t ht ht'
    refine setLIntegral_Ioc_prod_inter_le_of_ae ?_
    filter_upwards [ht, ae_restrict_mem measurableSet_Ioc] with t₂ ht₂ ht₂'
    refine (le_add_left le_rfl).trans (ht₂.trans ?_)
    rw [hγR]
    refine add_le_add (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hmax _))
      (mul_le_mul_right ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hmax _)).trans
        (lintegral_mono_set ?_)) _)
    exact prod_mono (Ioc_subset_Ioc ht'.1.le ht₂'.2) Subset.rfl
  -- integration in the initial time
  set J := Ioc (z.1 - R ^ 2) (z.1 - (R / 2) ^ 2) with hJ
  have hJs : J ⊆ Ioc (z.1 - R ^ 2) z.1 := Ioc_subset_Ioc_right (sub_le_self _ (sq_nonneg _))
  have hJv : volume J = ENNReal.ofReal (3 / 4 * R ^ 2) := by
    rw [hJ, Real.volume_Ioc]
    congr 1
    ring
  have h2 : ENNReal.ofReal (s ^ 2) * L ≤
      ∫⁻ y in cylinder z (R / 2) ∩ P, ENNReal.ofReal ((s * ‖Du y‖) ^ 2) := by
    rw [hL, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
  have h3 : ENNReal.ofReal (3 / 4 * R ^ 2) * (ENNReal.ofReal (s ^ 2) * L) ≤
      I + ENNReal.ofReal (4 * γ / R ^ 2) * I * ENNReal.ofReal (3 / 4 * R ^ 2) := by
    calc _ = ∫⁻ _ in J, ENNReal.ofReal (s ^ 2) * L := by
          rw [setLIntegral_const, hJv, mul_comm]
      _ ≤ ∫⁻ t in J, ((∫⁻ x in ball z.2 R, ENNReal.ofReal (‖u (t, x)‖ ^ 2)) +
          ENNReal.ofReal (4 * γ / R ^ 2) * I) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hJs h1,
            ae_restrict_mem measurableSet_Ioc] with t ht ht'
          refine h2.trans ((lintegral_mono_set (inter_subset_inter_left _ ?_)).trans ht)
          exact prod_mono (Ioc_subset_Ioc_left ht'.2) Subset.rfl
      _ = (∫⁻ t in J, ∫⁻ x in ball z.2 R, ENNReal.ofReal (‖u (t, x)‖ ^ 2)) +
          ENNReal.ofReal (4 * γ / R ^ 2) * I * ENNReal.ofReal (3 / 4 * R ^ 2) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hJv]
      _ ≤ _ := by
          gcongr
          rw [hI, cylinder, Measure.volume_eq_prod, setLIntegral_Ioc_prod (by fun_prop)]
          exact lintegral_mono_set hJs
  have h4 : ENNReal.ofReal (R ^ 2) * L = ENNReal.ofReal (4 / (3 * s ^ 2)) *
      (ENNReal.ofReal (3 / 4 * R ^ 2) * (ENNReal.ofReal (s ^ 2) * L)) := by
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have h5 : I + ENNReal.ofReal (4 * γ / R ^ 2) * I * ENNReal.ofReal (3 / 4 * R ^ 2) =
      ENNReal.ofReal (1 + 3 * γ) * I := by
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
    congr 3
    field_simp
  rw [h4]
  refine (mul_le_mul_right (h3.trans_eq h5) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- The Caccioppoli inequality without data. -/
private theorem exists_eLpNorm_deriv_le_of_homogeneous (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b : ℝ × (𝔼 d) → 𝔼 d) (u : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (B : ℝ),
      0 < R → IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → ENNReal.ofReal R * eLpNorm Du 2 (volume.restrict (cylinder z (R / 2))) ≤
        ENNReal.ofReal C * eLpNorm u 2 (volume.restrict (cylinder z R)) := by
  obtain ⟨C, hC, H⟩ := exists_lintegral_deriv_pos_le d hlam Lam κ
  refine ⟨√(2 * C) + 1, by positivity, fun z R A b u₀ Du₀ B hR hu₀ hA hκ ↦ ?_⟩
  obtain ⟨u, Du, hum, hDum, hue, hDue, -⟩ := hu₀.isWeakSubsolution.exists_measurable
  have hu := hu₀.congr_ae hue hDue
  rw [← restrict_cylinder] at hue hDue
  have hhalf : cylinder z (R / 2) ⊆ cylinder z R :=
    cylinder_subset_cylinder z (by positivity) (by linarith)
  rw [eLpNorm_congr_ae hue, eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hhalf hDue)]
  have h1 := H z R A b u Du B hR hum hu.isWeakSubsolution hA hκ
  have h2 := H z R A b (-u) (-Du) B hR hum.neg (by simpa using hu.neg.isWeakSubsolution) hA hκ
  simp only [Pi.neg_apply, norm_neg] at h2
  set I := ∫⁻ y in cylinder z R, ENNReal.ofReal (‖u y‖ ^ 2) with hI
  set G : ℝ × (𝔼 d) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖Du y‖ ^ 2) with hG
  have hGm : Measurable G := by fun_prop
  have m1 : MeasurableSet {y | 0 < u y} := measurableSet_lt measurable_const hum
  have m2 : MeasurableSet {y | 0 < -u y} := measurableSet_lt measurable_const hum.neg
  have h3 : ∫⁻ y in cylinder z (R / 2), G y ≤ (∫⁻ y in cylinder z (R / 2) ∩ {y | 0 < u y}, G y) +
      ∫⁻ y in cylinder z (R / 2) ∩ {y | 0 < -u y}, G y := by
    rw [inter_comm, ← Measure.restrict_restrict m1, ← lintegral_indicator m1,
      inter_comm (cylinder z (R / 2)), ← Measure.restrict_restrict m2, ← lintegral_indicator m2,
      ← lintegral_add_left (hGm.indicator m1)]
    have h4 := hu.1.ae_deriv_eq_zero
    rw [← restrict_cylinder] at h4
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hhalf h4] with y hy
    rcases lt_trichotomy (u y) 0 with h | h | h
    · rw [indicator_of_mem (show y ∈ {y | 0 < -u y} from neg_pos.2 h)]
      exact le_add_left le_rfl
    · have h5 : ‖Du y‖ = 0 := by
        rw [hy h]
        exact ContinuousLinearMap.opNorm_zero
      have h6 : G y = 0 := by
        change ENNReal.ofReal (‖Du y‖ ^ 2) = 0
        rw [h5, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      rw [h6]
      exact zero_le
    · rw [indicator_of_mem (show y ∈ {y | 0 < u y} from h)]
      exact le_add_right le_rfl
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, eLpNorm_two_sq hDum.aestronglyMeasurable,
    eLpNorm_two_sq hum.aestronglyMeasurable, ← ENNReal.ofReal_pow hR.le,
    ← ENNReal.ofReal_pow (by positivity)]
  calc _ ≤ ENNReal.ofReal C * I + ENNReal.ofReal C * I := by
        refine (mul_le_mul_right h3 _).trans ?_
        rw [mul_add]
        exact add_le_add h1 h2
    _ = ENNReal.ofReal (√(2 * C) ^ 2) * I := by
        rw [Real.sq_sqrt (by positivity), two_mul, ENNReal.ofReal_add hC hC, add_mul]
    _ ≤ _ := by
        gcongr
        linarith

/-- The triangle inequality in `L²` for a function and an approximation. -/
private theorem eLpNorm_le_eLpNorm_sub_add {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] (u v : X → G) (ν : Measure X) :
    eLpNorm u 2 ν ≤ eLpNorm (u - v) 2 ν + eLpNorm v 2 ν := by
  simpa only [sub_add_cancel] using eLpNorm_add_le (f := u - v) (g := v) (μ := ν) one_le_two

/-- **The Caccioppoli inequality with data** on backward cylinders: `R ‖Du‖_{L²(Q_{R/2}(z))}` is
bounded by `‖u‖ + R (‖F‖ + R ‖f‖)` in `L²(Q_R(z))`. -/
theorem exists_eLpNorm_deriv_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b F : ℝ × (𝔼 d) → 𝔼 d) (f u : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (B : ℝ),
      0 < R → IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b f F u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → MemLp f 2 (volume.restrict (cylinder z R)) →
      MemLp F 2 (volume.restrict (cylinder z R)) →
      ENNReal.ofReal R * eLpNorm Du 2 (volume.restrict (cylinder z (R / 2))) ≤
        ENNReal.ofReal C * (eLpNorm u 2 (volume.restrict (cylinder z R)) + ENNReal.ofReal R *
          (eLpNorm F 2 (volume.restrict (cylinder z R)) +
            ENNReal.ofReal R * eLpNorm f 2 (volume.restrict (cylinder z R)))) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_isWeakSolution_energy_le d hlam κ
  obtain ⟨C₂, hC₂, H₂⟩ := exists_eLpNorm_deriv_le_of_homogeneous d hlam Lam κ
  refine ⟨C₂ + C₂ * C₁ + C₁, by positivity, fun z R A b F f u Du B hR hu hA hκ hf hF ↦ ?_⟩
  obtain ⟨g, Dg, hg, hg1, hg2⟩ := H₁ z R A b F f Lam B hR hA hκ hf hF
  have h1 := H₂ z R A b (u - g) (Du - Dg) B hR (hu.sub hg hA) hA hκ
  have hhalf : volume.restrict (cylinder z (R / 2)) ≤ volume.restrict (cylinder z R) :=
    Measure.restrict_mono (cylinder_subset_cylinder z (by positivity) (by linarith)) le_rfl
  have mu := hu.1.memLp
  have mg := hg.1.memLp
  have mDu := hu.1.memLp_deriv
  have mDg := hg.1.memLp_deriv
  rw [← restrict_cylinder] at mu mg mDu mDg
  set T := eLpNorm F 2 (volume.restrict (cylinder z R)) +
    ENNReal.ofReal R * eLpNorm f 2 (volume.restrict (cylinder z R)) with hT
  set U := eLpNorm u 2 (volume.restrict (cylinder z R)) with hU
  have h2 : eLpNorm (u - g) 2 (volume.restrict (cylinder z R)) ≤
      U + ENNReal.ofReal C₁ * (ENNReal.ofReal R * T) := by
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [ENNReal.ofReal_mul hC₁.le, mul_assoc] at hg1
    exact add_le_add le_rfl hg1
  have h3 : eLpNorm Du 2 (volume.restrict (cylinder z (R / 2))) ≤
      eLpNorm (Du - Dg) 2 (volume.restrict (cylinder z (R / 2))) + ENNReal.ofReal C₁ * T := by
    exact (eLpNorm_le_eLpNorm_sub_add Du Dg _).trans
      (add_le_add le_rfl ((eLpNorm_mono_measure Dg hhalf).trans hg2))
  calc _ ≤ ENNReal.ofReal C₂ * (U + ENNReal.ofReal C₁ * (ENNReal.ofReal R * T)) +
        ENNReal.ofReal C₁ * (ENNReal.ofReal R * T) := by
        refine (mul_le_mul_right h3 _).trans ?_
        rw [mul_add, mul_left_comm _ (ENNReal.ofReal C₁)]
        exact add_le_add (h1.trans (mul_le_mul_right h2 _)) le_rfl
    _ = ENNReal.ofReal C₂ * U + ENNReal.ofReal (C₂ * C₁ + C₁) * (ENNReal.ofReal R * T) := by
        rw [ENNReal.ofReal_add (by positivity) hC₁.le, ENNReal.ofReal_mul hC₂.le]
        ring
    _ ≤ ENNReal.ofReal (C₂ + C₂ * C₁ + C₁) * U +
        ENNReal.ofReal (C₂ + C₂ * C₁ + C₁) * (ENNReal.ofReal R * T) := by
        gcongr
        · linarith [mul_pos hC₂ hC₁]
        · linarith
    _ = _ := (mul_add _ _ _).symm

/-! ### Frozen coefficients -/

/-- **Change of the coefficients**: a weak solution solves the equation with other coefficients
`A'`, `b'`, whose data are `f − (b − b')·∇u` and `F − (A − A') ∇u`. -/
theorem IsWeakSolution.change_coeff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {T₀ T₁ : ℝ} {Ω : Opens E}
    {A A' : ℝ × E → E →L[ℝ] E} {b b' F : ℝ × E → E} {f u : ℝ × E → ℝ}
    {Du : ℝ × E → E →L[ℝ] ℝ} {lam Lam B lam' Lam' B' : ℝ}
    (h : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hA' : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam' Lam' B' A' b')
    (hf : MemLp f 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hF : MemLp F 2 (volume.restrict (timeCylinder T₀ T₁ Ω))) :
    IsWeakSolution T₀ T₁ Ω A' b' (fun z ↦ f z - Du z (b z - b' z))
      (fun z ↦ F z - (A z - A' z) (gradOf (Du z))) u Du := by
  refine ⟨h.1, fun φ ↦ ?_⟩
  have hf' : MemLp (fun z ↦ f z - Du z (b z - b' z)) 2
      (volume.restrict (timeCylinder T₀ T₁ Ω)) := by
    have h1 : MemLp (fun z ↦ f z - (Du z (b z) - Du z (b' z))) 2
        (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
      hf.sub ((h.1.memLp_drift hA).sub (h.1.memLp_drift hA'))
    simpa only [map_sub] using h1
  have hF' : MemLp (fun z ↦ F z - (A z - A' z) (gradOf (Du z))) 2
      (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
    hF.sub ((h.1.memLp_flux hA).sub (h.1.memLp_flux hA'))
  have h1 := h.2 φ
  unfold weakForm dataForm at h1 ⊢
  rw [← sub_eq_zero, ← integral_sub (h.1.integrable_weakForm hA φ)
    (integrable_dataForm hf hF φ)] at h1
  rw [← sub_eq_zero, ← integral_sub (h.1.integrable_weakForm hA' φ)
    (integrable_dataForm hf' hF' φ)]
  refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans h1
  have e : ∀ v w : E, fderiv ℝ φ z (0, v - w) = fderiv ℝ φ z (0, v) - fderiv ℝ φ z (0, w) :=
    fun v w ↦ by rw [← map_sub, Prod.mk_sub_mk, sub_zero]
  simp only [e, map_sub, sub_apply]
  ring

/-- **Comparison with frozen coefficients**: if `‖A − A₀‖ ≤ ω` in `Q_R(z)`, then a weak solution
`u` differs from a solution `h` of `∂ₜh = ∇·(A₀ ∇h)` by at most `C R T`, and the gradients differ by
at most `C T`, in `L²(Q_R(z))`, where `T = ‖F‖ + R ‖f‖ + (ω + B R) ‖Du‖`. -/
theorem exists_parabolic_comparison (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (b F : ℝ × (𝔼 d) → 𝔼 d) (f u : ℝ × (𝔼 d) → ℝ)
      (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (Lam B ω : ℝ), 0 < R →
      IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b f F u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam 0
        (fun _ ↦ A₀) 0 →
      (∀ᵐ y ∂volume.restrict (cylinder z R), ‖A y - A₀‖ ≤ ω) → 0 ≤ ω →
      MemLp f 2 (volume.restrict (cylinder z R)) → MemLp F 2 (volume.restrict (cylinder z R)) →
      ∃ h Dh, IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) (fun _ ↦ A₀) 0 0 0 h Dh ∧
        eLpNorm (u - h) 2 (volume.restrict (cylinder z R)) ≤ ENNReal.ofReal (C * R) *
          (eLpNorm F 2 (volume.restrict (cylinder z R)) +
            ENNReal.ofReal R * eLpNorm f 2 (volume.restrict (cylinder z R)) +
            ENNReal.ofReal (ω + B * R) * eLpNorm Du 2 (volume.restrict (cylinder z R))) ∧
        eLpNorm (Du - Dh) 2 (volume.restrict (cylinder z R)) ≤ ENNReal.ofReal C *
          (eLpNorm F 2 (volume.restrict (cylinder z R)) +
            ENNReal.ofReal R * eLpNorm f 2 (volume.restrict (cylinder z R)) +
            ENNReal.ofReal (ω + B * R) * eLpNorm Du 2 (volume.restrict (cylinder z R))) := by
  obtain ⟨C, hC, H⟩ := exists_isWeakSolution_energy_le d hlam 0
  refine ⟨C, hC, fun z R A A₀ b F f u Du Lam B ω hR hu hA hA₀ hω hω0 hf hF ↦ ?_⟩
  have hB := hA.bound_nonneg
  have hb := hA.drift_le
  have mf := (hu.1.memLp_drift hA)
  have mF := (hu.1.memLp_flux hA).sub (hu.1.memLp_flux hA₀)
  have hu' := hu.change_coeff hA hA₀ (by rwa [← restrict_cylinder]) (by rwa [← restrict_cylinder])
  rw [← restrict_cylinder] at mf mF hb
  set ν := volume.restrict (cylinder z R) with hν
  have mf' : MemLp (fun y ↦ f y - Du y (b y - (0 : ℝ × (𝔼 d) → 𝔼 d) y)) 2 ν := by
    have h1 : MemLp (fun y ↦ f y - Du y (b y)) 2 ν := hf.sub mf
    simpa only [Pi.zero_apply, sub_zero] using h1
  have mF' : MemLp (fun y ↦ F y - (A y - A₀) (gradOf (Du y))) 2 ν := hF.sub mF
  obtain ⟨g, Dg, hg, hg1, hg2⟩ := H z R (fun _ ↦ A₀) 0 _ _ Lam 0 hR hA₀ (by simp) mf' mF'
  set D := eLpNorm Du 2 ν with hD
  have n1 : eLpNorm (fun y ↦ f y - Du y (b y - (0 : ℝ × (𝔼 d) → 𝔼 d) y)) 2 ν ≤
      eLpNorm f 2 ν + ENNReal.ofReal B * D := by
    simp only [Pi.zero_apply, sub_zero]
    refine (eLpNorm_sub_le one_le_two).trans
      (add_le_add le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul mf.aestronglyMeasurable
        (hb.mono fun y hy ↦ ?_) 2))
    rw [mul_comm]
    exact (Du y).le_opNorm_of_le hy
  have n2 : eLpNorm (fun y ↦ F y - (A y - A₀) (gradOf (Du y))) 2 ν ≤
      eLpNorm F 2 ν + ENNReal.ofReal ω * D := by
    refine (eLpNorm_sub_le one_le_two).trans
      (add_le_add le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul mF.aestronglyMeasurable
        (hω.mono fun y hy ↦ ?_) 2))
    rw [← norm_gradOf (Du y)]
    exact (A y - A₀).le_of_opNorm_le hy _
  have n3 : eLpNorm (fun y ↦ F y - (A y - A₀) (gradOf (Du y))) 2 ν + ENNReal.ofReal R *
      eLpNorm (fun y ↦ f y - Du y (b y - (0 : ℝ × (𝔼 d) → 𝔼 d) y)) 2 ν ≤
      eLpNorm F 2 ν + ENNReal.ofReal R * eLpNorm f 2 ν + ENNReal.ofReal (ω + B * R) * D := by
    refine (add_le_add n2 (mul_le_mul_right n1 _)).trans_eq ?_
    rw [ENNReal.ofReal_add hω0 (by positivity), ENNReal.ofReal_mul hB]
    ring
  refine ⟨u - g, Du - Dg, hu'.sub hg hA₀, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact hg1.trans (mul_le_mul_right n3 _)
  · rw [sub_sub_cancel]
    exact hg2.trans (mul_le_mul_right n3 _)

end EllipticRegularity.Parabolic
