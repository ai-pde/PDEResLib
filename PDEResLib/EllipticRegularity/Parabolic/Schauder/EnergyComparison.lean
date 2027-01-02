import PDEResLib.EllipticRegularity.Elliptic.Schauder.Affine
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

/-! ### The particular solution -/

/-- The integrals of the squares of a function and of its spatial differential are the sums of those
of the positive and the negative part. -/
private theorem MemL2H1.integral_sq_eq_add_posPart {T₀ T₁ : ℝ} {v : ℝ × (𝔼 d) → ℝ}
    {Dv : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} (hv : MemL2H1 T₀ T₁ ⊤ v Dv) :
    ∫ z in Ioo T₀ T₁ ×ˢ univ, v z ^ 2 = (∫ z in Ioo T₀ T₁ ×ˢ univ, max (v z - 0) 0 ^ 2) +
        ∫ z in Ioo T₀ T₁ ×ˢ univ, max ((-v) z - 0) 0 ^ 2 ∧
      ∫ z in Ioo T₀ T₁ ×ˢ univ, ‖Dv z‖ ^ 2 =
        (∫ z in Ioo T₀ T₁ ×ˢ univ, ‖{z | 0 < v z}.indicator Dv z‖ ^ 2) +
          ∫ z in Ioo T₀ T₁ ×ˢ univ, ‖{z | 0 < (-v) z}.indicator (-Dv) z‖ ^ 2 := by
  have i1 := hv.posPart_sub_of_nonneg le_rfl
  have i2 := hv.neg.posPart_sub_of_nonneg le_rfl
  constructor
  · refine Eq.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
      (integral_add i1.memLp.integrable_sq i2.memLp.integrable_sq)
    rcases le_total (v z) 0 with h | h <;> simp [h]
  · refine Eq.trans (integral_congr_ae ?_)
      (integral_add i1.memLp_deriv.norm.integrable_sq i2.memLp_deriv.norm.integrable_sq)
    filter_upwards [hv.ae_deriv_eq_zero] with z hz
    rcases lt_trichotomy (v z) 0 with h | h | h
    · simp [indicator, h, h.le]
    · simp [hz h, indicator]
    · simp [indicator, h, h.le]

/-- **The energy bounds** in terms of `L²` norms, for a solution on the whole space with initial
value zero. -/
private theorem sq_eLpNorm_le_of_hasInitialValue_zero {T₀ T₁ lam Lam B : ℝ}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b F : ℝ × (𝔼 d) → 𝔼 d} {f v : ℝ × (𝔼 d) → ℝ}
    {Dv : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} {ν : Measure (ℝ × 𝔼 d)}
    (hν : ν = volume.restrict (Ioo T₀ T₁ ×ˢ univ)) (hT : T₀ < T₁)
    (hv : IsWeakSolution T₀ T₁ ⊤ A b f F v Dv)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b) (hf : MemLp f 2 ν)
    (hF : MemLp F 2 ν) (hi : HasInitialValue T₀ T₁ ⊤ v 0) {κ S : ℝ}
    (hκ : 2 * B ^ 2 / lam * (T₁ - T₀) ≤ κ) (hS : 2 / lam * (eLpNorm F 2 ν).toReal ^ 2 +
      2 * ((eLpNorm f 2 ν).toReal * (eLpNorm v 2 ν).toReal) = S) :
    (eLpNorm v 2 ν).toReal ^ 2 ≤ (T₁ - T₀) * (S * Real.exp κ) ∧
      lam * (eLpNorm Dv 2 ν).toReal ^ 2 ≤ S * (1 + κ * Real.exp κ) := by
  subst hν
  have hlam := hA.lam_pos
  have hT' : 0 < T₁ - T₀ := sub_pos.2 hT
  have hv' := hv.neg.isWeakSubsolution
  obtain ⟨h1, h2⟩ := hv.isWeakSubsolution.truncation_bounds hT hA hf hF hi le_rfl
  obtain ⟨h3, h4⟩ := hv'.truncation_bounds hT hA hf.neg hF.neg (by simpa using hi.neg) le_rfl
  have i0 : MemLp v 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) := hv.1.memLp
  have i0' : MemLp Dv 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) := hv.1.memLp_deriv
  have i1 := hv.1.posPart_sub_of_nonneg le_rfl
  have i2 := hv'.1.posPart_sub_of_nonneg le_rfl
  have k1 := integrableOn_energySource (lam := lam) hv.1 le_rfl hf hF
  have k2 := integrableOn_energySource (lam := lam) hv'.1 le_rfl hf.neg hF.neg
  set K := 2 * B ^ 2 / lam * (T₁ - T₀)
  have hκ0 : 0 ≤ κ := (by positivity : 0 ≤ K).trans hκ
  have hsum : (∫ z in Ioo T₀ T₁ ×ˢ univ, energySource lam 0 f v F z) +
      ∫ z in Ioo T₀ T₁ ×ˢ univ, energySource lam 0 (-f) (-v) (-F) z ≤ S := by
    have j1 := hF.norm.integrable_sq.const_mul (2 / lam)
    have j2 := (L2Convergence.integrable_abs_mul_abs hf i0).const_mul 2
    rw [← integral_add k1 k2, ← hS, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hF]
    refine (integral_mono (k1.add k2) (j1.add j2) fun z ↦ ?_).trans ((integral_add j1 j2).trans_le
      ?_)
    · rcases lt_trichotomy (v z) 0 with h | h | h
      · simp [energySource, h, h.le, h.not_gt, abs_of_neg]
      · simpa [energySource, indicator, h] using (by positivity : 0 ≤ 2 / lam * ‖F z‖ ^ 2)
      · simp [energySource, h, h.le, h.not_gt, abs_of_pos]
    · rw [integral_const_mul, integral_const_mul]
      gcongr
      exact L2Convergence.integral_abs_mul_le hf i0
  have hS0 : 0 ≤ S := (add_nonneg (integral_nonneg fun z ↦ energySource_nonneg hlam z)
    (integral_nonneg fun z ↦ energySource_nonneg hlam z)).trans hsum
  have hY : ∀ {w : ℝ × (𝔼 d) → ℝ} {c : ℝ},
      MemLp (fun z ↦ max (w z - 0) 0) 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) →
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∫ x, max (w (t, x) - 0) 0 ^ 2 ≤ c) →
      ∫ z in Ioo T₀ T₁ ×ˢ univ, max (w z - 0) 0 ^ 2 ≤ (T₁ - T₀) * c := fun hw h ↦ by
    obtain ⟨h5, h6⟩ := setIntegral_prod_univ hw.integrable_sq
    exact (h6.trans_le (integral_mono_ae h5 (integrable_const _) h)).trans_eq (by simp [hT.le])
  obtain ⟨h5, h6⟩ := hv.1.integral_sq_eq_add_posPart
  rw [← L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two i0,
    ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two i0', h5, h6, mul_add lam]
  refine ⟨(add_le_add (hY i1.memLp h1) (hY i2.memLp h3)).trans ?_, (add_le_add h2 h4).trans ?_⟩
  · rw [← mul_add, ← add_mul]
    gcongr
  · rw [← add_mul]
    gcongr

/-- The norms `y` and `D` of a solution and of its gradient in terms of the norms `a` and `c` of the
data, from the energy bounds. -/
private theorem le_of_energy_bounds {lam k e R a c y D : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (he : 0 ≤ e) (hR : 0 ≤ R) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h1 : y ^ 2 ≤ R ^ 2 * ((2 / lam * a ^ 2 + 2 * (c * y)) * e))
    (h2 : lam * D ^ 2 ≤ (2 / lam * a ^ 2 + 2 * (c * y)) * (1 + k * e)) :
    y ≤ √(4 * e / lam + 4 * e ^ 2) * R * (a + R * c) ∧
      D ≤ √((2 / lam + 2 * √(4 * e / lam + 4 * e ^ 2)) * (1 + k * e) / lam) * (a + R * c) := by
  have haN : a ≤ a + R * c := le_add_of_nonneg_right (by positivity)
  have hcN : R * c ≤ a + R * c := le_add_of_nonneg_left ha
  set N := a + R * c
  set C₁ := √(4 * e / lam + 4 * e ^ 2)
  have hy : y ≤ C₁ * R * N := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc y ^ 2 ≤ 2 * (R ^ 2 * ((2 / lam * a ^ 2 + 2 * (c * y)) * e)) - y ^ 2 +
          (y - 2 * R ^ 2 * e * c) ^ 2 := by linarith [sq_nonneg (y - 2 * R ^ 2 * e * c)]
      _ = (4 * e / lam * a ^ 2 + 4 * e ^ 2 * (R * c) ^ 2) * R ^ 2 := by ring
      _ ≤ (4 * e / lam * N ^ 2 + 4 * e ^ 2 * N ^ 2) * R ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨hy, le_of_sq_le_sq (le_of_mul_le_mul_left (h2.trans ?_) hlam) (by positivity)⟩
  calc _ ≤ (2 / lam * a ^ 2 + 2 * (c * (C₁ * R * N))) * (1 + k * e) := by gcongr
    _ = (2 / lam * a ^ 2 + 2 * C₁ * (R * c) * N) * (1 + k * e) := by ring
    _ ≤ (2 / lam * N ^ 2 + 2 * C₁ * N * N) * (1 + k * e) := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp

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
  set e := Real.exp k
  set C₁ := √(4 * e / lam + 4 * e ^ 2)
  set C₂ := √((2 / lam + 2 * C₁) * (1 + k * e) / lam)
  refine ⟨C₁ + C₂, by positivity, fun z R A b F f Lam B hR hA hκ hf hF ↦ ?_⟩
  have hB := hA.bound_nonneg
  rw [restrict_cylinder] at hf hF ⊢
  set T₀ := z.1 - R ^ 2
  have hT : T₀ < z.1 := sub_lt_self _ (pow_pos hR 2)
  have hTR : z.1 - T₀ = R ^ 2 := sub_sub_cancel _ _
  set Q := timeCylinder T₀ z.1 (openBall z.2 R)
  have hm := Q.isOpen.measurableSet.nullMeasurableSet (μ := volume.restrict (Ioo T₀ z.1 ×ˢ univ))
  have hr := restrict_strip_restrict (T₀ := T₀) (T₁ := z.1) (Ω := openBall z.2 R)
  obtain ⟨A', b', g, Dg, hA', hg, hi, hgQ⟩ := exists_isWeakSolution_extension hR hA hf hF
  have hkB : 2 * B ^ 2 / lam * (z.1 - T₀) ≤ k := by
    calc 2 * B ^ 2 / lam * (z.1 - T₀) = 2 * (B * R) ^ 2 / lam := by rw [hTR]; ring
      _ ≤ _ := by rw [hk]; gcongr
  obtain ⟨h1, h2⟩ := sq_eLpNorm_le_of_hasInitialValue_zero rfl hT hg hA'
    ((memLp_indicator_iff_restrict hm).2 (by rwa [hr])) ((memLp_indicator_iff_restrict hm).2
      (by rwa [hr])) hi hkB rfl
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hm, eLpNorm_indicator_eq_eLpNorm_restrict hm, hr]
    at h1 h2
  rw [hTR] at h1
  obtain ⟨hy, hD⟩ := le_of_energy_bounds hlam (by positivity) (Real.exp_pos k).le hR.le
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg h1 h2
  have hmono := Measure.restrict_mono (prod_mono Subset.rfl (subset_univ _) :
    (Q : Set (ℝ × 𝔼 d)) ⊆ Ioo T₀ z.1 ×ˢ univ) (le_refl (volume : Measure (ℝ × 𝔼 d)))
  have ha := ENNReal.ofReal_toReal hF.eLpNorm_ne_top
  have hc := ENNReal.ofReal_toReal hf.eLpNorm_ne_top
  set a := (eLpNorm F 2 (volume.restrict (Q : Set (ℝ × 𝔼 d)))).toReal
  set c := (eLpNorm f 2 (volume.restrict (Q : Set (ℝ × 𝔼 d)))).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  rw [← ha, ← hc, ← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_add ha0 (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨g, Dg, hgQ, (eLpNorm_mono_measure g hmono).trans ?_,
    (eLpNorm_mono_measure Dg hmono).trans ?_⟩
  · refine (ENNReal.le_ofReal_iff_toReal_le hg.1.memLp.eLpNorm_ne_top (by positivity)).2
      (hy.trans ?_)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · exact (ENNReal.le_ofReal_iff_toReal_le hg.1.memLp_deriv.eLpNorm_ne_top (by positivity)).2
      (hD.trans (by gcongr; exact le_add_of_nonneg_left (by positivity)))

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
  set γ := pdgConst C₀ lam Lam κ
  have hγ0 : 0 ≤ γ := pdgConst_nonneg hlam
  set s := gradScale lam
  have hs0 : 0 < s := gradScale_pos hlam
  refine ⟨(s ^ 2)⁻¹ * (4 / 3 + 4 * γ), by positivity,
    fun z R A b u Du B hR hum hu hA hκ ↦ ?_⟩
  have h := (energy_thetaCyl (equationSetting d hlam) one_pos hum
    ((hC₀ hlam Lam B κ z R A b u Du hR hum hu hA hκ).energyPlusOn (θ := 1) (z' := z) (R' := R)
      Subset.rfl (by rw [one_mul]) le_rfl) (half_pos hR) (half_lt_self hR) le_rfl 0).2
  have hset (r : ℝ) : Ioc (z.1 - 1 * r ^ 2) z.1 ×ˢ ball z.2 r = cylinder z r := by
    rw [one_mul]; rfl
  change ∫⁻ y in Ioc (z.1 - 1 * (R / 2) ^ 2) z.1 ×ˢ ball z.2 (R / 2) ∩ {y | 0 < u y},
    ENNReal.ofReal ((s * ‖Du y‖) ^ 2) ≤ _ * ∫⁻ y in Ioc (z.1 - 1 * R ^ 2) z.1 ×ˢ ball z.2 R,
      ENNReal.ofReal (max (u y - 0) 0 ^ 2) at h
  rw [hset, hset, sub_half, ← ENNReal.ofReal_add (by ring_nf; positivity) (by positivity)] at h
  simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg s)] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have hmax (y : ℝ) : max (y - 0) 0 ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    exact posPart_sub_sq_le le_rfl y
  have h' := mul_le_mul_right (h.trans (mul_le_mul_right (lintegral_mono fun y ↦
    ENNReal.ofReal_le_ofReal (hmax (u y))) _)) (ENNReal.ofReal (R ^ 2 / s ^ 2))
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_ofNat] at h'
  refine h'.trans_eq ?_
  congr 2
  field_simp
  ring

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
  have h4 := hu.1.ae_deriv_eq_zero
  rw [← restrict_cylinder] at h4
  have h3 := setLIntegral_le_add_neg (g := fun y ↦ ENNReal.ofReal (‖Du y‖ ^ 2)) hum.aemeasurable
    ((ae_restrict_of_ae_restrict_of_subset hhalf h4).mono fun y hy h ↦ by simp [hy h])
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, eLpNorm_two_sq hDum.aestronglyMeasurable,
    eLpNorm_two_sq hum.aestronglyMeasurable, ← ENNReal.ofReal_pow hR.le,
    ← ENNReal.ofReal_pow (by positivity)]
  refine (mul_le_mul_right h3 _).trans ((mul_add _ _ _).trans_le ((add_le_add h1 h2).trans ?_))
  rw [← add_mul, ← ENNReal.ofReal_add hC hC, ← two_mul]
  gcongr
  exact (Real.sq_sqrt (by positivity)).symm.trans_le (by gcongr; linarith)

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
  set T := eLpNorm F 2 (volume.restrict (cylinder z R)) +
    ENNReal.ofReal R * eLpNorm f 2 (volume.restrict (cylinder z R))
  set U := eLpNorm u 2 (volume.restrict (cylinder z R))
  rw [ENNReal.ofReal_mul hC₁.le, mul_assoc] at hg1
  have h2 : eLpNorm (u - g) 2 (volume.restrict (cylinder z R)) ≤
      U + ENNReal.ofReal C₁ * (ENNReal.ofReal R * T) :=
    (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl hg1)
  have h3 : eLpNorm Du 2 (volume.restrict (cylinder z (R / 2))) ≤
      eLpNorm (Du - Dg) 2 (volume.restrict (cylinder z (R / 2))) + ENNReal.ofReal C₁ * T :=
    (eLpNorm_le_eLpNorm_sub_add (D := Dg) one_le_two).trans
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
