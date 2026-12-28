import PDEResLib.Toolkit.FunctionSpaces.BV.Embeddings.Sobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Constancy
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.Poincare
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Basic

/-!
# Poincaré inequalities in `BV`

## Main results

* `PDEResLib.variation_eq_zero_iff_exists_ae_eq_const`: on a connected open set, `|Du|(Ω) = 0` iff
  `u` is a.e. constant.
* `PDEResLib.MemBV.eLpNorm_sub_setAverage_le_of_forall_memWkp`: a Poincaré inequality for
  `W^{1,1}(Ω; F)`, with the mean over any `S ⊆ Ω` with `μ(S) > 0`, holds in `BV(Ω; F)` with the same
  constant.
* `PDEResLib.MemBV.eLpNorm_sub_setAverage_le_of_convex`: on a bounded convex `Ω`,
  `‖u - ⨍_S u‖_{L¹(Ω)} ≤ C Dⁿ μ(S)^{-(1-1/n)} |Du|(Ω)` with an explicit constant, and
  `PDEResLib.MemBV.eLpNorm_le_of_convex_of_ae_eq_zero` for `u = 0` on `S`.
* `PDEResLib.MemBV.exists_eLpNorm_sub_average_le_ball`: `‖u - ⨍_B u‖_{L¹(B)} ≤ C r |Du|(B)` on all
  balls `B` of radius `r`, with `C` independent of the ball.
* `PDEResLib.MemBV.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary` and, in the critical
  norm, `PDEResLib.MemBV.exists_eLpNorm_sobolevConjugate_sub_setAverage_le`: the
  **Sobolev–Poincaré inequality** `‖u - ⨍_Ω u‖_{L^{n/(n-1)}(Ω)} ≤ C |Du|(Ω)` on bounded connected
  Lipschitz domains (Evans–Gariepy §5.6, Theorem 1).
-/

open MeasureTheory TopologicalSpace Filter Topology Set Module Metric
open scoped ENNReal NNReal RealInnerProductSpace Distributions

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Functions of zero variation -/

/-- A locally integrable function with `|Du|(Ω) = 0` has weak differential `0`. -/
theorem hasWeakFDeriv_zero_of_variation_eq_zero {u : E → F} (hu : LocallyIntegrableOn u Ω μ)
    (h : variation μ Ω u = 0) : HasWeakFDeriv μ Ω u (0 : E → E →L[ℝ] F) := by
  refine ⟨(locallyIntegrable_const (0 : E →L[ℝ] F)).locallyIntegrableOn _,
    fun v ↦ ⟨hu, (locallyIntegrable_const (0 : F)).locallyIntegrableOn _, fun φ ↦ ?_⟩⟩
  have e0 : ∀ x, φ x • (0 : E → E →L[ℝ] F) x v = 0 := fun x ↦ smul_zero _
  simp only [e0, integral_zero, neg_zero]
  refine ext_inner_left ℝ fun w ↦ ?_
  set A : HSHom E F := HSHom.ofCLM E F ((innerSL ℝ v).smulRight w)
  let Φ : 𝓓(Ω, HSHom E F) := ⟨fun x ↦ φ x • A, φ.contDiff.smul contDiff_const,
    φ.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans φ.tsupport_subset⟩
  have hΦ : ∀ x, fieldDiv Φ x = fderiv ℝ φ x v • w := fun x ↦ by
    have hd : DifferentiableAt ℝ φ x := φ.contDiff.differentiable (by simp) x
    have hz : fieldDiv (fun _ : E ↦ A) x = 0 := by simp [fieldDiv]
    change fieldDiv (fun y ↦ φ y • A) x = _
    rw [fieldDiv_smul hd (differentiableAt_const _), hz, smul_zero, zero_add, HSHom.eval_ofCLM,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
  obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
  have h0 := ofReal_abs_integral_inner_fieldDiv_le (u := u) (μ := μ) Φ hC
  rw [h, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  have h1 : ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ = 0 := abs_nonpos_iff.1 h0
  have hi : IntegrableOn (fun x ↦ fderiv ℝ φ x v • u x) Ω μ :=
    (integrable_fderiv_testFunction_smul φ v hu).integrableOn
  rw [inner_zero_right, ← integral_inner hi, ← h1]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [hΦ, real_inner_smul_right, real_inner_smul_right, real_inner_comm]

/-- **Constancy theorem in `BV`**: on a connected open set `Ω`, a locally integrable `u` has
`|Du|(Ω) = 0` iff it is a.e. equal to a constant. -/
theorem variation_eq_zero_iff_exists_ae_eq_const (hΩ : IsPreconnected (Ω : Set E)) {u : E → F}
    (hu : LocallyIntegrableOn u Ω μ) :
    variation μ Ω u = 0 ↔ ∃ c : F, u =ᵐ[μ.restrict Ω] fun _ ↦ c := by
  refine ⟨fun h ↦ exists_ae_eq_const_of_hasWeakFDeriv_zero hΩ
    (hasWeakFDeriv_zero_of_variation_eq_zero hu h), fun ⟨c, hc⟩ ↦ ?_⟩
  rw [variation_congr_ae hc, variation_const]

/-! ### From `W^{1,1}` to `BV` -/

/-- **Passage of Poincaré inequalities from `W^{1,1}` to `BV`**: if `μ(Ω) < ∞`, `S ⊆ Ω` with
`μ(S) > 0`, and `‖g - ⨍_S g‖_{L¹(Ω)} ≤ C |Dg|(Ω)` for all `g ∈ W^{1,1}(Ω; F)`, then the same holds
for all `u ∈ BV(Ω; F)`. -/
theorem MemBV.eLpNorm_sub_setAverage_le_of_forall_memWkp (hΩ : μ Ω ≠ ⊤) {S : Set E}
    (hSΩ : S ⊆ Ω) (hS0 : μ S ≠ 0) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ g : E → F, MemWkp μ Ω 1 1 g →
      eLpNorm (fun x ↦ g x - ⨍ y in S, g y ∂μ) 1 (μ.restrict Ω) ≤ C * variation μ Ω g)
    {u : E → F} (hu : MemBV μ Ω u) :
    eLpNorm (fun x ↦ u x - ⨍ y in S, u y ∂μ) 1 (μ.restrict Ω) ≤ C * variation μ Ω u := by
  obtain ⟨g, -, hgW, hg1, hgV⟩ := hu.exists_memWkp_tendsto_variation
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ.lt_top⟩
  have hle : μ.restrict S ≤ μ.restrict Ω := Measure.restrict_mono hSΩ le_rfl
  have hSr : μ.real S ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨hS0, ((measure_mono hSΩ).trans_lt hΩ.lt_top).ne⟩
  -- the means converge
  have havg : ∀ n, ‖(⨍ y in S, g n y ∂μ) - ⨍ y in S, u y ∂μ‖ₑ ≤
      ‖(μ.real S)⁻¹‖ₑ * eLpNorm (g n - u) 1 (μ.restrict Ω) := fun n ↦ by
    have h1 : IntegrableOn (g n) S μ := (memLp_one_iff_integrable.1 (hgW n).memLp).mono_measure hle
    have h2 : IntegrableOn u S μ := (memLp_one_iff_integrable.1 hu.memLp).mono_measure hle
    have hm := ((hgW n).memLp.sub hu.memLp).aestronglyMeasurable
    rw [setAverage_eq, setAverage_eq, ← smul_sub, ← integral_sub h1 h2, eNorm_smul,
      eLpNorm_one_eq_lintegral_eNorm hm]
    gcongr
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono' hle le_rfl)
  have hlim : Tendsto (fun n ↦ (1 + ‖(μ.real S)⁻¹‖ₑ * μ Ω) * eLpNorm (g n - u) 1 (μ.restrict Ω) +
      C * variation μ Ω (g n)) atTop (𝓝 ((1 + ‖(μ.real S)⁻¹‖ₑ * μ Ω) * 0 + C * variation μ Ω u)) :=
    (ENNReal.Tendsto.const_mul hg1 (.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top eNorm_ne_top hΩ⟩))).add (ENNReal.Tendsto.const_mul hgV (.inr hC))
  rw [mul_zero, zero_add] at hlim
  refine ge_of_tendsto' hlim fun n ↦ ?_
  set a := ⨍ y in S, u y ∂μ
  set b := ⨍ y in S, g n y ∂μ
  have e : (fun x ↦ u x - a) =
      (fun x ↦ g n x - b) - (g n - u) + fun _ ↦ b - a := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  calc eLpNorm (fun x ↦ u x - a) 1 (μ.restrict Ω)
      ≤ eLpNorm ((fun x ↦ g n x - b) - (g n - u)) 1 (μ.restrict Ω) +
          eLpNorm (fun _ : E ↦ b - a) 1 (μ.restrict Ω) := by rw [e]; exact eLpNorm_add_le le_rfl
    _ ≤ (C * variation μ Ω (g n) + eLpNorm (g n - u) 1 (μ.restrict Ω)) +
          ‖(μ.real S)⁻¹‖ₑ * eLpNorm (g n - u) 1 (μ.restrict Ω) * μ Ω := by
        gcongr
        · exact (eLpNorm_sub_le le_rfl).trans (add_le_add (h _ (hgW n)) le_rfl)
        · rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const, lintegral_const,
            Measure.restrict_apply_univ]
          gcongr
          exact havg n
    _ = _ := by ring

/-! ### Convex domains -/

/-- **Poincaré inequality in `BV` with the mean over a subset, explicit constant**: for `Ω` open and
convex of diameter at most `D` and `S ⊆ Ω` with `μ(S) > 0`,
`‖u - ⨍_S u‖_{L¹(Ω)} ≤ C Dⁿ μ(S)^{-(1 - 1/n)} |Du|(Ω)` with `C = 2 (n μ(B(0,1)) + 2) / n`. -/
theorem MemBV.eLpNorm_sub_setAverage_le_of_convex (hn : 0 < finrank ℝ E)
    (hconv : Convex ℝ (Ω : Set E)) {D : ℝ}
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) {S : Set E} (hSΩ : S ⊆ Ω)
    (hS0 : μ S ≠ 0) {u : E → F} (hu : MemBV μ Ω u) :
    eLpNorm (fun x ↦ u x - ⨍ y in S, u y ∂μ) 1 (μ.restrict Ω) ≤
      ENNReal.ofReal (2 * (finrank ℝ E * μ.real (ball (0 : E) 1) + 2) / finrank ℝ E *
          D ^ finrank ℝ E) *
        μ S ^ (-(1 - 1 / (finrank ℝ E : ℝ))) * variation μ Ω u := by
  have hb : Bornology.IsBounded (Ω : Set E) :=
    isBounded_iff.2 ⟨D, fun x hx y hy ↦ by rw [dist_eq_norm]; exact hdiam x hx y hy⟩
  have hSt : μ S ≠ ⊤ := ((measure_mono hSΩ).trans_lt hb.measure_lt_top).ne
  refine hu.eLpNorm_sub_setAverage_le_of_forall_memWkp hb.measure_lt_top.ne hSΩ hS0
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_ne_zero hS0 hSt))
    fun g hg ↦ ?_
  refine (hg.eLpNorm_sub_setAverage_le hn hconv hdiam hSΩ hS0 le_rfl).trans ?_
  gcongr
  rw [eLpNorm_weakFDeriv]
  exact hg.eLpNorm_weakIteratedFDeriv_one_le_variation

/-- **Poincaré inequality in `BV` for functions vanishing on a set `Z` of positive measure** in a
convex `Ω` of diameter at most `D`:
`‖u‖_{L¹(Ω)} ≤ C Dⁿ μ(Z)^{-(1 - 1/n)} |Du|(Ω)` with `C = 2 (n μ(B(0,1)) + 2) / n`. -/
theorem MemBV.eLpNorm_le_of_convex_of_ae_eq_zero (hn : 0 < finrank ℝ E)
    (hconv : Convex ℝ (Ω : Set E)) {D : ℝ}
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) {Z : Set E} (hZΩ : Z ⊆ Ω)
    (hZ0 : μ Z ≠ 0) {u : E → F} (hu : MemBV μ Ω u) (hu0 : ∀ᵐ x ∂μ.restrict Z, u x = 0) :
    eLpNorm u 1 (μ.restrict Ω) ≤
      ENNReal.ofReal (2 * (finrank ℝ E * μ.real (ball (0 : E) 1) + 2) / finrank ℝ E *
          D ^ finrank ℝ E) *
        μ Z ^ (-(1 - 1 / (finrank ℝ E : ℝ))) * variation μ Ω u := by
  have h := hu.eLpNorm_sub_setAverage_le_of_convex hn hconv hdiam hZΩ hZ0
  rw [average_congr hu0, average_zero, funext fun x ↦ sub_zero (u x)] at h
  exact h

variable (μ F) in
/-- **Poincaré inequality in `BV` on balls**: there is `C`, depending only on `E` and `μ`, with
`‖u - ⨍_B u‖_{L¹(B)} ≤ C r |Du|(B)` for all balls `B` of radius `r > 0` and `u ∈ BV(B; F)`. -/
theorem MemBV.exists_eLpNorm_sub_average_le_ball (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ u : E → F,
      MemBV μ ⟨ball x₀ r, isOpen_ball⟩ u →
        eLpNorm (fun x ↦ u x - ⨍ y in ball x₀ r, u y ∂μ) 1 (μ.restrict (ball x₀ r)) ≤
          C * ENNReal.ofReal r * variation μ ⟨ball x₀ r, isOpen_ball⟩ u := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  set n := finrank ℝ E
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set K : ℝ := 2 * (n * μ.real (ball (0 : E) 1) + 2) / n
  have hK : 0 ≤ K := by positivity
  have hω0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hωt : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  set s : ℝ := -(1 - 1 / (n : ℝ))
  have hωs : μ (ball (0 : E) 1) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hω0 hωt
  refine ⟨(ENNReal.ofReal (K * 2 ^ n) * μ (ball (0 : E) 1) ^ s).toNNReal, fun x₀ r hr u hu ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωs)]
  have h := hu.eLpNorm_sub_setAverage_le_of_convex hn (convex_ball x₀ r) (D := 2 * r)
    (fun x hx y hy ↦ by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right x y x₀, mem_ball.1 hx, mem_ball.1 hy]) subset_rfl
    (measure_ball_pos μ x₀ hr).ne'
  refine h.trans (le_of_eq ?_)
  congr 1
  have hrs : ENNReal.ofReal (r ^ n) ^ s = ENNReal.ofReal (r ^ (n * s)) := by
    rw [ENNReal.ofReal_rpow_of_pos (pow_pos hr _), ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  change ENNReal.ofReal (K * (2 * r) ^ n) * μ (ball x₀ r) ^ s = _
  rw [Measure.addHaar_ball μ x₀ hr.le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hωt, hrs, mul_right_comm, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have : r ^ n * r ^ (n * s) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    conv_rhs => rw [← Real.rpow_one r]
    congr 1
    simp only [s]
    field_simp
    ring
  rw [mul_pow, ← mul_assoc, mul_assoc _ (r ^ n), this]

/-! ### Lipschitz domains -/

variable (μ F) in
/-- **Poincaré inequality in `BV`** on a bounded connected Lipschitz domain:
`‖u - ⨍_Ω u‖_{L¹(Ω)} ≤ C |Du|(Ω)`. -/
theorem MemBV.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsPreconnected (Ω : Set E)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : E → F, MemBV μ Ω u →
      eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) 1 (μ.restrict Ω) ≤ C * variation μ Ω u := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | hne
  · refine ⟨0, ENNReal.zero_lt_top, fun u _ ↦ ?_⟩
    simp [hΩe]
  obtain ⟨C, -, h⟩ :=
    PDEResLib.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary (μ := μ) (F := F)
    (p := 1) hL hΩb hΩc
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun u hu ↦
    hu.eLpNorm_sub_setAverage_le_of_forall_memWkp hΩb.measure_lt_top.ne subset_rfl
      (Ω.isOpen.measure_ne_zero μ hne) ENNReal.ofReal_ne_top fun g hg ↦ (h g hg).trans ?_⟩
  gcongr
  exact hg.eLpNorm_weakIteratedFDeriv_one_le_variation

variable (μ F) in
/-- **The Sobolev–Poincaré inequality in `BV`** on a bounded connected Lipschitz domain,
`n = dim E ≥ 2`: `‖u - ⨍_Ω u‖_{L^{n/(n-1)}(Ω)} ≤ C |Du|(Ω)`. -/
theorem MemBV.exists_eLpNorm_sobolevConjugate_sub_setAverage_le
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsPreconnected (Ω : Set E)) (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : E → F, MemBV μ Ω u →
      eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) ≤
        C * variation μ Ω u := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  obtain ⟨C₁, hC₁, h₁⟩ :=
    (hL.hasConeCondition hΩb).exists_eLpNorm_sobolevConjugate_le_variation (μ := μ) F hn
  obtain ⟨C₂, hC₂, h₂⟩ :=
    MemBV.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary μ F hL hΩb hΩc
  refine ⟨C₁ * (C₂ + 1), ENNReal.mul_lt_top hC₁ (ENNReal.add_lt_top.2 ⟨hC₂, ENNReal.one_lt_top⟩),
    fun u hu ↦ ?_⟩
  set c := ⨍ y in Ω, u y ∂μ
  have hV : variation μ Ω (fun x ↦ u x - c) = variation μ Ω u := by
    simpa only [sub_eq_add_neg] using variation_add_const hu.locallyIntegrableOn (-c)
  have hw : MemBV μ Ω (fun x ↦ u x - c) := ⟨hu.memLp.sub (memLp_const c), hV.trans_lt hu.2⟩
  calc _ ≤ C₁ * (eLpNorm (fun x ↦ u x - c) 1 (μ.restrict Ω) + variation μ Ω fun x ↦ u x - c) :=
        h₁ _ hw
    _ ≤ C₁ * (C₂ * variation μ Ω u + variation μ Ω u) := by
        rw [hV]
        gcongr
        exact h₂ u hu
    _ = _ := by ring

end PDEResLib
