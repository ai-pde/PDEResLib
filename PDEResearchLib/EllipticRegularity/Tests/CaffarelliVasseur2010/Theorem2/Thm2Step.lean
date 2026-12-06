import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2Reframe
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2BMO
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2Prop9

/-!
# Theorem 2, helpers: one step of the moving-frame iteration (§7, Steps 1–2)

`Good Θ V M Cv C₀` collects what is kept along the iteration for a rescaled solution `Θ` with
drift `V` (unit scale): `|Θ| ≤ M`, `Θ(s) ∈ L²`, `‖V(s)‖_{BMO(B₃)} ≤ Cv` and `|⨍_{B₂} V(s)| ≤ C₀` for
`s ∈ (−1, 0]`, a (qualitative) `L¹(B₃)` bound on `V` for all `s`, and the localized energy
inequalities with drift for `±Θ` on `(−1, 0] × box 3`.

`good_step`: the frame `Y(σ) = −∫_σ^0 ρ ⨍_{B_{2ρ}} V(ρ·)` (centre frozen at `0`, so no ODE is
needed: by John–Nirenberg `|Y| ≤ ρ Λ`, `Λ = C₀ + K ρ^{−1/2} Cv`, is small) gives the rescaled pair
`Θ'(σ, y) = Θ(ρσ, Y(σ) + ρy)`, `V'(σ, y) = V(ρσ, Y(σ) + ρy) − Y'(σ)/ρ`, which is again `Good`
with the same constants, when `ρ` is small and `C₀` large (`hmean`, `hnest`).

`good_localEnergy`: Proposition 5 for `Good` pairs; `ext_reframe_mem`: the cylinder `Q*₁` of the
new frame lies in `Q*_{1/16}` of the old one.
-/

open MeasureTheory PDEResLib Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### Small helpers -/

theorem memBMOOn_mono {Ω Ω' : Set E} {f : E → E} (hf : BMO.MemBMOOn Ω f) (h : Ω' ⊆ Ω) :
    BMO.MemBMOOn Ω' f where
  integrableOn c r hr hQ := hf.integrableOn c r hr (hQ.trans h)
  seminormOn_lt_top := (BMO.seminormOn_mono h).trans_lt hf.seminormOn_lt_top

theorem map_affine_volume {r : ℝ} (hr : 0 < r) (c : E) :
    Measure.map (fun y : E => c + r • y) volume = ENNReal.ofReal |(r ^ N)⁻¹| • volume := by
  show Measure.map ((fun x => c + x) ∘ fun x => r • x) volume = _
  rw [← Measure.map_map (measurable_const_add c) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr.ne', Measure.map_smul, map_add_left_eq_self,
    finrank_euclideanSpace_fin]

/-- `f ∈ L²` gives `f(c + r ·) ∈ L²`. -/
theorem memLp_comp_affine {r : ℝ} (hr : 0 < r) (c : E) {f : E → ℝ} (hf : MemLp f 2) :
    MemLp (fun y => f (c + r • y)) 2 := by
  have h : MemLp f 2 (Measure.map (fun y : E => c + r • y) volume) := by
    rw [map_affine_volume hr c]; exact hf.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map (by fun_prop)

/-- `‖x‖ₑ ≤ ofReal a * ofReal b` gives `‖x‖ ≤ a b`. -/
theorem norm_le_of_enorm_le {F : Type*} [NormedAddCommGroup F] {x : F} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : ‖x‖ₑ ≤ ENNReal.ofReal a * ENNReal.ofReal b) : ‖x‖ ≤ a * b := by
  rw [← ENNReal.ofReal_mul ha, ← ofReal_norm_eq_enorm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hb)).1 h

theorem abs_apply_le_norm (x : E) (i : Fin N) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- `cube c s ⊆ cube 0 S` when `‖c‖ + s ≤ S`. -/
theorem cube_subset_cube_zero {c : E} {s S : ℝ} (h : ‖c‖ + s ≤ S) :
    BMO.cube c s ⊆ BMO.cube 0 S := fun x hx => by
  rw [mem_cube_zero_iff]
  intro i
  have h1 : |x i - c i| < s := hx i
  have h2 := abs_apply_le_norm c i
  calc |x i| = |c i + (x i - c i)| := by ring_nf
    _ ≤ |c i| + |x i - c i| := abs_add_le _ _
    _ < ‖c‖ + s := by linarith
    _ ≤ S := h

/-! ### The standing conditions -/

/-- The conditions kept along the iteration (unit scale). -/
structure Good (Θ : ℝ → E → ℝ) (V : ℝ → E → E) (M Cv C₀ : ℝ) : Prop where
  meas : Measurable (Function.uncurry Θ)
  memLp : ∀ s, MemLp (Θ s) 2
  bdd : ∀ s, ∀ᵐ y, |Θ s y| ≤ M
  vmeas : Measurable (Function.uncurry V)
  vL1 : ∃ C₁ : ℝ, ∀ s, ∫⁻ y in BMO.cube 0 3, ‖V s y‖ₑ ≤ ENNReal.ofReal C₁
  bmo : ∀ s ∈ Ioc (-1 : ℝ) 0, BMO.MemBMOOn (BMO.cube 0 3) (V s) ∧
    BMO.seminormOn (BMO.cube 0 3) (V s) ≤ ENNReal.ofReal Cv ∧
    ‖⨍ y in BMO.cube 0 2, V s y‖ₑ ≤ ENNReal.ofReal C₀
  drift : LocalEnergyDrift Θ V (-1) 0 3
  drift' : LocalEnergyDrift (fun s y => -Θ s y) V (-1) 0 3

/-- **Proposition 5 for `Good` pairs.** -/
theorem good_localEnergy (hN : 2 ≤ N) {Cv C₀ : ℝ} (hCv : 0 ≤ Cv) (hC₀ : 0 ≤ C₀) :
    ∃ Φ : ℝ, 0 < Φ ∧ ∀ {Θ : ℝ → E → ℝ} {V : ℝ → E → E} {M : ℝ}, Good Θ V M Cv C₀ →
      LocalEnergy Φ Θ (-1) 0 1 ∧ LocalEnergy Φ (fun s y => -Θ s y) (-1) 0 1 := by
  obtain ⟨Φ, hΦ, h5⟩ := proposition5 N hN (Cv + C₀)
  refine ⟨Φ, hΦ, fun {Θ V M} hG => ?_⟩
  have hb : ∀ t ∈ Ioc (-1 : ℝ) 0, BMO.MemBMOOn (BMO.cube 0 2) (V t) ∧
      BMO.seminormOn (BMO.cube 0 2) (V t) + ‖⨍ x in BMO.cube 0 2, V t x‖ₑ ≤
        ENNReal.ofReal (Cv + C₀) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hG.bmo t ht
    have hsub : BMO.cube (0 : E) 2 ⊆ BMO.cube 0 3 := BMO.cube_mono 0 (by norm_num)
    refine ⟨memBMOOn_mono h1 hsub, ?_⟩
    rw [ENNReal.ofReal_add hCv hC₀]
    exact add_le_add ((BMO.seminormOn_mono hsub).trans h2) h3
  have hθ' : ∀ t, MemLp (fun x => -Θ t x) 2 := fun t => (hG.memLp t).neg
  exact ⟨(h5 Θ V (-1) 0 hG.meas hG.vmeas hG.memLp hb (hG.drift.mono le_rfl le_rfl (by norm_num))).mono
      le_rfl le_rfl le_rfl (by norm_num),
    (h5 (fun s y => -Θ s y) V (-1) 0 (by exact hG.meas.neg) hG.vmeas hθ' hb (hG.drift'.mono le_rfl le_rfl (by norm_num))).mono
      le_rfl le_rfl le_rfl (by norm_num)⟩

/-- The John–Nirenberg comparison of means over nested cubes, with constant `K`. -/
def JNMean (N : ℕ) (K : ℝ) : Prop :=
  ∀ (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (c c' : EuclideanSpace ℝ (Fin N))
    (s s' : ℝ), 0 < s → 0 < s' → BMO.cube c' s' ⊆ BMO.cube c s → BMO.MemBMOOn (BMO.cube c s) f →
    ‖(⨍ y in BMO.cube c' s', f y) - ⨍ y in BMO.cube c s, f y‖ₑ ≤
      ENNReal.ofReal (K * √(s / s')) * BMO.seminormOn (BMO.cube c s) f

theorem norm_le_add_norm_sub' (a b : E) : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
  simpa using norm_add_le (a - b) b

set_option maxHeartbeats 1000000 in
/-- **One step of the iteration**: the rescaled pair in the frozen-centre frame is again `Good`. -/
theorem good_step {K : ℝ} (hK : 0 < K) (hJN : JNMean N K) {M Cv C₀ ρ : ℝ} (hCv : 0 ≤ Cv)
    (hC₀ : 0 ≤ C₀) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hnest : ρ * (C₀ + K * √(1 / ρ) * Cv) ≤ 1 / 32)
    (hmean : 2 * (K * √((2 * ρ + ρ * (C₀ + K * √(1 / ρ) * Cv)) / (2 * ρ)) * Cv) ≤ C₀)
    {Θ : ℝ → E → ℝ} {V : ℝ → E → E} (hG : Good Θ V M Cv C₀) :
    ∃ Y : ℝ → E, Continuous Y ∧ Y 0 = 0 ∧
      (∀ σ ∈ Icc (-1 : ℝ) 0, ‖Y σ‖ ≤ ρ * (C₀ + K * √(1 / ρ) * Cv) * |σ|) ∧
      (∀ σ, ‖Y σ‖ ≤ ρ * (C₀ + K * √(1 / ρ) * Cv)) ∧
      ∃ V' : ℝ → E → E, Good (reframe 0 ρ Y Θ) V' M Cv C₀ := by
  set Λ := C₀ + K * √(1 / ρ) * Cv with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set Q := BMO.cube (0 : E) (2 * ρ) with hQ
  set avg : ℝ → E := fun σ => ⨍ y in Q, V (ρ * σ) y with havg
  have havgm : Measurable avg := by
    have hF : Measurable fun p : ℝ × E => V (ρ * p.1) p.2 :=
      hG.vmeas.comp ((measurable_fst.const_mul ρ).prodMk measurable_snd)
    have hI := (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable
    simp only [havg, setAverage_eq]
    exact hI.const_smul ((volume.real Q)⁻¹ : ℝ)
  have hsub23 : BMO.cube (0 : E) 2 ⊆ BMO.cube 0 3 := BMO.cube_mono 0 (by norm_num)
  have havgb : ∀ σ ∈ Icc (-1 : ℝ) 0, ‖avg σ‖ ≤ Λ := by
    intro σ hσ
    have hs : ρ * σ ∈ Ioc (-1 : ℝ) 0 := ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
    obtain ⟨h1, h2, h3⟩ := hG.bmo _ hs
    have hQ2 : Q ⊆ BMO.cube 0 2 := BMO.cube_mono 0 (by linarith)
    have hj := hJN (V (ρ * σ)) 0 0 2 (2 * ρ) two_pos (by positivity) hQ2 (memBMOOn_mono h1 hsub23)
    have e : √(2 / (2 * ρ)) = √(1 / ρ) := by congr 1; field_simp
    rw [e] at hj
    have hj' : ‖avg σ - ⨍ y in BMO.cube 0 2, V (ρ * σ) y‖ ≤ K * √(1 / ρ) * Cv :=
      norm_le_of_enorm_le (by positivity) hCv
        (hj.trans (by gcongr; exact (BMO.seminormOn_mono hsub23).trans h2))
    have h3' : ‖⨍ y in BMO.cube 0 2, V (ρ * σ) y‖ ≤ C₀ := by
      rw [← ofReal_norm_eq_enorm] at h3; exact (ENNReal.ofReal_le_ofReal_iff hC₀).1 h3
    calc ‖avg σ‖ ≤ ‖avg σ - ⨍ y in BMO.cube 0 2, V (ρ * σ) y‖ + ‖⨍ y in BMO.cube 0 2, V (ρ * σ) y‖ :=
          norm_le_add_norm_sub' _ _
      _ ≤ K * √(1 / ρ) * Cv + C₀ := add_le_add hj' h3'
      _ = Λ := by rw [hΛ]; ring
  -- the frame velocity and the frame
  set m : ℝ → E := (Icc (-1 : ℝ) 0).indicator fun σ => ρ • avg σ with hmdef
  have hm : Measurable m := (havgm.const_smul ρ).indicator measurableSet_Icc
  have hmK : ∀ σ, ‖m σ‖ ≤ ρ * Λ := fun σ => by
    by_cases hσ : σ ∈ Icc (-1 : ℝ) 0
    · rw [hmdef, indicator_of_mem hσ, norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_le_mul_of_nonneg_left (havgb σ hσ) hρ.le
    · rw [hmdef, indicator_of_notMem hσ, norm_zero]; positivity
  have hm0 : ∀ σ, σ ∉ Icc (-1 : ℝ) 0 → m σ = 0 := fun σ hσ => by
    rw [hmdef, indicator_of_notMem hσ]
  have hmi := integrable_of_bounded_support hm hmK hm0
  set X₀ : E := -∫ σ in (-1 : ℝ)..0, m σ with hX₀
  set Y := primitive X₀ (-1) m with hYdef
  have hYc : Continuous Y := continuous_primitive hmi X₀ (-1)
  have hYeq : ∀ σ, Y σ = -∫ τ in σ..0, m τ := fun σ => by
    simp only [hYdef, primitive, hX₀]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := σ) hmi.intervalIntegrable
      hmi.intervalIntegrable]
    abel
  have hY0 : Y 0 = 0 := by rw [hYeq]; simp
  have hYs : ∀ σ ∈ Icc (-1 : ℝ) 0, ‖Y σ‖ ≤ ρ * Λ * |σ| := fun σ hσ => by
    rw [hYeq, norm_neg]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ) (b := 0)
      (fun τ _ => hmK τ)
    rwa [show |(0 : ℝ) - σ| = |σ| by rw [zero_sub, abs_neg]] at this
  have hYb : ∀ σ, ‖Y σ‖ ≤ ρ * Λ := fun σ => by
    have hρΛ : 0 ≤ ρ * Λ := by positivity
    rcases le_or_gt σ (-1) with h | h
    · rw [show Y σ = Y (-1) by
        rw [hYdef, primitive_eq_of_le hm0 X₀ h, primitive_eq_of_le hm0 X₀ le_rfl]]
      refine (hYs _ ⟨le_rfl, by norm_num⟩).trans ?_
      norm_num
    rcases le_or_gt σ 0 with h' | h'
    · refine (hYs σ ⟨h.le, h'⟩).trans ?_
      have : |σ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    · rw [show Y σ = Y 0 by rw [hYdef, primitive_eq_of_ge hmi hm0 X₀ h'.le], hY0, norm_zero]
      exact hρΛ
  have hYsmall : ∀ σ, ‖Y σ‖ ≤ 1 / 32 := fun σ => (hYb σ).trans hnest
  refine ⟨Y, hYc, hY0, hYs, hYb, reframeDrift 0 ρ Y m V, ?_⟩
  have hV' : ∀ σ, reframeDrift 0 ρ Y m V σ = fun y => V (ρ * σ) (Y σ + ρ • y) - ρ⁻¹ • m σ :=
    fun σ => by funext y; simp [reframeDrift]
  have hΘ' : ∀ σ, reframe 0 ρ Y Θ σ = fun y => Θ (ρ * σ) (Y σ + ρ • y) :=
    fun σ => by funext y; simp [reframe]
  have hcube3 : ∀ σ, BMO.cube (Y σ) (ρ * 3) ⊆ BMO.cube 0 3 := fun σ =>
    cube_subset_cube_zero (by linarith [hYsmall σ])
  obtain ⟨C₁, hC₁⟩ := hG.vL1
  set C₁' := max C₁ 0
  have hC₁' : ∀ s, ∫⁻ y in BMO.cube 0 3, ‖V s y‖ₑ ≤ ENNReal.ofReal C₁' := fun s =>
    (hC₁ s).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hbox : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ i, |Y s i| + ρ * (3 + 1) ≤ 3 := fun s _ i => by
    linarith [abs_apply_le_norm (Y s) i, hYsmall s]
  refine ⟨measurable_reframe hYc.measurable hG.meas, fun σ => ?_, fun σ => ?_,
    measurable_reframeDrift hYc.measurable hm hG.vmeas, ?_, fun σ hσ => ?_, ?_, ?_⟩
  · rw [hΘ']; exact memLp_comp_affine hρ (Y σ) (hG.memLp _)
  · rw [hΘ']; exact ae_comp_affine hρ.ne' (Y σ) (hG.bdd _)
  · -- the `L¹` bound
    refine ⟨(ρ ^ N)⁻¹ * C₁' + 6 ^ N * Λ, fun σ => ?_⟩
    rw [hV']
    have h1 : ∫⁻ y in BMO.cube 0 3, ‖V (ρ * σ) (Y σ + ρ • y)‖ₑ ≤
        ENNReal.ofReal ((ρ ^ N)⁻¹ * C₁') := by
      rw [setLIntegral_cube_affine hρ (Y σ) 0 3 (fun x => ‖V (ρ * σ) x‖ₑ), smul_zero, add_zero,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
      gcongr
      exact (lintegral_mono_set (hcube3 σ)).trans (hC₁' _)
    have h2 : ‖ρ⁻¹ • m σ‖ₑ ≤ ENNReal.ofReal Λ := by
      rw [← ofReal_norm_eq_enorm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le]
      calc ρ⁻¹ * ‖m σ‖ ≤ ρ⁻¹ * (ρ * Λ) := mul_le_mul_of_nonneg_left (hmK σ) (by positivity)
        _ = Λ := by field_simp
    calc ∫⁻ y in BMO.cube 0 3, ‖V (ρ * σ) (Y σ + ρ • y) - ρ⁻¹ • m σ‖ₑ
        ≤ ∫⁻ y in BMO.cube 0 3, (‖V (ρ * σ) (Y σ + ρ • y)‖ₑ + ENNReal.ofReal Λ) :=
          lintegral_mono fun y => (enorm_sub_le).trans (add_le_add le_rfl h2)
      _ = (∫⁻ y in BMO.cube 0 3, ‖V (ρ * σ) (Y σ + ρ • y)‖ₑ) +
            volume (BMO.cube (0 : E) 3) * ENNReal.ofReal Λ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const,
            mul_comm (ENNReal.ofReal Λ)]
      _ ≤ ENNReal.ofReal ((ρ ^ N)⁻¹ * C₁') + ENNReal.ofReal (6 ^ N) * ENNReal.ofReal Λ := by
          rw [BMO.volume_cube _ (by norm_num : (0 : ℝ) ≤ 3), show (2 * 3 : ℝ) = 6 by norm_num]
          exact add_le_add h1 le_rfl
      _ = ENNReal.ofReal ((ρ ^ N)⁻¹ * C₁' + 6 ^ N * Λ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
  · -- BMO and the mean
    have hσI : σ ∈ Icc (-1 : ℝ) 0 := ⟨hσ.1.le, hσ.2⟩
    have hs : ρ * σ ∈ Ioc (-1 : ℝ) 0 := ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
    obtain ⟨h1, h2, h3⟩ := hG.bmo _ hs
    have hB := memBMOOn_cube_affine hρ (Y σ) (hcube3 σ) h1
    rw [hV']
    refine ⟨memBMOOn_sub_const hB _, ?_, ?_⟩
    · rw [seminormOn_sub_const hB.integrableOn]
      exact (seminormOn_cube_affine_le hρ (Y σ) (hcube3 σ) _).trans h2
    · have hint : IntegrableOn (fun y => V (ρ * σ) (Y σ + ρ • y)) (BMO.cube 0 2) :=
        hB.integrableOn 0 2 two_pos hsub23
      rw [setAverage_sub_const (BMO.volume_cube_pos _ two_pos).ne' (BMO.volume_cube_ne_top _ _) hint,
        setAverage_cube_affine hρ (Y σ) 0 two_pos, smul_zero, add_zero]
      have hmσ : ρ⁻¹ • m σ = avg σ := by
        rw [hmdef, indicator_of_mem hσI, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      rw [hmσ, mul_comm ρ 2]
      set S := 2 * ρ + ρ * Λ with hS
      have hS3 : S ≤ 3 := by rw [hS]; nlinarith
      have hSpos : 0 < S := by positivity
      have hBS : BMO.MemBMOOn (BMO.cube 0 S) (V (ρ * σ)) :=
        memBMOOn_mono h1 (BMO.cube_mono 0 hS3)
      have hsemS : BMO.seminormOn (BMO.cube 0 S) (V (ρ * σ)) ≤ ENNReal.ofReal Cv :=
        (BMO.seminormOn_mono (BMO.cube_mono 0 hS3)).trans h2
      have hQ1 : BMO.cube (Y σ) (2 * ρ) ⊆ BMO.cube 0 S :=
        cube_subset_cube_zero (by rw [hS]; linarith [hYb σ])
      have hQ2 : Q ⊆ BMO.cube 0 S := BMO.cube_mono 0 (by rw [hS]; nlinarith)
      have j1 := norm_le_of_enorm_le (by positivity) hCv
        ((hJN (V (ρ * σ)) 0 (Y σ) S (2 * ρ) hSpos (by positivity) hQ1 hBS).trans
          (mul_le_mul' le_rfl hsemS))
      have j2 := norm_le_of_enorm_le (by positivity) hCv
        ((hJN (V (ρ * σ)) 0 0 S (2 * ρ) hSpos (by positivity) hQ2 hBS).trans
          (mul_le_mul' le_rfl hsemS))
      rw [← ofReal_norm_eq_enorm]
      refine ENNReal.ofReal_le_ofReal ?_
      refine le_trans ?_ hmean
      calc ‖(⨍ y in BMO.cube (Y σ) (2 * ρ), V (ρ * σ) y) - avg σ‖
          ≤ ‖(⨍ y in BMO.cube (Y σ) (2 * ρ), V (ρ * σ) y) - ⨍ y in BMO.cube 0 S, V (ρ * σ) y‖ +
            ‖avg σ - ⨍ y in BMO.cube 0 S, V (ρ * σ) y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans
              (by rw [norm_sub_rev (⨍ y in BMO.cube 0 S, V (ρ * σ) y)])
        _ ≤ 2 * (K * √(S / (2 * ρ)) * Cv) := by
            have : avg σ = ⨍ y in Q, V (ρ * σ) y := rfl
            rw [this]; linarith
  · exact localEnergyDrift_reframe hG.drift hG.meas hG.bdd hG.vmeas hC₁' (t₀ := 0) hρ
      (by norm_num) (by linarith) (by norm_num) (by linarith) hm hmK hm0 X₀ hbox
  · exact localEnergyDrift_reframe hG.drift' (by exact hG.meas.neg)
      (fun t => (hG.bdd t).mono fun x hx => by rwa [abs_neg]) hG.vmeas hC₁' (t₀ := 0) hρ
      (by norm_num) (by linarith) (by norm_num) (by linarith) hm hmK hm0 X₀ hbox

end CaffarelliVasseur2010
