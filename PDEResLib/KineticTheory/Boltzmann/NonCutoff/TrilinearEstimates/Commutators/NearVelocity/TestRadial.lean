import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.RadialDensity

/-! # Radial bounds for the signed local commutator term -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "M₂" => Measure.prod (volume : Measure V) volume
local notation "Hnorm(" s ", " h ")" =>
  ‖(BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM h) :
    PDEResLib.BesselPotentialSpace V ℂ s 2)‖ₑ

/-- The relative power restricted to positive speeds of at most one. -/
def supportedRelativePower (a : ℝ) (p : V × V) : ℝ≥0∞ :=
  if ‖p.1 - p.2‖ ∈ Ioc 0 1 then ‖p.1 - p.2‖ₑ ^ a else 0

/-- Measurability of the supported relative power for the local commutator. -/
theorem measurable_supportedRelativePower (a : ℝ) : Measurable (supportedRelativePower a) :=
  Measurable.ite ((measurable_fst.sub measurable_snd).norm measurableSet_Ioc)
    ((measurable_fst.sub measurable_snd).eNorm.pow_const _) measurable_const

/-- The supported powers of the relative speed multiply by adding the exponents. -/
private theorem supportedRelativePower_mul (a b : ℝ) (p : V × V) :
    supportedRelativePower (a + b) p = supportedRelativePower a p * supportedRelativePower b p := by
  unfold supportedRelativePower
  split_ifs with hp
  · exact ENNReal.rpow_add _ _ (eNorm_pos.mpr (norm_pos_iff.mp hp.1)).ne' eNorm_ne_top
  · simp

/-- The nonsingular radial factor in the first Cauchy–Schwarz integral
for the local signed term, AMUXY JFA 2012, Proposition 3.13. -/
theorem exists_lintegral_supportedRelativePower_mul_sq_le {a : ℝ} (ha : -(3 / 2 : ℝ) < a) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (f g : S),
      (∫⁻ p : V × V, supportedRelativePower a p * ‖f p.2‖ₑ * ‖g p.1‖ₑ ^ 2 ∂M₂) ≤
        D * eLpNorm f 2 volume * (eLpNorm g 2 volume) ^ 2 := by
  let D := (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * a)) ^ (1 / 2 : ℝ)
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (lintegral_ball_norm_rpow_lt_top (volume : Measure V) (by
      simp [finrank_euclideanSpace]; linarith)).ne
  refine ⟨D, hD, fun f g ↦ ?_⟩
  have hm : Measurable (fun p : V × V ↦
      supportedRelativePower a p * ‖f p.2‖ₑ * ‖g p.1‖ₑ ^ 2) :=
    ((measurable_supportedRelativePower a).mul
      (f.continuous.measurable.comp measurable_snd).eNorm).mul
      ((g.continuous.measurable.comp measurable_fst).eNorm.pow_const 2)
  rw [lintegral_prod_symm _ hm.aemeasurable]
  refine (lintegral_mono (g := fun u ↦
    ‖f u‖ₑ * ∫⁻ v in closedBall u 1, ‖v - u‖ₑ ^ a * ‖g v‖ₑ ^ 2)
    fun u ↦ ?_).trans ?_
  · dsimp only
    rw [← lintegral_const_mul' _ _ eNorm_ne_top, ← lintegral_indicator measurableSet_closedBall]
    apply lintegral_mono
    intro v
    by_cases hv : ‖v - u‖ ∈ Ioc 0 1
    · rw [indicator_of_mem (mem_closedBall.mpr hv.2)]
      simp only [supportedRelativePower, ite_eq_left hv]
      exact le_of_eq (by ac_rfl)
    · simp only [supportedRelativePower, ite_eq_right hv, zero_mul]
      exact bot_le
  · rw [eLpNorm_two_sq (by fun_prop)]
    exact lintegral_localRadial_mul_partner_le a f.continuous.measurable
      (g.continuous.measurable.eNorm.pow_const 2)

/-- The product of the square roots of two supported powers has the mean exponent. -/
private theorem supportedRelativePower_half_mul (a b : ℝ) (p : V × V) :
    (supportedRelativePower a p) ^ (1 / 2 : ℝ) *
      (supportedRelativePower b p) ^ (1 / 2 : ℝ) =
        supportedRelativePower ((a + b) / 2) p := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← supportedRelativePower_mul]
  unfold supportedRelativePower
  split_ifs <;> simp [← ENNReal.rpow_mul, div_eq_mul_inv]

/-- The single radial displacement in the signed local commutator term
uses (r^{a+2}) in the (L²) factor and (r^a) in the Sobolev factor.
This yields the sharp sign-independent range in Proposition 3.13. -/
theorem exists_lintegral_supportedRelativePower_test_le {s a : ℝ}
    (ha : -3 < a) (ha' : a < -(3 / 2 : ℝ)) (hβ : -(3 / 2 : ℝ) < a + 2 * s) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g h : S,
      (∫⁻ p : V × V, supportedRelativePower (a + 1) p * ‖f p.2‖ₑ *
        ‖g p.1‖ₑ * ‖h p.1‖ₑ ∂M₂) ≤
          D * eLpNorm f 2 volume * eLpNorm g 2 volume * Hnorm(s, h) := by
  obtain ⟨A, hA, hA'⟩ := exists_lintegral_supportedRelativePower_mul_sq_le
    (a := a + 2) (by linarith)
  obtain ⟨B, hB, hB'⟩ := exists_lintegral_relative_power_test_sq_le ha ha'
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  refine ⟨A ^ q * B ^ q, by
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq hA)
      (ENNReal.rpow_ne_top_of_nonneg hq hB), fun f g h ↦ ?_⟩
  let X (p : V × V) := (supportedRelativePower (a + 2) p) ^ q * ‖f p.2‖ₑ ^ q * ‖g p.1‖ₑ
  let Y (p : V × V) := (supportedRelativePower a p) ^ q * ‖f p.2‖ₑ ^ q * ‖h p.1‖ₑ
  have hf := f.continuous.measurable
  have hg := g.continuous.measurable
  have hh := h.continuous.measurable
  have hX : Measurable X := (((measurable_supportedRelativePower _).pow_const _).mul
    ((hf.comp measurable_snd).eNorm.pow_const _)).mul (hg.comp measurable_fst).eNorm
  have hY : Measurable Y := (((measurable_supportedRelativePower _).pow_const _).mul
    ((hf.comp measurable_snd).eNorm.pow_const _)).mul (hh.comp measurable_fst).eNorm
  have hhalf (x : ℝ≥0∞) : x ^ q * x ^ q = x := by
    rw [← ENNReal.rpow_add_of_nonneg q q hq hq, show q + q = 1 by norm_num [q], ENNReal.rpow_one]
  have hsquare (x : ℝ≥0∞) : (x ^ q) ^ (2 : ℕ) = x := by
    rw [pow_two, hhalf]
  have hXY (p : V × V) :
      X p * Y p = supportedRelativePower (a + 1) p * ‖f p.2‖ₑ * ‖g p.1‖ₑ * ‖h p.1‖ₑ := by
    unfold X Y
    calc
      _ = ((supportedRelativePower (a + 2) p) ^ q * (supportedRelativePower a p) ^ q) *
          (‖f p.2‖ₑ ^ q * ‖f p.2‖ₑ ^ q) * ‖g p.1‖ₑ * ‖h p.1‖ₑ := by ac_rfl
      _ = _ := by
        rw [hhalf, supportedRelativePower_half_mul, show (a + 2 + a) / 2 = a + 1 by ring]
  have hX₂ : (∫⁻ p, X p ^ (2 : ℝ) ∂M₂) ≤
      A * eLpNorm f 2 volume * (eLpNorm g 2 volume) ^ 2 := by
    simpa only [X, ENNReal.rpow_ofNat, mul_pow, hsquare] using hA' f g
  have hY₂ : (∫⁻ p, Y p ^ (2 : ℝ) ∂M₂) ≤ B * eLpNorm f 2 volume * Hnorm(s, h) ^ 2 := by
    let t := -a / 2 - 3 / 4
    have hs : Hnorm(t, h) ≤ Hnorm(s, h) :=
      BesselPotentialSpace.enorm_le_enorm_of_le (by dsimp [t]; linarith)
        (BesselPotentialSpace.ofSchwartz _) (BesselPotentialSpace.ofSchwartz _) (by simp)
    refine le_trans ?_ ((hB' hf h).trans (mul_le_mul_right (pow_le_pow_left hs _) _))
    let W (p : V × V) := ‖h p.1‖ₑ ^ 2 * (‖p.1 - p.2‖ₑ ^ a * ‖f p.2‖ₑ)
    have hW : Measurable W := ((hh.comp measurable_fst).eNorm.pow_const _).mul
      (((measurable_fst.sub measurable_snd).eNorm.pow_const _).mul
        (hf.comp measurable_snd).eNorm)
    refine (lintegral_mono (g := W) fun p ↦ ?_).trans_eq ?_
    · simp only [Y, ENNReal.rpow_ofNat, mul_pow, hsquare, W]
      have hp : supportedRelativePower a p ≤ ‖p.1 - p.2‖ₑ ^ a := by
        unfold supportedRelativePower
        split_ifs <;> simp
      exact (mul_le_mul_left (mul_le_mul_left hp _) _).trans_eq (by ac_rfl)
    · rw [lintegral_prod _ hW.aemeasurable]
      refine lintegral_congr fun v ↦ lintegral_const_mul (‖h v‖ₑ ^ 2) ?_
      have hv : Measurable (fun u : V ↦ v - u) := measurable_const.sub measurable_id
      exact (hv.eNorm.pow_const a).mul hf.eNorm
  simp_rw [← hXY]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq M₂ Real.HolderConjugate.two_two
    hX.aemeasurable hY.aemeasurable).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hX₂ hq) (ENNReal.rpow_le_rpow hY₂ hq)).trans_eq ?_
  have hr (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ q = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [q]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq, hr]
  calc
    _ = A ^ q * B ^ q * (eLpNorm f 2 volume ^ q * eLpNorm f 2 volume ^ q) *
      eLpNorm g 2 volume * Hnorm(s, h) := by ac_rfl
    _ = _ := by rw [hhalf]

end KineticTheory.Boltzmann.AMUXY.JFA
