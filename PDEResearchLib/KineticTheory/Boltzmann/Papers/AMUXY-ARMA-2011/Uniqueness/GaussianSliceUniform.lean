import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceSobolev
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Uniform velocity bounds for a Gaussian exponent varying in a compact interval -/

open Bornology MeasureTheory PDEResLib Set TemperedDistribution FourierTransform
open scoped ContDiff ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

private def gaussianSchwartz (c : ℝ) (hc : 0 < c) : S :=
  let k := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * c)
  (Real.exp (-c) / k) • stdMaxwellianPowerRealSchwartz 3 (2 * c) (by positivity)

private theorem gaussianSchwartz_apply (c : ℝ) (hc : 0 < c) (v : V) :
    gaussianSchwartz c hc v = Real.exp (-(c * (1 + ‖v‖ ^ 2))) := by
  simpa only [gaussianSchwartz, SchwartzMap.smul_apply, smul_eq_mul,
    stdMaxwellianPowerRealSchwartz_apply, zero_mul, sub_zero, muKappa] using
    (muKappa_eq_maxwellianPower c 0 0 v).symm

private theorem isVonNBounded_gaussianSchwartz {a b : ℝ} (ha : 0 < a) :
    IsVonNBounded ℝ (range (fun c : Icc a b => gaussianSchwartz c (ha.trans_le c.2.1))) := by
  let ψ := Real.exp 1 • gaussianSchwartz 1 one_pos
  have hψ (v : V) : ψ v = Real.exp (-‖v‖ ^ 2) := by
    rw [show ψ v = Real.exp 1 * gaussianSchwartz 1 one_pos v from rfl,
      gaussianSchwartz_apply, ← Real.exp_add]
    congr 1
    ring
  apply (schwartz_withSeminorms ℝ V ℝ).isVonNBounded_iff_seminorm_bounded.mpr
  intro ⟨k, n⟩
  let C := (Real.sqrt a)⁻¹ ^ k * (Real.sqrt b) ^ n * SchwartzMap.seminorm ℝ k n ψ
  refine ⟨C + 1, by dsimp [C]; positivity, ?_⟩
  rintro _ ⟨c, rfl⟩
  have hc := ha.trans_le c.2.1
  let r := Real.sqrt (c : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 hc
  have he₁ : ‖r‖ ≤ Real.sqrt b :=
    (Real.norm_of_nonneg hr.le).trans_le (Real.sqrt_le_sqrt c.2.2)
  have he₂ : ‖r⁻¹‖ ≤ (Real.sqrt a)⁻¹ := by
    rw [norm_inv, Real.norm_of_nonneg hr.le]
    exact inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt c.2.1)
  have he : (gaussianSchwartz c hc : V → ℝ) = fun v => Real.exp (-(c : ℝ)) • ψ (r • v) := by
    funext v
    rw [gaussianSchwartz_apply, hψ, smul_eq_mul, ← Real.exp_add, norm_smul,
      Real.norm_of_nonneg hr.le, mul_pow, Real.sq_sqrt hc.le]
    congr 1
    ring
  refine (SchwartzMap.seminorm_le_bound ℝ k n _ (by dsimp [C]; positivity) fun v => ?_).trans_lt
    (lt_add_of_pos_right _ zero_lt_one)
  have hd : ContDiff ℝ n (fun v : V => ψ (r • v)) := by
    have hl : ContDiff ℝ n (fun v : V => r • v) := contDiff_id.const_smul _
    exact ((ψ.smooth ⊤).of_le (by exact_mod_cast le_top)).comp hl
  rw [he, iteratedFDeriv_const_smul_apply' hd.contDiffAt, iteratedFDeriv_comp_const_smul r
    ((ψ.smooth ⊤).of_le (by exact_mod_cast le_top)), norm_smul, norm_smul, norm_pow,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hnorm : ‖v‖ = ‖r⁻¹‖ * ‖r • v‖ := by
    rw [← norm_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hnorm, mul_pow]
  calc
    _ = Real.exp (-(c : ℝ)) * (‖r⁻¹‖ ^ k * ‖r‖ ^ n) *
        (‖r • v‖ ^ k * ‖iteratedFDeriv ℝ n ψ (r • v)‖) := by ring
    _ ≤ 1 * ((Real.sqrt a)⁻¹ ^ k * (Real.sqrt b) ^ n) *
        SchwartzMap.seminorm ℝ k n ψ := by
      gcongr
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)
      · exact SchwartzMap.le_seminorm ℝ k n ψ (r • v)
    _ = C := by rw [one_mul]

private theorem exists_uniform_integral_rpow_mul_schwartz {X : Type*} (F : X → 𝓢(V, ℂ))
    (hF : IsVonNBounded ℝ (range F)) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (∫ ζ : V, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖F x ζ‖) ≤ C := by
  obtain ⟨k, hk⟩ := exists_nat_ge a
  have hpoly (v : V) : (1 + ‖v‖ ^ 2) ^ (a / 2) ≤ 2 ^ (a / 2) * (1 + ‖v‖ ^ k) := by
    by_cases hv : ‖v‖ ≤ 1
    · calc
        _ ≤ (2 : ℝ) ^ (a / 2) := by gcongr; nlinarith [norm_nonneg v]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · have hv' : 1 ≤ ‖v‖ := (lt_of_not_ge hv).le
      calc
        _ ≤ (2 * ‖v‖ ^ 2) ^ (a / 2) := by gcongr; nlinarith
        _ = 2 ^ (a / 2) * ‖v‖ ^ a := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (norm_nonneg _)]
          congr 2
          ring
        _ ≤ _ := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le hv' hk).trans
            (by rw [Real.rpow_natCast]; exact le_add_of_nonneg_left zero_le_one)
  have hb := (schwartz_withSeminorms ℝ V ℂ).isVonNBounded_iff_seminorm_bounded.mp hF
  let μ : Measure V := volume
  let d := μ.integrablePower
  obtain ⟨A₀, hA₀, h₀⟩ := hb (0, 0)
  obtain ⟨A₁, hA₁, h₁⟩ := hb (d, 0)
  obtain ⟨A₂, hA₂, h₂⟩ := hb (k + d, 0)
  let B := 2 ^ d * ∫ v : V, (1 + ‖v‖) ^ (-(d : ℝ))
  refine ⟨2 ^ (a / 2) * (B * (A₀ + A₁) + B * (A₀ + A₂)), by dsimp [B]; positivity, ?_⟩
  intro x
  have hInt (j : ℕ) :
      (∫ v : V, ‖v‖ ^ j * ‖F x v‖) ≤ B *
        (SchwartzMap.seminorm ℝ 0 0 (F x) + SchwartzMap.seminorm ℝ (j + d) 0 (F x)) := by
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ μ (F x) j 0
  have hb₀ := hInt 0
  simp only [pow_zero, one_mul, zero_add] at hb₀
  let U (v : V) := 2 ^ (a / 2) * (‖F x v‖ + ‖v‖ ^ k * ‖F x v‖)
  have hU : Integrable U := ((F x).integrable.norm.add
    ((F x).integrable_pow_mul volume k)).const_mul _
  calc
    _ ≤ ∫ v, U v := integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hU
      (ae_of_all _ fun v => by
        dsimp only [U]
        calc
          _ ≤ (2 ^ (a / 2) * (1 + ‖v‖ ^ k)) * ‖F x v‖ :=
            mul_le_mul_of_nonneg_right (hpoly v) (norm_nonneg _)
          _ = _ := by ring)
    _ ≤ _ := by
      dsimp only [U]
      rw [integral_const_mul,
        integral_add (F x).integrable.norm ((F x).integrable_pow_mul volume k)]
      have hB : 0 ≤ B := by dsimp [B]; positivity
      gcongr
      · refine hb₀.trans (mul_le_mul_of_nonneg_left ?_ hB)
        exact add_le_add (h₀ _ (mem_range_self x)).le (h₁ _ (mem_range_self x)).le
      · refine (hInt k).trans (mul_le_mul_of_nonneg_left ?_ hB)
        exact add_le_add (h₀ _ (mem_range_self x)).le (h₂ _ (mem_range_self x)).le

/-- The change of Gaussian exponent is bounded uniformly over a compact positive range
of margins, at every real velocity order. -/
theorem exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    {a m ρ₀ ρ₁ ρ₂ : ℝ} (ham : a ≤ m) (hρ : ρ₂ < ρ₀) (w : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ {f : PhaseSpace 3 3 → ℝ} {x : V} {N : ℝ},
      VelocitySobolevBound m (gaussianWeightedSlice ρ₀ f x) N →
      ∃ u : L², ∃ U : Hᵣ a w,
        (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice ρ f x ∧
        U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
        ‖U‖ ≤ C * N := by
  let J := Icc (ρ₀ - ρ₂) (ρ₀ - ρ₁)
  have hJ : 0 < ρ₀ - ρ₂ := sub_pos.mpr hρ
  let F (c : J) := gaussianSchwartz c (hJ.trans_le c.2.1)
  let W := (SchwartzMap.postcompCLM Complex.ofRealCLM).comp (weightedSchwartzCLM (E := V) w)
  let A := (fourierCLM ℝ 𝓢(V, ℂ)).comp W
  have hb : IsVonNBounded ℝ (range (A ∘ F)) := by
    rw [range_comp]
    exact (isVonNBounded_gaussianSchwartz hJ).image A
  obtain ⟨C, hC, hF⟩ := exists_uniform_integral_rpow_mul_schwartz (A ∘ F) hb |a| (abs_nonneg a)
  refine ⟨2 ^ (|a| / 2) * C, mul_nonneg (by positivity) hC, ?_⟩
  intro ρ hρ' f x N hf
  let c : J := ⟨ρ₀ - ρ, sub_le_sub_left hρ'.2 _, sub_le_sub_left hρ'.1 _⟩
  obtain ⟨u, U, hu, hU, hn⟩ := weightedVelocitySobolev_of_schwartz_mul
    (F c) a w (hf.mono_order ham)
  have hN : 0 ≤ N := by
    obtain ⟨u, hu, hs, hN⟩ := hf
    exact (norm_nonneg _).trans hN
  refine ⟨u, U, hu.trans (ae_of_all _ fun v => ?_), hU, hn.trans ?_⟩
  · change F c v * gaussianWeightedSlice ρ₀ f x v = gaussianWeightedSlice ρ f x v
    rw [show F c v = Real.exp (-((ρ₀ - ρ) * (1 + ‖v‖ ^ 2))) from gaussianSchwartz_apply _ _ _,
      gaussianWeightedSlice, gaussianWeightedSlice, bracket_sq, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have he := hF c
    simp only [Function.comp_def, A, W, ContinuousLinearMap.comp_apply, fourierCLM_apply,
      SchwartzMap.fourier_coe] at he
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hN

end KineticTheory.Boltzmann.AMUXY.ARMA
