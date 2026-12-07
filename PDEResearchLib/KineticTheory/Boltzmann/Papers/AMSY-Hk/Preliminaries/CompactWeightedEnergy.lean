import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.AppendixB
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CompactCollisionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.CollisionDifference

/-! # The weighted collision form on compactly supported Sobolev tests -/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)

/-- `(∫⁻ v, ENNReal.ofReal (u v ^ 2))` equals `eLpNorm u 2 volume ^ 2`. -/
private theorem lintegral_sq_eq_eLpNorm_sq (u : V → ℝ) :
    (∫⁻ v, ENNReal.ofReal (u v ^ 2)) = eLpNorm u 2 volume ^ 2 := by
  rw [eLpNorm_two_sq]
  apply lintegral_congr
  intro v
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- Assume `F` is measurable, `∀ n, Measurable (a n)`, `∀ᵐ v, Tendsto (fun n => a n v) atTop (𝓝 (u
v))`, `b` converges to `B` at infinity, and `∀ n, collisionDifferenceEnergyWith K F (a n) ≤ b n`.
Then `collisionDifferenceEnergyWith K F u` is bounded above by `B`. -/
private theorem collisionDifferenceEnergyWith_le_of_tendsto_ae {K : CollisionKernel 3}
    {F u : V → ℝ} {a : ℕ → V → ℝ} (hF : Measurable F) (ha : ∀ n, Measurable (a n))
    (hlim : ∀ᵐ v, Tendsto (fun n => a n v) atTop (𝓝 (u v))) {b : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 B)) (hbound : ∀ n, collisionDifferenceEnergyWith K F (a n) ≤ b n) :
    collisionDifferenceEnergyWith K F u ≤ B := by
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let I (g : V → ℝ) (x : Z) := ENNReal.ofReal (F x.1.2 * (g (p x) - g x.1.1) ^ 2)
  have hm (n : ℕ) : Measurable (I (a n)) := by
    have han := ha n
    unfold I p
    fun_prop
  have ht : ∀ᵐ x ∂K.collisionMeasure,
      Tendsto (fun n => I (a n) x) atTop (𝓝 (I u x)) := by
    filter_upwards [ae_collisionMeasure_of_ae K hlim] with x hx
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hx.2.2.1.sub hx.1).pow 2).const_mul (F x.1.2))
  calc
    _ = ∫⁻ x, liminf (fun n => I (a n) x) atTop ∂K.collisionMeasure :=
      lintegral_congr_ae (ht.mono fun _ h => h.liminf_eq.symm)
    _ ≤ liminf (fun n => collisionDifferenceEnergyWith K F (a n)) atTop :=
      lintegral_liminf_le' fun n => (hm n).aemeasurable
    _ ≤ liminf b atTop := liminf_le_liminf (Eventually.of_forall hbound)
    _ = B := hb.liminf_eq

/-- Appendix B's upper collision estimate on a fixed velocity ball, using
only the weighted fractional Sobolev and Lebesgue norms of the test. -/
theorem exists_collisionDifferenceEnergyWith_le_weighted_fracDiff_of_support
    {K : CollisionKernel 3} {s γ a c C R : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (ha : a ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C) (hR : 0 ≤ R)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    {F : V → ℝ} (hF : Measurable F) (hF₀ : ∀ v, 0 ≤ F v)
    (hFi : Integrable (fun v => bracket v ^ max 2 (2 * s + γ) * F v)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {u : V → ℝ}, Measurable u → (∀ v, R < ‖v‖ → u v = 0) →
      let w (v : V) := bracket v ^ (γ / 2) * u v
      MemLp w 2 volume → fracDiffENorm volume univ 2 s w ≠ ⊤ →
      collisionDifferenceEnergyWith K F u ≤
        A * (fracDiffENorm volume univ 2 s w ^ (2 : ℕ) + eLpNorm w 2 volume ^ (2 : ℕ)) := by
  let J := K.regularizedPower 0
  have hJ : HasAngularTailBound J s B := ⟨hK.measurable_ang, hK.lintegral_Ioc_le⟩
  have hJk (r : ℝ) : J.kin r = 1 := by simp [J, CollisionKernel.regularizedPower]
  obtain ⟨D, hD, hDb⟩ := exists_collisionDifferenceEnergy_le_fracDiff_of_support
    hJ hfwd hJk hs₀ ha hc hC (by linarith : 0 ≤ R + 1) hang
  obtain ⟨A, hA, hAb⟩ := exists_collisionDifferenceEnergyWith_power_le
    hK (by norm_num : 2 ≤ 3) hs₀ hs hfwd hk hkin hγ hγ₂ ha.1 ha.2 (by positivity)
    (angular_lower_mul_sin K ha.2 hc.le (fun θ hθ => (hang θ hθ).1))
  let I := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ max 2 (2 * s + γ) * F v)
  have hI : I ≠ ⊤ := by
    rw [show I = _ from (ofReal_integral_eq_lintegral_ofReal hFi
      (ae_of_all _ fun v => mul_nonneg (bracket_rpow_nonneg _ _) (hF₀ v))).symm]
    exact ENNReal.ofReal_ne_top
  let L := (A * I) * (D + 1)
  have hL : L ≠ ⊤ := by unfold L; finiteness
  refine ⟨L, hL, ?_⟩
  intro u hu hus w hw₂ hwf
  have hwm : Measurable w := (continuous_bracket_rpow _).measurable.mul hu
  obtain ⟨q, hqs, hq₂, hqf⟩ := exists_schwartz_approx_fracDiff_of_support hw₂ hwf
    (fun v hv => show bracket v ^ (γ / 2) * u v = 0 by rw [hus v hv, mul_zero])
  let m (v : V) := bracket v ^ (-(γ / 2))
  have hm : m.HasTemperateGrowth := by dsimp [m]; simp_rw [bracket_rpow_eq]; fun_prop
  let g (n : ℕ) : S := SchwartzMap.smulLeftCLM ℝ m (q n)
  have hg (n : ℕ) (v : V) : g n v = m v * q n v :=
    SchwartzMap.smulLeftCLM_apply_apply hm (q n) v
  have he (n : ℕ) (v : V) : bracket v ^ (γ / 2) * g n v = q n v := by
    rw [hg, ← mul_assoc]
    dsimp only [m]
    rw [← Real.rpow_add (bracket_pos v), add_neg_cancel, Real.rpow_zero, one_mul]
  have hu' (v : V) : m v * w v = u v := by
    change _ * (bracket v ^ (γ / 2) * u v) = _
    dsimp only [m]
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), neg_add_cancel, Real.rpow_zero, one_mul]
  let T (h : V → ℝ) := fracDiffENorm volume univ 2 s h ^ (2 : ℕ) + eLpNorm h 2 volume ^ (2 : ℕ)
  have hbg (n : ℕ) : collisionDifferenceEnergyWith K F (g n) ≤ L * T (q n) := by
    have h := hAb hF hF₀ hFi (g n)
    dsimp only at h
    simp_rw [he] at h
    rw [lintegral_sq_eq_eLpNorm_sq] at h
    have hq := hDb (q n).continuous.measurable (hqs n)
    rw [lintegral_sq_eq_eLpNorm_sq, ENNReal.rpow_two] at hq
    have hq₂le : eLpNorm (q n : V → ℝ) 2 volume ^ 2 ≤ T (q n) := le_add_self
    have hsum := mul_le_mul_right (add_le_add hq hq₂le) (A * I)
    change _ ≤ _ at hsum
    refine h.trans (hsum.trans_eq ?_)
    change (A * I) * (D * T (q n) + T (q n)) = (A * I) * (D + 1) * T (q n)
    rw [mul_assoc (A * I), add_mul, one_mul]
  let X (n : ℕ) := fracDiffENorm volume univ 2 s (fun v => q n v - w v)
  let Y (n : ℕ) := eLpNorm (fun v => q n v - w v) 2 volume
  let X₀ := fracDiffENorm volume univ 2 s w
  let Y₀ := eLpNorm w 2 volume
  let b (n : ℕ) := L * ((X n + X₀) ^ 2 + (Y n + Y₀) ^ 2)
  have hb : Tendsto b atTop (𝓝 (L * T w)) := by
    have hx := hqf.add (tendsto_const_nhds (x := X₀))
    have hy := hq₂.add (tendsto_const_nhds (x := Y₀))
    have hx' := hx.ennrpow_const 2
    have hy' := hy.ennrpow_const 2
    simpa only [b, T, zero_add, X₀, Y₀, ENNReal.rpow_two] using
      ENNReal.Tendsto.const_mul (hx'.add hy') (a := L) (Or.inr hL)
  have hle (n : ℕ) : T (q n) ≤ (X n + X₀) ^ 2 + (Y n + Y₀) ^ 2 := by
    have hem := (q n).continuous.measurable.sub hwm
    have hX := fracDiffENorm_add_le (μ := volume) (p := 2) (s := s) (by norm_num) (Ω := univ)
      hem.aestronglyMeasurable hwm.aestronglyMeasurable
    have hY := eLpNorm_add_le (μ := volume) (p := 2) hem.aestronglyMeasurable
      hwm.aestronglyMeasurable (by norm_num)
    simp only [sub_add_cancel] at hX hY
    exact add_le_add (pow_le_pow_left' hX 2) (pow_le_pow_left' hY 2)
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (fun n => (q n).continuous.measurable.aestronglyMeasurable) hwm.aestronglyMeasurable hq₂
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have halim : ∀ᵐ v, Tendsto (fun n => g (ns n) v) atTop (𝓝 (u v)) := by
    filter_upwards [hae] with v hv
    simpa only [hg, hu'] using hv.const_mul (m v)
  exact collisionDifferenceEnergyWith_le_of_tendsto_ae hF
    (fun n => (g (ns n)).continuous.measurable) halim (hb.comp hns.tendsto_atTop)
      (fun n => (hbg (ns n)).trans (mul_le_mul_right (hle (ns n)) L))

/-- Smooth approximation on a bounded velocity set in the collision form
of the actual background, and in the weighted fractional Sobolev norm. -/
theorem exists_weighted_schwartz_approx_collisionDifferenceEnergyWith_of_support
    {K : CollisionKernel 3} {s γ a c C R : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (ha : a ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C) (hR : 0 ≤ R)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    {F : V → ℝ} (hF : Measurable F) (hF₀ : ∀ v, 0 ≤ F v)
    (hFi : Integrable (fun v => bracket v ^ max 2 (2 * s + γ) * F v))
    {u : V → ℝ} (hu : Measurable u) (hus : ∀ v, R < ‖v‖ → u v = 0) :
    let w (v : V) := bracket v ^ (γ / 2) * u v
    MemLp w 2 volume → fracDiffENorm volume univ 2 s w ≠ ⊤ →
    ∃ g q : ℕ → S, (∀ n v, q n v = bracket v ^ (γ / 2) * g n v) ∧
      Tendsto (fun n => eLpNorm (fun v => q n v - w v) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => fracDiffENorm volume univ 2 s (fun v => q n v - w v))
        atTop (𝓝 0) ∧
      Tendsto (fun n => collisionDifferenceEnergyWith K F (fun v => g n v - u v))
        atTop (𝓝 0) := by
  intro w hw₂ hwf
  obtain ⟨A, hA, hbound⟩ := exists_collisionDifferenceEnergyWith_le_weighted_fracDiff_of_support
    hK hs₀ hs hfwd hk hkin hγ hγ₂ ha hc hC (by linarith : 0 ≤ R + 1) hang hF hF₀ hFi
  obtain ⟨q, hqs, hq₂, hqf⟩ := exists_schwartz_approx_fracDiff_of_support hw₂ hwf
    (fun v hv => show bracket v ^ (γ / 2) * u v = 0 by rw [hus v hv, mul_zero])
  let m (v : V) := bracket v ^ (-(γ / 2))
  have hm : m.HasTemperateGrowth := by dsimp [m]; simp_rw [bracket_rpow_eq]; fun_prop
  let g (n : ℕ) : S := SchwartzMap.smulLeftCLM ℝ m (q n)
  have hg (n : ℕ) (v : V) : g n v = m v * q n v :=
    SchwartzMap.smulLeftCLM_apply_apply hm (q n) v
  have he (n : ℕ) (v : V) : q n v = bracket v ^ (γ / 2) * g n v := by
    rw [hg, ← mul_assoc]
    dsimp only [m]
    rw [← Real.rpow_add (bracket_pos v), add_neg_cancel, Real.rpow_zero, one_mul]
  refine ⟨g, q, he, hq₂, hqf, ?_⟩
  let e (n : ℕ) (v : V) := g n v - u v
  have hw (n : ℕ) (v : V) : bracket v ^ (γ / 2) * e n v = q n v - w v := by
    simp only [e, mul_sub, ← he, w]
  have hqLp (n : ℕ) : MemLp (fun v => q n v - w v) 2 volume := (q n).memLp 2 |>.sub hw₂
  have ht := ENNReal.Tendsto.const_mul
    ((hqf.ennrpow_const 2).add (hq₂.ennrpow_const 2)) (a := A) (Or.inr hA)
  simp only [ENNReal.rpow_two, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hqf.eventually (eventually_lt_nhds ENNReal.zero_lt_top)] with n hnf
  have hes (v : V) (hv : R + 1 < ‖v‖) : e n v = 0 := by
    dsimp only [e]
    rw [hg, hqs n v hv, mul_zero, hus v (by linarith), sub_self]
  have hem : Measurable (e n) := (g n).continuous.measurable.sub hu
  have hb := hbound hem hes
  dsimp only at hb
  simp only [hw] at hb
  exact hb (hqLp n) hnf.ne

end KineticTheory.Boltzmann.AMSY
