import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.RegularizedNonIsotropicEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# Velocity cutoff approximation in the non-isotropic energy
-/

open MeasureTheory Metric Filter PDEResLib
open scoped ENNReal NNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- Real velocity space of dimension `d`. -/
local notation "V" => Vel d
/-- An ordered pair of velocities. -/
local notation "P" => (V × V)
/-- Local notation for `(P × sphere (0 : V) 1)`. -/
local notation "Z" => (P × sphere (0 : V) 1)
/-- The standard Maxwellian in dimension `d`. -/
local notation "M" => stdMaxwellian d

set_option maxHeartbeats 500000 in
/-- Bounded velocity cutoffs with a uniform displacement estimate converge
in the non-isotropic energy on the finite-energy domain. The sequence
(q_n) represents the part removed by the cutoffs and tends pointwise to zero. -/
theorem HasAngularTailBound.tendsto_nonIsotropicEnergy_mul_of_tendsto_zero
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {g : V → ℝ}
    (hg : Measurable g) (hE : nonIsotropicEnergy K g ≠ ⊤)
    (hW : (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) ≠ ⊤)
    {q : ℕ → V → ℝ} (hm : ∀ n, Measurable (q n))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : ∀ n v, q n v ^ 2 ≤ A)
    (hdiff : ∀ n v w, (q n w - q n v) ^ 2 ≤ B * min (‖w - v‖ ^ 2) 1)
    (hlim : ∀ v, Tendsto (fun n => q n v) atTop (𝓝 0)) :
    Tendsto (fun n => nonIsotropicEnergy K (fun v => q n v * g v)) atTop (𝓝 0) := by
  let μ := K.collisionMeasure
  let F (x : Z) := ENNReal.ofReal (M x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  let G (p : P × P) := ENNReal.ofReal (M p.1.2 *
    min (‖p.2.1 - p.1.1‖ ^ 2) 1 * g p.1.1 ^ 2)
  let U (n : ℕ) (x : Z) := ENNReal.ofReal (M x.1.2 *
    (q n (postVel x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2) -
      q n x.1.1 * g x.1.1) ^ 2)
  let H (x : Z) := ENNReal.ofReal
    (g x.1.2 ^ 2 * (Real.sqrt (M (postVel x.1.1 x.1.2 x.2)) - Real.sqrt (M x.1.1)) ^ 2)
  let J (n : ℕ) (x : Z) := ENNReal.ofReal ((q n x.1.2 * g x.1.2) ^ 2 *
    (Real.sqrt (M (postVel x.1.1 x.1.2 x.2)) - Real.sqrt (M x.1.1)) ^ 2)
  have hF : Measurable F := by simp only [F, stdMaxwellian_def]; fun_prop
  have hG : Measurable G := by simp only [G, stdMaxwellian_def]; fun_prop
  have hcp := (continuous_collisionPair (d := d)).measurable
  have hG' : Measurable (fun x => G (collisionPair x)) := hG.comp hcp
  have hH : Measurable H := by simp only [H, stdMaxwellian_def]; fun_prop
  have hU (n : ℕ) : Measurable (U n) := by
    have hqn := hm n
    simp only [U, stdMaxwellian_def]
    fun_prop
  have hJ (n : ℕ) : Measurable (J n) := by
    have hqn := hm n
    simp only [J, stdMaxwellian_def]
    fun_prop
  have hfirst : (∫⁻ x : Z, F x ∂μ) ≠ ⊤ := by
    change collisionDifferenceEnergyWith K M g ≠ ⊤
    rw [collisionDifferenceEnergyWith_stdMaxwellian]
    apply ne_top_of_le_ne_top hE
    rw [nonIsotropicEnergy_eq_add]
    exact le_add_right le_rfl
  have hsecond : (∫⁻ x : Z, H x ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hE
    rw [nonIsotropicEnergy_eq_add]
    exact le_add_left le_rfl
  have hGfin : (∫⁻ x : Z, G (collisionPair x) ∂μ) ≠ ⊤ := by
    obtain ⟨D, hD, hbound⟩ := h.exists_lintegral_min_postVel_mul_stdMaxwellian_le hd hs hγ hkin
    rw [lintegral_collisionPair_swap_labels K hk h.measurable_ang hG]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hW)
      ((le_of_eq ?_).trans (hbound g hg))
    apply lintegral_congr
    intro x
    simp only [G, collisionPair, Prod.swap, postVelStar_sub_self, norm_neg]
  let W (x : Z) := ENNReal.ofReal 2 * (ENNReal.ofReal A * F x +
    ENNReal.ofReal B * G (collisionPair x))
  have hWfin : (∫⁻ x : Z, W x ∂μ) ≠ ⊤ := by
    have hAF := hF.const_mul (ENNReal.ofReal A)
    have hBG := hG'.const_mul (ENNReal.ofReal B)
    have hAB : Measurable (fun x : Z => ENNReal.ofReal A * F x +
        ENNReal.ofReal B * G (collisionPair x)) := hAF.add hBG
    unfold W
    rw [lintegral_const_mul _ hAB, lintegral_add_left hAF,
      lintegral_const_mul _ hF, lintegral_const_mul _ hG']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfirst,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin⟩)
  have hpt (n : ℕ) (x : Z) : U n x ≤ W x := by
    let v := x.1.1
    let w := postVel v x.1.2 x.2
    let m := M x.1.2
    let R := min (‖w - v‖ ^ 2) 1
    let a := q n w * (g w - g v)
    let b := (q n w - q n v) * g v
    have hm₀ : 0 ≤ m := (stdMaxwellian_pos _).le
    have hR : 0 ≤ R := le_min (sq_nonneg _) zero_le_one
    have ha : a ^ 2 ≤ A * (g w - g v) ^ 2 := by
      dsimp only [a]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hq _ _) (sq_nonneg _)
    have hb : b ^ 2 ≤ B * R * g v ^ 2 := by
      dsimp only [b]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hdiff _ _ _) (sq_nonneg _)
    have hsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have he : q n w * g w - q n v * g v = a + b := by dsimp only [a, b]; ring
    change ENNReal.ofReal (m * (q n w * g w - q n v * g v) ^ 2) ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal A * ENNReal.ofReal (m * (g w - g v) ^ 2) +
        ENNReal.ofReal B * ENNReal.ofReal (m * R * g v ^ 2))
    rw [he, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB,
      ← ENNReal.ofReal_add (mul_nonneg hA (mul_nonneg hm₀ (sq_nonneg _)))
        (mul_nonneg hB (mul_nonneg (mul_nonneg hm₀ hR) (sq_nonneg _))),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ m * (2 * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left hsq hm₀
      _ ≤ m * (2 * (A * (g w - g v) ^ 2 + B * R * g v ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num)) hm₀
      _ = _ := by ring
  have hJpt (n : ℕ) (x : Z) : J n x ≤ ENNReal.ofReal A * H x := by
    dsimp only [J, H]
    rw [← ENNReal.ofReal_mul hA, mul_pow]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hUt (x : Z) : Tendsto (fun n => U n x) atTop (𝓝 0) := by
    have h₁ := (hlim (postVel x.1.1 x.1.2 x.2)).mul_const (g (postVel x.1.1 x.1.2 x.2))
    have h₂ := (hlim x.1.1).mul_const (g x.1.1)
    have h₃ := ((h₁.sub h₂).pow 2).const_mul (M x.1.2)
    simpa only [U, Function.comp_def, zero_mul, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₃
  have hJt (x : Z) : Tendsto (fun n => J n x) atTop (𝓝 0) := by
    have h₁ := (((hlim x.1.2).mul_const (g x.1.2)).pow 2).mul_const
      ((Real.sqrt (M (postVel x.1.1 x.1.2 x.2)) - Real.sqrt (M x.1.1)) ^ 2)
    simpa only [J, Function.comp_def, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₁
  have hUlim := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
    W hU (fun n => ae_of_all _ (hpt n)) hWfin (ae_of_all _ hUt)
  have hJlim := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
    (fun x => ENNReal.ofReal A * H x) hJ (fun n => ae_of_all _ (hJpt n))
    (by rw [lintegral_const_mul _ hH]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsecond)
    (ae_of_all _ hJt)
  simpa only [nonIsotropicEnergy, lintegral_zero, zero_add, U, J] using hUlim.add hJlim

/-- Compactly supported measurable functions approximate any measurable
finite-energy function with finite weighted squared norm in the same energy. -/
theorem HasAngularTailBound.exists_compactlySupported_approx_nonIsotropicEnergy
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {g : V → ℝ}
    (hg : Measurable g) (hE : nonIsotropicEnergy K g ≠ ⊤)
    (hW : (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) ≠ ⊤) :
    ∃ f : ℕ → V → ℝ, (∀ n, Measurable (f n)) ∧
      (∀ (n : ℕ) v, (n : ℝ) + 1 ≤ ‖v‖ → f n v = 0) ∧
      Tendsto (fun n => nonIsotropicEnergy K (fun v => g v - f n v)) atTop (𝓝 0) ∧
      (MemLp g 2 volume →
        Tendsto (fun n => eLpNorm (fun v => g v - f n v) 2 volume) atTop (𝓝 0)) := by
  let q (n : ℕ) (v : V) := min 1 (max 0 (‖v‖ - n))
  let f (n : ℕ) (v : V) := (1 - q n v) * g v
  have hq₀ (n : ℕ) (v : V) : 0 ≤ q n v := le_min zero_le_one (le_max_left _ _)
  have hq₁ (n : ℕ) (v : V) : q n v ≤ 1 := min_le_left _ _
  have hq (n : ℕ) : LipschitzWith 1 (q n) := by
    have hf : LipschitzWith 1 (fun v : V => ‖v‖ - n) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun v w => ?_
      simp only [dist_eq_norm, Real.norm_eq_abs, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul]
      exact abs_norm_sub_norm_le v w
    exact (hf.const_max 0).const_min 1
  refine ⟨f, fun n => (measurable_const.sub (hq n).continuous.measurable).mul hg,
    fun n v hv => ?_, ?_⟩
  · have hv' : 1 ≤ ‖v‖ - n := by linarith
    simp [f, q, max_eq_right (zero_le_one.trans hv'), min_eq_left hv']
  have hq₂ (n : ℕ) (v : V) : q n v ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (hq₀ n v) (hq₁ n v) 2
  have hqd (n : ℕ) (v w : V) :
      (q n w - q n v) ^ 2 ≤ 1 * min (‖w - v‖ ^ 2) 1 := by
    rw [one_mul, le_min_iff]
    have hnear : |q n w - q n v| ≤ ‖w - v‖ := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
        (hq n).dist_le_mul w v
    have hfar : |q n w - q n v| ≤ 1 := abs_le.mpr
      ⟨by linarith [hq₀ n w, hq₁ n v], by linarith [hq₁ n w, hq₀ n v]⟩
    constructor
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hnear 2
    · simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hfar 2
  have hlim (v : V) : Tendsto (fun n => q n v) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖v‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := hN.trans (Nat.cast_le.mpr hn)
    simp [q, max_eq_left (sub_nonpos.mpr h)]
  have ht := h.tendsto_nonIsotropicEnergy_mul_of_tendsto_zero hd hs hγ hk hkin hg hE hW
    (fun n => (hq n).continuous.measurable) zero_le_one zero_le_one hq₂ hqd hlim
  have he (n : ℕ) : (fun v => g v - f n v) = fun v => q n v * g v := by
    funext v
    unfold f
    ring
  refine ⟨by simpa only [he] using ht, fun hm => ?_⟩
  simp_rw [he]
  refine tendsto_eLpNorm_zero_of_dominated (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (fun n => ((hq n).continuous.measurable.mul hg).aestronglyMeasurable) hm.norm
    (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (hq₀ n v)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hq₁ n v)
  · simpa only [zero_mul] using (hlim v).mul_const (g v)

end KineticTheory.Boltzmann.NonCutoff
