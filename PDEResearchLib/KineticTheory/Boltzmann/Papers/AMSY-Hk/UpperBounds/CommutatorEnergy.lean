import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorExtension
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Multiplier

/-! # Put the odd weight commutator in collision-difference energy form -/

open MeasureTheory PDEResLib Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- Assume `K.kin` is measurable, `K.ang` is measurable, and `K` is forward supported. Then for
almost every `x : Z` with respect to `K.collisionMeasure`, `⟪x.1.1 - x.1.2, (x.2 : V)⟫` is
nonnegative. -/
private theorem ae_inner_nonneg_collisionMeasure {K : CollisionKernel 3} (hk : Measurable K.kin)
    (hb : Measurable K.ang) (hf : IsForwardSupported K) :
    ∀ᵐ x : Z ∂K.collisionMeasure, 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : V)⟫ := by
  let U (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  have hU : Measurable U := (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  apply (ae_withDensity_iff hU).mpr
  refine ae_of_all _ fun x hx => le_of_not_gt fun hneg => hx ?_
  have hh := hf.ang_div_norm_eq_zero_of_inner_neg (norm_eq_of_mem_sphere x.2) hneg
  simp only [U, CollisionKernel.B, hh, mul_zero, ENNReal.ofReal_zero]

/-- The two inverse-bracket factors in the odd commutator retain extra decay.
The first estimate keeps the incoming bracket. The second keeps one outgoing
bracket in the Taylor remainder, using the forward collision geometry. -/
theorem abs_odd_displacement_inverse_bracket_bounds
    (v w σ : V) (hσ : ‖σ‖ = 1) (hfwd : 0 ≤ ⟪v - w, σ⟫) :
    let p := postVel v w σ
    let θ := deviationAngle (v - w) σ
    let X := bracket v
    let Y := bracket p
    let W := bracket w
    |⟪w, p - v⟫| * X ^ (-2 : ℝ) ≤ W ^ 2 * θ / X ∧
      |⟪w, p - v⟫| * X ^ (-2 : ℝ) ≤ 2 * W ^ 3 * θ / Y ∧
      |⟪w, p - v⟫| * |X ^ (-2 : ℝ) - Y ^ (-2 : ℝ)| ≤ 5 * W ^ 3 * θ ^ 2 ∧
      |⟪w, p - v⟫| * |X ^ (-2 : ℝ) - Y ^ (-2 : ℝ)| ≤ 9 * W ^ 4 * θ ^ 2 / Y := by
  intro p θ X Y W
  set r := ‖v - w‖
  have hX : 0 < X := bracket_pos _
  have hY : 0 < Y := bracket_pos _
  have hW : 0 < W := bracket_pos _
  have hX₁ : 1 ≤ X := one_le_bracket _
  have hY₁ : 1 ≤ Y := one_le_bracket _
  have hr : 0 ≤ r := norm_nonneg _
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hd : ‖p - v‖ ≤ r * θ := by
    rw [norm_postVel_sub_eq_mul_sin_half v w σ hσ]
    exact mul_le_mul_of_nonneg_left
      ((Real.sin_le (by linarith : 0 ≤ θ / 2)).trans (by linarith)) hr
  have hinner : |⟪w, p - v⟫| ≤ W * (r * θ) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_le_bracket w) hd (norm_nonneg _) hW.le)
  have hrv : r ≤ X * W := norm_sub_le_bracket_mul v w
  have hrp : r ≤ 2 * Y * W := by
    have h := half_norm_le_norm_postVel_zero hσ hfwd
    rw [← postVel_sub v w σ] at h
    linarith [norm_sub_le_bracket_mul p w]
  have hbr : |X - Y| ≤ ‖p - v‖ := by
    rw [abs_le]
    constructor
    · linarith [bracket_le_add_norm_sub p v]
    · linarith [bracket_le_add_norm_sub v p, norm_sub_rev v p]
  have hsum : X + Y ≤ X ^ 2 + Y ^ 2 := by
    nlinarith [mul_nonneg hX.le (sub_nonneg.mpr hX₁),
      mul_nonneg hY.le (sub_nonneg.mpr hY₁)]
  have hrat : |(X ^ 2)⁻¹ - (Y ^ 2)⁻¹| ≤ ‖p - v‖ * ((X ^ 2)⁻¹ + (Y ^ 2)⁻¹) := by
    rw [show (X ^ 2)⁻¹ - (Y ^ 2)⁻¹ =
        (Y - X) * (X + Y) / (X ^ 2 * Y ^ 2) by field_simp; ring]
    rw [abs_div, abs_mul, abs_sub_comm Y X, abs_of_nonneg (by positivity : 0 ≤ X + Y),
      abs_of_pos (by positivity : 0 < X ^ 2 * Y ^ 2)]
    have he : ‖p - v‖ * ((X ^ 2)⁻¹ + (Y ^ 2)⁻¹) =
        ‖p - v‖ * (X ^ 2 + Y ^ 2) / (X ^ 2 * Y ^ 2) := by
      field_simp
      ring
    rw [he]
    exact div_le_div_of_nonneg_right (mul_le_mul hbr hsum (by positivity) (norm_nonneg _))
      (by positivity)
  have hq (x : V) : bracket x ^ (-2 : ℝ) = (bracket x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (bracket_pos x).le, Real.rpow_two]
  rw [hq, hq]
  have hp₁ : |⟪w, p - v⟫| * (X ^ 2)⁻¹ ≤ W ^ 2 * θ / X := by
    calc
      _ ≤ (W * (X * W * θ)) * (X ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (hinner.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrv hθ) hW.le))
          (by positivity)
      _ = _ := by field_simp
  have hp₂ : |⟪w, p - v⟫| * |(X ^ 2)⁻¹ - (Y ^ 2)⁻¹| ≤ 5 * W ^ 3 * θ ^ 2 := by
    have h1 : r ^ 2 * (X ^ 2)⁻¹ ≤ W ^ 2 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (sq_pos_of_pos hX)).mpr
      calc
        _ ≤ (X * W) ^ 2 := pow_le_pow_left₀ hr hrv 2
        _ = _ := by ring
    have h2 : r ^ 2 * (Y ^ 2)⁻¹ ≤ 4 * W ^ 2 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (sq_pos_of_pos hY)).mpr
      calc
        _ ≤ (2 * Y * W) ^ 2 := pow_le_pow_left₀ hr hrp 2
        _ = _ := by ring
    calc
      _ ≤ (W * (r * θ)) * ((r * θ) * ((X ^ 2)⁻¹ + (Y ^ 2)⁻¹)) := by
        exact mul_le_mul hinner (hrat.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
          (abs_nonneg _) (by positivity)
      _ = (r ^ 2 * (X ^ 2)⁻¹ + r ^ 2 * (Y ^ 2)⁻¹) * (W * θ ^ 2) := by ring
      _ ≤ (W ^ 2 + 4 * W ^ 2) * (W * θ ^ 2) :=
        mul_le_mul_of_nonneg_right (add_le_add h1 h2) (by positivity)
      _ = _ := by ring
  have hd' : ‖p - v‖ ≤ r := by
    rw [norm_postVel_sub_eq_mul_sin_half v w σ hσ]
    exact mul_le_of_le_one_right hr (Real.sin_le_one _)
  have hYX : Y ≤ 2 * X * W := by
    have hw : 1 ≤ W := one_le_bracket _
    have hp : Y ≤ X + ‖p - v‖ := bracket_le_add_norm_sub p v
    nlinarith [mul_nonneg hX.le (sub_nonneg.mpr hw)]
  refine ⟨hp₁, hp₁.trans ?_, hp₂, ?_⟩
  · rw [div_le_div_iff₀ hX hY]
    have hh := mul_le_mul_of_nonneg_left hYX (mul_nonneg (sq_nonneg W) hθ)
    nlinarith only [hh]
  have hrat' : |(X ^ 2)⁻¹ - (Y ^ 2)⁻¹| ≤
      ‖p - v‖ * ((X ^ 2 * Y)⁻¹ + (X * Y ^ 2)⁻¹) := by
    rw [show (X ^ 2)⁻¹ - (Y ^ 2)⁻¹ =
        (Y - X) * ((X ^ 2 * Y)⁻¹ + (X * Y ^ 2)⁻¹) by field_simp; ring]
    have hnon : 0 ≤ (X ^ 2 * Y)⁻¹ + (X * Y ^ 2)⁻¹ :=
      add_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) hY.le))
        (inv_nonneg.mpr (mul_nonneg hX.le (sq_nonneg _)))
    rw [abs_mul, abs_sub_comm Y X, abs_of_nonneg hnon]
    exact mul_le_mul_of_nonneg_right hbr hnon
  have h1 : r ^ 2 * (X ^ 2 * Y)⁻¹ ≤ W ^ 2 / Y := by
    calc
      _ ≤ (X * W) ^ 2 * (X ^ 2 * Y)⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrv 2) (by positivity)
      _ = _ := by field_simp
  have h2 : r ^ 2 * (X * Y ^ 2)⁻¹ ≤ 8 * W ^ 3 / Y := by
    calc
      _ ≤ (2 * Y * W) ^ 2 * (X * Y ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrp 2) (by positivity)
      _ = 4 * W ^ 2 / X := by field_simp; ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ hX hY]
        nlinarith [mul_le_mul_of_nonneg_left hYX (by positivity : 0 ≤ 4 * W ^ 2)]
  calc
    _ ≤ (W * (r * θ)) * ((r * θ) * ((X ^ 2 * Y)⁻¹ + (X * Y ^ 2)⁻¹)) :=
      mul_le_mul hinner (hrat'.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
        (abs_nonneg _) (by positivity)
    _ = (r ^ 2 * (X ^ 2 * Y)⁻¹ + r ^ 2 * (X * Y ^ 2)⁻¹) * (W * θ ^ 2) := by ring
    _ ≤ (W ^ 2 / Y + 8 * W ^ 3 / Y) * (W * θ ^ 2) :=
      mul_le_mul_of_nonneg_right (add_le_add h1 h2) (by positivity)
    _ ≤ _ := by
      rw [← add_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hY.le
      have hw : 1 ≤ W := one_le_bracket _
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg W),
        mul_nonneg (sub_nonneg.mpr hw) (mul_nonneg (pow_nonneg hW.le 3) (sq_nonneg θ))]

/-- Separate the difference of the weighted input from the difference of the
inverse bracket. The latter contributes an extra first angular power. -/
theorem abs_odd_displacement_mul_weighted_sub_le
    (v w σ : V) (hσ : ‖σ‖ = 1) (hfwd : 0 ≤ ⟪v - w, σ⟫)
    (H : V → ℝ) :
    let p := postVel v w σ
    let θ := deviationAngle (v - w) σ
    |⟪w, p - v⟫| * |bracket v ^ (-2 : ℝ) * H v - bracket p ^ (-2 : ℝ) * H p| ≤
      bracket w ^ 2 * θ * |H v - H p| + 5 * bracket w ^ 3 * θ ^ 2 * |H p| := by
  intro p θ
  obtain ⟨h₁, _, h₂, _⟩ := abs_odd_displacement_inverse_bracket_bounds v w σ hσ hfwd
  let X := bracket v
  let Y := bracket p
  let W := bracket w
  have hp₁ : |⟪w, p - v⟫| * X ^ (-2 : ℝ) ≤ W ^ 2 * θ :=
    h₁.trans (div_le_self (mul_nonneg (sq_nonneg _) (Real.arccos_nonneg _))
      (one_le_bracket _))
  have hp₂ : |⟪w, p - v⟫| * |X ^ (-2 : ℝ) - Y ^ (-2 : ℝ)| ≤ 5 * W ^ 3 * θ ^ 2 := h₂
  change |⟪w, p - v⟫| * |X ^ (-2 : ℝ) * H v - Y ^ (-2 : ℝ) * H p| ≤ _
  have he : X ^ (-2 : ℝ) * H v - Y ^ (-2 : ℝ) * H p =
      X ^ (-2 : ℝ) * (H v - H p) + (X ^ (-2 : ℝ) - Y ^ (-2 : ℝ)) * H p := by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (bracket_rpow_nonneg v (-2)), mul_add,
    ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hp₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hp₂ (abs_nonneg _))

/-- The odd term after angular cancellation, with its kernel dependence
displayed as a collision-difference energy and the second angular moment. -/
theorem lintegral_odd_weight_commutator_energy_le {K : CollisionKernel 3} {γ : ℝ}
    (hk : Measurable K.kin) (hb : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    {a : ℝ → ℝ} (ha₁ : ∀ t, |a t| ≤ 1) (f g h : 𝓢(V, ℝ)) :
    let F (v : V) := |f v|
    let M := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K 2
    let W (q : ℝ) := eLpNorm (fun v => bracket v ^ q * f v) 1 volume
    let G (u : V → ℝ) := eLpNorm (fun v => bracket v ^ (γ / 2) * u v) 2 volume ^ 2
    (∫⁻ x, ‖oddCommutatorIntegrand a f g h x‖ₑ ∂K.collisionMeasure) ≤
      (collisionDifferenceEnergyWith K F g) ^ (1 / 2 : ℝ) *
        (M * G h * W (4 + γ)) ^ (1 / 2 : ℝ) +
      ENNReal.ofReal (5 / 2) * (M * G g * W (3 + γ) + M * G h * W (3 + γ)) := by
  intro F M W G
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let θ (x : Z) := deviationAngle (x.1.1 - x.1.2) x.2
  let T (x : Z) := F x.1.2
  let U (x : Z) := |g x.1.1 - g (p x)|
  let Y (x : Z) := bracket x.1.2 ^ 2 * θ x * |h (p x)|
  let Q (u : 𝓢(V, ℝ)) (x : Z) := θ x ^ 2 * (bracket x.1.2 ^ 3 * T x) * u (p x) ^ 2
  have hp : Measurable p := by unfold p; fun_prop
  have hθ : Measurable θ := by unfold θ deviationAngle; fun_prop
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  have hTm : Measurable T := by unfold T F; fun_prop
  have hUm : Measurable U := by unfold U; fun_prop
  have hYm : Measurable Y := by unfold Y; fun_prop
  have hQm (u : 𝓢(V, ℝ)) : Measurable (Q u) := by unfold Q; fun_prop
  have hY₀ (x : Z) : 0 ≤ Y x := mul_nonneg
    (mul_nonneg (sq_nonneg _) (Real.arccos_nonneg _)) (abs_nonneg _)
  have hprincipal : (∫⁻ x, ENNReal.ofReal (T x * (U x * Y x)) ∂K.collisionMeasure) ≤
      (collisionDifferenceEnergyWith K F g) ^ (1 / 2 : ℝ) *
        (M * G h * W (4 + γ)) ^ (1 / 2 : ℝ) := by
    have hCS := Inequalities.lintegral_mul_mul_le (μ := K.collisionMeasure)
      hTm.ennreal_ofReal.aemeasurable hUm.ennreal_ofReal.aemeasurable
      hYm.ennreal_ofReal.aemeasurable
    simp only [ENNReal.rpow_two] at hCS
    have h₁ (x : Z) : ENNReal.ofReal (T x * (U x * Y x)) =
        ENNReal.ofReal (T x) * (ENNReal.ofReal (U x) * ENNReal.ofReal (Y x)) := by
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
    have h₂ (x : Z) : ENNReal.ofReal (T x) * ENNReal.ofReal (U x) ^ 2 =
        ENNReal.ofReal (F x.1.2 * (g (p x) - g x.1.1) ^ 2) := by
      rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _)]
      simp only [F, sq_abs]
      congr 1
      ring
    simp only [h₁, h₂] at hCS ⊢
    refine hCS.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
    let f₃ := weightedSchwartzCLM 3 f
    have hc := lintegral_angular_power_gain_sq_le (a := 2) hb hfwd hk hkin hγ
      f₃.continuous.measurable h.continuous.measurable
    have he (x : Z) : ENNReal.ofReal (T x) * ENNReal.ofReal (Y x) ^ 2 =
        ENNReal.ofReal (θ x ^ (2 : ℝ) * (bracket x.1.2 * |f₃ x.1.2|) * h (p x) ^ 2) := by
      rw [← ENNReal.ofReal_pow (hY₀ x), ← ENNReal.ofReal_mul (abs_nonneg _)]
      have hb₃ : bracket x.1.2 ^ (3 : ℝ) = bracket x.1.2 ^ (3 : ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (bracket x.1.2) 3
      simp only [Y, f₃, weightedSchwartzCLM_apply, abs_mul,
        abs_of_nonneg (pow_nonneg (bracket_pos x.1.2).le (3 : ℕ)),
        Real.rpow_two, hb₃, mul_pow, sq_abs]
      congr 1
      ring
    have hf₃ (v : V) : bracket v ^ (1 + γ) * f₃ v = bracket v ^ (4 + γ) * f v := by
      rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
      congr 2
      ring
    simp_rw [hf₃] at hc
    simp only [he]
    exact hc
  have hq (u : 𝓢(V, ℝ)) :
      (∫⁻ x, ENNReal.ofReal (Q u x) ∂K.collisionMeasure) ≤ M * G u * W (3 + γ) := by
    let f₂ := weightedSchwartzCLM 2 f
    have hc := lintegral_angular_power_gain_sq_le (a := 2) hb hfwd hk hkin hγ
      f₂.continuous.measurable u.continuous.measurable
    have he (x : Z) : Q u x =
        θ x ^ (2 : ℝ) * (bracket x.1.2 * |f₂ x.1.2|) * u (p x) ^ 2 := by
      simp only [Q, T, F, f₂, weightedSchwartzCLM_apply, abs_mul, Real.rpow_two,
        abs_of_nonneg (sq_nonneg (bracket x.1.2))]
      ring
    have hf₂ (v : V) : bracket v ^ (1 + γ) * f₂ v = bracket v ^ (3 + γ) * f v := by
      rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
      congr 2
      ring
    simp only [he]
    simp_rw [hf₂] at hc
    exact hc
  have hpt : ∀ᵐ x : Z ∂K.collisionMeasure, ‖oddCommutatorIntegrand a f g h x‖ₑ ≤
      ENNReal.ofReal (T x * (U x * Y x)) +
      ENNReal.ofReal (5 / 2) * (ENNReal.ofReal (Q g x) + ENNReal.ofReal (Q h x)) := by
    filter_upwards [ae_inner_nonneg_collisionMeasure hk hb hfwd] with x hx
    let t := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
    have hdisp := abs_odd_displacement_mul_weighted_sub_le x.1.1 x.1.2 x.2
      (norm_eq_of_mem_sphere x.2) hx g
    have hs : |g (p x)| * |h (p x)| ≤ (g (p x) ^ 2 + h (p x) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|g (p x)| - |h (p x)|), sq_abs (g (p x)), sq_abs (h (p x))]
    have hbound : |oddCommutatorIntegrand a f g h x| ≤
        T x * (U x * Y x) + (5 / 2) * (Q g x + Q h x) := by
      calc
        _ = |a t| * (|⟪x.1.2, p x - x.1.1⟫| *
            |bracket x.1.1 ^ (-2 : ℝ) * g x.1.1 - bracket (p x) ^ (-2 : ℝ) * g (p x)|) *
              (T x * |h (p x)|) := by
          simp only [oddCommutatorIntegrand, abs_mul, T, F]
          ring
        _ ≤ (bracket x.1.2 ^ 2 * θ x * U x + 5 * bracket x.1.2 ^ 3 * θ x ^ 2 * |g (p x)|) *
            (T x * |h (p x)|) := mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (by positivity) (ha₁ t)).trans hdisp) (by positivity [T, F])
        _ ≤ _ := by
          have hnon : 0 ≤ 5 * bracket x.1.2 ^ 3 * θ x ^ 2 * T x :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (bracket_pos _).le _))
              (sq_nonneg _)) (abs_nonneg _)
          have ht' := mul_le_mul_of_nonneg_left hs hnon
          calc
            _ = T x * (U x * Y x) + (5 * bracket x.1.2 ^ 3 * θ x ^ 2 * T x) *
                (|g (p x)| * |h (p x)|) := by unfold Y; ring
            _ ≤ T x * (U x * Y x) + (5 * bracket x.1.2 ^ 3 * θ x ^ 2 * T x) *
                ((g (p x) ^ 2 + h (p x) ^ 2) / 2) := add_le_add_right ht' _
            _ = _ := by unfold Q; ring
    have hq₀ (u : 𝓢(V, ℝ)) : 0 ≤ Q u x :=
      mul_nonneg (mul_nonneg (sq_nonneg _)
        (mul_nonneg (pow_nonneg (bracket_pos _).le _) (abs_nonneg _))) (sq_nonneg _)
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_add (hq₀ g) (hq₀ h),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5 / 2),
      ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hY₀ x)))
        (mul_nonneg (by norm_num) (add_nonneg (hq₀ g) (hq₀ h)))]
    exact ENNReal.ofReal_le_ofReal hbound
  refine (lintegral_mono_ae hpt).trans ?_
  have hm : Measurable (fun x => ENNReal.ofReal (T x * (U x * Y x))) :=
    (hTm.mul (hUm.mul hYm)).ennreal_ofReal
  have hm' : Measurable (fun x => ENNReal.ofReal (Q g x) + ENNReal.ofReal (Q h x)) :=
    (hQm g).ennreal_ofReal.add (hQm h).ennreal_ofReal
  rw [lintegral_add_left hm, lintegral_const_mul _ hm',
    lintegral_add_left (hQm g).ennreal_ofReal]
  exact add_le_add hprincipal (mul_le_mul_right (add_le_add (hq g) (hq h)) _)

/-- Young's inequality for the odd diagonal commutator. Only the outgoing error
is split between a nonnegative background and the absolute perturbation. The
collision-difference term keeps the full nonnegative first input. -/
theorem abs_odd_diagonal_commutatorOnFunctions_le {a : ℝ → ℝ} (ha : ∀ t, |a t| ≤ 1)
    (F u : V → ℝ) (M g : V → ℝ) {η : ℝ} (hη : 0 < η)
    (x : Z) (hfwd : 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : V)⟫)
    (hF : 0 ≤ F x.1.2) (hM : 0 ≤ M x.1.2) (hFg : F x.1.2 ≤ M x.1.2 + |g x.1.2|) :
    let p := postVel x.1.1 x.1.2 x.2
    let θ := deviationAngle (x.1.1 - x.1.2) x.2
    let W := bracket x.1.2
    let Y := bracket p
    |oddCommutatorIntegrandOnFunctions a F u u x| ≤
      η * (F x.1.2 * (u p - u x.1.1) ^ 2) +
      (4 / η + 9) * (θ ^ 2 * W ^ 6 * M x.1.2 * (u p ^ 2 / Y)) +
      (1 / η + 5) * (θ ^ 2 * W ^ 4 * |g x.1.2| * u p ^ 2) := by
  intro p θ W Y
  let v := x.1.1
  let w := x.1.2
  let δ := |⟪w, p - v⟫|
  let A := δ * bracket v ^ (-2 : ℝ)
  let B := δ * |bracket v ^ (-2 : ℝ) - Y ^ (-2 : ℝ)|
  let D := |u v - u p|
  let U := |u p|
  have hY : 0 < Y := bracket_pos _
  have hY₁ : 1 ≤ Y := one_le_bracket _
  have hW : 1 ≤ W := one_le_bracket _
  have hW₀ : 0 ≤ W := by linarith
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hA₀ : 0 ≤ A := mul_nonneg (abs_nonneg _) (bracket_rpow_nonneg _ _)
  have hB₀ : 0 ≤ B := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨hA, hAY, hB, hBY⟩ := abs_odd_displacement_inverse_bracket_bounds v w x.2
    (norm_eq_of_mem_sphere x.2) hfwd
  have hAY : A ≤ 2 * W ^ 3 * θ / Y := hAY
  have hBY : B ≤ 9 * W ^ 4 * θ ^ 2 / Y := hBY
  have hAv : A ≤ W ^ 2 * θ :=
    hA.trans (div_le_self (mul_nonneg (sq_nonneg _) hθ) (one_le_bracket v))
  have hBv : B ≤ 5 * W ^ 3 * θ ^ 2 := hB
  have hsplit : |oddCommutatorIntegrandOnFunctions a F u u x| ≤
      F w * (A * (D * U) + B * U ^ 2) := by
    let t := ⟪v - w, (x.2 : V)⟫ / ‖v - w‖
    let G (z : V) := bracket z ^ (-2 : ℝ) * u z
    have he : G v - G p = bracket v ^ (-2 : ℝ) * (u v - u p) +
        (bracket v ^ (-2 : ℝ) - Y ^ (-2 : ℝ)) * u p := by
      dsimp only [G, Y]
      ring
    calc
      _ = |a t| * (|G v - G p| * (F w * (δ * U))) := by
        simp only [oddCommutatorIntegrandOnFunctions, abs_mul, abs_of_nonneg hF]
        unfold G t δ U p v w
        ring
      _ ≤ |G v - G p| * (F w * (δ * U)) :=
        mul_le_of_le_one_left (by positivity [hF, δ, U]) (ha t)
      _ ≤ _ := by
        rw [he]
        refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity [hF, δ, U])).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (bracket_rpow_nonneg v (-2))]
        dsimp only [A, B, D, U]
        ring
  let L := A ^ 2 / η + B
  have hL : 0 ≤ L := add_nonneg (div_nonneg (sq_nonneg _) hη.le) hB₀
  have hYoung : A * (D * U) + B * U ^ 2 ≤ η * D ^ 2 + L * U ^ 2 := by
    have hh : A * (D * U) ≤ η * D ^ 2 + A ^ 2 * U ^ 2 / η := by
      apply (le_of_mul_le_mul_right _ hη)
      rw [add_mul, div_mul_cancel₀ _ hη.ne']
      nlinarith only [sq_nonneg (η * D - A * U),
        mul_nonneg (mul_nonneg (mul_nonneg hA₀ hη.le) (abs_nonneg (u v - u p)))
          (abs_nonneg (u p))]
    unfold L
    rw [add_mul, div_mul_eq_mul_div]
    linarith
  have hLm : L ≤ (4 / η + 9) * (θ ^ 2 * W ^ 6 / Y) := by
    have hs := pow_le_pow_left₀ hA₀ hAY 2
    have hs' : (2 * W ^ 3 * θ / Y) ^ 2 ≤ 4 * (θ ^ 2 * W ^ 6 / Y) := by
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hY) hY]
      have hh := mul_nonneg (sub_nonneg.mpr hY₁)
        (mul_nonneg hY.le (mul_nonneg (sq_nonneg θ) (pow_nonneg hW₀ 6)))
      nlinarith only [hh]
    have hw' : W ^ 4 ≤ W ^ 6 := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hW 2)
        (pow_nonneg hW₀ 4)
      nlinarith only [hh]
    have hb' : (9 * W ^ 4 * θ ^ 2 / Y) ≤ 9 * (θ ^ 2 * W ^ 6 / Y) := by
      apply (div_le_iff₀ hY).mpr
      rw [show 9 * (θ ^ 2 * W ^ 6 / Y) * Y = 9 * θ ^ 2 * W ^ 6 by field_simp]
      nlinarith only [mul_le_mul_of_nonneg_right hw'
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg θ))]
    calc
      _ ≤ (4 * (θ ^ 2 * W ^ 6 / Y)) / η + 9 * (θ ^ 2 * W ^ 6 / Y) :=
        add_le_add (div_le_div_of_nonneg_right (hs.trans hs') hη.le) (hBY.trans hb')
      _ = _ := by ring
  have hLg : L ≤ (1 / η + 5) * (θ ^ 2 * W ^ 4) := by
    have hs := pow_le_pow_left₀ hA₀ hAv 2
    have hw' : W ^ 3 ≤ W ^ 4 := by
      nlinarith only [mul_nonneg (pow_nonneg hW₀ 3) (sub_nonneg.mpr hW)]
    calc
      _ ≤ (W ^ 2 * θ) ^ 2 / η + 5 * W ^ 4 * θ ^ 2 :=
        add_le_add (div_le_div_of_nonneg_right hs hη.le)
          (hBv.trans (by
            nlinarith only [mul_le_mul_of_nonneg_right hw'
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (sq_nonneg θ))]))
      _ = _ := by ring
  have hRest : F w * L ≤ M w * ((4 / η + 9) * (θ ^ 2 * W ^ 6 / Y)) +
      |g w| * ((1 / η + 5) * (θ ^ 2 * W ^ 4)) := calc
    _ ≤ (M w + |g w|) * L := mul_le_mul_of_nonneg_right hFg hL
    _ = M w * L + |g w| * L := add_mul _ _ _
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hLm hM)
      (mul_le_mul_of_nonneg_left hLg (abs_nonneg _))
  refine (hsplit.trans (mul_le_mul_of_nonneg_left hYoung hF)).trans ?_
  rw [mul_add, ← mul_assoc (F w) L]
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hRest (sq_nonneg U)) _).trans_eq ?_
  dsimp only [D, U]
  rw [sq_abs, sq_abs]
  ring

/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- A weighted angular moment bounds the gain integral by weighted velocity norms of the
background and test. -/
private theorem lintegral_angular_gain_moment_le
    {K : CollisionKernel 3} {γ α : ℝ} (hb : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (q b : ℝ) {F u : V → ℝ} (hF : Measurable F) (hu : Measurable u) :
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let θ (x : Z) := deviationAngle (x.1.1 - x.1.2) x.2
    let M := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K α
    (∫⁻ x, ENNReal.ofReal (θ x ^ α * bracket x.1.2 ^ q * |F x.1.2| *
      (bracket (p x) ^ (2 * b) * u (p x) ^ 2)) ∂K.collisionMeasure) ≤
      M * N[γ / 2 + b,2,u] ^ 2 * N[q + γ,1,F] := by
  intro p θ M
  let f (v : V) := bracket v ^ (q - 1) * F v
  let h (v : V) := bracket v ^ b * u v
  have hf : Measurable f := (continuous_bracket_rpow _).measurable.mul hF
  have hh : Measurable h := (continuous_bracket_rpow _).measurable.mul hu
  have hgain := lintegral_angular_power_gain_sq_le (a := α) hb hfwd hk hkin hγ hf hh
  have h₁ (v : V) : bracket v * |f v| = bracket v ^ q * |F v| := by
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _), ← mul_assoc]
    nth_rw 1 [← Real.rpow_one (bracket v)]
    rw [← Real.rpow_add (bracket_pos v)]
    rw [show 1 + (q - 1) = q by ring]
  have h₂ (v : V) : h v ^ 2 = bracket v ^ (2 * b) * u v ^ 2 := by
    dsimp only [h]
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (bracket_pos v).le, mul_comm b 2]
  have h₃ (v : V) : bracket v ^ (γ / 2) * h v = bracket v ^ (γ / 2 + b) * u v := by
    dsimp only [h]
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v)]
  have h₄ (v : V) : bracket v ^ (1 + γ) * f v = bracket v ^ (q + γ) * F v := by
    dsimp only [f]
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v)]
    rw [show 1 + γ + (q - 1) = q + γ by ring]
  simp only [h₁, h₂, h₃, h₄] at hgain
  refine (le_of_eq ?_).trans hgain
  refine lintegral_congr fun x => congrArg ENNReal.ofReal ?_
  change θ x ^ α * bracket x.1.2 ^ q * |F x.1.2| *
    (bracket (p x) ^ (2 * b) * u (p x) ^ 2) =
    θ x ^ α * (bracket x.1.2 ^ q * |F x.1.2|) *
      (bracket (p x) ^ (2 * b) * u (p x) ^ 2)
  ring

/-- The odd part of (3.15) is controlled by an arbitrarily small fraction of
the collision-difference energy. When the background is the Maxwellian, the
first outgoing square is bounded by the unweighted norm for (gamma ≤ 1).
The perturbation uses only its (4 + gamma) moment, within the paper's
(3 + gamma + 2s) moment in the strongly singular regime. -/
theorem lintegral_odd_diagonal_commutatorOnFunctions_le
    {K : CollisionKernel 3} {γ : ℝ} (hb : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    {a : ℝ → ℝ} (ha : ∀ t, |a t| ≤ 1) {F u : V → ℝ} (hmF : Measurable F) (hmu : Measurable u)
    {M g : V → ℝ}
    (hM : Measurable M) (hg : Measurable g) (hF : ∀ v, 0 ≤ F v)
    (hM₀ : ∀ v, 0 ≤ M v) (hFg : ∀ v, F v ≤ M v + |g v|) {η : ℝ} (hη : 0 < η) :
    let J := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K 2
    (∫⁻ x, ‖oddCommutatorIntegrandOnFunctions a F u u x‖ₑ ∂K.collisionMeasure) ≤
      ENNReal.ofReal η * collisionDifferenceEnergyWith K F u +
      ENNReal.ofReal (4 / η + 9) * (J * N[γ / 2 - 1 / 2,2,u] ^ 2 * N[6 + γ,1,M]) +
      ENNReal.ofReal (1 / η + 5) * (J * N[γ / 2,2,u] ^ 2 * N[4 + γ,1,g]) := by
  intro J
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let θ (x : Z) := deviationAngle (x.1.1 - x.1.2) x.2
  let W (x : Z) := bracket x.1.2
  let Y (x : Z) := bracket (p x)
  let D (x : Z) := F x.1.2 * (u (p x) - u x.1.1) ^ 2
  let A (x : Z) := θ x ^ 2 * W x ^ 6 * M x.1.2 * (u (p x) ^ 2 / Y x)
  let B (x : Z) := θ x ^ 2 * W x ^ 4 * |g x.1.2| * u (p x) ^ 2
  have hD₀ (x : Z) : 0 ≤ D x := mul_nonneg (hF _) (sq_nonneg _)
  have hA₀ (x : Z) : 0 ≤ A x := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity [W])) (hM₀ _))
      (div_nonneg (sq_nonneg _) (bracket_pos _).le)
  have hB₀ (x : Z) : 0 ≤ B x := by unfold B W; positivity
  have hD : Measurable D := by unfold D p; fun_prop
  have hθ : Measurable θ := by unfold θ deviationAngle; fun_prop
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  have hA : Measurable A := by unfold A W Y p; fun_prop
  have hB : Measurable B := by unfold B W p; fun_prop
  have hc₁ : 0 ≤ 4 / η + 9 := by positivity
  have hc₂ : 0 ≤ 1 / η + 5 := by positivity
  have hpt : ∀ᵐ x : Z ∂K.collisionMeasure, ‖oddCommutatorIntegrandOnFunctions a F u u x‖ₑ ≤
      ENNReal.ofReal η * ENNReal.ofReal (D x) +
      ENNReal.ofReal (4 / η + 9) * ENNReal.ofReal (A x) +
      ENNReal.ofReal (1 / η + 5) * ENNReal.ofReal (B x) := by
    filter_upwards [ae_inner_nonneg_collisionMeasure hk hb hfwd] with x hx
    rw [← ofReal_norm, Real.norm_eq_abs,
      ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
      ← ENNReal.ofReal_add (mul_nonneg hη.le (hD₀ x)) (mul_nonneg hc₁ (hA₀ x)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hη.le (hD₀ x)) (mul_nonneg hc₁ (hA₀ x)))
        (mul_nonneg hc₂ (hB₀ x))]
    exact ENNReal.ofReal_le_ofReal
      (abs_odd_diagonal_commutatorOnFunctions_le ha F u M g hη x hx (hF _) (hM₀ _) (hFg _))
  refine (lintegral_mono_ae hpt).trans ?_
  have hDA : Measurable fun x => ENNReal.ofReal η * ENNReal.ofReal (D x) +
      ENNReal.ofReal (4 / η + 9) * ENNReal.ofReal (A x) :=
    (hD.ennreal_ofReal.const_mul _).add (hA.ennreal_ofReal.const_mul _)
  rw [lintegral_add_left hDA,
    lintegral_add_left (hD.ennreal_ofReal.const_mul _),
    lintegral_const_mul _ hD.ennreal_ofReal, lintegral_const_mul _ hA.ennreal_ofReal,
    lintegral_const_mul _ hB.ennreal_ofReal]
  have hAm := lintegral_angular_gain_moment_le (α := 2) hb hfwd hk hkin hγ 6 (-1 / 2)
    hM hmu
  have hBg := lintegral_angular_gain_moment_le (α := 2) hb hfwd hk hkin hγ 4 0
    hg hmu
  have hAm' : (∫⁻ x, ENNReal.ofReal (A x) ∂K.collisionMeasure) ≤
      J * N[γ / 2 - 1 / 2,2,u] ^ 2 * N[6 + γ,1,M] := by
    refine (le_of_eq ?_).trans (by simpa only [← sub_eq_add_neg, neg_div] using hAm)
    refine lintegral_congr fun x => congrArg ENNReal.ofReal ?_
    dsimp only [A, W, Y, p, θ]
    have hpow (v : V) : bracket v ^ (6 : ℝ) = bracket v ^ (6 : ℕ) :=
      Real.rpow_natCast (bracket v) 6
    rw [Real.rpow_two, show 2 * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, hpow,
      abs_of_nonneg (hM₀ _)]
    ring
  have hBg' : (∫⁻ x, ENNReal.ofReal (B x) ∂K.collisionMeasure) ≤
      J * N[γ / 2,2,u] ^ 2 * N[4 + γ,1,g] := by
    refine (le_of_eq ?_).trans (by simpa only [add_zero] using hBg)
    refine lintegral_congr fun x => congrArg ENNReal.ofReal ?_
    dsimp only [B, W]
    have hpow (v : V) : bracket v ^ (4 : ℝ) = bracket v ^ (4 : ℕ) :=
      Real.rpow_natCast (bracket v) 4
    rw [Real.rpow_two, mul_zero, Real.rpow_zero, one_mul, hpow]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_right hAm' _)) (mul_le_mul_right hBg' _)

/-- For the strongly singular range, the odd perturbation uses the paper's
(3 + gamma + 2s) moment. The background term costs just the unweighted (L²)
norm of the diagonal test for hard potentials with gamma at most one. -/
theorem abs_integral_odd_diagonal_commutatorOnFunctions_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hstrong : 1 / 2 ≤ s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {a : ℝ → ℝ} (ha : ∀ t, |a t| ≤ 1)
    {F u M g : V → ℝ} (hFm : Measurable F) (hum : Measurable u)
    (hM : Measurable M) (hg : Measurable g) (hF : ∀ v, 0 ≤ F v) (hM₀ : ∀ v, 0 ≤ M v)
    (hFg : ∀ v, F v ≤ M v + |g v|)
    (hMfin : N[6 + γ,1,M] ≠ ⊤) (hgfin : N[3 + γ + 2 * s,1,g] ≠ ⊤)
    (hW : N[γ / 2,2,u] ≠ ⊤) (hE : collisionDifferenceEnergyWith K F u ≠ ⊤)
    {η : ℝ} (hη : 0 < η) :
    let J := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K 2
    |∫ x, oddCommutatorIntegrandOnFunctions a F u u x ∂K.collisionMeasure| ≤
      η * (collisionDifferenceEnergyWith K F u).toReal +
      (4 / η + 9) * (J.toReal * N[0,2,u].toReal ^ 2 * N[6 + γ,1,M].toReal) +
      (1 / η + 5) * (J.toReal * N[γ / 2,2,u].toReal ^ 2 * N[3 + γ + 2 * s,1,g].toReal) := by
  intro J
  have hJ : J ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (commutatorAngularMoment_ne_top hK hfwd (by norm_num) (by linarith))
  have hL := lintegral_odd_diagonal_commutatorOnFunctions_le hK.measurable_ang hfwd hk hkin hγ ha
    hFm hum
    hM hg hF hM₀ hFg hη
  have hNu := ne_top_of_le_ne_top hW (weightedNorm_mono (by linarith : 0 ≤ γ / 2) 2 u)
  have hm := weightedNorm_mono (show γ / 2 - 1 / 2 ≤ 0 by linarith) 2 u
  have hgm := weightedNorm_mono (show 4 + γ ≤ 3 + γ + 2 * s by linarith) 1 g
  let R₁ := ENNReal.ofReal η * collisionDifferenceEnergyWith K F u
  let R₂ := ENNReal.ofReal (4 / η + 9) * (J * N[0,2,u] ^ 2 * N[6 + γ,1,M])
  let R₃ := ENNReal.ofReal (1 / η + 5) * (J * N[γ / 2,2,u] ^ 2 * N[3 + γ + 2 * s,1,g])
  have hR₁ : R₁ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE
  have hR₂ : R₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hJ (by finiteness)) hMfin)
  have hR₃ : R₃ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hJ (by finiteness)) hgfin)
  have hB : ‖∫ x, oddCommutatorIntegrandOnFunctions a F u u x ∂K.collisionMeasure‖ₑ ≤
      R₁ + R₂ + R₃ := by
    refine ((enorm_integral_le_lintegral_enorm _).trans hL).trans ?_
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact mul_le_mul_right (mul_le_mul_left
        (mul_le_mul_right (pow_le_pow_left' hm 2) J) _) _
    · exact mul_le_mul_right (mul_le_mul_right hgm _) _
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hR₁, hR₂⟩, hR₃⟩) hB
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hR₁, hR₂⟩) hR₃,
    ENNReal.toReal_add hR₁ hR₂] at hreal
  have hη₁ : 0 ≤ 4 / η + 9 := by positivity
  have hη₂ : 0 ≤ 1 / η + 5 := by positivity
  simpa only [R₁, R₂, R₃, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hη.le,
    ENNReal.toReal_ofReal hη₁, ENNReal.toReal_ofReal hη₂, toReal_enorm, Real.norm_eq_abs]
    using hreal

/-- Both placements of the diagonal displacement are integrable at positive
cutoff under the partner moment of order (2 + gamma) and the weighted square. -/
theorem integrable_cutoff_diagonal_displacement
    {K : CollisionKernel 3} {s γ ε : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hε : 0 < ε) {a : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ t, |a t| ≤ 1)
    {F u : V → ℝ} (hF : Measurable F) (hu : Measurable u)
    (hFi : Integrable (fun v => bracket v ^ (2 + γ) * |F v|))
    (hui : Integrable (fun v => bracket v ^ γ * u v ^ 2)) :
    let J := K.angularTruncation ε
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
    let G (v : V) := bracket v ^ (-2 : ℝ) * u v
    let W (x : Z) := a (t x) * ⟪x.1.2, p x - x.1.1⟫ * u (p x) * F x.1.2
    Integrable (fun x => W x * G x.1.1) J.collisionMeasure ∧
      Integrable (fun x => W x * G (p x)) J.collisionMeasure := by
  intro J p t G W
  let Φ (v : V) := bracket v ^ (2 : ℝ) * |F v|
  have hΦ : Measurable Φ :=
    (continuous_bracket_rpow _).measurable.mul (continuous_abs.measurable.comp hF)
  have hΦ₀ (v : V) : 0 ≤ Φ v := mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _)
  have hΦi : Integrable (fun v => bracket v ^ γ * |Φ v|) := hFi.congr
    (ae_of_all _ fun v => by
      dsimp only
      rw [abs_of_nonneg (hΦ₀ v)]
      dsimp only [Φ]
      rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_comm γ 2])
  have hIn := integrable_incoming_sq_angularTruncation hK (by norm_num) hk hkin
    hγ hε hΦ hu hΦi hui
  have hOut := integrable_outgoing_sq_angularTruncation hK hfwd hk hkin hγ hε hΦ hu hΦi hui
  have hp : Measurable p := by unfold p; fun_prop
  have ht : Measurable t := by unfold t; fun_prop
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul hu
  have hW : Measurable W := by
    have hat : Measurable fun x => a (t x) := ha.comp ht
    unfold W
    fun_prop
  have hbound : ∀ᵐ x ∂J.collisionMeasure, ∀ v : V, v = x.1.1 ∨ v = p x →
      ‖W x * G v‖ ≤
        (2 * Real.pi) * (Φ x.1.2 * u x.1.1 ^ 2 + Φ x.1.2 * u (p x) ^ 2) := by
    filter_upwards [ae_inner_nonneg_collisionMeasure (K := J) hk
      (K.measurable_angularTruncation_ang hK.measurable_ang ε) (hfwd.angularTruncation ε)]
      with x hx
    have hσ := norm_eq_of_mem_sphere x.2
    let θ := deviationAngle (x.1.1 - x.1.2) x.2
    let B := bracket x.1.2
    have hB : 0 ≤ B := (bracket_pos _).le
    have hθ : 0 ≤ θ := Real.arccos_nonneg _
    have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
    have hdisp : ‖p x - x.1.1‖ ≤ ‖x.1.1 - x.1.2‖ * θ := by
      rw [norm_postVel_sub_eq_mul_sin_half _ _ _ hσ]
      exact mul_le_mul_of_nonneg_left
        ((Real.sin_le (by linarith : 0 ≤ θ / 2)).trans (by linarith)) (norm_nonneg _)
    have hrp : ‖x.1.1 - x.1.2‖ ≤ 2 * bracket (p x) * B := by
      have he := half_norm_le_norm_postVel_zero hσ hx
      rw [← postVel_sub _ _ (x.2 : V)] at he
      have hh : ‖p x - x.1.2‖ ≤ bracket (p x) * B := norm_sub_le_bracket_mul _ _
      linarith
    intro v hv
    have hrv : ‖x.1.1 - x.1.2‖ ≤ 2 * bracket v * B := by
      rcases hv with rfl | rfl
      · exact (norm_sub_le_bracket_mul _ _).trans (by
          linarith [mul_nonneg (bracket_pos x.1.1).le hB])
      · exact hrp
    have hi : |⟪x.1.2, p x - x.1.1⟫| * bracket v ^ (-2 : ℝ) ≤ 2 * Real.pi * B ^ 2 := by
      rw [Real.rpow_neg (bracket_pos v).le, Real.rpow_two, ← div_eq_mul_inv]
      apply (div_le_iff₀ (sq_pos_of_pos (bracket_pos v))).mpr
      calc
        _ ≤ B * (‖x.1.1 - x.1.2‖ * θ) :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_le_bracket _) hdisp
            (norm_nonneg _) hB)
        _ ≤ B * ((2 * bracket v * B) * Real.pi) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hrv hθπ hθ
            (mul_nonneg (mul_nonneg (by norm_num) (bracket_pos v).le) hB)) hB
        _ ≤ _ := by
          nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg B))
            (mul_nonneg (bracket_pos v).le (sub_nonneg.mpr (one_le_bracket v)))]
    have hprod : |u (p x)| * |u v| ≤ u x.1.1 ^ 2 + u (p x) ^ 2 := by
      rcases hv with rfl | rfl
      · nlinarith only [sq_nonneg (|u (p x)| - |u x.1.1|),
          sq_abs (u (p x)), sq_abs (u x.1.1)]
      · rw [← sq, sq_abs]
        linarith [sq_nonneg (u x.1.1)]
    calc
      _ = |a (t x)| * (|⟪x.1.2, p x - x.1.1⟫| * bracket v ^ (-2 : ℝ)) *
          (|F x.1.2| * (|u (p x)| * |u v|)) := by
        simp only [W, G, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (bracket_rpow_nonneg _ _)]
        ring
      _ ≤ (2 * Real.pi * B ^ 2) * (|F x.1.2| * (u x.1.1 ^ 2 + u (p x) ^ 2)) :=
        mul_le_mul ((mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (bracket_rpow_nonneg _ _))
          (ha₁ _)).trans hi)
          (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) (by positivity) (by positivity)
      _ = _ := by dsimp only [B, Φ]; rw [Real.rpow_two]; ring
  have hmajor := (hIn.add hOut).const_mul (2 * Real.pi)
  constructor
  · exact hmajor.mono' (hW.mul (hG.comp (by fun_prop))).aestronglyMeasurable
      (hbound.mono fun x hx => hx x.1.1 (Or.inl rfl))
  · exact hmajor.mono' (hW.mul (hG.comp hp)).aestronglyMeasurable
      (hbound.mono fun x hx => hx (p x) (Or.inr rfl))

/-- The angular-square gain term is integrable against the collision measure under the prescribed
moment assumptions. -/
private theorem integrable_angle_sq_gain
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hs : s < 1)
    {F u : V → ℝ} (hF : Measurable F) (hF₀ : ∀ w, 0 ≤ F w) (hu : Measurable u)
    (hFi : N[γ,1,F] ≠ ⊤) (hui : N[γ / 2,2,u] ≠ ⊤) :
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
    Integrable (fun x => Real.arccos (t x) ^ 2 * F x.1.2 * u (p x) ^ 2)
      K.collisionMeasure := by
  intro p t
  let A (x : Z) := Real.arccos (t x) ^ 2 * F x.1.2 * u (p x) ^ 2
  have hp : Measurable p := by unfold p; fun_prop
  have ht : Measurable t := by unfold t; fun_prop
  have hAM : Measurable A := by unfold A; fun_prop
  have hA : (∫⁻ x, ENNReal.ofReal (A x) ∂K.collisionMeasure) ≠ ⊤ := by
    have h := lintegral_angular_gain_moment_le (α := 2) hK.measurable_ang hfwd hk hkin hγ 0 0 hF hu
    dsimp only at h
    simp only [mul_zero, add_zero, zero_add, Real.rpow_zero, Real.rpow_two, one_mul, mul_one,
      abs_of_nonneg (hF₀ _)] at h
    have hJ := commutatorAngularMoment_ne_top hK hfwd (by norm_num : (0 : ℝ) < 2)
      (by linarith : 2 * s < 2)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ) (ENNReal.pow_ne_top hui))
      hFi) h
  refine ⟨hAM.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hA₀ (x : Z) : 0 ≤ A x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hF₀ _)) (sq_nonneg _)
  change (∫⁻ x, ‖A x‖ₑ ∂K.collisionMeasure) < ⊤
  simpa only [← ofReal_norm, Real.norm_of_nonneg (hA₀ _)] using hA.lt_top

/-- If `1 ≤ k`, then `(commutatorCosine k t - 1) ^ 2` is bounded above by `(k / 8 * Real.pi) ^ 2 *
Real.arccos t ^ 2`. -/
private theorem commutatorCosine_sub_one_sq_le {k : ℝ} (hk₁ : 1 ≤ k) (t : ℝ) :
    (commutatorCosine k t - 1) ^ 2 ≤ (k / 8 * Real.pi) ^ 2 * Real.arccos t ^ 2 := by
  let θ := Real.arccos t
  let a := commutatorCosine k t
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have ht₀ : |a - 1| ≤ (k / 8) * θ ^ 2 := by
    simpa only [a, commutatorCosine, bracket_zero, one_mul, Real.one_rpow, mul_one, θ] using
      abs_bracket_cos_rpow_sub_le (0 : V) hk₁ hθ hθπ
  have ht₂ : (a - 1) ^ 2 ≤ (k / 8 * Real.pi) ^ 2 * θ ^ 2 := by
    have hh : |a - 1| ≤ (k / 8 * Real.pi) * θ := ht₀.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hθπ
        (mul_nonneg (show 0 ≤ k / 8 by linarith) hθ)])
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  exact ht₂

/-- The cosine-adjusted dissipative square is integrable on the usual
collision-difference energy domain. Only the ordinary weighted mass and
square are needed for the angle-dependent correction. -/
theorem integrable_cosineCollisionSquare_of_energy {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hs : s < 1) (hk₁ : 1 ≤ k) {F u : V → ℝ}
    (hF : Measurable F) (hF₀ : ∀ w, 0 ≤ F w) (hu : Measurable u)
    (hFi : N[γ,1,F] ≠ ⊤) (hui : N[γ / 2,2,u] ≠ ⊤)
    (hE : collisionDifferenceEnergyWith K F u ≠ ⊤) :
    Integrable (cosineCollisionSquare k F u) K.collisionMeasure := by
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let D (x : Z) := F x.1.2 * (u (p x) - u x.1.1) ^ 2
  let A (x : Z) := Real.arccos (t x) ^ 2 * F x.1.2 * u (p x) ^ 2
  have hp : Measurable p := by unfold p; fun_prop
  have ht : Measurable t := by unfold t; fun_prop
  have ha := (measurable_commutatorCosine k).comp ht
  have hD : Measurable D := by unfold D; fun_prop
  have hAM : Measurable A := by unfold A; fun_prop
  have hS : Measurable (cosineCollisionSquare k F u) := by
    change Measurable (fun x : Z => F x.1.2 * (commutatorCosine k (t x) * u (p x) - u x.1.1) ^ 2)
    fun_prop
  have hAi : Integrable A K.collisionMeasure :=
    integrable_angle_sq_gain hK hfwd hk hkin hγ hs hF hF₀ hu hFi hui
  have hA₀ (x : Z) : 0 ≤ A x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hF₀ _)) (sq_nonneg _)
  have hA : (∫⁻ x, ENNReal.ofReal (A x) ∂K.collisionMeasure) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ hA₀)]
    exact ENNReal.ofReal_ne_top
  let c := 2 * (k / 8 * Real.pi) ^ 2
  have hc : 0 ≤ c := by positivity
  have hbound (x : Z) : ‖cosineCollisionSquare k F u x‖ₑ ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (D x) + ENNReal.ofReal c * ENNReal.ofReal (A x) := by
    let θ := Real.arccos (t x)
    let a := commutatorCosine k (t x)
    have ht₂ := commutatorCosine_sub_one_sq_le hk₁ (t x)
    have hreal : cosineCollisionSquare k F u x ≤ 2 * D x + c * A x := by
      have hh : (a * u (p x) - u x.1.1) ^ 2 ≤
          2 * (u (p x) - u x.1.1) ^ 2 + 2 * (((a - 1) ^ 2) * u (p x) ^ 2) := by
        nlinarith only [sq_nonneg (u (p x) - u x.1.1 - (a - 1) * u (p x))]
      have ht' := mul_le_mul_of_nonneg_right ht₂ (sq_nonneg (u (p x)))
      have hh' : (a * u (p x) - u x.1.1) ^ 2 ≤
          2 * (u (p x) - u x.1.1) ^ 2 + 2 * ((k / 8 * Real.pi) ^ 2 * θ ^ 2 * u (p x) ^ 2) :=
        hh.trans (by linarith only [ht'])
      change F x.1.2 * (a * u (p x) - u x.1.1) ^ 2 ≤ _
      refine (mul_le_mul_of_nonneg_left hh' (hF₀ x.1.2)).trans_eq ?_
      dsimp only [D, A, c, θ]
      ring
    have hD₀ : 0 ≤ D x := mul_nonneg (hF₀ _) (sq_nonneg _)
    have hS₀ : 0 ≤ cosineCollisionSquare k F u x := mul_nonneg (hF₀ _) (sq_nonneg _)
    rw [← ofReal_norm, Real.norm_of_nonneg hS₀, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc (hA₀ x))]
    exact ENNReal.ofReal_le_ofReal hreal
  refine ⟨hS.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_add_left (hD.ennreal_ofReal.const_mul _),
    lintegral_const_mul _ hD.ennreal_ofReal, lintegral_const_mul _ hAM.ennreal_ofReal]
  exact (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA⟩).lt_top

/-- The collision-difference square is bounded by twice the cosine-adjusted
square and a finite gain correction, uniformly on submeasures. -/
theorem integral_collisionDifference_sq_le_cosineCollisionSquare
    {K : CollisionKernel 3} {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hs : s < 1) (hk₁ : 1 ≤ k)
    {F u : V → ℝ} (hF : Measurable F) (hF₀ : ∀ w, 0 ≤ F w) (hu : Measurable u)
    (hFi : N[γ,1,F] ≠ ⊤) (hui : N[γ / 2,2,u] ≠ ⊤) :
    let J := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K 2
    ∃ B ≥ 0, B ≤ 2 * (k / 8 * Real.pi) ^ 2 *
        (J.toReal * N[γ / 2,2,u].toReal ^ 2 * N[γ,1,F].toReal) ∧
      ∀ {ν : Measure Z}, ν ≤ K.collisionMeasure →
      let D (x : Z) := F x.1.2 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) ^ 2
      Integrable D ν → Integrable (cosineCollisionSquare k F u) ν →
      (∫ x, D x ∂ν) ≤ 2 * (∫ x, cosineCollisionSquare k F u x ∂ν) + B := by
  intro J
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let A (x : Z) := Real.arccos (t x) ^ 2 * F x.1.2 * u (p x) ^ 2
  let L :=  cosineCollisionSquare k F u
  let c := 2 * (k / 8 * Real.pi) ^ 2
  have hc : 0 ≤ c := by positivity
  have hAi : Integrable A K.collisionMeasure :=
    integrable_angle_sq_gain hK hfwd hk hkin hγ hs hF hF₀ hu hFi hui
  have hA₀ (x : Z) : 0 ≤ A x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hF₀ _)) (sq_nonneg _)
  refine ⟨c * (∫ x, A x ∂K.collisionMeasure),
    mul_nonneg hc (integral_nonneg hA₀), ?_, ?_⟩
  · have hh := lintegral_angular_gain_moment_le (α := 2) hK.measurable_ang hfwd hk hkin
      hγ 0 0 hF hu
    dsimp only at hh
    simp only [mul_zero, add_zero, zero_add, Real.rpow_zero, Real.rpow_two, one_mul, mul_one,
      abs_of_nonneg (hF₀ _)] at hh
    change (∫⁻ x, ENNReal.ofReal (A x) ∂K.collisionMeasure) ≤
      J * N[γ / 2,2,u] ^ 2 * N[γ,1,F] at hh
    rw [← ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ hA₀)] at hh
    have hJ : J ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (commutatorAngularMoment_ne_top hK hfwd (by norm_num) (by linarith))
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hJ (ENNReal.pow_ne_top hui)) hFi) hh
    simp only [ENNReal.toReal_ofReal (integral_nonneg hA₀), ENNReal.toReal_mul,
      ENNReal.toReal_pow] at ht
    exact mul_le_mul_of_nonneg_left ht hc
  intro ν hν D hDi hSi
  have hAν := hAi.mono_measure hν
  have hpt (x : Z) : D x ≤ 2 * L x + c * A x := by
    let a := commutatorCosine k (t x)
    have ht := commutatorCosine_sub_one_sq_le hk₁ (t x)
    have he : (u (p x) - u x.1.1) ^ 2 ≤
        2 * (a * u (p x) - u x.1.1) ^ 2 + 2 * ((a - 1) ^ 2 * u (p x) ^ 2) := by
      nlinarith only [sq_nonneg (a * u (p x) - u x.1.1 + (a - 1) * u (p x))]
    have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (u (p x)))
    refine (mul_le_mul_of_nonneg_left he (hF₀ x.1.2)).trans ?_
    change _ ≤ 2 * (F x.1.2 * (a * u (p x) - u x.1.1) ^ 2) + c * A x
    dsimp only [c, A]
    nlinarith only [mul_le_mul_of_nonneg_left ht' (hF₀ x.1.2)]
  calc
    _ ≤ ∫ x, 2 * L x + c * A x ∂ν := integral_mono hDi
      ((hSi.const_mul 2).add (hAν.const_mul c)) hpt
    _ = 2 * (∫ x, L x ∂ν) + c * (∫ x, A x ∂ν) := by
      rw [integral_add (hSi.const_mul 2) (hAν.const_mul c), integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_left (integral_mono_measure hν (ae_of_all _ hA₀) hAi) hc) _

/-- In the mildly singular regime the signed displacement is integrable and
its signed integral is controlled by the unweighted square norm. -/
theorem exists_integrable_mild_odd_diagonal_commutatorOnFunctions {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hs : s < 1 / 2) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {a : ℝ → ℝ}, Measurable a → (∀ t, |a t| ≤ 1) →
      ∀ {F u : V → ℝ}, Measurable F → Measurable u →
      N[2 + γ,1,F] ≠ ⊤ → N[γ / 2,2,u] ≠ ⊤ →
      Integrable (oddCommutatorIntegrandOnFunctions a F u u) K.collisionMeasure ∧
      ‖∫ x, oddCommutatorIntegrandOnFunctions a F u u x ∂K.collisionMeasure‖ₑ ≤
        B * eLpNorm u 2 volume ^ 2 * N[2 + γ,1,F] := by
  obtain ⟨B, hB, hb⟩ := exists_lintegral_mild_odd_commutator_le (k := 0) hK hfwd hs hγ hγ₁
  refine ⟨B, hB, ?_⟩
  intro a ha ha₁ F u hF hu hFi hui
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let G (v : V) := bracket v ^ (-2 : ℝ) * u v
  let W (x : Z) := a (t x) * ⟪x.1.2, p x - x.1.1⟫ * u (p x) * F x.1.2
  have hp : Measurable p := by unfold p; fun_prop
  have ht : Measurable t := by unfold t; fun_prop
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul hu
  have hW : Measurable W := by
    have hat : Measurable fun x => a (t x) := ha.comp ht
    unfold W
    fun_prop
  let I (x : Z) := W x * G x.1.1
  have hIm : Measurable I := hW.mul (hG.comp (by fun_prop))
  have hun : eLpNorm u 2 volume ≠ ⊤ := by
    simpa only [Real.rpow_zero, one_mul] using
      ne_top_of_le_ne_top hui (weightedNorm_mono (by linarith : (0 : ℝ) ≤ γ / 2) 2 u)
  have hIbound : (∫⁻ x, ‖I x‖ₑ ∂K.collisionMeasure) ≤
      B * eLpNorm u 2 volume ^ 2 * N[2 + γ,1,F] := by
    rw [lintegral_enorm_collisionMeasure_eq hk hK.measurable_ang hkin hIm]
    have hh := hb ha₁ hF hu hu
    simpa only [I, W, G, p, t, zero_sub, Real.rpow_zero, one_mul, pow_two, mul_assoc] using hh
  have hI : Integrable I K.collisionMeasure :=
    ⟨hIm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr (hIbound.trans_lt
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB (ENNReal.pow_ne_top hun)) hFi).lt_top)⟩
  let A (x : Z) := Real.arccos (t x) * bracket x.1.2 ^ (2 : ℝ) *
    |F x.1.2| * u (p x) ^ 2
  have hAm : Measurable A := by
    have hbr : Measurable (fun v : V => bracket v ^ (2 : ℝ)) :=
      (continuous_bracket_rpow _).measurable
    have hw : Measurable fun x : Z => x.1.2 := measurable_snd.comp measurable_fst
    exact (((Real.continuous_arccos.measurable.comp ht).mul (hbr.comp hw)).mul
      (continuous_abs.measurable.comp (hF.comp hw))).mul ((hu.comp hp).pow_const 2)
  have hA : (∫⁻ x, ENNReal.ofReal (A x) ∂K.collisionMeasure) ≠ ⊤ := by
    have hh := lintegral_angular_gain_moment_le (α := 1) hK.measurable_ang hfwd hk hkin hγ
      2 0 hF hu
    dsimp only at hh
    simp only [Real.rpow_one, mul_zero, add_zero, Real.rpow_zero, one_mul] at hh
    have hJ := commutatorAngularMoment_ne_top hK hfwd (by norm_num : (0 : ℝ) < 1)
      (by linarith : 2 * s < 1)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ) (ENNReal.pow_ne_top hui)) hFi) hh
  have hOut : Integrable (fun x => W x * G (p x)) K.collisionMeasure := by
    refine ⟨(hW.mul (hG.comp hp)).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have hbound : ∀ᵐ x : Z ∂K.collisionMeasure, ‖W x * G (p x)‖ₑ ≤ 2 * ENNReal.ofReal (A x) := by
      filter_upwards [ae_inner_nonneg_collisionMeasure hk hK.measurable_ang hfwd] with x hx
      let θ := Real.arccos (t x)
      let w := bracket x.1.2
      let y := bracket (p x)
      have hw : 0 < w := bracket_pos _
      have hy : 0 < y := bracket_pos _
      have hθ : 0 ≤ θ := Real.arccos_nonneg _
      have hσ := norm_eq_of_mem_sphere x.2
      have hr : ‖x.1.1 - x.1.2‖ ≤ 2 * y * w := by
        have he := half_norm_le_norm_postVel_zero hσ hx
        rw [← postVel_sub _ _ (x.2 : V)] at he
        have hh : ‖p x - x.1.2‖ ≤ y * w := norm_sub_le_bracket_mul _ _
        linarith
      have hd : ‖p x - x.1.1‖ ≤ (2 * y * w) * θ := by
        rw [norm_postVel_sub_eq_mul_sin_half _ _ _ hσ]
        have hh : Real.sin (θ / 2) ≤ θ :=
          (Real.sin_le (by linarith : 0 ≤ θ / 2)).trans (by linarith)
        exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hr hθ)
      have hi : |⟪x.1.2, p x - x.1.1⟫| * y ^ (-2 : ℝ) ≤ 2 * θ * w ^ 2 := by
        rw [Real.rpow_neg hy.le, Real.rpow_two, ← div_eq_mul_inv]
        apply (div_le_iff₀ (sq_pos_of_pos hy)).mpr
        refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_le_bracket _) hd
          (norm_nonneg _) hw.le).trans ?_)
        nlinarith only [mul_nonneg (mul_nonneg hθ (sq_nonneg w))
          (mul_nonneg hy.le (sub_nonneg.mpr (one_le_bracket (p x))))]
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = |a (t x)| * (|⟪x.1.2, p x - x.1.1⟫| * y ^ (-2 : ℝ)) *
            (|F x.1.2| * u (p x) ^ 2) := by
          simp only [W, G, norm_mul, Real.norm_eq_abs,
            abs_of_nonneg (bracket_rpow_nonneg _ _), ← sq_abs (u (p x))]
          ring
        _ ≤ (2 * θ * w ^ 2) * (|F x.1.2| * u (p x) ^ 2) :=
          mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (bracket_rpow_nonneg _ _))
              (ha₁ _)).trans hi) (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        _ = _ := by dsimp only [A, θ, w]; rw [Real.rpow_two]; ring
    refine (lintegral_mono_ae hbound).trans_lt ?_
    rw [lintegral_const_mul _ hAm.ennreal_ofReal]
    exact (ENNReal.mul_ne_top (by norm_num) hA).lt_top
  have he (x : Z) : I x - W x * G (p x) = oddCommutatorIntegrandOnFunctions a F u u x := by
    simp only [I, W, G, p, t, oddCommutatorIntegrandOnFunctions]
    ring
  refine ⟨(hI.sub hOut).congr (ae_of_all _ he), ?_⟩
  have hCancel := integral_collision_displacement_eq_integral_difference (J := K)
    hk hK.measurable_ang (fun _ t => a t) F G u hI hOut
  change (∫ x, I x ∂K.collisionMeasure) =
    ∫ x, W x * (G x.1.1 - G (p x)) ∂K.collisionMeasure at hCancel
  simp only [mul_sub] at hCancel
  change (∫ x, I x ∂K.collisionMeasure) =
    ∫ x, I x - W x * G (p x) ∂K.collisionMeasure at hCancel
  simp only [he] at hCancel
  rw [← hCancel]
  exact (enorm_integral_le_lintegral_enorm _).trans hIbound

/-- In the mildly singular regime the signed displacement is integrable
under the partner moment of order (2+γ) and the weighted square norm. -/
theorem integrable_mild_odd_diagonal_commutatorOnFunctions {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hs : s < 1 / 2)
    {a : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ t, |a t| ≤ 1)
    {F u : V → ℝ} (hF : Measurable F) (hu : Measurable u)
    (hFi : N[2 + γ,1,F] ≠ ⊤) (hui : N[γ / 2,2,u] ≠ ⊤) :
    Integrable (oddCommutatorIntegrandOnFunctions a F u u) K.collisionMeasure := by
  obtain ⟨_, _, h⟩ :=
    exists_integrable_mild_odd_diagonal_commutatorOnFunctions hK hfwd hk hkin hγ hγ₁ hs
  exact (h ha ha₁ hF hu hFi hui).1

/-- The change of the radial cutoff through a collision is bounded by the scattering angle times
six times the partner velocity bracket. -/
private theorem abs_radial_cutoff_sub_le {R : ℝ} (hR : 1 ≤ R) (v w σ : V)
    (hσ : ‖σ‖ = 1) (hfwd : 0 ≤ ⟪v - w, σ⟫) :
    let q (y : V) := min 1 (max 0 (‖y‖ / R - 1))
    |q (postVel v w σ) - q v| ≤ 6 * bracket w * deviationAngle (v - w) σ := by
  intro q
  let p := postVel v w σ
  let θ := deviationAngle (v - w) σ
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hR₀ : 0 < R := by linarith
  by_cases h : 2 * R ≤ ‖p‖ ∧ 2 * R ≤ ‖v‖
  · have hq (y : V) (hy : 2 * R ≤ ‖y‖) : q y = 1 := by
      have hy' : 1 ≤ ‖y‖ / R - 1 := by
        have hd := (le_div_iff₀ hR₀).mpr hy
        linarith
      simp only [q, max_eq_right (zero_le_one.trans hy'), min_eq_left hy']
    rw [hq p h.1, hq v h.2, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (bracket_pos w).le) hθ
  · have hL : LipschitzWith ⟨R⁻¹, inv_nonneg.mpr hR₀.le⟩ (fun y : V => ‖y‖ / R - 1) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun y z => ?_
      simp only [dist_eq_norm, Real.norm_eq_abs, sub_sub_sub_cancel_right]
      rw [← sub_div, abs_div, abs_of_pos hR₀, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y z) (inv_nonneg.mpr hR₀.le)
    have hq := (hL.const_max 0).const_min 1
    have hdist : |q p - q v| ≤ ‖p - v‖ / R := by
      have ht := hq.dist_le_mul p v
      change dist (q p) (q v) ≤ R⁻¹ * dist p v at ht
      simpa only [dist_eq_norm, Real.norm_eq_abs, div_eq_inv_mul] using ht
    have hdisp : ‖p - v‖ ≤ ‖v - w‖ * θ := by
      rw [norm_postVel_sub_eq_mul_sin_half _ _ _ hσ]
      exact mul_le_mul_of_nonneg_left
        ((Real.sin_le (by linarith : 0 ≤ θ / 2)).trans (by linarith)) (norm_nonneg _)
    have hsmall (y : V) (hy : ‖y‖ < 2 * R) : bracket y ≤ 3 * R :=
      (bracket_le_one_add y).trans (by linarith)
    have hr : ‖v - w‖ ≤ 6 * R * bracket w := by
      by_cases hv : 2 * R ≤ ‖v‖
      · have hp : ‖p‖ < 2 * R := lt_of_not_ge fun hp => h ⟨hp, hv⟩
        have he := half_norm_le_norm_postVel_zero hσ hfwd
        rw [← postVel_sub _ _ σ] at he
        have hb := mul_le_mul_of_nonneg_right (hsmall p hp) (bracket_pos w).le
        linarith [norm_sub_le_bracket_mul p w]
      · have hb := mul_le_mul_of_nonneg_right (hsmall v (lt_of_not_ge hv)) (bracket_pos w).le
        have hm : 0 ≤ R * bracket w := mul_nonneg hR₀.le (bracket_pos w).le
        linarith [norm_sub_le_bracket_mul v w]
    refine hdist.trans ((div_le_div_of_nonneg_right hdisp hR₀.le).trans ?_)
    apply (div_le_iff₀ hR₀).mpr
    exact (mul_le_mul_of_nonneg_right hr hθ).trans_eq (by ring)

/-- Radial cutoffs approximate a finite-energy test in the collision form
of its own background. The bound uses its (2+γ) moment and the test's
(L^2_{γ/2}) norm. -/
theorem exists_compactlySupported_approx_collisionDifferenceEnergyWith
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hs : s < 1)
    {F u : V → ℝ} (hF : Measurable F) (hF₀ : ∀ v, 0 ≤ F v) (hu : Measurable u)
    (hFfin : N[2 + γ,1,F] ≠ ⊤) (hufin : N[γ / 2,2,u] ≠ ⊤)
    (hE : collisionDifferenceEnergyWith K F u ≠ ⊤) :
    ∃ f : ℕ → V → ℝ, (∀ n, Measurable (f n)) ∧
      (∀ (n : ℕ) v, 2 * ((n : ℝ) + 1) ≤ ‖v‖ → f n v = 0) ∧
      Tendsto (fun n => collisionDifferenceEnergyWith K F (fun v => u v - f n v))
        atTop (𝓝 0) ∧
      Tendsto (fun n => N[γ / 2,2,fun v => u v - f n v]) atTop (𝓝 0) ∧
      (∀ n, MemLp (fun v => bracket v ^ (γ / 2) * f n v) 2 volume) ∧
      (0 < s → (fracDiffENorm volume Set.univ 2 s (fun v => bracket v ^ (γ / 2) * u v)) ≠ ⊤ →
        ∀ n, (fracDiffENorm volume Set.univ 2 s (fun v => bracket v ^ (γ / 2) * f n v)) ≠ ⊤) :=
by
  let R (n : ℕ) := (n : ℝ) + 1
  let q (n : ℕ) (y : V) := min 1 (max 0 (‖y‖ / R n - 1))
  let f (n : ℕ) (y : V) := (1 - q n y) * u y
  have hR (n : ℕ) : 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hR₀ (n : ℕ) : 0 < R n := lt_of_lt_of_le zero_lt_one (hR n)
  have hq (n : ℕ) : Measurable (q n) := by unfold q; fun_prop
  have hq₀ (n : ℕ) (v : V) : 0 ≤ q n v := le_min zero_le_one (le_max_left _ _)
  have hq₁ (n : ℕ) (v : V) : q n v ≤ 1 := min_le_left _ _
  let U (v : V) := bracket v ^ (γ / 2) * u v
  have hUm : Measurable U := (continuous_bracket_rpow _).measurable.mul hu
  have hU : MemLp U 2 volume := ⟨hUm.aestronglyMeasurable, hufin.lt_top⟩
  have hqL (v : V) : Tendsto (fun n => q n v) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨m, hm⟩ := exists_nat_ge ‖v‖
    filter_upwards [eventually_ge_atTop m] with n hn
    have hnr : ‖v‖ ≤ R n := hm.trans (by dsimp [R]; exact_mod_cast Nat.le_succ_of_le hn)
    have hd : ‖v‖ / R n - 1 ≤ 0 :=
      sub_nonpos.mpr ((div_le_one (hR₀ n)).mpr hnr)
    simp [q, max_eq_left hd]
  refine ⟨f, fun n => (measurable_const.sub (hq n)).mul hu, fun n v hv => ?_, ?_⟩
  · have hv' : 1 ≤ ‖v‖ / R n - 1 := by
      have hd := (le_div_iff₀ (hR₀ n)).mpr hv
      linarith
    simp [f, q, max_eq_right (zero_le_one.trans hv'), min_eq_left hv']
  have he (n : ℕ) : (fun v => u v - f n v) = fun v => q n v * u v := by
    funext v
    dsimp only [f]
    ring
  constructor
  · let μ := K.collisionMeasure
    simp_rw [he]
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let θ (x : Z) := deviationAngle (x.1.1 - x.1.2) x.2
    let A (x : Z) := ENNReal.ofReal (F x.1.2 * (u (p x) - u x.1.1) ^ 2)
    let B (x : Z) := ENNReal.ofReal (θ x ^ 2 * bracket x.1.2 ^ (2 : ℝ) * F x.1.2 *
      u (p x) ^ 2)
    let G (n : ℕ) (x : Z) := ENNReal.ofReal
      (F x.1.2 * (q n (p x) * u (p x) - q n x.1.1 * u x.1.1) ^ 2)
    have hA : Measurable A := by unfold A p; fun_prop
    have hB : Measurable B := by
      have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
      unfold B p θ deviationAngle
      fun_prop
    have hG (n : ℕ) : Measurable (G n) := by
      have hqn := hq n
      unfold G p
      fun_prop
    have hBfin : (∫⁻ x, B x ∂μ) ≠ ⊤ := by
      have hh := lintegral_angular_gain_moment_le (α := 2) hK.measurable_ang hfwd hk hkin
        hγ 2 0 hF hu
      dsimp only at hh
      simp only [mul_zero, add_zero, Real.rpow_zero, one_mul, Real.rpow_two,
        abs_of_nonneg (hF₀ _)] at hh
      have hJ := commutatorAngularMoment_ne_top hK hfwd (by norm_num : (0 : ℝ) < 2)
        (by linarith : 2 * s < 2)
      have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (Real.sqrt (1 / 2)) ^ (-γ - 3))) hJ)
        (ENNReal.pow_ne_top (n := 2) hufin)) hFfin
      simpa only [B, p, θ, μ, Real.rpow_two] using ne_top_of_le_ne_top hfin hh
    have ht (x : Z) : Tendsto (fun n => G n x) atTop (𝓝 0) := by
      have h₁ := (hqL (p x)).mul_const (u (p x))
      have h₂ := (hqL x.1.1).mul_const (u x.1.1)
      have h₃ := ((h₁.sub h₂).pow 2).const_mul (F x.1.2)
      simpa only [G, Function.comp_def, zero_mul, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₃
    change Tendsto (fun n => ∫⁻ x, G n x ∂μ) atTop (𝓝 0)
    rw [show (0 : ℝ≥0∞) = (∫⁻ _ : Z, (0 : ℝ≥0∞) ∂μ) by simp]
    refine tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      (fun x => ENNReal.ofReal 2 * A x + ENNReal.ofReal 72 * B x) hG ?_ ?_ (ae_of_all _ ht)
    · intro n
      filter_upwards [ae_inner_nonneg_collisionMeasure hk hK.measurable_ang hfwd] with x hx
      have hδ := abs_radial_cutoff_sub_le (hR n) x.1.1 x.1.2 x.2
        (norm_eq_of_mem_sphere x.2) hx
      change |q n (p x) - q n x.1.1| ≤ 6 * bracket x.1.2 * θ x at hδ
      have hq₂ := pow_le_pow_left₀ (hq₀ n x.1.1) (hq₁ n x.1.1) 2
      have hδ₂ := pow_le_pow_left₀ (abs_nonneg _) hδ 2
      rw [sq_abs] at hδ₂
      let a := q n x.1.1 * (u (p x) - u x.1.1)
      let b := (q n (p x) - q n x.1.1) * u (p x)
      have hab : q n (p x) * u (p x) - q n x.1.1 * u x.1.1 = a + b := by
        dsimp [a, b]
        ring
      have ha : a ^ 2 ≤ (u (p x) - u x.1.1) ^ 2 := by
        dsimp only [a]
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by simpa only [one_pow] using hq₂)
      have hb : b ^ 2 ≤ 36 * (θ x ^ 2 * bracket x.1.2 ^ (2 : ℝ) * u (p x) ^ 2) := by
        dsimp only [b]
        rw [Real.rpow_two, mul_pow]
        exact (mul_le_mul_of_nonneg_right hδ₂ (sq_nonneg _)).trans_eq (by ring)
      have hsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
        nlinarith only [sq_nonneg (a - b)]
      have hA₀ := mul_nonneg (hF₀ x.1.2) (sq_nonneg (u (p x) - u x.1.1))
      have hB₀ := mul_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg (θ x)) (bracket_rpow_nonneg x.1.2 2)) (hF₀ x.1.2))
        (sq_nonneg (u (p x)))
      dsimp only [G, A, B]
      rw [hab, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 72),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hA₀) (mul_nonneg (by norm_num) hB₀)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left hsq (hF₀ x.1.2)).trans ?_
      calc
        _ ≤ F x.1.2 * (2 * ((u (p x) - u x.1.1) ^ 2 +
            36 * (θ x ^ 2 * bracket x.1.2 ^ (2 : ℝ) * u (p x) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ha hb)
            (by norm_num)) (hF₀ x.1.2)
        _ = _ := by ring
    · rw [lintegral_add_left (hA.const_mul _), lintegral_const_mul _ hA, lintegral_const_mul _ hB]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin⟩
  · have hmul (n : ℕ) (v : V) : bracket v ^ (γ / 2) * f n v = (1 - q n v) * U v := by
      dsimp [U, f]
      ring
    have hbound (n : ℕ) (v : V) : ‖1 - q n v‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hq₁ n v))]
      linarith [hq₀ n v]
    refine ⟨?_, ?_, ?_⟩
    · have hmul' (n : ℕ) (v : V) :
          bracket v ^ (γ / 2) * (u v - f n v) = q n v * U v := by
        dsimp [U, f]
        ring
      simp_rw [hmul']
      refine tendsto_eLpNorm_zero_of_dominated (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (fun n => ((hq n).mul hUm).aestronglyMeasurable)
        hU.norm (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
      · rw [norm_mul, Real.norm_of_nonneg (hq₀ n v)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hq₁ n v)
      · simpa only [zero_mul] using (hqL v).mul_const (U v)
    · intro n
      simp_rw [hmul]
      refine hU.mono ((measurable_const.sub (hq n)).mul hUm).aestronglyMeasurable ?_
      exact ae_of_all _ fun v => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hbound n v)
    · intro hs₀ hfin n
      have hqLips : LipschitzWith ⟨(R n)⁻¹, inv_nonneg.mpr (hR₀ n).le⟩
          (fun y : V => ‖y‖ / R n - 1) := by
        refine lipschitzWith_iff_dist_le_mul.mpr fun y z => ?_
        simp only [dist_eq_norm, Real.norm_eq_abs, sub_sub_sub_cancel_right]
        rw [← sub_div, abs_div, abs_of_pos (hR₀ n), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y z) (inv_nonneg.mpr (hR₀ n).le)
      have hLip : LipschitzWith ⟨(R n)⁻¹, inv_nonneg.mpr (hR₀ n).le⟩
          (fun y : V => 1 - q n y) := by
        refine lipschitzWith_iff_dist_le_mul.mpr fun y z => ?_
        have ht := ((hqLips.const_max 0).const_min 1).dist_le_mul y z
        change dist (q n y) (q n z) ≤ _ at ht
        simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using ht
      simp_rw [hmul]
      exact (fracDiffENorm_smul_lt_top_of_lipschitzOnWith (μ := volume) (Ω := Set.univ)
        (p := 2) (by norm_num) (by norm_num) hs₀ hs MeasurableSet.univ.nullMeasurableSet
        hLip.lipschitzOnWith (M := 1) (fun v _ => hbound n v)
        (by simpa using hU.aestronglyMeasurable) hfin.lt_top (by simpa using hU.eLpNorm_lt_top)).ne

end KineticTheory.Boltzmann.AMSY
