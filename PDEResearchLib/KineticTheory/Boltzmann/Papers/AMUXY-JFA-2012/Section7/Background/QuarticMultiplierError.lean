import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.MaxwellianDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.QuarticGaussianPairing

/-! # A smooth partner multiplier in the quartic Gaussian contribution

The quartic part of the Gaussian decomposition in the proof of Theorem 1.2 has a test coefficient
`(μ^a(v) - μ^a(v_*))⁴ μ^{2b}(v_*) u(v)`. The quartic factor vanishes to fourth order at grazing
collisions, which lets the singular kinetic factor be moved onto the test. This file shows that
inserting a Schwartz multiplier `η` on the partner velocity keeps this term absolutely integrable.
It is a step towards the differentiated background of Proposition 4.7 (p. 981), used in
`QuarticRemainder.lean`.

## Main definitions and results

* `globalInputSquare`: the square of the input side of Theorem 1.2 (p. 921),
  `‖f‖²_{L²_β} |||g|||² + ‖g‖²_{L²_β} |||f|||² + min{‖f‖² ‖g‖²_{L²_β}, ‖f‖²_{L²_β} ‖g‖²}` with
  `β = γ + 2s`.
* `IsPowerLawNonCutoff.exists_quarticPartnerMultiplier_error_le`: the error term with the increment
  `η(v_*) - η(v'_*)` is bounded by `C (globalInputSquare f g)^{1/2} |||u|||`.
* `IsPowerLawNonCutoff.exists_quarticPartnerMultiplier_le`: the full quartic term with the
  multiplier `η` satisfies the same bound.

## Proof outline

The singular factor `|v - v_*|^γ` is first replaced by the regularized power `⟨v - v_*⟩^γ`, with the
ratio moved into the test (`lintegral_regularized_quarticProduct_eq`). Cauchy–Schwarz on the
collision measure then separates an input factor, bounded by `globalInputSquare f g` through a
regularized moment bound, from a test factor. In the test factor, the quartic Gaussian difference
absorbs the ratio pointwise (`quarticPartnerMultiplier_pointwise_le`). The partner increment
contributes the clipped displacement `min{|v' - v|², 1}`. After a relabelling of the collision
(`lintegral_scaled_collisionPair_swap_eq`), this is bounded by `|||u|||²` through the grazing
asymptotics of the angular kernel.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "P" => (V × V)
local notation "Z" => P × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "L" => fun (b : ℝ) (f : V → ℝ) => ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)

/-! ### The input factor of Theorem 1.2 -/

/-- The input factor in the velocity estimate of Theorem 1.2 (p. 921), before taking its square
root:
`‖f‖²_{L²_β} |||g|||² + ‖g‖²_{L²_β} |||f|||² + min{‖f‖²_{L²} ‖g‖²_{L²_β}, ‖f‖²_{L²_β} ‖g‖²_{L²}}`.
Theorem 1.2 uses it with `β = γ + 2s`, i.e. the weight `⟨v⟩^{s+γ/2}`. -/
def AMUXY.JFA.globalInputSquare (K : CollisionKernel 3) (β : ℝ) (f g : V → ℝ) : ℝ≥0∞ :=
  L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
    min (L 0 f * L β g) (L β f * L 0 g)

/-! ### Pointwise and measure-theoretic steps -/

/-- A Schwartz partner profile `η` has a first difference bounded by the clipped displacement:
`|η(v) - η(w)|² ≤ D₀² min{|v - w|², 1}`, with `D₀` from the first two Schwartz seminorms. -/
private theorem AMUXY.JFA.schwartz_partner_sub_sq_le_clipped (η : S) (v w : V) :
    let D₀ := SchwartzMap.seminorm ℝ 0 1 η + 2 * SchwartzMap.seminorm ℝ 0 0 η
    ‖η v - η w‖ ^ 2 ≤ D₀ ^ 2 * min (‖v - w‖ ^ 2) 1 := by
  intro D₀
  have hD : ∀ v : V, ‖fderiv ℝ η v‖ ≤ D₀ := fun v =>
    (by simpa only [norm_iteratedFDeriv_one] using
      SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ η 1 v : ‖fderiv ℝ η v‖ ≤ _).trans
      (le_add_of_nonneg_right (by positivity))
  have hLip := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => η.differentiable v) (fun v _ => hD v)
    (convex_univ : Convex ℝ (Set.univ : Set V)) (Set.mem_univ w) (Set.mem_univ v)
  have hBound : ‖η v - η w‖ ≤ D₀ :=
    (norm_sub_le _ _).trans ((add_le_add (SchwartzMap.norm_le_seminorm ℝ η v)
      (SchwartzMap.norm_le_seminorm ℝ η w)).trans (by
        dsimp only [D₀]
        linarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 1) η]))
  by_cases h : ‖v - w‖ ^ 2 ≤ 1
  · rw [min_eq_left h]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hLip 2
  · rw [min_eq_right (le_of_not_ge h), mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hBound 2

/-- Rearrangement for Cauchy–Schwarz: the nonnegative kinetic multiplier `k` is moved into the test
factor. -/
private theorem AMUXY.JFA.ofReal_mul_enorm_collisionProduct {k m : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (f g : ℝ) :
    ENNReal.ofReal k * ‖m * f * g‖ₑ = ENNReal.ofReal m * (‖f‖ₑ * ‖k * g‖ₑ) := by
  rw [show ENNReal.ofReal k = ‖k‖ₑ by rw [← ofReal_norm, Real.norm_of_nonneg hk],
    show ENNReal.ofReal m = ‖m‖ₑ by rw [← ofReal_norm, Real.norm_of_nonneg hm]]
  simp only [enorm_mul, mul_left_comm, mul_assoc]

/-- The kinetic factor `|v - v_*|^γ / ⟨v - v_*⟩^γ` in a squared quartic test increment is absorbed
pointwise. The quartic Gaussian factor bounds it by a constant `W`, and the partner increment
contributes `D₀² min{|v' - v|², 1}`. -/
private theorem AMUXY.JFA.quarticPartnerMultiplier_pointwise_le {a b γ W D₀ : ℝ} (η u : S)
    (hW : 0 ≤ W)
    (hQuartic : ∀ v vₛ : V,
      (‖v - vₛ‖ ^ γ / bracket ‖v - vₛ‖ ^ γ) ^ 2 * ((M v ^ a - M vₛ ^ a) ^ 4) ^ 2 ≤ W)
    (hη : ∀ v vₛ : V, ‖η v - η vₛ‖ ^ 2 ≤ D₀ ^ 2 * min (‖v - vₛ‖ ^ 2) 1)
    (x : Z) :
    let k (l : ℝ) := l ^ γ / bracket l ^ γ
    let m (v : V) := M v ^ (2 * b)
    let U (p : P × P) := (M p.1.1 ^ a - M p.1.2 ^ a) ^ 4 * u p.1.1 *
      (η p.1.2 - η p.2.2)
    let T (p : P × P) := ENNReal.ofReal
      ((m p.1.1 + m p.2.1) * min (‖p.2.1 - p.1.1‖ ^ 2) 1 * u p.1.2 ^ 2)
    let T' := T ((collisionPair x).1.swap, (collisionPair x).2.swap)
    let w := ENNReal.ofReal (m x.1.2)
    let G := ‖k ‖x.1.1 - x.1.2‖ * U (collisionPair x)‖ₑ
    w * G ^ (2 : ℝ) ≤ ENNReal.ofReal (W * D₀ ^ 2) * T' := by
  intro k m U T T' w G
  have hsquare (v : ℝ) : ‖v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (v ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  let v := x.1.1
  let vₛ := x.1.2
  let vₛ' := postVelStar v vₛ x.2
  have hδ : ‖vₛ - vₛ'‖ = ‖vₛ' - vₛ‖ := norm_sub_rev _ _
  dsimp only [w, G, T', T, U, collisionPair, Prod.fst_swap, Prod.snd_swap]
  rw [hsquare, ← ENNReal.ofReal_mul (Real.rpow_nonneg (stdMaxwellian_pos _).le _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hmul := mul_le_mul (hQuartic v vₛ) (hη vₛ vₛ') (sq_nonneg _) hW
  have hh : 0 ≤ m vₛ := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hh' : 0 ≤ m vₛ' := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  change m vₛ * (k ‖v - vₛ‖ * ((M v ^ a - M vₛ ^ a) ^ 4 * u v *
    (η vₛ - η vₛ'))) ^ 2 ≤ (W * D₀ ^ 2) *
      ((m vₛ + m vₛ') * min (‖vₛ' - vₛ‖ ^ 2) 1 * u v ^ 2)
  calc
    _ = ((‖v - vₛ‖ ^ γ / bracket ‖v - vₛ‖ ^ γ) ^ 2 *
        ((M v ^ a - M vₛ ^ a) ^ 4) ^ 2 * ‖η vₛ - η vₛ'‖ ^ 2) * (m vₛ * u v ^ 2) := by
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [k]
      ring
    _ ≤ (W * (D₀ ^ 2 * min (‖vₛ - vₛ'‖ ^ 2) 1)) * (m vₛ * u v ^ 2) :=
      mul_le_mul_of_nonneg_right hmul (mul_nonneg hh (sq_nonneg _))
    _ ≤ _ := by
      rw [hδ]
      calc
        _ ≤ (W * (D₀ ^ 2 * min (‖vₛ' - vₛ‖ ^ 2) 1)) * ((m vₛ + m vₛ') * u v ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hh') (sq_nonneg _))
            (by positivity)
        _ = _ := by ring

/-- Transfer the kinetic power `|v - v_*|^γ` into the factor involving the test function. This
replaces the collision measure by the one with the regularized power `⟨v - v_*⟩^γ`. -/
private theorem AMUXY.JFA.lintegral_regularized_quarticProduct_eq {K : CollisionKernel 3} {γ : ℝ}
    (hk : Measurable K.kin) (hb : Measurable K.ang) (hkin : ∀ l ≥ 0, K.kin l = l ^ γ)
    (m Δ U : Z → ℝ) (hm : Measurable m) (hΔ : Measurable Δ) (hU : Measurable U)
    (hm₀ : ∀ x, 0 ≤ m x) :
    let R := K.regularizedPower γ
    let k (l : ℝ) := l ^ γ / bracket l ^ γ
    (∫⁻ x : Z, ‖m x * Δ x * U x‖ₑ ∂K.collisionMeasure) =
      ∫⁻ x : Z, ENNReal.ofReal (m x) *
        (‖Δ x‖ₑ * ‖k ‖x.1.1 - x.1.2‖ * U x‖ₑ) ∂ R.collisionMeasure := by
  intro R k
  have hkR : Measurable R.kin := by
    change Measurable (fun l : ℝ => (1 + l ^ 2) ^ (γ / 2))
    fun_prop
  have hk₀ : Measurable k := by unfold k; simp only [bracket_rpow_eq]; fun_prop
  have hMul (l : ℝ) (hl : 0 ≤ l) : K.kin l = R.kin l * k l := by
    rw [hkin l hl]
    change l ^ γ = (1 + l ^ 2) ^ (γ / 2) * k l
    unfold k
    rw [show (1 + l ^ 2) ^ (γ / 2) = bracket l ^ γ by
          rw [bracket_rpow_eq, Real.norm_eq_abs, sq_abs],
      mul_div_cancel₀ _ (bracket_rpow_pos _ _).ne']
  have hMeas : Measurable (fun x : Z => ‖m x * Δ x * U x‖ₑ) :=
    ((hm.mul hΔ).mul hU).enorm
  rw [lintegral_collisionMeasure_eq_of_kinetic_mul hk hkR hb rfl hk₀ hMul hMeas]
  refine lintegral_congr fun x => ofReal_mul_enorm_collisionProduct ?_ (hm₀ x) _ _
  exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (bracket_rpow_nonneg _ _)

/-- The collision measure admits label exchange `(v, v_*) ↔ (v_*, v)` in the nonnegative test
integral. -/
private theorem AMUXY.JFA.lintegral_scaled_collisionPair_swap_eq {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    (T : P × P → ℝ≥0∞) (hT : Measurable T) (c : ℝ≥0∞) :
    let T' (x : Z) := T ((collisionPair x).1.swap, (collisionPair x).2.swap)
    (∫⁻ x : Z, c * T' x ∂K.collisionMeasure) =
      c * ∫⁻ x : Z, T (collisionPair x) ∂K.collisionMeasure := by
  intro T'
  have hT' : Measurable T' := hT.comp (by
    have hp := (continuous_collisionPair (d := 3)).measurable
    exact (measurable_swap.comp (measurable_fst.comp hp)).prodMk
      (measurable_swap.comp (measurable_snd.comp hp)))
  rw [lintegral_const_mul _ hT']
  rw [← lintegral_collisionPair_swap_labels K hk hb hT]

/-! ### The quartic bounds -/

/-- A quartic Gaussian test coefficient allows transferring the singular kinetic factor to the test.
Multiplication by a smooth partner profile `η` then adds a term with a clipped first collision
displacement. That term is bounded by `C (globalInputSquare f g)^{1/2} |||u|||`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_quarticPartnerMultiplier_error_le
    {K : CollisionKernel 3}
    {s γ a b : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (ha : 0 < a) (hB : 0 < b) (η : S) :
    let q (u : V → ℝ) (p : P) := (M p.1 ^ a - M p.2 ^ a) ^ 4 * M p.2 ^ (2 * b) * u p.1
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g u : S,
      (∫⁻ x : Z, ‖perturbationInputDifference f g (collisionPair x) *
        (q u (collisionPair x).1 * (η (collisionPair x).1.2 - η (collisionPair x).2.2))‖ₑ
        ∂K.collisionMeasure) ≤
        C * globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ) *
          nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  intro q
  obtain ⟨b₀, hb₀, hAsymp⟩ := hK.grazing_asymptotic
  obtain ⟨C, hC, hInput⟩ :=
    exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_sq_le
      K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb₀ hK.forward_supported hK.measurable_angular
    hK.angular_mass_finite hk hkin hAsymp (τ := 2 * b) (by positivity)
  obtain ⟨A, hA, r, hr, hrπ, d, hd, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hK.s_pos hb₀ hK.measurable_angular
      hK.angular_mass_finite hAsymp
  have hγs : -(3 : ℝ) < γ + 2 * s := by linarith [hK.neg_three_lt_gamma, hK.s_pos]
  obtain ⟨B, hB', hMoment⟩ := hA.exists_lintegral_regularized_min_maxwellian_sum_le
    hK.forward_supported (by decide) hK.s_pos.le hK.s_lt_one hγs (b := 2 * b) (by positivity)
  obtain ⟨W, hW, hQuartic⟩ := exists_kineticPower_div_regularized_mul_quartic_sq_le (d := 3) ha
    hK.neg_three_lt_gamma
  obtain ⟨E, hE, hEnergy⟩ :=
    exists_lintegral_weighted_sq_le_nonIsotropicEnergy hK.measurable_angular (by decide)
      hK.s_pos.le hr hrπ hd hlo hkin
  let D₀ := (SchwartzMap.seminorm ℝ 0 1 η) + 2 * SchwartzMap.seminorm ℝ 0 0 η
  have hD₀ : 0 ≤ D₀ := by positivity
  have hη := schwartz_partner_sub_sq_le_clipped η
  let Z₀ : ℝ≥0∞ := ENNReal.ofReal (W * D₀ ^ 2) * B * E
  refine ⟨C ^ (1 / 2 : ℝ) * Z₀ ^ (1 / 2 : ℝ), by dsimp only [Z₀]; finiteness, fun f g u => ?_⟩
  let R := K.regularizedPower γ
  let k (l : ℝ) := l ^ γ / bracket l ^ γ
  let m (v : V) := M v ^ (2 * b)
  let Δ (p : P × P) := perturbationInputDifference f g p
  let U (p : P × P) := (M p.1.1 ^ a - M p.1.2 ^ a) ^ 4 * u p.1.1 * (η p.1.2 - η p.2.2)
  have hkR : Measurable R.kin := by change Measurable (fun l : ℝ => (1 + l ^ 2) ^ (γ / 2)); fun_prop
  have hk₀ : Measurable k := by unfold k; simp only [bracket_rpow_eq]; fun_prop
  have hm : Measurable m := continuous_maxwellian.measurable.pow_const _
  have hΔ : Measurable Δ := by unfold Δ perturbationInputDifference; fun_prop
  have hU : Measurable U := by unfold U; simp only [stdMaxwellian_def]; fun_prop
  let F (x : Z) := ‖Δ (collisionPair x)‖ₑ
  let G (x : Z) := ‖k ‖x.1.1 - x.1.2‖ * U (collisionPair x)‖ₑ
  let w (x : Z) := ENNReal.ofReal (m x.1.2)
  have hF : Measurable F := (hΔ.comp continuous_collisionPair.measurable).enorm
  have hG : Measurable G :=
    ((hk₀.comp (by fun_prop)).mul (hU.comp continuous_collisionPair.measurable)).enorm
  have hw : Measurable w := (hm.comp (by fun_prop)).ennreal_ofReal
  have hTerm (x : Z) : Δ (collisionPair x) *
      (q u (collisionPair x).1 * (η (collisionPair x).1.2 - η (collisionPair x).2.2)) =
        m x.1.2 * Δ (collisionPair x) * U (collisionPair x) := by
    dsimp only [q, m, U, collisionPair]
    ring
  change (∫⁻ x : Z, ‖Δ (collisionPair x) *
    (q u (collisionPair x).1 * (η (collisionPair x).1.2 - η (collisionPair x).2.2))‖ₑ
      ∂K.collisionMeasure) ≤ _
  simp_rw [hTerm]
  rw [lintegral_regularized_quarticProduct_eq hk hK.measurable_angular hkin
    (fun x => m x.1.2) (fun x => Δ (collisionPair x)) (fun x => U (collisionPair x)) (hm.comp (by
      fun_prop))
    (hΔ.comp continuous_collisionPair.measurable) (hU.comp continuous_collisionPair.measurable)
    (fun x => Real.rpow_nonneg (stdMaxwellian_pos x.1.2).le _)]
  have hCS := Inequalities.lintegral_mul_mul_le (μ := R.collisionMeasure) hw.aemeasurable
    hF.aemeasurable hG.aemeasurable
  refine hCS.trans ?_
  have hsquare (v : ℝ) : ‖v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (v ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  have hF₂ : (∫⁻ x : Z, w x * F x ^ (2 : ℝ) ∂ R.collisionMeasure) ≤
      C * globalInputSquare K (γ + 2 * s) f g := by
    have hf (x : Z) : w x * F x ^ (2 : ℝ) = ENNReal.ofReal (m x.1.2 * Δ (collisionPair x) ^ 2) := by
      simp only [w, F, hsquare]
      rw [← ENNReal.ofReal_mul (show 0 ≤ m x.1.2 from Real.rpow_nonneg (stdMaxwellian_pos _).le _)]
    simp_rw [hf]
    simpa only [R, m, Δ, globalInputSquare] using hInput f g
  let T (p : P × P) := ENNReal.ofReal
    ((m p.1.1 + m p.2.1) * min (‖p.2.1 - p.1.1‖ ^ 2) 1 * u p.1.2 ^ 2)
  have hT : Measurable T := by
    unfold T m
    simp only [stdMaxwellian_def]
    fun_prop
  let T' (x : Z) := T ((collisionPair x).1.swap, (collisionPair x).2.swap)
  have hG₂ : (∫⁻ x : Z, w x * G x ^ (2 : ℝ) ∂ R.collisionMeasure) ≤ Z₀ * nonIsotropicEnergy K u := by
    refine (lintegral_mono (g := fun x => ENNReal.ofReal (W * D₀ ^ 2) * T' x) fun x => ?_).trans ?_
    · exact quarticPartnerMultiplier_pointwise_le (b := b) η u hW hQuartic hη x
    · rw [lintegral_scaled_collisionPair_swap_eq hkR hK.measurable_angular T hT]
      have hEU := mul_le_mul_right (hEnergy u u.continuous.measurable) B
      exact (mul_le_mul_right ((hMoment u.continuous.measurable).trans hEU) _).trans_eq
        (by dsimp only [Z₀]; ac_rfl)
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hF₂ (by norm_num))
    (ENNReal.rpow_le_rpow hG₂ (by norm_num))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  ac_rfl

/-- The quartic term remains absolutely integrable after inserting any Schwartz multiplier `η` on
the partner velocity, with the Theorem 1.2 bound `C (globalInputSquare f g)^{1/2} |||u|||`. The
increment splits into a bounded multiple of the plain quartic increment, which is absolutely
integrable by the quartic Gaussian estimate, and the error term of
`exists_quarticPartnerMultiplier_error_le`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_quarticPartnerMultiplier_le
    {K : CollisionKernel 3}
    {s γ a b : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (ha : 0 < a) (hb : 0 < b) (η : S) :
    let q (u : V → ℝ) (p : P) := (M p.1 ^ a - M p.2 ^ a) ^ 4 * M p.2 ^ (2 * b) * u p.1
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g u : S,
      (∫⁻ x : Z, ‖perturbationInputDifference f g (collisionPair x) *
        (q u (collisionPair x).1 * η (collisionPair x).1.2 -
          q u (collisionPair x).2 * η (collisionPair x).2.2)‖ₑ ∂K.collisionMeasure) ≤
        C * globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ) *
          nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  intro q
  obtain ⟨b₀, hb₀, hAsymp⟩ := hK.grazing_asymptotic
  obtain ⟨A, hA, hMain⟩ := exists_lintegral_enorm_quartic_collision_le K hK.s_pos hK.s_lt_one
    hK.neg_three_lt_gamma hb₀ hK.forward_supported hK.measurable_angular hK.angular_mass_finite
    hk hkin hAsymp ha hb
  obtain ⟨B, hB, hErr⟩ := hK.exists_quarticPartnerMultiplier_error_le hk hkin ha hb η
  let E := ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 η)
  refine ⟨E * A + B, by dsimp only [E]; finiteness, fun f g u => ?_⟩
  let e (v : V) := η v
  let Δ (p : P × P) := perturbationInputDifference f g p
  let F (p : P × P) := ‖Δ p * (q u p.1 - q u p.2)‖ₑ
  let G (p : P × P) := ‖Δ p * (q u p.1 * (e p.1.2 - e p.2.2))‖ₑ
  have hF : Measurable F := by
    have hf := f.continuous.measurable
    have hg := g.continuous.measurable
    have hu := u.continuous.measurable
    unfold F Δ q perturbationInputDifference
    simp only [stdMaxwellian_def]
    fun_prop
  have hFM : Measurable (fun x : Z => F (collisionPair x)) :=
    hF.comp continuous_collisionPair.measurable
  have hEF : Measurable (fun x : Z => E * F (collisionPair x)) := hFM.const_mul _
  have hη (v : V) : ‖e v‖ₑ ≤ E := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ η v)
  have hq (p : P) : q u p =
      (M p.1 ^ a - M p.2 ^ a) ^ 4 * M p.2 ^ b * (M p.2 ^ b * u p.1) := by
    dsimp only [q]
    rw [two_mul, Real.rpow_add (stdMaxwellian_pos _)]
    ring
  have hM : (∫⁻ x : Z, F (collisionPair x) ∂K.collisionMeasure) ≤
      A * globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ) * nonIsotropicEnergy K u ^ (1 / 2 :
        ℝ) := by
    simpa only [F, Δ, hq, globalInputSquare] using hMain f g u
  refine (lintegral_mono (g := fun x : Z =>
    E * F (collisionPair x) + G (collisionPair x)) fun x => ?_).trans ?_
  · let p := collisionPair x
    have hs : Δ p * (q u p.1 * e p.1.2 - q u p.2 * e p.2.2) =
        e p.2.2 * (Δ p * (q u p.1 - q u p.2)) + Δ p * (q u p.1 * (e p.1.2 - e p.2.2)) := by ring
    change ‖Δ p * (q u p.1 * e p.1.2 - q u p.2 * e p.2.2)‖ₑ ≤ E * F p + G p
    rw [hs]
    have h₀ : ‖e p.2.2 * (Δ p * (q u p.1 - q u p.2))‖ₑ ≤ E * F p := by
      rw [enorm_mul]
      exact mul_le_mul_left (hη _) _
    exact (enorm_add_le _ _).trans (add_le_add h₀ le_rfl)
  · rw [lintegral_add_left hEF, lintegral_const_mul _ hFM]
    refine (add_le_add (mul_le_mul_right hM E) (hErr f g u)).trans_eq ?_
    simp only [add_mul, mul_assoc]

end KineticTheory.Boltzmann
