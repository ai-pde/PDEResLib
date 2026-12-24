import PDEResLib.FluidEquations.Euler.Compressible.Implosion.Linearized
import Mathlib.Analysis.Calculus.MeanValue
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Bracket
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weights: exponents, sonic point and the modified profile (BCGJVY §2.4, §3.1, Lemma 3.2)

Part of `LinearStability/Weights.lean` (see there for the overview). Exponents (`etaBar`,
`lamEta`), the sonic point, the cutoff and radial profiles, Lemma 3.2 ((3.3a)–(3.3d)) and the
integrated repulsivity (3.5).
-/

open PDEResLib (bracket bracket_le_of_norm_le bracket_pos bracket_rpow_sub_nat)
open Real Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open Symb

variable (P : ImplodingProfile)

/-! ### Exponents -/

/-- The weighted-`L²`-critical exponent `η̄ = −3 + 6(r − 1)` (2.31). -/
def etaBar : ℝ := -3 + 6 * (P.r - 1)

/-- The decay rate `λ_η = −½(3c̄_v + ½c̄_x(η + 3))` of Theorem 4.2 (4.5b). -/
def lamEta (η : ℝ) : ℝ := -(1 / 2) * (3 * P.cv + P.cx / 2 * (η + 3))

/-- `P.cx` is positive. -/
theorem cx_pos : 0 < P.cx := by
  unfold ImplodingProfile.cx
  have := P.one_lt_r
  positivity

/-- `λ_η = ¼ c̄_x (η̄ − η)` (4.5b), (4.19). -/
theorem lamEta_eq (η : ℝ) : lamEta P η = P.cx / 4 * (etaBar P - η) := by
  unfold lamEta etaBar ImplodingProfile.cv ImplodingProfile.cx
  have := P.one_lt_r
  field_simp
  ring

/-- If `η < etaBar P`, then `lamEta P η` is positive. -/
theorem lamEta_pos {η : ℝ} (h : η < etaBar P) : 0 < lamEta P η := by
  rw [lamEta_eq]
  exact mul_pos (by linarith [cx_pos P]) (by linarith)

/-! ### The sonic point (3.2) -/

/-- The sonic point `ξ* > 0`, the unique root of `c̄_x ξ + Ū(ξ) − C̄(ξ) = 0` (3.2). -/
def sonicPt : ℝ := P.sonic.exists.choose

/-- `sonicPt P` is positive. -/
theorem sonicPt_pos : 0 < sonicPt P := P.sonic.exists.choose_spec.1

/-- `P.cx * sonicPt P + P.U (sonicPt P) - P.C (sonicPt P)` vanishes. -/
theorem sonicPt_eq : P.cx * sonicPt P + P.U (sonicPt P) - P.C (sonicPt P) = 0 := by
  have := P.sonic.exists.choose_spec.2
  simpa [ImplodingProfile.cx, sonicPt] using this

/-! ### The cutoff and radial profiles -/

/-- The cutoff of (2.14): `χ ∈ C^∞_c(ℝ³)` radial with `1_{B₁} ≤ χ ≤ 1_{B₂}`. -/
structure IsRadialCutoff (χ : R3 → ℝ) : Prop where
  /-- `χ` is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- For every `X Y : R3`, if the norm of `X` equals the norm of `Y`, then `χ X` equals `χ Y`. -/
  radial : ∀ X Y : R3, ‖X‖ = ‖Y‖ → χ X = χ Y
  /-- For every `X`, `χ X` is nonnegative. -/
  nonneg : ∀ X, 0 ≤ χ X
  /-- For every `X`, `χ X` is bounded above by `1`. -/
  le_one : ∀ X, χ X ≤ 1
  /-- For every `X`, if the norm of `X` is bounded above by `1`, then `χ X` equals one. -/
  eq_one : ∀ X, ‖X‖ ≤ 1 → χ X = 1
  /-- For every `X`, if `2` is bounded above by the norm of `X`, then `χ X` vanishes. -/
  eq_zero : ∀ X, 2 ≤ ‖X‖ → χ X = 0

/-- The unit vector `e₀`, used to read off radial profiles. -/
abbrev eR : R3 := EuclideanSpace.single 0 1

/-- The radial profile `ξ ↦ f(ξ e₀)` of a field `f` on `ℝ³`; `∂_ξ f = deriv (radAt f)`. -/
def radAt {F : Type*} (f : R3 → F) (ξ : ℝ) : F := f (ξ • eR)

/-- The radial profile of the modified sound speed `C̄_s` (2.14a). -/
def CsRad (χ : R3 → ℝ) (R0 s : ℝ) : ℝ → ℝ := radAt (modSound P χ R0 s)

/-! ### Lemma 3.2: the modified profile -/

/-- Assume `0 < x`, `x ≤ y`, and `e ≤ 0`. Then `y ^ e` is bounded above by `x ^ e`. -/
theorem rpow_le_of_nonpos {x y e : ℝ} (hx : 0 < x) (hxy : x ≤ y) (he : e ≤ 0) :
    y ^ e ≤ x ^ e := by
  have hy : 0 < y := hx.trans_le hxy
  rw [show e = -(-e) by ring, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxy (by linarith))

/-- If `1 ≤ R0` and `0 ≤ s`, then `1` is bounded above by `Rs R0 P.cx s`. -/
theorem one_le_Rs {R0 s : ℝ} (hR0 : 1 ≤ R0) (hs : 0 ≤ s) : 1 ≤ Rs R0 P.cx s := by
  unfold Rs
  exact one_le_mul_of_one_le_of_one_le hR0 (Real.one_le_exp (mul_nonneg (cx_pos P).le hs))

/-- **Lemma 3.2, (3.3a), first part**: `C̄_s ≍ ⟨X⟩^{−r+1} + R_s^{−r+1}`, uniformly in `s ≥ 0`
and `R₀ ≥ 1`. -/
theorem modSound_comparable {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      c * (bracket X ^ (-P.r + 1) + Rs R0 P.cx s ^ (-P.r + 1)) ≤ modSound P χ R0 s X ∧
        modSound P χ R0 s X ≤ K * (bracket X ^ (-P.r + 1) + Rs R0 P.cx s ^ (-P.r + 1)) := by
  obtain ⟨c0, K0, hc0, hC⟩ := P.sound_comparable
  have hr := P.one_lt_r
  set e := -P.r + 1 with he
  have he0 : e ≤ 0 := by linarith
  set κ := √5 ^ e
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  set c := min (c0 / (1 + 1 / κ)) (min (c0 * κ) 1 / 2)
  have hc : 0 < c := lt_min (by positivity) (half_pos (lt_min (mul_pos hc0 hκ) one_pos))
  refine ⟨c, max K0 1, hc, fun R0 s hR0 hs X => ?_⟩
  have hR := one_le_Rs P hR0 hs
  set R := Rs R0 P.cx s
  set t := χ (R⁻¹ • X)
  have ht0 : 0 ≤ t := hχ.nonneg _
  have ht1 : t ≤ 1 := hχ.le_one _
  set a := soundField P.C X
  set b := R ^ e
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  set g := bracket X ^ e
  have hg : 0 < g := Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by positivity)) _
  have ha1 : c0 * g ≤ a := (hC X).1
  have ha2 : a ≤ K0 * g := (hC X).2
  have hmod : modSound P χ R0 s X = a * t + b * (1 - t) := rfl
  have hnX : ‖R⁻¹ • X‖ = ‖X‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < R)]; ring
  have hjX : ‖X‖ ≤ bracket X := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [hmod]
  constructor
  · -- lower bound, three cases
    by_cases h1 : ‖X‖ ≤ R
    · have ht : t = 1 := hχ.eq_one _ (by rw [hnX, div_le_one (by linarith)]; exact h1)
      rw [ht]
      have hjR : bracket X ≤ √5 * R := by
        unfold bracket
        rw [show √5 * R = √(5 * R ^ 2) by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]]
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X])
      have hbg : b ≤ g / κ := by
        have := rpow_le_of_nonpos (Real.sqrt_pos.2 (by positivity)) hjR he0
        rw [Real.mul_rpow (by positivity) (by linarith)] at this
        rw [le_div_iff₀ hκ, mul_comm]; exact this
      have h2 : c * (g + b) ≤ c0 / (1 + 1 / κ) * (g + b) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      have h3 : c0 / (1 + 1 / κ) * (g + b) ≤ c0 * g := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : g + b ≤ g * (1 + 1 / κ) := by
          have : g / κ = g * (1 / κ) := by ring
          linarith
        nlinarith
      nlinarith
    · push Not at h1
      have hgb : g ≤ b := rpow_le_of_nonpos (by linarith) (h1.le.trans hjX) he0
      by_cases h2 : 2 * R ≤ ‖X‖
      · have ht : t = 0 := hχ.eq_zero _ (by rw [hnX, le_div_iff₀ (by linarith)]; linarith)
        rw [ht]
        have : c ≤ 1 / 2 := (min_le_right _ _).trans (by
          have := min_le_right (c0 * κ) 1; linarith)
        nlinarith
      · push Not at h2
        have hjR : bracket X ≤ √5 * R := by
          unfold bracket
          rw [show √5 * R = √(5 * R ^ 2) by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]]
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X])
        have hκb : κ * b ≤ g := by
          have := rpow_le_of_nonpos (Real.sqrt_pos.2 (by positivity)) hjR he0
          rwa [Real.mul_rpow (by positivity) (by linarith)] at this
        have hab : min (c0 * κ) 1 * b ≤ a * t + b * (1 - t) := by
          have h3 : min (c0 * κ) 1 * b ≤ a := by
            calc min (c0 * κ) 1 * b ≤ c0 * κ * b :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le
              _ ≤ c0 * g := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hκb hc0.le
              _ ≤ a := ha1
          have h4 : min (c0 * κ) 1 * b ≤ b := by
            have := min_le_right (c0 * κ) 1; nlinarith
          nlinarith
        have h5 : c * (g + b) ≤ min (c0 * κ) 1 / 2 * (g + b) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        have h6 : 0 ≤ min (c0 * κ) 1 := le_min (by positivity) zero_le_one
        nlinarith
  · -- upper bound
    have hK : K0 ≤ max K0 1 := le_max_left _ _
    have hK1 : 1 ≤ max K0 1 := le_max_right _ _
    have h1 : a * t ≤ a := mul_le_of_le_one_right (by linarith [mul_pos hc0 hg]) ht1
    have h2 : b * (1 - t) ≤ b := mul_le_of_le_one_right hb.le (by linarith)
    have h3 := mul_le_mul_of_nonneg_right hK hg.le
    have h4 : b ≤ max K0 1 * b := le_mul_of_one_le_left hb.le hK1
    nlinarith

/-- Assume `IsRadialCutoff χ`, `1 ≤ i`, and `‖Y‖ < 1 ∨ 2 < ‖Y‖`. Then `iteratedFDeriv ℝ i χ Y`
vanishes. -/
theorem iteratedFDeriv_cutoff_eq_zero {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {i : ℕ} (hi : 1 ≤ i)
    {Y : R3} (hY : ‖Y‖ < 1 ∨ 2 < ‖Y‖) : iteratedFDeriv ℝ i χ Y = 0 := by
  have hc : ∀ a : ℝ, χ =ᶠ[nhds Y] (fun _ => a) → iteratedFDeriv ℝ i χ Y = 0 := fun a h => by
    rw [(h.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]; rfl
  rcases hY with hY | hY
  · refine hc 1 ?_
    filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hY] with Z hZ
    exact hχ.eq_one Z (le_of_lt hZ)
  · refine hc 0 ?_
    filter_upwards [(continuous_norm.isOpen_preimage (Ioi (2 : ℝ)) isOpen_Ioi).mem_nhds hY] with Z hZ
    exact hχ.eq_zero Z (le_of_lt hZ)

/-- If `IsRadialCutoff χ`, then `cutoffR χ R` is smooth. -/
theorem contDiff_cutoffR {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (R : ℝ) :
    ContDiff ℝ ∞ (cutoffR χ R) :=
  hχ.contDiff.comp (contDiff_const_smul _)

/-- `χ_R` is a symbol of order `0`, uniformly in `R ≥ 1`, and `Dⁱχ_R` (`i ≥ 1`) is supported in
`{R ≤ |X| ≤ 2R}`. -/
theorem exists_symb_cutoffR {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ R : ℝ, 1 ≤ R → ∀ X : R3,
      SymbAt (cutoffR χ R) K 1 X ∧ ∀ i, 1 ≤ i → iteratedFDeriv ℝ i (cutoffR χ R) X ≠ 0 →
        R ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * R := by
  have hcs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 2) fun X hX => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hX
    exact hχ.eq_zero X hX.le
  have hb : ∀ i : ℕ, ∃ M : ℝ, ∀ Y, ‖iteratedFDeriv ℝ i χ Y‖ ≤ M := fun i =>
    (hχ.contDiff.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support (hcs.iteratedFDeriv i)
  choose M hM using hb
  refine ⟨fun i => |M i| * √5 ^ i + 1, fun i => by positivity, fun R hR X => ?_⟩
  have hR0 : 0 < R := by linarith
  set L : R3 →L[ℝ] R3 := R⁻¹ • ContinuousLinearMap.id ℝ R3
  have hL : ‖L‖ ≤ R⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hR0.le) fun x => ?_
    simp [L, norm_smul, abs_of_pos hR0]
  have hcomp : cutoffR χ R = χ ∘ L := by funext Y; rfl
  have hD : ∀ i, iteratedFDeriv ℝ i (cutoffR χ R) X =
      (iteratedFDeriv ℝ i χ (L X)).compContinuousLinearMap fun _ => L := fun i => by
    rw [hcomp, L.iteratedFDeriv_comp_right hχ.contDiff X (by exact_mod_cast le_top)]
  have hLX : ‖L X‖ = ‖X‖ / R := by
    change ‖R⁻¹ • X‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0]; ring
  have hsupp : ∀ i, 1 ≤ i → iteratedFDeriv ℝ i (cutoffR χ R) X ≠ 0 →
      R ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * R := fun i hi h => by
    by_contra hc
    apply h
    rw [hD, iteratedFDeriv_cutoff_eq_zero hχ hi]
    · ext; simp
    rw [hLX]
    rcases not_and_or.1 hc with h1 | h1
    · left; rw [div_lt_one hR0]; linarith
    · right; rw [lt_div_iff₀ hR0]; linarith
  refine ⟨fun i => ?_, hsupp⟩
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]
    simp only [pow_zero, mul_one]
    have h1 := hχ.nonneg (R⁻¹ • X)
    have h2 := hχ.le_one (R⁻¹ • X)
    change ‖χ (R⁻¹ • X)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    linarith [abs_nonneg (M 0)]
  · by_cases h0 : iteratedFDeriv ℝ (i + 1) (cutoffR χ R) X = 0
    · rw [h0, norm_zero]; have := rho_nonneg X (i + 1); positivity
    · obtain ⟨h1, h2⟩ := hsupp (i + 1) (by omega) h0
      have hjR : bracket X ≤ √5 * R := by
        have := bracket_le_of_norm_le hR one_le_two h2; norm_num at this; exact this
      have hRinv : R⁻¹ ≤ √5 * (bracket X)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (bracket_pos X), inv_mul_eq_div, div_le_iff₀ hR0]
        linarith
      rw [hD]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hLp : ‖L‖ ^ (i + 1) ≤ √5 ^ (i + 1) * (bracket X)⁻¹ ^ (i + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hL.trans hRinv) _
      calc ‖iteratedFDeriv ℝ (i + 1) χ (L X)‖ * ‖L‖ ^ (i + 1)
          ≤ |M (i + 1)| * (√5 ^ (i + 1) * (bracket X)⁻¹ ^ (i + 1)) :=
            mul_le_mul ((hM _ _).trans (le_abs_self _)) hLp (by positivity) (abs_nonneg _)
        _ ≤ (|M (i + 1)| * √5 ^ (i + 1) + 1) * 1 * (bracket X)⁻¹ ^ (i + 1) := by
            have := rho_nonneg X (i + 1)
            nlinarith

/-- The profile `C̄` as a symbol of order `−r + 1` (3.1a). -/
theorem exists_symb_sound : ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∀ X, SymbAt (soundField P.C) K (bracket X ^ (-P.r + 1)) X := by
  have h := P.sound_decay
  choose K hK using h
  refine ⟨fun i => |K i|, fun _ => abs_nonneg _, fun X i => ?_⟩
  refine (hK i X).trans ?_
  rw [bracket_rpow_sub_nat]
  have : 0 ≤ bracket X ^ (-P.r + 1) * (bracket X)⁻¹ ^ i :=
    mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (rho_nonneg X i)
  nlinarith [le_abs_self (K i)]

/-- The profile `Ū` as a symbol of order `−r + 1` (3.1a). -/
theorem exists_symb_vel : ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∀ X, SymbAt (velField P.U) K (bracket X ^ (-P.r + 1)) X := by
  have h := P.vel_decay
  choose K hK using h
  refine ⟨fun i => |K i|, fun _ => abs_nonneg _, fun X i => ?_⟩
  refine (hK i X).trans ?_
  rw [bracket_rpow_sub_nat]
  have : 0 ≤ bracket X ^ (-P.r + 1) * (bracket X)⁻¹ ^ i :=
    mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (rho_nonneg X i)
  nlinarith [le_abs_self (K i)]

/-- `R^{−r+1} ≤ 5^{(r−1)/2}⟨X⟩^{−r+1}` on `{|X| ≤ 2R}`. -/
theorem Rpow_le_of_norm_le {R : ℝ} (hR : 1 ≤ R) {X : R3} (hX : ‖X‖ ≤ 2 * R) :
    R ^ (-P.r + 1) ≤ √5 ^ (P.r - 1) * bracket X ^ (-P.r + 1) := by
  have hjR : bracket X ≤ √5 * R := by
    have := bracket_le_of_norm_le hR one_le_two hX; norm_num at this; exact this
  have h5 : (0 : ℝ) < √5 := by positivity
  have hj0 := bracket_pos X
  have h1 : bracket X / √5 ≤ R := by rw [div_le_iff₀ h5]; linarith
  have h2 := rpow_le_of_nonpos (by positivity) h1 (show -P.r + 1 ≤ 0 by linarith [P.one_lt_r])
  rw [Real.div_rpow hj0.le h5.le] at h2
  refine h2.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← Real.rpow_neg h5.le, mul_comm]
  ring_nf

/-- `modSound P χ R0 s` is given pointwise by `fun X => (soundField P.C X * cutoffR χ (Rs R0 P.cx
s) X + (-(Rs R0 P.cx s ^ (-P.r + 1))) • cutoffR χ (Rs R0 P.cx s) X) + Rs R0 P.cx s ^ (-P.r + 1)`.
-/
theorem modSound_eq_fun {χ : R3 → ℝ} (R0 s : ℝ) : modSound P χ R0 s = fun X =>
    (soundField P.C X * cutoffR χ (Rs R0 P.cx s) X +
      (-(Rs R0 P.cx s ^ (-P.r + 1))) • cutoffR χ (Rs R0 P.cx s) X) +
      Rs R0 P.cx s ^ (-P.r + 1) := by
  funext X; simp only [modSound, smul_eq_mul]; ring

/-- **(3.3a)** in symbol form: `‖DᵏC̄_s(X)‖ ≤ Kₖ⟨X⟩^{−r+1−k}` for `k ≥ 1`. -/
theorem exists_modSound_symb {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3, ∀ k, 1 ≤ k →
      ‖iteratedFDeriv ℝ k (modSound P χ R0 s) X‖ ≤ K k * bracket X ^ (-P.r + 1) *
          (bracket X)⁻¹ ^ k := by
  obtain ⟨Kc, hKc0, hKc⟩ := exists_symb_sound P
  obtain ⟨Kχ, hKχ0, hKχ⟩ := exists_symb_cutoffR hχ
  have hr := P.one_lt_r
  refine ⟨fun k => leib Kc Kχ k + √5 ^ (P.r - 1) * Kχ k, fun k => ?_,
    fun R0 s hR0 hs X k hk => ?_⟩
  · have : 0 ≤ leib Kc Kχ k := Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hKc0 i)) (hKχ0 _)
    exact add_nonneg this (mul_nonneg (by positivity) (hKχ0 k))
  have hR := one_le_Rs P hR0 hs
  set R := Rs R0 P.cx s
  set b := R ^ (-P.r + 1)
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hχX, hsupp⟩ := hKχ R hR X
  have hcC := contDiff_cutoffR hχ R
  have hprod := SymbAt.mul P.contDiff_sound hcC (hKc X) hχX
  have hs1 : ContDiff ℝ ∞ fun X => soundField P.C X * cutoffR χ R X := P.contDiff_sound.mul hcC
  have hs2 : ContDiff ℝ ∞ fun X => (-b) • cutoffR χ R X := hcC.const_smul _
  have hk0 : k ≠ 0 := by omega
  rw [modSound_eq_fun, fun_iteratedFDeriv_add_apply ((hs1.add hs2).contDiffAt.of_le
      (by exact_mod_cast le_top)) contDiff_const.contDiffAt,
    iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, add_zero,
    fun_iteratedFDeriv_add_apply (hs1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hs2.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' (hcC.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_add_le _ _).trans ?_
  have hρ := rho_nonneg X k
  have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r + 1)).le
  have t1 := hprod k
  rw [mul_one] at t1
  have t2 : ‖(-b) • iteratedFDeriv ℝ k (cutoffR χ R) X‖ ≤
      √5 ^ (P.r - 1) * Kχ k * bracket X ^ (-P.r + 1) * (bracket X)⁻¹ ^ k := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hb0]
    by_cases h0 : iteratedFDeriv ℝ k (cutoffR χ R) X = 0
    · rw [h0, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hKχ0 k)) hj) hρ
    · obtain ⟨-, h2⟩ := hsupp k hk h0
      have hbX := Rpow_le_of_norm_le P hR h2
      have h3 := hχX k
      rw [mul_one] at h3
      calc b * ‖iteratedFDeriv ℝ k (cutoffR χ R) X‖
          ≤ (√5 ^ (P.r - 1) * bracket X ^ (-P.r + 1)) * (Kχ k * (bracket X)⁻¹ ^ k) :=
            mul_le_mul hbX h3 (norm_nonneg _) (by positivity)
        _ = _ := by ring
  calc _ ≤ leib Kc Kχ k * bracket X ^ (-P.r + 1) * (bracket X)⁻¹ ^ k +
        √5 ^ (P.r - 1) * Kχ k * bracket X ^ (-P.r + 1) * (bracket X)⁻¹ ^ k := add_le_add t1 t2
    _ = _ := by ring

/-- **Lemma 3.2, (3.3a), second part**: `|∇ᵏC̄_s| ≲ₖ ⟨X⟩^{−r+1−k}` for `k ≥ 1`, uniformly in
`s ≥ 0` and `R₀ ≥ 1`. -/
theorem modSound_iteratedFDeriv_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      ‖iteratedFDeriv ℝ k (modSound P χ R0 s) X‖ ≤ K * bracket X ^ (-P.r + 1 - k) := by
  obtain ⟨K, -, hK⟩ := exists_modSound_symb P hχ
  refine ⟨K k, fun R0 s hR0 hs X => ?_⟩
  rw [bracket_rpow_sub_nat, ← mul_assoc]
  exact hK R0 s hR0 hs X k hk

/-- `C̄_s` is smooth in `X`. -/
theorem contDiff_modSound {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (R0 s : ℝ) :
    ContDiff ℝ ∞ (modSound P χ R0 s) := by
  have h1 : ContDiff ℝ ∞ fun X : R3 => χ ((Rs R0 P.cx s)⁻¹ • X) :=
    hχ.contDiff.comp (contDiff_const_smul _)
  exact (P.contDiff_sound.mul h1).add (contDiff_const.mul (contDiff_const.sub h1))

/-- **Lemma 3.2, (3.3b)** (interior repulsivity of the modified profile). -/
theorem deriv_C_abs_le (ξ : ℝ) (hξ : 0 ≤ ξ) :
    |deriv (fun t => P.C |t|) ξ| ≤ |deriv P.C ξ| := by
  rcases hξ.eq_or_lt with rfl | hξ
  · -- an even function has zero derivative at `0`
    have h0 : deriv (fun t => P.C |t|) 0 = 0 := by
      by_cases hd : DifferentiableAt ℝ (fun t => P.C |t|) 0
      · have h1 := deriv_comp_neg (f := fun t => P.C |t|) (x := 0)
        simp only [abs_neg, neg_zero] at h1
        linarith
      · exact deriv_zero_of_not_differentiableAt hd
    rw [h0, abs_zero]; exact abs_nonneg _
  · have h : (fun t => P.C |t|) =ᶠ[nhds ξ] P.C := by
      filter_upwards [lt_mem_nhds hξ] with t ht
      rw [abs_of_pos ht]
    rw [h.deriv_eq]

/-- **Lemma 3.2, (3.3b)** (interior repulsivity of the modified profile). (With the full
repulsivity (3.1b) of `ImplodingProfile`, any `ξ₁ > ξ*` works.) -/
theorem modSound_repulsive {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ c1 ξ1 R01 : ℝ, 0 < c1 ∧ sonicPt P < ξ1 ∧ ∀ R0 s : ℝ, R01 ≤ R0 → 0 ≤ s →
      ∀ ξ ∈ Icc 0 ξ1, c1 < P.cx + deriv P.U ξ - |deriv (CsRad P χ R0 s) ξ| := by
  obtain ⟨c0, hc0, hrep⟩ := P.repulsive
  have hs := sonicPt_pos P
  refine ⟨c0, sonicPt P + 1, sonicPt P + 2, hc0, by linarith, fun R0 s hR0 hs0 ξ hξ => ?_⟩
  have hR0' : 0 < R0 := by linarith
  have hRs : ξ < Rs R0 P.cx s := by
    have : R0 ≤ Rs R0 P.cx s := le_mul_of_one_le_right hR0'.le
      (Real.one_le_exp (mul_nonneg (cx_pos P).le hs0))
    linarith [hξ.2]
  have hx := P.modSound_eventuallyEq (fun Y hY => hχ.eq_one Y hY.le) hR0' (s := s)
    (X := ξ • eR) (by simpa [norm_smul, abs_of_nonneg hξ.1] using hRs)
  have hc : Continuous fun t : ℝ => t • eR := continuous_id.smul continuous_const
  have hrad : CsRad P χ R0 s =ᶠ[nhds ξ] fun t => P.C |t| := by
    have := hx.comp_tendsto (hc.tendsto ξ)
    filter_upwards [this] with t ht
    simp only [Function.comp] at ht
    rw [CsRad, radAt, ht]
    simp [soundField, norm_smul]
  rw [hrad.deriv_eq]
  have := hrep ξ hξ.1
  have := deriv_C_abs_le P ξ hξ.1
  have hcx : P.cx = 1 / P.r := rfl
  linarith

/-! #### The integrated repulsivity (3.5) -/

/-- The derivative of `P.U` at `ξ` is `deriv P.U ξ`. -/
theorem hasDerivAt_U (ξ : ℝ) : HasDerivAt P.U (deriv P.U ξ) ξ :=
  (P.contDiff_U.differentiable (by simp) ξ).hasDerivAt

/-- The derivative of `P.C` at `ξ` is `deriv P.C ξ`. -/
theorem hasDerivAt_C (ξ : ℝ) : HasDerivAt P.C (deriv P.C ξ) ξ :=
  (P.contDiff_C.differentiable (by simp) ξ).hasDerivAt

/-- **(3.5a)**: `c̄_x ξ + Ū(ξ) ≥ c₀ ξ` for `ξ ≥ 0`, where `c₀` is the repulsivity constant (3.1b).
-/
theorem repulsive_integrated {c0 : ℝ}
    (hc0 : ∀ ξ : ℝ, 0 ≤ ξ → c0 < P.cx + deriv P.U ξ - |deriv P.C ξ|) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    c0 * ξ ≤ P.cx * ξ + P.U ξ := by
  rcases hξ.eq_or_lt with rfl | hξ
  · simp [P.U_zero]
  set g : ℝ → ℝ := fun t => P.cx * t + P.U t - c0 * t
  have hg : ∀ t, HasDerivAt g (P.cx + deriv P.U t - c0) t := fun t => by
    have h := (((hasDerivAt_id t).const_mul P.cx).add (hasDerivAt_U P t)).sub
      ((hasDerivAt_id t).const_mul c0)
    simp only [id, mul_one] at h
    exact h
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hg t).continuousAt
      |>.continuousWithinAt) (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hg t).deriv]
    have := hc0 t (interior_subset ht)
    linarith [abs_nonneg (deriv P.C t)]
  have := hmono (mem_Ici.2 le_rfl) hξ.le hξ.le
  simp [g, P.U_zero] at this
  linarith

/-- **(3.3d)**: `c̄_x + ξ⁻¹Ū(ξ) > c₁` for `ξ > 0` (any `c₁` below the repulsivity constant). -/
theorem cx_add_U_div_gt : ∃ c1 : ℝ, 0 < c1 ∧ ∀ ξ : ℝ, 0 < ξ → c1 < P.cx + P.U ξ / ξ := by
  obtain ⟨c0, hc0, hrep⟩ := P.repulsive
  refine ⟨c0 / 2, by positivity, fun ξ hξ => ?_⟩
  have h := repulsive_integrated P hrep hξ.le
  have : P.cx + P.U ξ / ξ = (P.cx * ξ + P.U ξ) / ξ := by field_simp
  rw [this, lt_div_iff₀ hξ]
  nlinarith

/-- **(3.5b)**: `c̄_x ξ + Ū(ξ) − C̄(ξ) ≥ c₀(ξ − ξ*)` for `ξ ≥ ξ*`. -/
theorem outgoing_integrated {c0 : ℝ}
    (hc0 : ∀ ξ : ℝ, 0 ≤ ξ → c0 < P.cx + deriv P.U ξ - |deriv P.C ξ|) {ξ : ℝ}
    (hξ : sonicPt P ≤ ξ) : c0 * (ξ - sonicPt P) ≤ P.cx * ξ + P.U ξ - P.C ξ := by
  set g : ℝ → ℝ := fun t => P.cx * t + P.U t - P.C t - c0 * t
  have hg : ∀ t, HasDerivAt g (P.cx + deriv P.U t - deriv P.C t - c0) t := fun t => by
    have h := ((((hasDerivAt_id t).const_mul P.cx).add (hasDerivAt_U P t)).sub
      (hasDerivAt_C P t)).sub ((hasDerivAt_id t).const_mul c0)
    simp only [id, mul_one] at h
    exact h
  have hs := (sonicPt_pos P).le
  have hmono : MonotoneOn g (Ici (sonicPt P)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t _ => (hg t).continuousAt
      |>.continuousWithinAt) (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hg t).deriv]
    have ht' : sonicPt P ≤ t := interior_subset ht
    have := hc0 t (hs.trans ht')
    linarith [le_abs_self (deriv P.C t)]
  have := hmono (mem_Ici.2 le_rfl) hξ hξ
  have h0 := sonicPt_eq P
  simp only [g] at this
  linarith

/-- **Lemma 3.2, (3.3c)** (outgoing property outside the sonic point). -/
theorem modSound_outgoing {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ R01 : ℝ, ∀ R0 s : ℝ, R01 ≤ R0 → 0 ≤ s → ∀ ξ : ℝ, sonicPt P < ξ →
      min (P.cx * ξ + P.U ξ - P.C ξ) (P.cx * ξ / 2) ≤ P.cx * ξ + P.U ξ - CsRad P χ R0 s ξ ∧
        0 < min (P.cx * ξ + P.U ξ - P.C ξ) (P.cx * ξ / 2) := by
  obtain ⟨c0, hc0, hrep⟩ := P.repulsive
  obtain ⟨Kv, hKv⟩ := P.vel_decay 0
  obtain ⟨c, KC, hc, hcomp⟩ := modSound_comparable P hχ
  have hcx := cx_pos P
  have hr := P.one_lt_r
  set M := |Kv| + 2 * |KC|
  refine ⟨max 1 (2 * M / P.cx + 1), fun R0 s hR0 hs ξ hξ => ?_⟩
  have hR01 : 1 ≤ R0 := (le_max_left _ _).trans hR0
  have hs' := sonicPt_pos P
  have hξ0 : 0 < ξ := hs'.trans hξ
  have hA : 0 < P.cx * ξ + P.U ξ - P.C ξ := by
    have := outgoing_integrated P (fun t ht => hrep t ht) hξ.le
    have : 0 < c0 * (ξ - sonicPt P) := mul_pos hc0 (by linarith)
    have hcx' : P.cx = 1 / P.r := rfl
    linarith
  refine ⟨?_, lt_min hA (by positivity)⟩
  set R := Rs R0 P.cx s
  have hR : 1 ≤ R := one_le_Rs P hR01 hs
  have hnorm : ‖ξ • eR‖ = ξ := by simp [norm_smul, abs_of_pos hξ0]
  by_cases hξR : ξ ≤ R
  · refine min_le_left _ _ |>.trans (le_of_eq ?_)
    have h1 : χ (R⁻¹ • (ξ • eR)) = 1 := hχ.eq_one _ (by
      rw [norm_smul, hnorm, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < R)]
      exact inv_mul_le_one_of_le₀ hξR (by linarith))
    have h2 : CsRad P χ R0 s ξ = P.C ξ := by
      rw [CsRad, radAt]
      unfold modSound cutoffR
      rw [h1]
      simp only [soundField, hnorm, mul_one, sub_self, mul_zero, add_zero]
    rw [h2]
  · push Not at hξR
    refine min_le_right _ _ |>.trans ?_
    have hj1 : 1 ≤ bracket (ξ • eR) := by
      unfold bracket; rw [Real.one_le_sqrt]; nlinarith [norm_nonneg (ξ • eR)]
    have hp : bracket (ξ • eR) ^ (-P.r + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith)
    have hp0 : 0 ≤ bracket (ξ • eR) ^ (-P.r + 1) := (Real.rpow_pos_of_pos (by linarith) _).le
    have hb : R ^ (-P.r + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
    have hb0 : 0 ≤ R ^ (-P.r + 1) := (Real.rpow_pos_of_pos (by linarith) _).le
    have hU : |P.U ξ| ≤ |Kv| := by
      have h := hKv (ξ • eR)
      rw [norm_iteratedFDeriv_zero] at h
      have hv : ‖velField P.U (ξ • eR)‖ = |P.U ξ| := by
        simp only [velField, hnorm, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hξ0]
        field_simp
      rw [hv] at h
      simp only [CharP.cast_eq_zero, sub_zero] at h
      calc |P.U ξ| ≤ Kv * bracket (ξ • eR) ^ (-P.r + 1) := h
        _ ≤ |Kv| * 1 := mul_le_mul (le_abs_self _) hp hp0 (abs_nonneg _)
        _ = |Kv| := mul_one _
    have hCs : CsRad P χ R0 s ξ ≤ 2 * |KC| := by
      have h := (hcomp R0 s hR01 hs (ξ • eR)).2
      calc CsRad P χ R0 s ξ ≤ KC * (bracket (ξ • eR) ^ (-P.r + 1) + R ^ (-P.r + 1)) := h
        _ ≤ |KC| * (1 + 1) := mul_le_mul (le_abs_self _) (by linarith) (by positivity)
            (abs_nonneg _)
        _ = 2 * |KC| := by ring
    have hξbig : 2 * M / P.cx + 1 ≤ ξ := by
      have : R0 ≤ R := le_mul_of_one_le_right (by linarith)
        (Real.one_le_exp (mul_nonneg hcx.le hs))
      linarith [le_max_right 1 (2 * M / P.cx + 1)]
    have hM : M ≤ P.cx * ξ / 2 := by
      have h1 : 2 * M / P.cx ≤ ξ := by linarith
      rw [div_le_iff₀ hcx] at h1
      linarith
    linarith [neg_abs_le (P.U ξ)]

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
