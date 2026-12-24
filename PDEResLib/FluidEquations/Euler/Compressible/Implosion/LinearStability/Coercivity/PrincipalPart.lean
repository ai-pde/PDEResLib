import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.InterpB
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.LaplacianLeibniz
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.WeightedEnergy
import PDEResLib.Toolkit.Calculus.Differentiation.NormDerivative

/-!
# Top order (4.15): the principal part (4.9)–(4.13) and the remainder (4.8)

`top_principal_le` ((4.9)–(4.13), with the weight condition (4.2a)); `topRem_le` ((4.8)): the
coefficients of `L_{E,s}`, the zero-order coefficient, the radial cancellation of the first-order
commutator (`norm_commErr_le`), the decay of the commutator coefficients.
-/

open PDEResLib (bracket bracket_le_two_of_norm_le_one bracket_pos bracket_rpow_div_norm_le
  bracket_rpow_mul_inv bracket_rpow_sub_nat continuous_bracket_rpow one_le_bracket)
open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

section TopOrder

variable {χ : R3 → ℝ}

/-- `∂_ξ(c̄_x ξ + Ū)` at `ξ = |X|`. -/
def dTrans (X : R3) : ℝ := P.cx + deriv P.U ‖X‖

/-- The entries of `g ⊗ e_P + e_P ⊗ g` (velocity indices `0, 1, 2`, `P` index `3`). -/
def cplEnt (g : Fin 3 → ℝ) (i j : Fin 5) : ℝ :=
  if hi : (i : ℕ) < 3 then (if j = 3 then g ⟨i, hi⟩ else 0)
  else if i = 3 then (if hj : (j : ℕ) < 3 then g ⟨j, hj⟩ else 0) else 0

/-- The leading commutator matrix of (4.7): `∂_ξ(c̄_xξ + Ū) Id + (∇C̄_s ⊗ e_P + e_P ⊗ ∇C̄_s)`. -/
def commMat (χ : R3 → ℝ) (R0 s : ℝ) (X : R3) : St5 →L[ℂ] St5 :=
  matOf fun i j => (if i = j then dTrans P X else 0) +
    cplEnt (fun a => fderiv ℝ (modSound P χ R0 s) X (e3 a)) i j

/-- The principal part `L^{(k)}_{E,s}V = L_{E,s}V − 2k M V` of `Δᵏ L_{E,s}` (4.7). -/
def principalOp (χ : R3 → ℝ) (R0 s : ℝ) (k : ℕ) (V : R3 → St5) (X : R3) : St5 :=
  LEs P χ R0 s V X - ((2 * k : ℕ) : ℂ) • commMat P χ R0 s X (V X)

/-- The remainder `R_k W = Δᵏ(L_{E,s}W) − L^{(k)}_{E,s}(ΔᵏW)` of (4.7). -/
def topRem (χ : R3 → ℝ) (R0 s : ℝ) (k : ℕ) (W : R3 → St5) : R3 → St5 :=
  lapIter k (LEs P χ R0 s W) - principalOp P χ R0 s k (lapIter k W)

/-- The majorant `Σ_{i<2k} ⟨X⟩^{−2k+i−r}|∇ⁱW|` of (4.8). -/
def remSum (k : ℕ) (W : R3 → St5) (X : R3) : ℝ :=
  ∑ i ∈ Finset.range (2 * k), bracket X ^ (-(2 * k : ℝ) + i - P.r) * √(gradSq i W X)

/-! #### The principal part (4.9)–(4.13) -/

/-- If `∀ i j, Continuous fun X => M X i j`, then the map `fun X => matOf (M X)` is continuous. -/
theorem continuous_matOf {M : R3 → Fin 5 → Fin 5 → ℝ} (h : ∀ i j, Continuous fun X => M X i j) :
    Continuous fun X => matOf (M X) := by
  unfold matOf
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (h i j)).smul continuous_const

/-- If `V` is smooth and `CoeffSmooth bg s`, then `opE bg s V` is smooth. -/
theorem contDiff_opE {bg : Background} {s : ℝ} (h : CoeffSmooth bg s) {V : R3 → St5}
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (opE bg s V) := by
  have hA : ∀ k, ContDiff ℝ ∞ (Acoef bg s k) := fun k => by
    have ha := contDiff_aFun h k
    refine LinearStability.contDiff_matOf' fun i j => ?_
    unfold aMat
    split_ifs
    · exact ha.add h.Cs
    · simp only [add_zero]; exact ha
    · simp only [zero_add]; exact h.Cs
    · exact contDiff_const
  have hZ : ContDiff ℝ ∞ (Zcoef bg s) := LinearStability.contDiff_matOf' fun i j => contDiff_zEnt h
      i j
  have h1 : ContDiff ℝ ∞ fun X => ∑ k, Acoef bg s k X (HyperbolicEquations.pd k V X) :=
    ContDiff.sum fun k _ =>
      HyperbolicEquations.contDiff_clm_apply_complex (hA k) (contDiff_pd hV k)
  have h2 : ContDiff ℝ ∞ fun X => Zcoef bg s X (V X) :=
    HyperbolicEquations.contDiff_clm_apply_complex hZ hV
  exact h1.neg.add h2

/-- If `IsRadialCutoff χ`, then `commMat P χ R0 s` is continuous. -/
theorem continuous_commMat (hχ : IsRadialCutoff χ) (R0 s : ℝ) :
    Continuous (commMat P χ R0 s) := by
  have hd : Continuous (dTrans P) :=
    continuous_const.add ((P.contDiff_U.continuous_deriv (by simp)).comp continuous_norm)
  have hg : ∀ a : Fin 3, Continuous fun X => fderiv ℝ (modSound P χ R0 s) X (e3 a) := fun a =>
    ((contDiff_modSound P hχ R0 s).continuous_fderiv (by simp)).clm_apply continuous_const
  refine continuous_matOf fun i j => ?_
  refine Continuous.add (continuous_if_const _ (fun _ => hd) fun _ => continuous_const) ?_
  change Continuous (fun X => cplEnt
    (fun a => fderiv ℝ (modSound P χ R0 s) X (e3 a)) i j)
  by_cases hi : (i : ℕ) < 3
  · simp only [cplEnt, dif_pos hi]
    exact continuous_if_const _ (fun _ => hg _) fun _ => continuous_const
  · simp only [cplEnt, dif_neg hi]
    refine continuous_if_const _ (fun _ => ?_) fun _ => continuous_const
    by_cases hj : (j : ℕ) < 3
    · simp only [hj, dite_true]; exact hg _
    · simp only [hj, dite_false]; exact continuous_const

open HyperbolicEquations.WeightedL2 (Good pdw wSys)

/-- If `IsRadialCutoff χ`, then `modSound P χ R0 s Y` equals `CsRad P χ R0 s ‖Y‖`. -/
theorem modSound_radial (hχ : IsRadialCutoff χ) (R0 s : ℝ) (Y : R3) :
    modSound P χ R0 s Y = CsRad P χ R0 s ‖Y‖ := by
  have hn : ‖‖Y‖ • eR‖ = ‖Y‖ := by rw [norm_smul, norm_eR, mul_one, norm_norm]
  simp only [CsRad, radAt, modSound, soundField, cutoffR, hn]
  rw [hχ.radial ((Rs R0 P.cx s)⁻¹ • Y) ((Rs R0 P.cx s)⁻¹ • (‖Y‖ • eR))
    (by rw [norm_smul, norm_smul, hn])]

/-- If `IsRadialCutoff χ`, then `CsRad P χ R0 s` is differentiable. -/
theorem differentiable_CsRad (hχ : IsRadialCutoff χ) (R0 s : ℝ) :
    Differentiable ℝ (CsRad P χ R0 s) := fun ξ =>
  ((contDiff_modSound P hχ R0 s).differentiable (by simp) _).comp ξ
    ((differentiableAt_id.smul_const eR))

/-- `phi1Rad w.φb w.c2 w.c3` is differentiable. -/
theorem differentiable_phi1Rad (w : Phi1Weight P χ) :
    Differentiable ℝ (phi1Rad w.φb w.c2 w.c3) := fun ξ => by
  unfold phi1Rad
  refine DifferentiableAt.mul ?_ ?_
  · exact ((w.contDiff_φb.differentiable (by simp)) ξ).rpow_const (Or.inl (w.φb_pos ξ).ne')
  · have h : DifferentiableAt ℝ (fun t : ℝ => √(1 + t ^ 2)) ξ :=
      (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => 1 + t ^ 2) ξ).sqrt (by positivity)
    exact (differentiableAt_const _).add ((differentiableAt_const _).mul h)

/-- The spatial weight supplied by the profile is smooth and strictly positive. -/
theorem good_field (w : Phi1Weight P χ) : Good w.field := ⟨w.field_pos, w.contDiff_field'⟩

/-- The real part of `wInner (matOf (cplEnt g) v) v` equals `crossRe g v`. -/
theorem re_wInner_matOf_cplEnt (g : Fin 3 → ℝ) (v : St5) :
    RCLike.re (wInner (matOf (cplEnt g) v) v) = crossRe g v := by
  simp only [wInner, matOf_apply, Fin.sum_univ_five, cplEnt, crossRe, Fin.sum_univ_three]
  simp [uIdx, wt]
  ring

/-- The real part of `wInner (commMat P χ R0 s X v) v` equals `dTrans P X * wNormSq v + crossRe
(fun a => fderiv ℝ (modSound P χ R0 s) X (e3 a)) v`. -/
theorem re_wInner_commMat (R0 s : ℝ) (X : R3) (v : St5) :
    RCLike.re (wInner (commMat P χ R0 s X v) v) = dTrans P X * wNormSq v +
      crossRe (fun a => fderiv ℝ (modSound P χ R0 s) X (e3 a)) v := by
  have hd : matOf (fun i j => if i = j then dTrans P X else 0) v = ((dTrans P X : ℝ) : ℂ) • v := by
    ext i
    simp [matOf_apply, apply_ite (fun x : ℝ => (x : ℂ)), ite_mul]
  rw [commMat, matOf_add, add_apply, wInner_add_left, map_add, hd, wInner_smul_left,
    wInner_self, Complex.conj_ofReal, re_wInner_matOf_cplEnt]
  simp

/-- The scalar core of (4.11)–(4.13) with (4.2a). -/
theorem principal_alg {kk p p' C C' A D μ J cr1 cr2 upN wN : ℝ} (hkk : 0 ≤ kk) (hp : 0 < p)
    (hC : 0 ≤ C) (hu : 0 ≤ upN) (huw : upN ≤ wN) (hcr1 : |cr1| ≤ upN)
    (hcr2 : |cr2| ≤ |C'| * upN)
    (h1 : A * p' / p + 1 * C * |p'| / p - (D - 1 * |C'|) ≤ -μ / J)
    (h0 : A * p' / p + 0 * C * |p'| / p - (D - 0 * |C'|) ≤ -μ / J) :
    kk * (p' / p) * (A * wN + C * cr1) - kk * (D * wN + cr2) ≤ -(kk * μ / J) * wN := by
  have ha : A * p' / p - D ≤ -μ / J := by
    have := h0; simp only [zero_mul, zero_div, add_zero, sub_zero] at this; linarith
  have hab : (A * p' / p - D) + (C * |p'| / p + |C'|) ≤ -μ / J := by
    have := h1; simp only [one_mul] at this; linarith
  have e1 : p' / p * C * cr1 ≤ C * |p'| / p * upN := by
    have : |p' / p * C * cr1| ≤ C * |p'| / p * upN := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hp, abs_of_nonneg hC]
      have := mul_le_mul_of_nonneg_left hcr1 (by positivity : 0 ≤ |p'| / p * C)
      calc |p'| / p * C * |cr1| ≤ |p'| / p * C * upN := this
        _ = C * |p'| / p * upN := by ring
    exact (le_abs_self _).trans this
  have e2 : -cr2 ≤ |C'| * upN := (neg_le_abs _).trans hcr2
  set a := A * p' / p - D with ha_def
  set b := C * |p'| / p + |C'| with hb_def
  have key : kk * (p' / p) * (A * wN + C * cr1) - kk * (D * wN + cr2) ≤
      kk * ((a + b) * upN + a * (wN - upN)) := by
    have : kk * (p' / p) * (A * wN + C * cr1) - kk * (D * wN + cr2) =
        kk * (a * wN + (p' / p * C * cr1 - cr2)) := by rw [ha_def]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hkk
    have : (a + b) * upN + a * (wN - upN) = a * wN + b * upN := by ring
    rw [this]
    have : b * upN = C * |p'| / p * upN + |C'| * upN := by rw [hb_def]; ring
    linarith
  refine key.trans ?_
  have hwu : 0 ≤ wN - upN := by linarith
  have := mul_le_mul_of_nonneg_right hab hu
  have := mul_le_mul_of_nonneg_right ha hwu
  have : kk * ((a + b) * upN + a * (wN - upN)) ≤ kk * (-μ / J * upN + -μ / J * (wN - upN)) :=
    mul_le_mul_of_nonneg_left (by linarith) hkk
  refine this.trans (le_of_eq ?_)
  ring

/-- If `X ≠ 0`, then `(X 0 / ‖X‖) ^ 2 + (X 1 / ‖X‖) ^ 2 + (X 2 / ‖X‖) ^ 2` equals one. -/
theorem sum_sq_div_norm {X : R3} (hX : X ≠ 0) :
    (X 0 / ‖X‖) ^ 2 + (X 1 / ‖X‖) ^ 2 + (X 2 / ‖X‖) ^ 2 = 1 := by
  have hn : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hXX : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = ‖X‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  field_simp
  linarith

/-- **Pointwise form of (4.11)–(4.13)**: the energy density of the principal part with the weight
`φ₁^{4k}⟨X⟩^η`, at `X ≠ 0`, is bounded using the weight condition (4.2a). -/
theorem principal_density_le (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ) {R0 s : ℝ}
    (hR01 : w.R01 ≤ R0) (hR0 : 0 < R0) (hs : 0 ≤ s) (η : ℝ) (k : ℕ) {X : R3} (hX : X ≠ 0)
    (v : St5) :
    RCLike.re ⟪((1 / 2 : ℂ) • (SD (coeffSmooth_modBg P hχ hR0 s)).divA X -
      (wSys (SD (coeffSmooth_modBg P hχ hR0 s)) (good_mul (good_pow (good_field P w)
        (2 * (2 * k))) (good_bracket_rpow η))).B X) v, v⟫_ℂ -
      2 * k * RCLike.re (wInner (commMat P χ R0 s X v) v) ≤
    (-2 * lamEta P η + errFun (P.modBg χ R0) s η X - 2 * k * w.μ1 / bracket X) * wNormSq v := by
  set h := coeffSmooth_modBg P hχ hR0 s
  rw [re_density_mul _ (good_pow (good_field P w) _) (good_bracket_rpow η)]
  have hN := re_inner_N_le h η X v
  have hξ : 0 < ‖X‖ := norm_pos_iff.2 hX
  set ξ := ‖X‖ with hξdef
  set p := phi1Rad w.φb w.c2 w.c3 ξ
  set p' := deriv (phi1Rad w.φb w.c2 w.c3) ξ
  set C := CsRad P χ R0 s ξ
  set C' := deriv (CsRad P χ R0 s) ξ
  set wN := wNormSq v with hwN
  have hupw : upNormSq v ≤ wN := by
    have e := upNormSq_le v
    rw [← hwN] at e
    nlinarith [sq_nonneg ‖v 4‖]
  have hp : 0 < p := w.field_pos X
  have hC : 0 < C := by
    have := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0 s X
    rwa [modSound_radial P hχ] at this
  have hq : ∀ i, pdw (fun X => w.field X ^ (2 * (2 * k))) i X /
      (2 * w.field X ^ (2 * (2 * k))) = 2 * k * (p' * (X i / ξ) / p) := by
    intro i
    rw [pdw_pow_div (good_field P w)]
    have : pdw w.field i X = p' * (X i / ξ) :=
      fderiv_radial_e3 (fun Y => rfl) hX (differentiable_phi1Rad P w _) i
    rw [this]
    change _ * (_ / phi1Rad w.φb w.c2 w.c3 ‖X‖) = _
    push_cast; ring
  have hA : ∀ i, RCLike.re ⟪(SD h).A i X v, v⟫_ℂ =
      (P.cx + P.U ξ / ξ) * X i * wN + C * RCLike.re ⟪Sm i v, v⟫_ℂ := by
    intro i
    rw [re_inner_SDA h]
    change (P.cx * X i + velField P.U X i) * wN + modSound P χ R0 s X * _ = _
    rw [modSound_radial P hχ]
    simp only [velField, PiLp.smul_apply, smul_eq_mul]
    ring
  have hnX : X 0 / ξ * X 0 + X 1 / ξ * X 1 + X 2 / ξ * X 2 = ξ := by
    have h1 := sum_sq_div_norm hX
    field_simp at h1 ⊢
    linarith
  have hsum : ∑ i, pdw (fun X => w.field X ^ (2 * (2 * k))) i X /
      (2 * w.field X ^ (2 * (2 * k))) * RCLike.re ⟪(SD h).A i X v, v⟫_ℂ =
      2 * k * (p' / p) * ((P.cx * ξ + P.U ξ) * wN + C * crossRe (fun i => X i / ξ) v) := by
    rw [← sum_re_inner_Sm]
    simp only [hq, hA, Fin.sum_univ_three]
    have hcU : P.cx * ξ + P.U ξ = (P.cx + P.U ξ / ξ) * ξ := by field_simp
    rw [hcU]
    linear_combination (2 * k * (p' / p) * (P.cx + P.U ξ / ξ) * wN) * hnX
  have hM : RCLike.re (wInner (commMat P χ R0 s X v) v) =
      (P.cx + deriv P.U ξ) * wN + crossRe (fun i => C' * (X i / ξ)) v := by
    rw [re_wInner_commMat]
    congr 2
    funext i
    exact fderiv_radial_e3 (modSound_radial P hχ R0 s) hX (differentiable_CsRad P hχ R0 s _) i
  have hn1 : (X 0 / ξ) ^ 2 + (X 1 / ξ) ^ 2 + (X 2 / ξ) ^ 2 = 1 := sum_sq_div_norm hX
  have hcr1 : |crossRe (fun i => X i / ξ) v| ≤ upNormSq v := by
    have := abs_crossRe_le (g := fun i => X i / ξ) (c := 1) zero_le_one
      (by rw [one_pow]; exact hn1.le) v
    linarith
  have hcr2 : |crossRe (fun i => C' * (X i / ξ)) v| ≤ |C'| * upNormSq v :=
    abs_crossRe_le (abs_nonneg _) (by
      simp only [mul_pow, sq_abs]
      nlinarith [hn1]) v
  have hcoer := fun (i : ℝ) (hi : i ∈ ({0, 1} : Set ℝ)) => w.coercive R0 s hR01 hs ξ hξ i hi
  have key := principal_alg (kk := 2 * k) (by positivity) hp hC.le (upNormSq_nonneg v)
    hupw hcr1 hcr2
    (hcoer 1 (by simp)) (hcoer 0 (by simp))
  have hJ : √(1 + ξ ^ 2) = bracket X := rfl
  rw [hJ, show deriv (phi1Rad w.φb w.c2 w.c3) ξ = p' from rfl] at key
  rw [hsum, hM]
  have hl : -2 * lamEta P η = 3 * P.cv + P.cx / 2 * (η + 3) := by unfold lamEta; ring
  have hN' : RCLike.re ⟪((1 / 2 : ℂ) • (SD h).divA X -
      (wSys (SD h) (good_bracket_rpow η)).B X) v, v⟫_ℂ ≤
      (3 * P.cv + P.cx / 2 * (η + 3) + errFun (P.modBg χ R0) s η X) * wN := hN
  rw [hl]
  linarith [key, hN']

/-- **Principal part of (4.15)** ((4.9)–(4.13), i.e. (4.11a), (4.11b), (4.13) with the weight
condition (4.2a)): for every test field `V` (radial or not),
`Re ∫ L^{(k)}_{E,s}V · V̄ φ₁^{4k}⟨X⟩^η ≤
 ∫ (−2λ_η − 2kμ₁⟨X⟩^{−1} + a₁(⟨X⟩^{−r} + R_s^{−r+1}⟨X⟩^{−1})) |V|²_w φ₁^{4k}⟨X⟩^η`,
with `a₁` independent of `k`, `η ∈ [−6, η̄]`, `s ≥ 0`, `R₀ ≥ R₀₁`. The term `R_s^{−r+1}⟨X⟩^{−1}`
is the far-field correction of the module docstring (from `C̄_s|∇⟨X⟩^η|/⟨X⟩^η` in (4.11a)).
Proof: the energy identity of `L2Energy.lean` with the weight `φ₁^{4k}⟨X⟩^η`; the transport term
gives `½c̄_x(η + 3) + 2k(c̄_xξ + Ū)∂_ξφ₁/φ₁`, the cross term `2kC̄_s|∂_ξφ₁|/φ₁ + 2k|∂_ξC̄_s|`
(Cauchy–Schwarz (4.12)), and `−2k∂_ξ(c̄_xξ + Ū)` comes from `M`; (4.2a) with `i = 1` (for
`U, P`) and `i = 0` (for `B`) bounds the `2k`-terms by `−2kμ₁/⟨ξ⟩` (a.e., `X ≠ 0`). -/
theorem top_principal_le (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ) (hr : P.r ≤ 2) :
    ∃ a1 : ℝ, 0 ≤ a1 ∧ ∀ η ∈ Icc (-6) (etaBar P), ∀ k : ℕ, ∀ R0 s : ℝ, w.R01 ≤ R0 → 1 ≤ R0 →
      0 ≤ s → ∀ V : R3 → St5, IsTestField V →
        RCLike.re (∫ X, ((w.field X ^ (2 * (2 * k)) * bracket X ^ η : ℝ) : ℂ) *
          wInner (principalOp P χ R0 s k V X) (V X)) ≤
        ∫ X, (-2 * lamEta P η - 2 * k * w.μ1 / bracket X +
            a1 * (bracket X ^ (-P.r) + Rs R0 P.cx s ^ (-P.r + 1) * bracket X ^ (-1 : ℝ))) *
          (w.field X ^ (2 * (2 * k)) * bracket X ^ η) * wNormSq (V X) := by
  obtain ⟨a1, ha1, hE⟩ := errFun_modBg_le P hχ hr
  refine ⟨a1, ha1, fun η hη k R0 s hR01 hR0 hs V hV => ?_⟩
  have hR0' : (0 : ℝ) < R0 := by linarith
  set h := coeffSmooth_modBg P hχ hR0' s
  have hw := good_mul (good_pow (good_field P w) (2 * (2 * k))) (good_bracket_rpow η)
  set om : R3 → ℝ := fun X => w.field X ^ (2 * (2 * k)) * bracket X ^ η with hom
  have homc : Continuous om := hw.2.continuous
  have hcV := hV.1.continuous
  have hcLV : Continuous (LEs P χ R0 s V) := (contDiff_opE h hV.1).continuous
  have hcM : Continuous fun X => commMat P χ R0 s X (V X) :=
    (continuous_commMat P hχ R0 s).clm_apply hcV
  have hI1 := integrable_wInner homc hcLV hcV hV.2
  have hI2 := integrable_wInner homc hcM hcV hV.2
  have hpt : (fun X => ((w.field X ^ (2 * (2 * k)) * bracket X ^ η : ℝ) : ℂ) *
      wInner (principalOp P χ R0 s k V X) (V X)) = fun X =>
        ((om X : ℝ) : ℂ) * wInner (LEs P χ R0 s V X) (V X) -
          (((2 * k : ℕ) : ℝ) : ℂ) *
            (((om X : ℝ) : ℂ) * wInner (commMat P χ R0 s X (V X)) (V X)) := by
    funext X
    simp only [principalOp, sub_eq_add_neg, wInner_add_left, ← neg_smul, wInner_smul_left,
      map_neg, map_natCast, hom]
    push_cast
    ring
  have E : RCLike.re (∫ X, ((om X : ℝ) : ℂ) * wInner (LEs P χ R0 s V X) (V X)) = _ :=
    re_integral_wInner_opE_eq h hw hV
  rw [hpt, integral_sub hI1 (hI2.const_mul _), integral_const_mul, map_sub, E,
    RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex, ← integral_re hI2]
  -- the density
  set N : R3 → ℝ := fun X => RCLike.re ⟪((1 / 2 : ℂ) • (SD h).divA X - (wSys (SD h) hw).B X)
    (V X), V X⟫_ℂ with hN
  have hcN : Continuous N := by
    have hcA : Continuous fun X => (SD h).divA X := by
      unfold HyperbolicEquations.SymmetricSystem.divA
      exact continuous_finsetSum _ fun k _ =>
        (((SD h).contDiff_A k).continuous_fderiv (by simp)).clm_apply continuous_const
    have hcB : Continuous fun X => (wSys (SD h) hw).B X := (wSys (SD h) hw).contDiff_B.continuous
    exact RCLike.continuous_re.comp ((((hcA.const_smul (1 / 2 : ℂ)).sub hcB).clm_apply
      hcV).inner hcV)
  have hJ1 : Integrable fun X => om X * N X :=
    integrable_of_test (homc.mul hcN) hV.2 fun X h0 => by simp [hN, h0]
  have hJ2 := hI2.re
  have hre : ∀ X, RCLike.re (((om X : ℝ) : ℂ) * wInner (commMat P χ R0 s X (V X)) (V X)) =
      om X * RCLike.re (wInner (commMat P χ R0 s X (V X)) (V X)) := fun X => by
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl
  simp only [hre] at hJ2 ⊢
  rw [← integral_const_mul, ← integral_sub hJ1 (hJ2.const_mul _)]
  have hcR : Continuous fun X => (-2 * lamEta P η - 2 * k * w.μ1 / bracket X +
      a1 * (bracket X ^ (-P.r) + Rs R0 P.cx s ^ (-P.r + 1) * bracket X ^ (-1 : ℝ))) *
        (w.field X ^ (2 * (2 * k)) * bracket X ^ η) * wNormSq (V X) := by
    refine ((continuous_const.sub (continuous_const.div ((continuous_bracket_rpow 1).congr
      fun X => Real.rpow_one _) fun X => (bracket_pos X).ne')).add (continuous_const.mul
        ((continuous_bracket_rpow _).add (continuous_const.mul (continuous_bracket_rpow _))))).mul
          homc |>.mul (LinearStability.continuous_wNormSq' hcV)
  refine integral_mono_ae ((hJ1.sub (hJ2.const_mul _))) (integrable_of_test hcR hV.2
    fun X h0 => by simp [h0, wNormSq]) ?_
  have hae : ∀ᵐ X : R3, X ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hae] with X hX
  have hd := principal_density_le P hχ w hR01 hR0' hs η k hX (V X)
  have hEX := hE η hη R0 s hR0 hs X
  have hom0 : 0 ≤ om X := (hw.1 X).le
  have hwN := wNormSq_nonneg (V X)
  have h1 : om X * (N X - 2 * k * RCLike.re (wInner (commMat P χ R0 s X (V X)) (V X))) ≤
      om X * ((-2 * lamEta P η + errFun (P.modBg χ R0) s η X - 2 * k * w.μ1 / bracket X) *
        wNormSq (V X)) := mul_le_mul_of_nonneg_left hd hom0
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEX hwN) hom0
  change om X * N X - ((2 * k : ℕ) : ℝ) *
      (om X * RCLike.re (wInner (commMat P χ R0 s X (V X)) (V X))) ≤
    (-2 * lamEta P η - 2 * k * w.μ1 / bracket X +
      a1 * (bracket X ^ (-P.r) + Rs R0 P.cx s ^ (-P.r + 1) * bracket X ^ (-1 : ℝ))) *
        om X * wNormSq (V X)
  push_cast
  clear_value om N
  linarith [h1, h3]

/-- If `W` is smooth, then `remSum P k W` is continuous. -/
theorem continuous_remSum (k : ℕ) {W : R3 → St5} (hW : ContDiff ℝ ∞ W) :
    Continuous (remSum P k W) :=
  continuous_finsetSum _ fun i _ => (continuous_bracket_rpow _).mul
    (continuous_gradSq i (hW.of_le (by exact_mod_cast le_top))).sqrt

/-- `remSum P k W X` is nonnegative. -/
theorem remSum_nonneg (k : ℕ) (W : R3 → St5) (X : R3) : 0 ≤ remSum P k W X :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le
    (Real.sqrt_nonneg _)

/-! #### Proof of (4.8): coefficient bounds and the radial cancellation -/

section RemainderProof

open HyperbolicEquations (pd)
open Symb

/-! #### Coefficients of `L_{E,s}` -/

/-- `Acoef bg s j X` equals `aFun bg j X • (1 : St5 →L[ℂ] St5) + bg.Cs s X • Sm j`. -/
theorem Acoef_eq (bg : Background) (s : ℝ) (j : Fin 3) (X : R3) :
    Acoef bg s j X = aFun bg j X • (1 : St5 →L[ℂ] St5) + bg.Cs s X • Sm j := by
  ext1 v
  rw [Acoef, matOf_aMat]
  simp only [aFun, add_apply, smul_apply, one_apply_eq_self, ← Complex.coe_smul]

/-- `‖Dⁱ(φ T)‖ ≤ ‖Dⁱφ‖ ‖T‖` for a constant `T`. -/
theorem norm_iteratedFDeriv_smul_const_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (T : E) (i : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ i (fun Y => φ Y • T) X‖ ≤ ‖iteratedFDeriv ℝ i φ X‖ * ‖T‖ := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight T
  have hL : ‖L‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t => ?_
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul]
    rw [mul_comm]
  have e : (fun Y => φ Y • T) = L ∘ φ := by funext Y; simp [L]
  rw [e]
  refine (L.norm_iteratedFDeriv_comp_left hφ.contDiffAt (infty_ge i)).trans ?_
  have := norm_nonneg (iteratedFDeriv ℝ i φ X)
  nlinarith

/-- Iterated derivatives of order `≥ 2` of a continuous linear map vanish. -/
theorem iteratedFDeriv_clm_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : R3 →L[ℝ] E) {i : ℕ} (hi : 2 ≤ i) (X : R3) : ‖iteratedFDeriv ℝ i (⇑L) X‖ = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (⇑L) = fun _ => L from funext fun Y => L.fderiv,
    iteratedFDeriv_const_of_ne (by omega)]
  simp

/-- If `f` is smooth and `g` is smooth, then the norm of `iteratedFDeriv ℝ i (fun Y => f Y + g Y)
X` is bounded above by `‖iteratedFDeriv ℝ i f X‖ + ‖iteratedFDeriv ℝ i g X‖`. -/
theorem norm_iteratedFDeriv_fun_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : R3 → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ i (fun Y => f Y + g Y) X‖ ≤
      ‖iteratedFDeriv ℝ i f X‖ + ‖iteratedFDeriv ℝ i g X‖ := by
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le (infty_ge i))
    (hg.contDiffAt.of_le (infty_ge i))]
  exact norm_add_le _ _

/-- If `f` is smooth, then the norm of `iteratedFDeriv ℝ i (fun Y => L (f Y)) X` is bounded above
by `‖L‖ * ‖iteratedFDeriv ℝ i f X‖`. -/
theorem norm_iteratedFDeriv_comp_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → E} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F)
    (i : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ i (fun Y => L (f Y)) X‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i f X‖ :=
  L.norm_iteratedFDeriv_comp_left hf.contDiffAt (infty_ge i)

/-- If `f` is smooth, then the norm of `iteratedFDeriv ℝ i (fun Y => f Y j) X` is bounded above by
the norm of `iteratedFDeriv ℝ i f X`. -/
theorem norm_iteratedFDeriv_coord_le {f : R3 → R3} (hf : ContDiff ℝ ∞ f) (j : Fin 3) (i : ℕ)
    (X : R3) : ‖iteratedFDeriv ℝ i (fun Y => f Y j) X‖ ≤ ‖iteratedFDeriv ℝ i f X‖ := by
  refine (norm_iteratedFDeriv_comp_clm_le hf (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) i X).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simpa using PiLp.norm_apply_le v j

/-- **(3.1a), (3.3a)** for the principal coefficients: `‖Dⁱ A_j‖ ≲ ⟨X⟩^{−r+1−i}` for `i ≥ 2`. -/
theorem Acoef_iteratedFDeriv_le (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3, ∀ j : Fin 3, ∀ i, 2 ≤ i →
      ‖iteratedFDeriv ℝ i (Acoef (P.modBg χ R0) s j) X‖ ≤ K i * bracket X ^ (-P.r + 1 - i) := by
  choose KU hKU using P.vel_decay
  obtain ⟨KC, hKC0, hKC⟩ := exists_modSound_symb P hχ
  set S : ℝ := ∑ j : Fin 3, ‖Sm j‖
  refine ⟨fun i => |KU i| + KC i * S, fun R0 s hR0 hs X j i hi => ?_⟩
  have hR0' : (0 : ℝ) < R0 := by linarith
  have hsm := modBg_smooth P hχ hR0' s
  have hUb : ContDiff ℝ ∞ (velField P.U) := P.contDiff_vel
  have hCs : ContDiff ℝ ∞ (modSound P χ R0 s) := contDiff_modSound P hχ R0 s
  have hlin : ContDiff ℝ ∞ (fun Y : R3 => P.cx * Y j) :=
    contDiff_const.mul (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff
  have hU : ContDiff ℝ ∞ (fun Y : R3 => velField P.U Y j) :=
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.comp hUb
  have ha : ContDiff ℝ ∞ (aFun (P.modBg χ R0) j) := hlin.add hU
  have e : Acoef (P.modBg χ R0) s j = fun Y => aFun (P.modBg χ R0) j Y • (1 : St5 →L[ℂ] St5) +
      modSound P χ R0 s Y • Sm j := funext fun Y => Acoef_eq _ s j Y
  rw [e]
  refine (norm_iteratedFDeriv_fun_add_le (ha.smul contDiff_const) (hCs.smul contDiff_const) i
    X).trans ?_
  have h1 := norm_iteratedFDeriv_smul_const_le ha (1 : St5 →L[ℂ] St5) i X
  have h2 := norm_iteratedFDeriv_smul_const_le hCs (Sm j) i X
  have ha' : ‖iteratedFDeriv ℝ i (aFun (P.modBg χ R0) j) X‖ ≤ |KU i| * bracket X ^ (-P.r + 1 - i) :=
      by
    have e2 : aFun (P.modBg χ R0) j = fun Y => (P.cx • (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)) Y +
        velField P.U Y j := by
      funext Y; simp [aFun, ImplodingProfile.modBg]
    rw [e2]
    refine (norm_iteratedFDeriv_fun_add_le (ContinuousLinearMap.contDiff _) hU i X).trans ?_
    rw [iteratedFDeriv_clm_eq_zero _ hi, zero_add]
    refine (norm_iteratedFDeriv_coord_le hUb j i X).trans ((hKU i X).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have hc : ‖iteratedFDeriv ℝ i (modSound P χ R0 s) X‖ ≤ KC i * bracket X ^ (-P.r + 1 - i) := by
    rw [bracket_rpow_sub_nat, ← mul_assoc]; exact hKC R0 s hR0 hs X i (by omega)
  have hone : ‖(1 : St5 →L[ℂ] St5)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hS : ‖Sm j‖ ≤ S := Finset.single_le_sum (f := fun j => ‖Sm j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r + 1 - i)).le
  have hKCi := hKC0 i
  calc _ ≤ ‖iteratedFDeriv ℝ i (aFun (P.modBg χ R0) j) X‖ * ‖(1 : St5 →L[ℂ] St5)‖ +
        ‖iteratedFDeriv ℝ i (modSound P χ R0 s) X‖ * ‖Sm j‖ := add_le_add h1 h2
    _ ≤ |KU i| * bracket X ^ (-P.r + 1 - i) * 1 + KC i * bracket X ^ (-P.r + 1 - i) * S := by
        gcongr
    _ = _ := by ring

/-! #### The zero-order coefficient `Z` -/

/-- The norm of `elem i j` is bounded above by `1`. -/
theorem norm_elem_le' (i j : Fin 5) : ‖elem i j‖ ≤ 1 := by
  unfold elem
  rw [ContinuousLinearMap.norm_smulRight_apply, PiLp.norm_single, norm_one, mul_one]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using PiLp.norm_apply_le v j

/-- If `∀ a b, ContDiff ℝ ∞ (fun Y => M Y a b)`, then the norm of `iteratedFDeriv ℝ n (fun Y =>
matOf (M Y)) X` is bounded above by `∑ a, ∑ b, ‖iteratedFDeriv ℝ n (fun Y => M Y a b) X‖`. -/
theorem norm_iteratedFDeriv_matOf_sum_le {M : R3 → Fin 5 → Fin 5 → ℝ}
    (h : ∀ a b, ContDiff ℝ ∞ (fun Y => M Y a b)) (n : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ n (fun Y => matOf (M Y)) X‖ ≤
      ∑ a, ∑ b, ‖iteratedFDeriv ℝ n (fun Y => M Y a b) X‖ := by
  have e : (fun Y => matOf (M Y)) = fun Y => ∑ a, ∑ b, M Y a b • elem a b := by
    funext Y; simp only [matOf]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ext v c; simp [Complex.real_smul]
  have hab : ∀ a b, ContDiff ℝ ∞ (fun Y => M Y a b • elem a b) := fun a b =>
    (h a b).smul contDiff_const
  rw [e, iteratedFDeriv_sum fun a _ => (ContDiff.sum fun b _ => hab a b).of_le (infty_ge n)]
  rw [Finset.sum_apply (M := fun _ : R3 => R3 [×n]→L[ℝ] St5 →L[ℂ] St5) X]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [iteratedFDeriv_sum fun b _ => (hab a b).of_le (infty_ge n),
    Finset.sum_apply (M := fun _ : R3 => R3 [×n]→L[ℝ] St5 →L[ℂ] St5) X]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (norm_iteratedFDeriv_smul_const_le (h a b) _ n X).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_elem_le' a b)

/-- Smooth functions with symbol bounds `c K` at `X`, closed under linear combinations. -/
def SGood (K : ℕ → ℝ) (A : ℝ) (X : R3) (f : R3 → ℝ) (c : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ SymbAt f (fun n => c * K n) A X

section SGood

variable {K : ℕ → ℝ} {A : ℝ} {X : R3}

/-- Assume `f` is smooth with pointwise symbol bounds at `X` of amplitude `A` and constants `c`
times `K` and `g` is smooth with pointwise symbol bounds at `X` of amplitude `A` and constants `d`
times `K`. Then the map `fun Y => f Y + g Y` is smooth with pointwise symbol bounds at `X` of
amplitude `A` and constants `c + d` times `K`. -/
theorem SGood.add {f g : R3 → ℝ} {c d : ℝ} (h1 : SGood K A X f c) (h2 : SGood K A X g d) :
    SGood K A X (fun Y => f Y + g Y) (c + d) :=
  ⟨h1.1.add h2.1, fun n => by
    have := SymbAt.add h1.1 h2.1 h1.2 h2.2 n
    simpa only [add_mul] using this⟩

/-- If `f` is smooth with pointwise symbol bounds at `X` of amplitude `A` and constants `c` times
`K`, then the map `fun Y => -f Y` is smooth with pointwise symbol bounds at `X` of amplitude `A`
and constants `c` times `K`. -/
theorem SGood.neg {f : R3 → ℝ} {c : ℝ} (h : SGood K A X f c) : SGood K A X (fun Y => -f Y) c :=
  ⟨h.1.neg, SymbAt.neg h.2⟩

/-- Assume `f` is smooth with pointwise symbol bounds at `X` of amplitude `A` and constants `c`
times `K` and `g` is smooth with pointwise symbol bounds at `X` of amplitude `A` and constants `d`
times `K`. Then the map `fun Y => f Y - g Y` is smooth with pointwise symbol bounds at `X` of
amplitude `A` and constants `c + d` times `K`. -/
theorem SGood.sub {f g : R3 → ℝ} {c d : ℝ} (h1 : SGood K A X f c) (h2 : SGood K A X g d) :
    SGood K A X (fun Y => f Y - g Y) (c + d) := by
  simpa only [sub_eq_add_neg] using h1.add h2.neg

/-- If `f` is smooth with pointwise symbol bounds at `X` of amplitude `A` and constants `c` times
`K`, then the map `fun Y => r * f Y` is smooth with pointwise symbol bounds at `X` of amplitude
`A` and constants `|r| * c` times `K`. -/
theorem SGood.const_mul {f : R3 → ℝ} {c : ℝ} (h : SGood K A X f c) (r : ℝ) :
    SGood K A X (fun Y => r * f Y) (|r| * c) :=
  ⟨contDiff_const.mul h.1, fun n => by
    have := SymbAt.scale (SymbAt.const_smul h.1 h.2 r) n
    simpa only [smul_eq_mul, mul_assoc] using this⟩

/-- The map `fun _ => 0` is smooth with pointwise symbol bounds at `X` of amplitude `A` and
constants `0` times `K`. -/
theorem SGood.zero : SGood K A X (fun _ => 0) 0 :=
  ⟨contDiff_const, fun i => by
    simp⟩

/-- Assume `∀ i, 0 ≤ K i`, `0 ≤ A`, `f` is smooth with pointwise symbol bounds at `X` of amplitude
`A` and constants `c` times `K`, and `c ≤ d`. Then `f` is smooth with pointwise symbol bounds at
`X` of amplitude `A` and constants `d` times `K`. -/
theorem SGood.mono {f : R3 → ℝ} {c d : ℝ} (hK : ∀ i, 0 ≤ K i) (hA : 0 ≤ A)
    (h : SGood K A X f c) (hcd : c ≤ d) : SGood K A X f d :=
  ⟨h.1, SymbAt.mono_K h.2 hA fun n => mul_le_mul_of_nonneg_right hcd (hK n)⟩

/-- Assume `f` is smooth with pointwise symbol bounds at `X` of amplitude `A` and constants `c`
times `K` and `f = g`. Then `g` is smooth with pointwise symbol bounds at `X` of amplitude `A` and
constants `c` times `K`. -/
theorem SGood.congr {f g : R3 → ℝ} {c : ℝ} (h : SGood K A X f c) (e : f = g) :
    SGood K A X g c := e ▸ h

end SGood

/-- The entries of `zMat` with `c̄_v = 0` are symbols, given symbol bounds on the sources. -/
theorem sGood_zMat {gU : R3 → Fin 3 → Fin 3 → ℝ} {divU EC ratio : R3 → ℝ}
    {dCs dC EU : R3 → Fin 3 → ℝ} {K : ℕ → ℝ} {A : ℝ} {X : R3} (hK : ∀ i, 0 ≤ K i) (hA : 0 ≤ A)
    (hgU : ∀ a b, SGood K A X (fun Y => gU Y a b) 1) (hdiv : SGood K A X divU 1)
    (hEC : SGood K A X EC 1) (hdCs : ∀ a, SGood K A X (fun Y => dCs Y a) 1)
    (hrd : ∀ a, SGood K A X (fun Y => ratio Y * dC Y a) 1)
    (hEU : ∀ a, SGood K A X (fun Y => EU Y a) 1) (i j : Fin 5) :
    SGood K A X (fun Y => zMat (gU Y) (divU Y) (EC Y) (dCs Y) (dC Y) (ratio Y) (EU Y) 0 i j) 6 := by
  have z := SGood.zero (K := K) (A := A) (X := X)
  have h3 : ∀ a, SGood K A X (fun Y => 3 * ratio Y * dC Y a) (|3| * 1) := fun a =>
    ((hrd a).const_mul 3).congr (funext fun Y => by ring)
  have hd0 : SGood K A X (fun Y => 3 * (0 : ℝ) - 2 / 3 * divU Y) (0 + |2 / 3| * 1) :=
    (z.congr (funext fun Y => by ring)).sub (hdiv.const_mul _)
  have mono := fun {f : R3 → ℝ} {c : ℝ} (h : SGood K A X f c) (hc : c ≤ 6) =>
    SGood.mono hK hA h hc
  unfold zMat
  by_cases hi : (i : ℕ) < 3
  · by_cases hj : (j : ℕ) < 3
    · simp only [hi, hj, dite_true]
      by_cases hij : i = j
      · simp only [hij, if_true]
        exact mono ((hd0.sub hEC).sub (hgU _ _)) (by norm_num [abs_of_pos])
      · simp only [hij, if_false]
        exact mono (z.sub (hgU _ _)) (by norm_num)
    · simp only [hi, hj, dite_true, dite_false]
      by_cases hj3 : j = 3
      · simp only [hj3, if_true]
        exact mono (((hdCs _).const_mul (-2)).add (h3 _)) (by norm_num [abs_of_pos])
      · simp only [hj3, if_false]
        exact mono (h3 _) (by norm_num)
  · by_cases hi3 : i = 3
    · by_cases hj : (j : ℕ) < 3
      · simp only [hj, hi3, dite_true, if_true]
        exact mono ((hdCs _).neg.sub ((hEU _).const_mul _)) (by norm_num [abs_of_pos])
      · by_cases hj3 : j = 3
        · simp only [hi3, hj3, if_true]
          exact mono (((z.congr (funext fun Y => by ring)).sub hdiv).sub (hEC.const_mul 2))
            (by norm_num)
        · simp only [hj, hi3, hj3, dite_false, if_true, if_false]
          exact mono z (by norm_num)
    · by_cases hj : (j : ℕ) < 3
      · simp only [hi, hj, hi3, dite_true, dite_false, if_false]
        exact mono ((hEU _).const_mul _) (by norm_num [abs_of_pos])
      · by_cases hj3 : j = 3
        · simp only [hi, hi3, hj3, dite_false, if_true, if_false]
          exact mono (hEC.const_mul 2) (by norm_num)
        · simp only [hi, hj, hi3, hj3, dite_false, if_false]
          exact mono ((z.congr (funext fun Y => by ring)).sub hdiv) (by norm_num)

/-- `‖Dⁿ(Y ↦ Df(Y)v)‖ ≤ ‖v‖ ‖Dⁿ⁺¹f‖`. -/
theorem norm_iteratedFDeriv_fderiv_apply_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : R3 → F} (hf : ContDiff ℝ ∞ f) (v : R3) (n : ℕ) (X : R3) :
    ‖iteratedFDeriv ℝ n (fun Y => fderiv ℝ f Y v) X‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f X‖ := by
  set L : (R3 →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hL : ‖L‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => ?_
    simp only [L, ContinuousLinearMap.apply_apply]
    rw [mul_comm]; exact T.le_opNorm v
  refine (norm_iteratedFDeriv_comp_clm_le (hf.fderiv_right (m := ∞) le_rfl) L n X).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- The norm of `e3 a` equals one. -/
theorem norm_e3 (a : Fin 3) : ‖e3 a‖ = 1 := by simp [e3]

/-- Assume `f` is smooth, `0 ≤ A`, `∀ n, ‖iteratedFDeriv ℝ n f X‖ ≤ Ks n * A * (bracket X)⁻¹ ^ n`,
and `∀ n, Ks n ≤ K n`. Then `f` is smooth with pointwise symbol bounds at `X` of amplitude `A` and
constants `1` times `K`. -/
theorem sGood_of_le {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) {K Ks : ℕ → ℝ} {A : ℝ} {X : R3}
    (hA : 0 ≤ A) (h : ∀ n, ‖iteratedFDeriv ℝ n f X‖ ≤ Ks n * A * (bracket X)⁻¹ ^ n)
    (hK : ∀ n, Ks n ≤ K n) : SGood K A X f 1 :=
  ⟨hf, fun n => (h n).trans (by
    simp only [one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK n) hA) (rho_nonneg X n))⟩

/-- `C̄/C̄_s` is a symbol of order `0`, uniformly in `s ≥ 0`, `R₀ ≥ 1`. -/
theorem exists_symb_ratio (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      SymbAt (fun Y => soundField P.C Y / modSound P χ R0 s Y) K 1 X := by
  obtain ⟨Kh, hKh0, hKh⟩ := exists_symb_inv_h P hχ
  obtain ⟨Kc, hKc0, hKc⟩ := exists_symb_sound P
  refine ⟨fun n => leib Kc Kh n + 1, fun n => by have := leib_nonneg hKc0 hKh0 n; linarith,
    fun R0 s hR0 hs X => ?_⟩
  have hR := one_le_Rs P hR0 hs
  have hR0' : (0 : ℝ) < R0 := by linarith
  set R := Rs R0 P.cx s
  set b := R ^ (-P.r + 1)
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hCs : ContDiff ℝ ∞ (modSound P χ R0 s) := contDiff_modSound P hχ R0 s
  have hpos := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0' s
  have hmono : ∀ {L : ℕ → ℝ}, SymbAt (fun Y => soundField P.C Y / modSound P χ R0 s Y) L 1 X →
      (∀ n, L n ≤ leib Kc Kh n + 1) →
      SymbAt (fun Y => soundField P.C Y / modSound P χ R0 s Y) (fun n => leib Kc Kh n + 1) 1 X :=
    fun h hL => h.mono_K zero_le_one hL
  rcases lt_or_ge ‖X‖ R with hX | hX
  · have hev : (fun Y => soundField P.C Y / modSound P χ R0 s Y) =ᶠ[nhds X] fun _ => (1 : ℝ) := by
      filter_upwards [P.modSound_eventuallyEq (fun Y hY => hχ.eq_one Y hY.le) hR0' hX] with Y hY
      rw [hY, div_self (P.soundField_pos Y).ne']
    intro n
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    rcases n with _ | n
    · simp only [norm_iteratedFDeriv_zero, norm_one, pow_zero, mul_one]
      have := leib_nonneg hKc0 hKh0 0; linarith
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp only [Pi.zero_apply, norm_zero]
      have := leib_nonneg hKc0 hKh0 (n + 1)
      exact mul_nonneg (by linarith) (rho_nonneg X _)
  · have e : (fun Y => soundField P.C Y / modSound P χ R0 s Y) =
        fun Y => (b⁻¹ * soundField P.C Y) * (b⁻¹ * modSound P χ R0 s Y)⁻¹ := by
      funext Y; field_simp
    have h1 : SymbAt (fun Y => b⁻¹ * soundField P.C Y) Kc 1 X := by
      have := SymbAt.const_smul P.contDiff_sound (hKc X) b⁻¹
      rw [abs_of_pos (inv_pos.2 hb)] at this
      refine SymbAt.mono this hKc0 ?_
      exact Rinv_mul_le_one P hR hX
    have h2 := hKh R0 s hR0 hs X hX
    have hm := SymbAt.mul (contDiff_const.mul P.contDiff_sound)
      ((contDiff_const.mul hCs).inv fun Y => (mul_pos (inv_pos.2 hb) (hpos Y)).ne') h1 h2
    rw [one_mul] at hm
    rw [e]
    exact hm.mono_K zero_le_one fun n => by linarith

/-- `zMat gU divU EC dCs dC ratio EU cv i j` equals `zMat gU divU EC dCs dC ratio EU 0 i j + (if i
= j then 3 * cv else 0)`. -/
theorem zMat_cv (gU : Fin 3 → Fin 3 → ℝ) (divU EC : ℝ) (dCs dC : Fin 3 → ℝ) (ratio : ℝ)
    (EU : Fin 3 → ℝ) (cv : ℝ) (i j : Fin 5) :
    zMat gU divU EC dCs dC ratio EU cv i j =
      zMat gU divU EC dCs dC ratio EU 0 i j + (if i = j then 3 * cv else 0) := by
  unfold zMat
  by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (j : ℕ) < 3 <;>
    simp only [hi, hj, dite_true, dite_false]
  · by_cases hij : i = j <;> simp only [hij, if_true, if_false] <;> ring
  · have : i ≠ j := fun h => hj (h ▸ hi)
    have hi3 : i ≠ 3 := fun h => by subst h; simp at hi
    by_cases hj3 : j = 3 <;> simp [hj3, this, hi3]
  · have : i ≠ j := fun h => hi (h ▸ hj)
    have hj3 : (3 : Fin 5) ≠ j := fun h => by subst h; simp at hj
    by_cases hi3 : i = 3 <;> simp [hi3, this, hj3]
  · by_cases hi3 : i = 3 <;> by_cases hj3 : j = 3
    · subst hi3 hj3; simp; ring
    · subst hi3
      have h4 : j = 4 := by fin_omega
      subst h4; simp
    · subst hj3
      have h4 : i = 4 := by fin_omega
      subst h4; simp
    · have h4 : i = 4 := by fin_omega
      have h4' : j = 4 := by fin_omega
      subst h4 h4'; simp; ring

/-- **(3.1a), (3.3a), (A.4), (A.5)** for the zero-order coefficient:
`‖DⁿZ‖ ≲ₙ ⟨X⟩^{−r−n}` for `n ≥ 1`, uniformly in `s ≥ 0`, `R₀ ≥ 1`. -/
theorem Zcoef_iteratedFDeriv_le (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3, ∀ n, 1 ≤ n →
      ‖iteratedFDeriv ℝ n (Zcoef (P.modBg χ R0) s) X‖ ≤ K n * bracket X ^ (-P.r - n) := by
  choose KU hKU using P.vel_decay
  choose KS hKS using P.sound_decay
  obtain ⟨KC, hKC0, hKC⟩ := exists_modSound_symb P hχ
  choose KE hKE using fun k => EC_iteratedFDeriv_le P hχ k
  choose KEU hKEU using fun k => EU_iteratedFDeriv_le P hχ k
  obtain ⟨Kr, hKr0, hKr⟩ := exists_symb_ratio P hχ
  set Kd : ℕ → ℝ := fun n => |KS (n + 1)|
  set Ks : ℕ → ℝ := fun n => (1 + ‖divL‖) * |KU (n + 1)| + |KE n| + KC (n + 1) +
    leib Kr Kd n + |KEU n|
  have hKs0 : ∀ n, 0 ≤ Ks n := fun n => by
    have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
    have := hKC0 (n + 1)
    have : 0 ≤ (1 + ‖divL‖) * |KU (n + 1)| := by positivity
    simp only [Ks]; positivity
  refine ⟨fun n => 150 * Ks n, fun R0 s hR0 hs X n hn => ?_⟩
  have hR0' : (0 : ℝ) < R0 := by linarith
  have h := coeffSmooth_modBg P hχ hR0' s
  set bg := P.modBg χ R0
  set A := bracket X ^ (-P.r)
  have hA : 0 ≤ A := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have hρ : ∀ n, 0 ≤ (bracket X)⁻¹ ^ n := rho_nonneg X
  have hj1 : ∀ e : ℝ, ∀ n : ℕ, bracket X ^ (e - ((n + 1 : ℕ) : ℝ)) =
      bracket X ^ (e - 1) * (bracket X)⁻¹ ^ n := fun e n => by
    rw [← bracket_rpow_sub_nat]; congr 1; push_cast; ring
  have hUb : ContDiff ℝ ∞ bg.Ub := h.Ub
  have hdUb : ContDiff ℝ ∞ (fun Y => fderiv ℝ bg.Ub Y) := hUb.fderiv_right (m := ∞) le_rfl
  -- the sources
  have sgU : ∀ a b : Fin 3, SGood Ks A X (fun Y => fderiv ℝ bg.Ub Y (e3 b) a) 1 := by
    intro a b
    have hc : ContDiff ℝ ∞ (fun Y => fderiv ℝ bg.Ub Y (e3 b)) := hdUb.clm_apply contDiff_const
    refine sGood_of_le ((EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp hc) hA
      (Ks := fun n => |KU (n + 1)|) (fun n => ?_) fun n => ?_
    · refine (norm_iteratedFDeriv_coord_le hc a n X).trans ?_
      refine (norm_iteratedFDeriv_fderiv_apply_le hUb (e3 b) n X).trans ?_
      rw [norm_e3, one_mul]
      refine (hKU (n + 1) X).trans ?_
      rw [show -P.r + 1 - ((n + 1 : ℕ) : ℝ) = -P.r - n by push_cast; ring, bracket_rpow_sub_nat]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
    · simp only [Ks]
      have := hKC0 (n + 1)
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      have : |KU (n + 1)| ≤ (1 + ‖divL‖) * |KU (n + 1)| :=
        le_mul_of_one_le_left (abs_nonneg _) (by linarith [norm_nonneg divL])
      linarith [abs_nonneg (KE n), abs_nonneg (KEU n)]
  have sdiv : SGood Ks A X (div3 bg.Ub) 1 := by
    rw [div3_eq]
    refine sGood_of_le (divL.contDiff.comp hdUb) hA (Ks := fun n => ‖divL‖ * |KU (n + 1)|)
      (fun n => ?_) fun n => ?_
    · refine (norm_iteratedFDeriv_comp_clm_le hdUb divL n X).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      have hb : ‖iteratedFDeriv ℝ (n + 1) bg.Ub X‖ ≤ |KU (n + 1)| * A * (bracket X)⁻¹ ^ n := by
        refine (hKU (n + 1) X).trans ?_
        rw [show -P.r + 1 - ((n + 1 : ℕ) : ℝ) = -P.r - n by push_cast; ring, bracket_rpow_sub_nat]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
      calc _ ≤ ‖divL‖ * (|KU (n + 1)| * A * (bracket X)⁻¹ ^ n) :=
            mul_le_mul_of_nonneg_left hb divL.opNorm_nonneg
        _ = _ := by ring
    · simp only [Ks]
      have := hKC0 (n + 1)
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1))]
  have sEC : SGood Ks A X (bg.EC s) 1 := by
    refine sGood_of_le h.EC hA (Ks := fun n => |KE n|) (fun n => ?_) fun n => ?_
    · refine (hKE n R0 s hR0 hs X).trans ?_
      rw [bracket_rpow_sub_nat, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
    · simp only [Ks]
      have := hKC0 (n + 1)
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1)),
        norm_nonneg divL]
  have sdCs : ∀ a : Fin 3, SGood Ks A X (fun Y => fderiv ℝ (bg.Cs s) Y (e3 a)) 1 := by
    intro a
    refine sGood_of_le ((h.Cs.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const) hA
      (Ks := fun n => KC (n + 1)) (fun n => ?_) fun n => ?_
    · refine (norm_iteratedFDeriv_fderiv_apply_le h.Cs (e3 a) n X).trans ?_
      rw [norm_e3, one_mul]
      refine (hKC R0 s hR0 hs X (n + 1) (by omega)).trans (le_of_eq ?_)
      have e : bracket X ^ (-P.r + 1) * (bracket X)⁻¹ = bracket X ^ (-P.r) := by
        rw [bracket_rpow_mul_inv]; congr 1; ring
      simp only [A, ← e, pow_succ]; ring
    · simp only [Ks]
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1)),
        norm_nonneg divL]
  have srd : ∀ a : Fin 3, SGood Ks A X
      (fun Y => bg.C Y / bg.Cs s Y * fderiv ℝ bg.C Y (e3 a)) 1 := by
    intro a
    have hdC : ContDiff ℝ ∞ (fun Y => fderiv ℝ bg.C Y (e3 a)) :=
      (h.C.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hrat : ContDiff ℝ ∞ fun Y => bg.C Y / bg.Cs s Y :=
      h.C.div h.Cs fun Y => (h.Cs_pos Y).ne'
    have s1 : SymbAt (fun Y => fderiv ℝ bg.C Y (e3 a)) Kd A X := fun n => by
      refine (norm_iteratedFDeriv_fderiv_apply_le h.C (e3 a) n X).trans ?_
      rw [norm_e3, one_mul]
      refine (hKS (n + 1) X).trans ?_
      rw [show -P.r + 1 - ((n + 1 : ℕ) : ℝ) = -P.r - n by push_cast; ring, bracket_rpow_sub_nat]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
    have hm := SymbAt.mul hrat hdC (hKr R0 s hR0 hs X) s1
    rw [one_mul] at hm
    refine sGood_of_le (hrat.mul hdC) hA (Ks := leib Kr Kd) hm fun n => ?_
    simp only [Ks]
    have := hKC0 (n + 1)
    nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1)),
      norm_nonneg divL]
  have sEU : ∀ a : Fin 3, SGood Ks A X (fun Y => bg.EU s Y a) 1 := by
    intro a
    refine sGood_of_le ((EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp h.EU) hA
      (Ks := fun n => |KEU n|) (fun n => ?_) fun n => ?_
    · refine (norm_iteratedFDeriv_coord_le h.EU a n X).trans ((hKEU n R0 s hR0 hs X).trans ?_)
      rw [bracket_rpow_sub_nat, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (hρ n)
    · simp only [Ks]
      have := hKC0 (n + 1)
      have := leib_nonneg hKr0 (fun n => abs_nonneg (KS (n + 1))) n
      nlinarith [abs_nonneg (KE n), abs_nonneg (KEU n), abs_nonneg (KU (n + 1)),
        norm_nonneg divL]
  have hent := fun a b => sGood_zMat (X := X) (gU := fun Y i j => fderiv ℝ bg.Ub Y (e3 j) i)
    (dCs := fun Y i => fderiv ℝ (bg.Cs s) Y (e3 i)) (dC := fun Y i => fderiv ℝ bg.C Y (e3 i))
    (ratio := fun Y => bg.C Y / bg.Cs s Y) (EU := fun Y i => bg.EU s Y i) hKs0 hA
    (fun a b => sgU a b) sdiv sEC sdCs srd sEU a b
  -- `DⁿZ = DⁿZ₀` for `n ≥ 1`
  have hZ : Zcoef bg s = fun Y => matOf (zEnt bg s Y) := rfl
  rw [hZ]
  refine (norm_iteratedFDeriv_matOf_sum_le (contDiff_zEnt h) n X).trans ?_
  have hterm : ∀ a b, ‖iteratedFDeriv ℝ n (fun Y => zEnt bg s Y a b) X‖ ≤
      6 * Ks n * A * (bracket X)⁻¹ ^ n := by
    intro a b
    have e : (fun Y => zEnt bg s Y a b) = fun Y => zMat (fun i j => fderiv ℝ bg.Ub Y (e3 j) i)
        (div3 bg.Ub Y) (bg.EC s Y) (fun i => fderiv ℝ (bg.Cs s) Y (e3 i))
        (fun i => fderiv ℝ bg.C Y (e3 i)) (bg.C Y / bg.Cs s Y) (fun i => bg.EU s Y i) 0 a b +
          (if a = b then 3 * bg.cv else 0) := funext fun Y => zMat_cv _ _ _ _ _ _ _ _ a b
    rw [e, fun_iteratedFDeriv_add_apply ((hent a b).1.contDiffAt.of_le (infty_ge n))
      contDiff_const.contDiffAt, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply,
      add_zero]
    exact (hent a b).2 n
  calc _ ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, 6 * Ks n * A * (bracket X)⁻¹ ^ n :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = 150 * Ks n * bracket X ^ (-P.r - n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]
        rw [bracket_rpow_sub_nat]; push_cast; ring

/-! #### The first-order commutator: radial cancellation -/

/-- `∂_mŪ_j = (Ū/ξ)δ_{mj} + (∂_ξŪ − Ū/ξ)X_mX_j/ξ²` for `X ≠ 0`. -/
theorem fderiv_velField_apply {X : R3} (hX : X ≠ 0) (m j : Fin 3) :
    fderiv ℝ (velField P.U) X (e3 m) j = P.U ‖X‖ / ‖X‖ * (if m = j then 1 else 0) +
      (deriv P.U ‖X‖ - P.U ‖X‖ / ‖X‖) / ‖X‖ ^ 2 * (X m * X j) := by
  have hn : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
  have hN := (PDEResLib.hasStrictFDerivAt_norm hX).hasFDerivAt
  have hφ : HasDerivAt (fun t => P.U t / t)
      ((deriv P.U ‖X‖ * ‖X‖ - P.U ‖X‖ * 1) / ‖X‖ ^ 2) ‖X‖ :=
    (hasDerivAt_U P ‖X‖).div (hasDerivAt_id _) hn
  have hψ : HasFDerivAt (fun Y : R3 => P.U ‖Y‖ / ‖Y‖) _ X := hφ.comp_hasFDerivAt X hN
  have hv : HasFDerivAt (velField P.U) _ X := HasFDerivAt.smul hψ (hasFDerivAt_id X)
  rw [hv.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    innerSL_apply_apply, e3, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  by_cases hmj : m = j
  · subst hmj; simp; field_simp
  · simp [hmj, Ne.symm hmj]; field_simp

/-- The norm of `pd j V X c` is bounded above by the norm of `fderiv ℝ V X`. -/
theorem norm_pd_apply_le (V : R3 → St5) (X : R3) (j : Fin 3) (c : Fin 5) :
    ‖pd j V X c‖ ≤ ‖fderiv ℝ V X‖ :=
  (PiLp.norm_apply_le _ c).trans (((fderiv ℝ V X).le_opNorm (e3 j)).trans
    (by rw [norm_e3, mul_one]))

/-- The absolute value of `X j` is bounded above by the norm of `X`. -/
theorem abs_coord_le (X : R3) (j : Fin 3) : |X j| ≤ ‖X‖ := by
  simpa using PiLp.norm_apply_le X j

/-- `|Σ_j X_j ∂_jV_c| ≤ 3|X| ‖DV‖`. -/
theorem norm_radial_deriv_le (V : R3 → St5) (X : R3) (c : Fin 5) :
    ‖∑ j : Fin 3, (X j : ℂ) * pd j V X c‖ ≤ 3 * ‖X‖ * ‖fderiv ℝ V X‖ := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j : Fin 3, ‖(X j : ℂ) * pd j V X c‖ ≤ ‖X‖ * ‖fderiv ℝ V X‖ := fun j => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (abs_coord_le X j) (norm_pd_apply_le V X j c) (norm_nonneg _)
      (norm_nonneg _)
  refine (Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
  simp; ring

/-- The transport part of the first-order commutator mismatch, for radial `V`:
`Σ_{j,m} ∂_m(c̄_xX_j + Ū_j) ∂_m∂_jV − (c̄_x + ∂_ξŪ)ΔV = O(|∂_ξŪ − Ū/ξ|/ξ · |∇V|)`. -/
theorem norm_transport_err_le {V : R3 → St5} (hV : ContDiff ℝ ∞ V) (hS : RadStr V)
    (hS' : RadStr (lap V)) {X : R3} (hX : X ≠ 0) (c : Fin 5) :
    ‖∑ j : Fin 3, ∑ m : Fin 3,
        (((if m = j then P.cx else 0) + fderiv ℝ (velField P.U) X (e3 m) j : ℝ) : ℂ) *
          pd m (pd j V) X c - ((dTrans P X : ℝ) : ℂ) * lap V X c‖ ≤
      12 * (|deriv P.U ‖X‖ - P.U ‖X‖ / ‖X‖| / ‖X‖) * ‖fderiv ℝ V X‖ := by
  have hn : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
  have hn0 : 0 < ‖X‖ := norm_pos_iff.2 hX
  set lam := P.U ‖X‖ / ‖X‖ with hlam
  set mu := (deriv P.U ‖X‖ - lam) / ‖X‖ ^ 2 with hmu_def
  have hN := norm_sq_eq_sum X
  have hNc : ((‖X‖ ^ 2 : ℝ) : ℂ) = ∑ a : Fin 3, (X a : ℂ) ^ 2 := by
    rw [hN]; push_cast; rfl
  set S2 := ∑ j : Fin 3, ∑ m : Fin 3, (X m : ℂ) * X j * pd m (pd j V) X c
  -- the identity `T = μ (S₂ − |X|² ΔV)`
  have hT : ∑ j : Fin 3, ∑ m : Fin 3,
        (((if m = j then P.cx else 0) + fderiv ℝ (velField P.U) X (e3 m) j : ℝ) : ℂ) *
          pd m (pd j V) X c - ((dTrans P X : ℝ) : ℂ) * lap V X c =
      (mu : ℂ) * (S2 - ((‖X‖ ^ 2 : ℝ) : ℂ) * lap V X c) := by
    simp only [fderiv_velField_apply P hX, ← hlam, ← hmu_def]
    have e1 : ∀ j m : Fin 3, ((((if m = j then P.cx else 0) + (lam * (if m = j then 1 else 0) +
        mu * (X m * X j)) : ℝ) : ℂ) * pd m (pd j V) X c) =
          (if m = j then ((P.cx + lam : ℝ) : ℂ) * pd m (pd j V) X c else 0) +
            (mu : ℂ) * ((X m : ℂ) * X j * pd m (pd j V) X c) := fun j m => by
      by_cases h : m = j <;> simp [h] <;> ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.mul_sum]
    rw [← lap_apply_eq]
    have hmu : mu * ‖X‖ ^ 2 = deriv P.U ‖X‖ - lam := by
      simp only [mu]; field_simp
    have hmuc : (mu : ℂ) * ((‖X‖ ^ 2 : ℝ) : ℂ) = ((deriv P.U ‖X‖ - lam : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hmu]
    simp only [dTrans]
    push_cast at hmuc ⊢
    linear_combination (lap V X c) * hmuc
  rw [hT, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  -- the bracket
  have hB : ‖S2 - ((‖X‖ ^ 2 : ℝ) : ℂ) * lap V X c‖ ≤ 12 * ‖X‖ * ‖fderiv ℝ V X‖ := by
    have hR := norm_radial_deriv_le V X c
    have hDV := norm_nonneg (fderiv ℝ V X)
    by_cases hc : 3 ≤ (c : ℕ)
    · have e : S2 - ((‖X‖ ^ 2 : ℝ) : ℂ) * lap V X c =
          -2 * ∑ j : Fin 3, (X j : ℂ) * pd j V X c := by
        have h2 : ∀ j : Fin 3, ∑ m : Fin 3, (X m : ℂ) * X j * pd m (pd j V) X c =
            (X j : ℂ) * ((X j : ℂ) * lap V X c - 2 * pd j V X c) := fun j => by
          rw [← hS.scal_second hV hc X j, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
        simp only [S2, h2, hNc, Fin.sum_univ_three]
        ring
      rw [e, norm_mul]
      have : ‖(-2 : ℂ)‖ = 2 := by simp
      rw [this]
      nlinarith [norm_nonneg X]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, c = uIdx i := ⟨⟨c, by omega⟩, by ext; simp [uIdx]⟩
      have hv := hS.vel_second hV hS' X i
      have hp := hS.par_first hV X i
      have e : S2 - ((‖X‖ ^ 2 : ℝ) : ℂ) * lap V X (uIdx i) =
          (X i : ℂ) * ∑ b : Fin 3, pd b V X (uIdx b) -
            3 * ∑ b : Fin 3, (X b : ℂ) * pd b V X (uIdx i) := by
        have hS2 : S2 = ∑ a : Fin 3, ∑ b : Fin 3, (X a : ℂ) * X b * pd a (pd b V) X (uIdx i) :=
          Finset.sum_comm
        rw [hS2, hv, hNc]
        linear_combination hp
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(X i : ℂ) * ∑ b : Fin 3, pd b V X (uIdx b)‖ ≤ ‖X‖ * (3 * ‖fderiv ℝ V X‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (abs_coord_le X i) ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
          (norm_nonneg _)
        refine (Finset.sum_le_sum fun b _ => norm_pd_apply_le V X b _).trans (le_of_eq ?_)
        simp
      have h2 : ‖3 * ∑ b : Fin 3, (X b : ℂ) * pd b V X (uIdx i)‖ ≤
          3 * (3 * ‖X‖ * ‖fderiv ℝ V X‖) := by
        rw [norm_mul]; simpa using mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [norm_nonneg X]
  have hmu : |mu| = |deriv P.U ‖X‖ - lam| / ‖X‖ ^ 2 := by
    simp only [mu, abs_div, abs_of_pos (pow_pos hn0 2)]
  rw [hmu]
  calc |deriv P.U ‖X‖ - lam| / ‖X‖ ^ 2 * ‖S2 - ((‖X‖ ^ 2 : ℝ) : ℂ) * lap V X c‖
      ≤ |deriv P.U ‖X‖ - lam| / ‖X‖ ^ 2 * (12 * ‖X‖ * ‖fderiv ℝ V X‖) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by field_simp

/-- `matOf (cplEnt g) v (uIdx i)` equals `(g i : ℂ) * v 3`. -/
theorem cpl_apply_u (g : Fin 3 → ℝ) (v : St5) (i : Fin 3) :
    matOf (cplEnt g) v (uIdx i) = (g i : ℂ) * v 3 := by
  fin_cases i <;> simp [matOf_apply, Fin.sum_univ_five, cplEnt, uIdx]

/-- `matOf (cplEnt g) v 3` expands as the sum `∑ j : Fin 3, (g j : ℂ) * v (uIdx j)`. -/
theorem cpl_apply_3 (g : Fin 3 → ℝ) (v : St5) :
    matOf (cplEnt g) v 3 = ∑ j : Fin 3, (g j : ℂ) * v (uIdx j) := by
  simp [matOf_apply, Fin.sum_univ_five, cplEnt, uIdx, Fin.sum_univ_three]

/-- `matOf (cplEnt g) v 4` vanishes. -/
theorem cpl_apply_4 (g : Fin 3 → ℝ) (v : St5) : matOf (cplEnt g) v 4 = 0 := by
  simp [matOf_apply, cplEnt]

/-- `Sm j v (uIdx i)` equals `if i = j then v 3 else 0`. -/
theorem Sm_apply_u (j i : Fin 3) (v : St5) :
    Sm j v (uIdx i) = if i = j then v 3 else 0 := by
  rw [Sm_apply]
  by_cases h : i = j
  · subst h; simp
  · have h1 : uIdx i ≠ uIdx j := fun e => h (by
      have := congrArg Fin.val e; simp [uIdx] at this; exact Fin.ext this)
    simp [h, h1, uIdx_ne_three i]

/-- The sound-speed part of the first-order commutator mismatch, for radial `V` and radial
`C̄_s`: it is `O(|∇C̄_s|/ξ · |∇V|)` (and vanishes in the `P, B` components). -/
theorem norm_cs_err_le {Cf : R3 → ℝ} {G : ℝ → ℝ} (hC : ∀ Y, Cf Y = G ‖Y‖) {X : R3}
    (hd : DifferentiableAt ℝ Cf X) {V : R3 → St5} (hV : ContDiff ℝ ∞ V) (hS : RadStr V)
    (hX : X ≠ 0) (c : Fin 5) :
    ‖∑ j : Fin 3, ∑ m : Fin 3, ((fderiv ℝ Cf X (e3 m) : ℝ) : ℂ) * Sm j (pd m (pd j V) X) c -
        matOf (cplEnt fun a => fderiv ℝ Cf X (e3 a)) (lap V X) c‖ ≤
      6 * (‖fderiv ℝ Cf X‖ / ‖X‖) * ‖fderiv ℝ V X‖ := by
  set g : Fin 3 → ℝ := fun a => fderiv ℝ Cf X (e3 a)
  have hn0 : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hDV := norm_nonneg (fderiv ℝ V X)
  have hR : 0 ≤ 6 * (‖fderiv ℝ Cf X‖ / ‖X‖) * ‖fderiv ℝ V X‖ := by positivity
  by_cases hc : (c : ℕ) < 3
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, c = uIdx i := ⟨⟨c, hc⟩, by ext; simp [uIdx]⟩
    simp only [Sm_apply_u, mul_ite, mul_zero, cpl_apply_u]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    -- angular identity `X_m g_i = X_i g_m`
    have hang : ∀ m i : Fin 3, X m * g i = X i * g m := fun m i => by
      have := fderiv_radial_angular hC hd m i
      simpa [g, smul_eq_mul] using this
    set S := ∑ l : Fin 3, X l * g l
    have hNg : ∀ m, ‖X‖ ^ 2 * g m = X m * S := fun m => by
      rw [norm_sq_eq_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [sq, mul_assoc, hang l m]; ring
    have hsc := hS.scal_second hV (c := 3) (by simp) X i
    have hE : ((‖X‖ ^ 2 : ℝ) : ℂ) * (∑ m : Fin 3, (g m : ℂ) * pd m (pd i V) X 3 -
        (g i : ℂ) * lap V X 3) = -2 * (S : ℂ) * pd i V X 3 := by
      have hNg' : ∀ m, ((‖X‖ ^ 2 : ℝ) : ℂ) * (g m : ℂ) = (X m : ℂ) * (S : ℂ) := fun m => by
        rw [← Complex.ofReal_mul, hNg, Complex.ofReal_mul]
      rw [mul_sub, Finset.mul_sum]
      simp only [← mul_assoc, hNg']
      rw [show ∑ m : Fin 3, (X m : ℂ) * S * pd m (pd i V) X 3 =
        S * ∑ m : Fin 3, (X m : ℂ) * pd m (pd i V) X 3 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring, hsc]
      ring
    have hN0 : ((‖X‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hn0 2).ne'
    have hE' : ∑ m : Fin 3, (g m : ℂ) * pd m (pd i V) X 3 - (g i : ℂ) * lap V X 3 =
        -2 * (S : ℂ) * pd i V X 3 / ((‖X‖ ^ 2 : ℝ) : ℂ) := by
      rw [eq_div_iff hN0, mul_comm]; exact hE
    rw [hE', norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    simp only [Real.norm_eq_abs, abs_of_pos (pow_pos hn0 2)]
    have hS : |S| ≤ 3 * ‖X‖ * ‖fderiv ℝ Cf X‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ l : Fin 3, |X l * g l| ≤ ‖X‖ * ‖fderiv ℝ Cf X‖ := fun l => by
        rw [abs_mul]
        refine mul_le_mul (abs_coord_le X l) ?_ (abs_nonneg _) (norm_nonneg _)
        simpa [g, norm_e3] using (fderiv ℝ Cf X).le_opNorm (e3 l)
      refine (Finset.sum_le_sum fun l _ => this l).trans (le_of_eq ?_)
      simp; ring
    have hp := norm_pd_apply_le V X i 3
    have h2 : ‖(-2 : ℂ)‖ = 2 := by simp
    rw [h2, div_le_iff₀ (pow_pos hn0 2)]
    have hCn := norm_nonneg (fderiv ℝ Cf X)
    calc 2 * |S| * ‖pd i V X 3‖ ≤ 2 * (3 * ‖X‖ * ‖fderiv ℝ Cf X‖) * ‖fderiv ℝ V X‖ := by
          gcongr
      _ = 6 * (‖fderiv ℝ Cf X‖ / ‖X‖) * ‖fderiv ℝ V X‖ * ‖X‖ ^ 2 := by
          field_simp; ring
  · by_cases hc3 : c = 3
    · subst hc3
      have h3 : ∀ x : Fin 3, ((3 : Fin 5) = uIdx x) = False := fun x =>
        eq_false (uIdx_ne_three x).symm
      simp only [Sm_apply, h3, if_false, if_true, cpl_apply_3]
      have : ∑ j : Fin 3, ∑ m : Fin 3, (g m : ℂ) * pd m (pd j V) X (uIdx j) -
          ∑ j : Fin 3, (g j : ℂ) * lap V X (uIdx j) = 0 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hS.div_grad hV X, sub_self]
      simp only [g] at this
      rw [this, norm_zero]; exact hR
    · have hc4 : c = 4 := by
        rcases c with ⟨c, hc'⟩; simp only [Fin.ext_iff] at hc3 ⊢; simp at hc; omega
      subst hc4
      have h4 : ∀ j : Fin 3, ∀ v : St5, Sm j v 4 = 0 := fun j v => by
        rw [Sm_apply]; simp [uIdx_ne_four j |>.symm]
      simp only [h4, mul_zero, Finset.sum_const_zero, cpl_apply_4, sub_zero, norm_zero]
      exact hR

/-- If `IsRadialCutoff χ`, then `fderiv ℝ (Acoef (P.modBg χ R0) s j) X (e3 m)` equals `((if m = j
then P.cx else 0) + fderiv ℝ (velField P.U) X (e3 m) j) • (1 : St5 →L[ℂ] St5) + fderiv ℝ (modSound
P χ R0 s) X (e3 m) • Sm j`. -/
theorem fderiv_Acoef_modBg (hχ : IsRadialCutoff χ) (R0 s : ℝ) (j : Fin 3) (X : R3) (m : Fin 3) :
    fderiv ℝ (Acoef (P.modBg χ R0) s j) X (e3 m) =
      ((if m = j then P.cx else 0) + fderiv ℝ (velField P.U) X (e3 m) j) • (1 : St5 →L[ℂ] St5) +
        fderiv ℝ (modSound P χ R0 s) X (e3 m) • Sm j := by
  have hUb : DifferentiableAt ℝ (velField P.U) X := P.contDiff_vel.differentiable (by simp) X
  have hCs : DifferentiableAt ℝ (modSound P χ R0 s) X :=
    (contDiff_modSound P hχ R0 s).differentiable (by simp) X
  have ha : HasFDerivAt (fun Y : R3 => P.cx * Y j + velField P.U Y j)
      (P.cx • (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) +
        (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).comp (fderiv ℝ (velField P.U) X)) X :=
    ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).hasFDerivAt.const_mul P.cx).add
      ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).hasFDerivAt.comp X hUb.hasFDerivAt)
  have e : Acoef (P.modBg χ R0) s j = fun Y => (P.cx * Y j + velField P.U Y j) •
      (1 : St5 →L[ℂ] St5) + modSound P χ R0 s Y • Sm j := funext fun Y => by
    rw [Acoef_eq]; rfl
  have hF : HasFDerivAt (fun Y => (P.cx * Y j + velField P.U Y j) • (1 : St5 →L[ℂ] St5) +
      modSound P χ R0 s Y • Sm j) _ X :=
    (ha.smul_const (1 : St5 →L[ℂ] St5)).add (hCs.hasFDerivAt.smul_const (Sm j))
  rw [e, hF.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply]
  congr 2
  by_cases h : m = j
  · subst h; simp [e3]
  · simp [e3, h, Ne.symm h]

/-- `commMat P χ R0 s X v c` equals `((dTrans P X : ℝ) : ℂ) * v c + matOf (cplEnt fun a => fderiv
ℝ (modSound P χ R0 s) X (e3 a)) v c`. -/
theorem commMat_apply (R0 s : ℝ) (X : R3) (v : St5) (c : Fin 5) :
    commMat P χ R0 s X v c = ((dTrans P X : ℝ) : ℂ) * v c +
      matOf (cplEnt fun a => fderiv ℝ (modSound P χ R0 s) X (e3 a)) v c := by
  rw [commMat, matOf_add, add_apply, PiLp.add_apply]
  congr 1
  simp [matOf_apply, apply_ite (fun x : ℝ => (x : ℂ)), ite_mul]

/-- The norm of `v` is bounded above by `‖v 0‖ + ‖v 1‖ + ‖v 2‖ + ‖v 3‖ + ‖v 4‖`. -/
theorem norm_le_sum_coord (v : St5) :
    ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ + ‖v 2‖ + ‖v 3‖ + ‖v 4‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_five]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := norm_nonneg (v 0); have := norm_nonneg (v 1); have := norm_nonneg (v 2)
  have := norm_nonneg (v 3); have := norm_nonneg (v 4)
  nlinarith [mul_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 1))]

/-- **The radial cancellation of Lemma B.1** (top-order part of (4.8)): for radial `V`,
`|Σ_{j,m} ∂_mA_j ∂_m∂_jV − M ΔV| ≲ (|∂_ξŪ − Ū/ξ|/ξ + |∇C̄_s|/ξ) |∇V|` at `X ≠ 0`. -/
theorem norm_commErr_le (hχ : IsRadialCutoff χ) (R0 s : ℝ) {V : R3 → St5}
    (hV : ContDiff ℝ ∞ V) (hS : RadStr V) (hS' : RadStr (lap V)) {X : R3} (hX : X ≠ 0) :
    ‖∑ j : Fin 3, ∑ m : Fin 3, fderiv ℝ (Acoef (P.modBg χ R0) s j) X (e3 m)
        (pd m (pd j V) X) - commMat P χ R0 s X (lap V X)‖ ≤
      5 * (12 * (|deriv P.U ‖X‖ - P.U ‖X‖ / ‖X‖| / ‖X‖) +
        6 * (‖fderiv ℝ (modSound P χ R0 s) X‖ / ‖X‖)) * ‖fderiv ℝ V X‖ := by
  have hd : DifferentiableAt ℝ (modSound P χ R0 s) X :=
    (contDiff_modSound P hχ R0 s).differentiable (by simp) X
  have hcomp : ∀ c : Fin 5, ‖(∑ j : Fin 3, ∑ m : Fin 3, fderiv ℝ (Acoef (P.modBg χ R0) s j) X
      (e3 m) (pd m (pd j V) X) - commMat P χ R0 s X (lap V X)) c‖ ≤
        12 * (|deriv P.U ‖X‖ - P.U ‖X‖ / ‖X‖| / ‖X‖) * ‖fderiv ℝ V X‖ +
          6 * (‖fderiv ℝ (modSound P χ R0 s) X‖ / ‖X‖) * ‖fderiv ℝ V X‖ := by
    intro c
    have e : (∑ j : Fin 3, ∑ m : Fin 3, fderiv ℝ (Acoef (P.modBg χ R0) s j) X
        (e3 m) (pd m (pd j V) X) - commMat P χ R0 s X (lap V X)) c =
        (∑ j : Fin 3, ∑ m : Fin 3,
          (((if m = j then P.cx else 0) + fderiv ℝ (velField P.U) X (e3 m) j : ℝ) : ℂ) *
            pd m (pd j V) X c - ((dTrans P X : ℝ) : ℂ) * lap V X c) +
        (∑ j : Fin 3, ∑ m : Fin 3, ((fderiv ℝ (modSound P χ R0 s) X (e3 m) : ℝ) : ℂ) *
            Sm j (pd m (pd j V) X) c -
          matOf (cplEnt fun a => fderiv ℝ (modSound P χ R0 s) X (e3 a)) (lap V X) c) := by
      simp only [fderiv_Acoef_modBg P hχ, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
        add_apply, smul_apply, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply,
        Complex.real_smul, commMat_apply, Finset.sum_add_distrib]
      ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_transport_err_le P hV hS hS' hX c)
      (norm_cs_err_le (G := CsRad P χ R0 s) (modSound_radial P hχ R0 s) hd hV hS hX c))
  refine (norm_le_sum_coord _).trans ?_
  have := hcomp 0; have := hcomp 1; have := hcomp 2; have := hcomp 3; have := hcomp 4
  linarith

/-! #### Decay of the commutator coefficients -/

/-- On `{|X| ≤ 1}`: `1 ≤ 2^{r+1} ⟨X⟩^{−r−1}`. -/
theorem one_le_bracket_rpow_of_le_one {X : R3} (h : ‖X‖ ≤ 1) :
    1 ≤ 2 ^ (P.r + 1) * bracket X ^ (-P.r - 1) := by
  have hj := bracket_pos X
  have h2 := bracket_le_two_of_norm_le_one h
  rw [show -P.r - 1 = -(P.r + 1) by ring, Real.rpow_neg hj.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hj _), one_mul]
  exact Real.rpow_le_rpow hj.le h2 (by linarith [P.one_lt_r])

/-- `|∂_ξŪ − Ū/ξ|/ξ ≲ ⟨X⟩^{−r−1}` (smooth at `0`, (3.1a) at infinity). -/
theorem exists_U_aniso_le :
    ∃ K : ℝ, ∀ X : R3, X ≠ 0 →
      |deriv P.U ‖X‖ - P.U ‖X‖ / ‖X‖| / ‖X‖ ≤ K * bracket X ^ (-P.r - 1) := by
  have hd1 := contDiff_infty_iff_deriv.1 P.contDiff_U
  have hd2 := contDiff_infty_iff_deriv.1 hd1.2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd2.2.continuous.continuousOn
  obtain ⟨K0, hK0⟩ := P.vel_decay 0
  obtain ⟨K1, hK1⟩ := P.vel_decay 1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M * 2 ^ (P.r + 1) + 2 * |K1| + 4 * |K0|, fun X hX => ?_⟩
  have hn0 : 0 < ‖X‖ := norm_pos_iff.2 hX
  set ξ := ‖X‖
  have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r - 1)).le
  have h2r : 0 ≤ M * 2 ^ (P.r + 1) * bracket X ^ (-P.r - 1) := by positivity
  rcases le_total ξ 1 with hξ | hξ
  · -- `g(t) = t U'(t) − U(t)` has `g(0) = 0`, `g' = t U''`
    set g : ℝ → ℝ := fun t => t * deriv P.U t - P.U t
    have hg : ∀ t, HasDerivAt g (t * deriv (deriv P.U) t) t := fun t => by
      have h := ((hasDerivAt_id t).mul ((hd2.1 t).hasDerivAt)).sub (hasDerivAt_U P t)
      refine h.congr_deriv ?_; simp only [id]; ring
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := ξ)
      (C := ξ * M) (fun t _ => (hg t).hasDerivWithinAt) (fun t ht => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_mul ht.2.le (hM t ⟨ht.1, ht.2.le.trans hξ⟩) (norm_nonneg _) hn0.le)
      ξ ⟨hn0.le, le_rfl⟩
    have hg0 : g 0 = 0 := by simp [g, P.U_zero]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hb
    have e : g ξ = ξ * (deriv P.U ξ - P.U ξ / ξ) := by simp only [g]; field_simp
    rw [e, abs_mul, abs_of_pos hn0] at hb
    have h1 : |deriv P.U ξ - P.U ξ / ξ| / ξ ≤ M := by
      rw [div_le_iff₀ hn0]; nlinarith
    have h3 := one_le_bracket_rpow_of_le_one P hξ
    have : M ≤ M * 2 ^ (P.r + 1) * bracket X ^ (-P.r - 1) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right hM0 h3
    nlinarith [abs_nonneg K1, abs_nonneg K0]
  · have hjX : bracket (ξ • eR) = bracket X := by
      unfold bracket; rw [norm_smul, norm_eR, mul_one, Real.norm_eq_abs, abs_of_pos hn0]
    have hU1 : |deriv P.U ξ| ≤ |K1| * bracket X ^ (-P.r) := by
      have h1 := hK1 (ξ • eR)
      rw [norm_iteratedFDeriv_one] at h1
      refine (abs_deriv_U_le P hn0).trans (h1.trans ?_)
      rw [hjX, show -P.r + 1 - ((1 : ℕ) : ℝ) = -P.r by push_cast; ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos (bracket_pos X) _).le
    have hU0 : |P.U ξ| ≤ |K0| * bracket X ^ (-P.r + 1) := by
      have h := hK0 X
      have e : ‖velField P.U X‖ = |P.U ξ| := by
        rw [velField, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn0]; field_simp
        exact mul_comm _ _
      rw [norm_iteratedFDeriv_zero, e,
        show -P.r + 1 - ((0 : ℕ) : ℝ) = -P.r + 1 by push_cast; ring] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.rpow_pos_of_pos (bracket_pos X) _).le)
    have hA := bracket_rpow_div_norm_le hξ (-P.r)
    have hB := bracket_rpow_div_norm_le hξ (-P.r + 1)
    have hC := bracket_rpow_div_norm_le hξ (-P.r)
    rw [show -P.r + 1 - 1 = -P.r by ring] at hB
    rw [show -P.r - 1 = -P.r - 1 by ring] at hA
    have hk1 := abs_nonneg K1; have hk0 := abs_nonneg K0
    have t1 : |deriv P.U ξ| / ξ ≤ |K1| * (2 * bracket X ^ (-P.r - 1)) := by
      rw [div_le_iff₀ hn0]
      have := mul_le_mul_of_nonneg_left (div_le_iff₀ hn0 |>.1 hA) hk1
      nlinarith
    have t2 : |P.U ξ| / ξ / ξ ≤ |K0| * (4 * bracket X ^ (-P.r - 1)) := by
      have s1 : |P.U ξ| / ξ ≤ |K0| * (2 * bracket X ^ (-P.r)) := by
        rw [div_le_iff₀ hn0]
        have := mul_le_mul_of_nonneg_left (div_le_iff₀ hn0 |>.1 hB) hk0
        nlinarith
      rw [div_le_iff₀ hn0]
      have := mul_le_mul_of_nonneg_left (div_le_iff₀ hn0 |>.1 hC) hk0
      nlinarith
    have tri : |deriv P.U ξ - P.U ξ / ξ| / ξ ≤ |deriv P.U ξ| / ξ + |P.U ξ| / ξ / ξ := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hn0.le
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_div, abs_of_pos hn0]
    nlinarith

/-- `|∇C̄_s|/|X| ≲ ⟨X⟩^{−r−1}`, uniformly in `s ≥ 0`, `R₀ ≥ 1` (`∇C̄_s(0) = 0` by radiality). -/
theorem exists_Cs_grad_le (hχ : IsRadialCutoff χ) :
    ∃ K : ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3, X ≠ 0 →
      ‖fderiv ℝ (modSound P χ R0 s) X‖ / ‖X‖ ≤ K * bracket X ^ (-P.r - 1) := by
  obtain ⟨KC, hKC0, hKC⟩ := exists_modSound_symb P hχ
  refine ⟨KC 2 * 2 ^ (P.r + 1) + 2 * KC 1, fun R0 s hR0 hs X hX => ?_⟩
  have hn0 : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hCs := contDiff_modSound P hχ R0 s
  have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r - 1)).le
  have hK1 := hKC0 1; have hK2 := hKC0 2
  have hr := P.one_lt_r
  rcases le_total ‖X‖ 1 with hξ | hξ
  · have h0 : fderiv ℝ (modSound P χ R0 s) 0 = 0 := by
      ext1 v
      exact fderiv_radial_orth (G := CsRad P χ R0 s) (modSound_radial P hχ R0 s)
        (hCs.differentiable (by simp) 0) (inner_zero_left v)
    have hdd : ContDiff ℝ ∞ (fderiv ℝ (modSound P χ R0 s)) := hCs.fderiv_right (m := ∞) le_rfl
    have hb : ∀ Y ∈ (univ : Set R3), ‖fderiv ℝ (fderiv ℝ (modSound P χ R0 s)) Y‖ ≤ KC 2 := by
      intro Y _
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      refine (hKC R0 s hR0 hs Y 2 (by norm_num)).trans ?_
      have h1 : bracket Y ^ (-P.r + 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket Y) (by linarith)
      have h2 := rho_le_one Y 2
      have := Real.rpow_pos_of_pos (bracket_pos Y) (-P.r + 1)
      have := rho_nonneg Y 2
      calc KC 2 * bracket Y ^ (-P.r + 1) * (bracket Y)⁻¹ ^ 2 ≤ KC 2 * 1 * 1 := by gcongr
        _ = KC 2 := by ring
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun Y _ => hdd.differentiable (by simp) Y) hb convex_univ (mem_univ 0) (mem_univ X)
    rw [h0, sub_zero, sub_zero] at hm
    have h3 := one_le_bracket_rpow_of_le_one P hξ
    rw [div_le_iff₀ hn0]
    have : KC 2 ≤ KC 2 * 2 ^ (P.r + 1) * bracket X ^ (-P.r - 1) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right hK2 h3
    have t1 := mul_le_mul_of_nonneg_right this hn0.le
    have t2 : 0 ≤ 2 * KC 1 * bracket X ^ (-P.r - 1) * ‖X‖ := by positivity
    nlinarith
  · have h1 := hKC R0 s hR0 hs X 1 le_rfl
    rw [norm_iteratedFDeriv_one, pow_one, mul_assoc, bracket_rpow_mul_inv,
      show -P.r + 1 - 1 = -P.r by ring] at h1
    have hA := bracket_rpow_div_norm_le hξ (-P.r)
    have : ‖fderiv ℝ (modSound P χ R0 s) X‖ / ‖X‖ ≤ KC 1 * (2 * bracket X ^ (-P.r - 1)) := by
      calc _ ≤ KC 1 * bracket X ^ (-P.r) / ‖X‖ := div_le_div_of_nonneg_right h1 hn0.le
        _ = KC 1 * (bracket X ^ (-P.r) / ‖X‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hA hK1
    have : 0 ≤ KC 2 * 2 ^ (P.r + 1) * bracket X ^ (-P.r - 1) := by positivity
    nlinarith

/-! #### Proof of (4.8) -/

/-- The norm of `iteratedFDeriv ℝ n W X` is bounded above by `3 ^ n * √(gradSq n W X)`. -/
theorem norm_iteratedFDeriv_le_gradSq (n : ℕ) (W : R3 → St5) (X : R3) :
    ‖iteratedFDeriv ℝ n W X‖ ≤ 3 ^ n * √(gradSq n W X) := by
  have h := HyperbolicEquations.SymmetricSystem.norm_sq_le_sum_norm_apply_single_sq
    (iteratedFDeriv ℝ n W X)
  have hg : ∑ i : Fin n → Fin 3, ‖iteratedFDeriv ℝ n W X
      (fun l => EuclideanSpace.single (i l) (1 : ℝ))‖ ^ 2 = gradSq n W X := rfl
  rw [hg] at h
  have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have hs : √((3 : ℝ) ^ n) ≤ 3 ^ n := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  calc ‖iteratedFDeriv ℝ n W X‖ = √(‖iteratedFDeriv ℝ n W X‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((3 : ℝ) ^ n * gradSq n W X) := Real.sqrt_le_sqrt (by exact_mod_cast h)
    _ = √((3 : ℝ) ^ n) * √(gradSq n W X) := Real.sqrt_mul (by positivity) _
    _ ≤ 3 ^ n * √(gradSq n W X) :=
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)

/-- A single term `⟨X⟩^{−2k+n−r}|∇ⁿW|` is bounded by `3^{2k}` times the majorant of (4.8). -/
theorem term_le_remSum (k : ℕ) (W : R3 → St5) (X : R3) {n : ℕ} (hn : n < 2 * k) {e : ℝ}
    (he : e = -(2 * k : ℝ) + n - P.r) :
    bracket X ^ e * ‖iteratedFDeriv ℝ n W X‖ ≤ 3 ^ (2 * k) * remSum P k W X := by
  have hj := (Real.rpow_pos_of_pos (bracket_pos X) e).le
  have h1 := mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_gradSq n W X) hj
  have h2 : bracket X ^ e * √(gradSq n W X) ≤ remSum P k W X := by
    rw [he]
    exact Finset.single_le_sum (f := fun i : ℕ => bracket X ^ (-(2 * k : ℝ) + i - P.r) *
      √(gradSq i W X)) (fun i _ => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le
        (Real.sqrt_nonneg _)) (Finset.mem_range.2 hn)
  have h3 : (3 : ℝ) ^ n ≤ 3 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) hn.le
  have hr := remSum_nonneg P k W X
  calc bracket X ^ e * ‖iteratedFDeriv ℝ n W X‖ ≤ bracket X ^ e * (3 ^ n * √(gradSq n W X)) := h1
    _ = 3 ^ n * (bracket X ^ e * √(gradSq n W X)) := by ring
    _ ≤ 3 ^ (2 * k) * remSum P k W X :=
        mul_le_mul h3 h2 (mul_nonneg hj (Real.sqrt_nonneg _)) (by positivity)

/-- If `∀ i ∈ Finset.range (N + 1), a i * b i ≤ |K i| * T`, then `∑ i` belongs to `Finset.range (N
+ 1), (N.choose i : ℝ) * a i * b i ≤ (∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * |K i|) * T`.
-/
theorem leib_sum_le {N : ℕ} {a b K : ℕ → ℝ} {T : ℝ}
    (h : ∀ i ∈ Finset.range (N + 1), a i * b i ≤ |K i| * T) :
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * a i * b i ≤
      (∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * |K i|) * T := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hi) (Nat.cast_nonneg _)

end RemainderProof

end TopOrder

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
