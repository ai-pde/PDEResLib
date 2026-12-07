import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.L2Energy

/-!
# The energy identity for `L_{E,s}` with a general smooth weight (BCGJVY (4.9)–(4.13))

`L2Energy.lean` proves the weighted energy identity for the weight `⟨X⟩^η`. Here the same argument
(K5's energy identity `re_integral_inner_op_self` for the `√w`-conjugate `WeightedL2.wSys` of the
symmetrized system `SD`) is run for an arbitrary smooth positive weight `w`
(`re_integral_wInner_opE_eq`):

  `Re ∫ w ⟨opE W, W⟩_w = ∫ w Re⟨(½ div A − B̃_w) W, W⟩`,   `B̃_w = B − ½ Σₖ (∂ₖw/w) Aₖ`.

For a product weight `w = g j` the density splits (`re_density_mul`) into the density for `j`
plus `Σₖ (∂ₖg / 2g) Re⟨Aₖ v, v⟩`; for `g = φⁿ`, `∂ₖg / 2g = (n/2) ∂ₖφ/φ` (`pdw_pow_div`). This is
the form used for the top-order weight `φ₁^{4k}⟨X⟩^η` in (4.11), (4.13).

We also collect the pointwise algebra of the cross terms `v̄_P (g · v_U)` (`crossRe`) and the
derivatives of radial functions (`pdw_radial`).
-/

open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion
namespace LinearStability
open HyperbolicEquations (pd)
open HyperbolicEquations.WeightedL2 (Good pdw wSys)

/-! ### The energy identity with a general weight -/

/-- **The weighted energy identity** for `opE` with a smooth positive weight `w`. -/
theorem re_integral_wInner_opE_eq {bg : Background} {s : ℝ} (h : CoeffSmooth bg s)
    {w : R3 → ℝ} (hw : Good w) {W : R3 → St5} (hW : HyperbolicEquations.IsTest W) :
    RCLike.re (∫ X, ((w X : ℝ) : ℂ) * wInner (opE bg s W X) (W X)) =
      ∫ X, w X * RCLike.re ⟪((1 / 2 : ℂ) • (SD h).divA X - (wSys (SD h) hw).B X) (W X),
        W X⟫_ℂ := by
  have hV' := HyperbolicEquations.WeightedL2.isTest_sqrt_smul hw hW
  have E := (wSys (SD h) hw).re_integral_inner_op_self hV'
  rw [HyperbolicEquations.WeightedL2.wSys_op (SD h) hw hW] at E
  have hs : ∀ X, √(w X) * √(w X) = w X := fun X => Real.mul_self_sqrt (hw.1 X).le
  have hL : (fun X => ⟪√(w X) • (SD h).op W X, √(w X) • W X⟫_ℂ) =
      fun X => ((w X : ℝ) : ℂ) * wInner (opE bg s W X) (W X) := by
    funext X
    rw [SD_op, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_Dm_left, ← mul_assoc, ← Complex.ofReal_mul, hs]
  have hR : (fun X => RCLike.re ⟪((1 / 2 : ℂ) • (wSys (SD h) hw).divA X -
      (wSys (SD h) hw).B X) (√(w X) • W X), √(w X) • W X⟫_ℂ) =
      fun X => w X * RCLike.re ⟪((1 / 2 : ℂ) • (SD h).divA X - (wSys (SD h) hw).B X) (W X),
        W X⟫_ℂ := by
    funext X
    rw [ContinuousLinearMap.map_smul_of_tower, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      hs]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    rfl
  rw [hL, hR] at E
  exact E

/-! ### Product and power weights -/

/-- The product of two smooth positive weights is a smooth positive weight. -/
theorem good_mul {g j : R3 → ℝ} (hg : Good g) (hj : Good j) : Good fun X => g X * j X :=
  ⟨fun X => mul_pos (hg.1 X) (hj.1 X), hg.2.mul hj.2⟩

/-- Every natural power of a smooth positive weight is again smooth and positive. -/
theorem good_pow {φ : R3 → ℝ} (hφ : Good φ) (n : ℕ) : Good fun X => φ X ^ n :=
  ⟨fun X => pow_pos (hφ.1 X) n, hφ.2.pow n⟩

/-- If `Good g` and `Good j`, then `pdw (fun X => g X * j X) k X` equals `g X * pdw j k X + j X *
pdw g k X`. -/
theorem pdw_mul {g j : R3 → ℝ} (hg : Good g) (hj : Good j) (k : Fin 3) (X : R3) :
    pdw (fun X => g X * j X) k X = g X * pdw j k X + j X * pdw g k X := by
  unfold pdw
  rw [fderiv_fun_mul ((hg.2.differentiable (by simp)) X) ((hj.2.differentiable (by simp)) X)]
  simp

/-- `B̃_{gj} = B̃_j − Σₖ (∂ₖg / 2g) Aₖ`. -/
theorem wSys_B_mul (S : HyperbolicEquations.SymmetricSystem 3 5) {g j : R3 → ℝ} (hg : Good g)
    (hj : Good j) (X : R3) :
    (wSys S (good_mul hg hj)).B X =
      (wSys S hj).B X - ∑ k, (pdw g k X / (2 * g X)) • S.A k X := by
  change S.B X - ∑ k, (pdw (fun X => g X * j X) k X / (2 * (g X * j X))) • S.A k X =
    S.B X - ∑ k, (pdw j k X / (2 * j X)) • S.A k X - ∑ k, (pdw g k X / (2 * g X)) • S.A k X
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hg.1 X
  have := hj.1 X
  have e : pdw (fun X => g X * j X) k X / (2 * (g X * j X)) =
      pdw j k X / (2 * j X) + pdw g k X / (2 * g X) := by
    rw [pdw_mul hg hj]; field_simp
  rw [e]
  exact add_smul (R := ℝ) (M := St5 →L[ℂ] St5) _ _ _

/-- **Splitting of the energy density** for a product weight `g j`. -/
theorem re_density_mul (S : HyperbolicEquations.SymmetricSystem 3 5) {g j : R3 → ℝ}
    (hg : Good g) (hj : Good j) (X : R3) (v : St5) :
    RCLike.re ⟪((1 / 2 : ℂ) • S.divA X - (wSys S (good_mul hg hj)).B X) v, v⟫_ℂ =
      RCLike.re ⟪((1 / 2 : ℂ) • S.divA X - (wSys S hj).B X) v, v⟫_ℂ +
        ∑ k, pdw g k X / (2 * g X) * RCLike.re ⟪S.A k X v, v⟫_ℂ := by
  rw [wSys_B_mul S hg hj, sub_sub_eq_add_sub, add_sub_right_comm]
  simp only [add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, inner_add_left,
    inner_sub_left, sum_inner,
    map_add, map_sub, map_sum]
  have e : ∀ k, RCLike.re ⟪((pdw g k X / (2 * g X)) • S.A k X) v, v⟫_ℂ =
      pdw g k X / (2 * g X) * RCLike.re ⟪S.A k X v, v⟫_ℂ := fun k => by
    rw [smul_apply, ← Complex.coe_smul, re_inner_ofReal_smul]
  simp only [e]

/-- `∂ₖ(φⁿ) / (2φⁿ) = (n/2) ∂ₖφ/φ`. -/
theorem pdw_pow_div {φ : R3 → ℝ} (hφ : Good φ) (n : ℕ) (k : Fin 3) (X : R3) :
    pdw (fun X => φ X ^ n) k X / (2 * φ X ^ n) = n / 2 * (pdw φ k X / φ X) := by
  unfold pdw
  rw [fderiv_fun_pow n ((hφ.2.differentiable (by simp)) X)]
  have hp := hφ.1 X
  simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp

/-! ### Radial functions -/

/-- For a radial function `f(Y) = g(|Y|)` and `X ≠ 0`, `∂ᵥf(X) = g'(|X|) ⟨X, v⟩/|X|`. -/
theorem fderiv_radial_apply {f : R3 → ℝ} {g : ℝ → ℝ} (hfg : ∀ Y, f Y = g ‖Y‖) {X : R3}
    (hX : X ≠ 0) (hg : DifferentiableAt ℝ g ‖X‖) (v : R3) :
    fderiv ℝ f X v = deriv g ‖X‖ * (inner ℝ X v / ‖X‖) := by
  have hn : 0 < ‖X‖ := norm_pos_iff.2 hX
  have h1 : HasFDerivAt (fun Y : R3 => ‖Y‖ ^ 2) (2 • innerSL ℝ X) X :=
    (hasStrictFDerivAt_norm_sq X).hasFDerivAt
  have h2 := h1.sqrt (by positivity)
  have h3 : (fun Y : R3 => √(‖Y‖ ^ 2)) = fun Y => ‖Y‖ := funext fun Y =>
    Real.sqrt_sq (norm_nonneg Y)
  rw [h3] at h2
  have h4 := hg.hasDerivAt.comp_hasFDerivAt X h2
  rw [show f = g ∘ fun Y => ‖Y‖ from funext hfg, h4.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul,
    Real.sqrt_sq (norm_nonneg X)]
  field_simp
  ring

/-- `∂ₖ f(X) = g'(|X|) Xₖ/|X|` for a radial `f(Y) = g(|Y|)`, `X ≠ 0`. -/
theorem fderiv_radial_e3 {f : R3 → ℝ} {g : ℝ → ℝ} (hfg : ∀ Y, f Y = g ‖Y‖) {X : R3}
    (hX : X ≠ 0) (hg : DifferentiableAt ℝ g ‖X‖) (k : Fin 3) :
    fderiv ℝ f X (e3 k) = deriv g ‖X‖ * (X k / ‖X‖) := by
  rw [fderiv_radial_apply hfg hX hg]
  simp [e3, EuclideanSpace.inner_single_right]

/-! ### The cross terms `Re v̄_P (g · v_U)` -/

/-- `2 Σₖ gₖ Re(v̄_P v_{Uₖ})`. -/
def crossRe (g : Fin 3 → ℝ) (v : St5) : ℝ :=
  2 * ∑ k : Fin 3, g k * ((v 3).re * (v (uIdx k)).re + (v 3).im * (v (uIdx k)).im)

/-- `|v_U|² + |v_P|²`. -/
def upNormSq (v : St5) : ℝ := ‖v 3‖ ^ 2 + ∑ k : Fin 3, ‖v (uIdx k)‖ ^ 2

/-- `upNormSq v` equals `wNormSq v - 3 / 2 * ‖v 4‖ ^ 2`. -/
theorem upNormSq_le (v : St5) : upNormSq v = wNormSq v - 3 / 2 * ‖v 4‖ ^ 2 := by
  have e0 : uIdx 0 = 0 := rfl
  have e1 : uIdx 1 = 1 := rfl
  have e2 : uIdx 2 = 2 := rfl
  have w4 : wt 4 = 3 / 2 := rfl
  have w0 : wt 0 = 1 := rfl
  have w1 : wt 1 = 1 := rfl
  have w2 : wt 2 = 1 := rfl
  have w3 : wt 3 = 1 := rfl
  simp only [upNormSq, wNormSq, Fin.sum_univ_five, Fin.sum_univ_three, e0, e1, e2, w0, w1, w2,
    w3, w4]
  ring

/-- `(g0 * x0 + g1 * x1 + g2 * x2) ^ 2` is bounded above by `(g0 ^ 2 + g1 ^ 2 + g2 ^ 2) * (x0 ^ 2
+ x1 ^ 2 + x2 ^ 2)`. -/
theorem cs3 (g0 g1 g2 x0 x1 x2 : ℝ) :
    (g0 * x0 + g1 * x1 + g2 * x2) ^ 2 ≤
      (g0 ^ 2 + g1 ^ 2 + g2 ^ 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
  have e : (g0 ^ 2 + g1 ^ 2 + g2 ^ 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) =
      (g0 * x0 + g1 * x1 + g2 * x2) ^ 2 + ((g0 * x1 - g1 * x0) ^ 2 + (g0 * x2 - g2 * x0) ^ 2 +
        (g1 * x2 - g2 * x1) ^ 2) := by ring
  rw [e]
  have : 0 ≤ (g0 * x1 - g1 * x0) ^ 2 + (g0 * x2 - g2 * x0) ^ 2 + (g1 * x2 - g2 * x1) ^ 2 := by
    positivity
  linarith

/-- Assume `0 ≤ c`, `0 ≤ X2`, `0 ≤ Y2`, `A ^ 2 ≤ c ^ 2 * X2`, and `B ^ 2 ≤ c ^ 2 * Y2`. Then the
absolute value of `2 * (a * A + b * B)` is bounded above by `c * ((a ^ 2 + b ^ 2) + (X2 + Y2))`.
-/
theorem cross_alg2 {a b A B c X2 Y2 : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X2) (hY : 0 ≤ Y2)
    (hA : A ^ 2 ≤ c ^ 2 * X2) (hB : B ^ 2 ≤ c ^ 2 * Y2) :
    |2 * (a * A + b * B)| ≤ c * ((a ^ 2 + b ^ 2) + (X2 + Y2)) := by
  have hp : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h1 : (a * A + b * B) ^ 2 ≤ (a ^ 2 + b ^ 2) * (A ^ 2 + B ^ 2) := by
    have e : (a ^ 2 + b ^ 2) * (A ^ 2 + B ^ 2) = (a * A + b * B) ^ 2 + (a * B - b * A) ^ 2 := by
      ring
    rw [e]; linarith [sq_nonneg (a * B - b * A)]
  have h2 : A ^ 2 + B ^ 2 ≤ c ^ 2 * (X2 + Y2) := by rw [mul_add]; linarith
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h3 : (2 * (a * A + b * B)) ^ 2 ≤ 4 * ((a ^ 2 + b ^ 2) * (c ^ 2 * (X2 + Y2))) := by
    have := mul_le_mul_of_nonneg_left h2 hp
    rw [mul_pow]; norm_num; linarith
  have h4 : 4 * ((a ^ 2 + b ^ 2) * (X2 + Y2)) ≤ ((a ^ 2 + b ^ 2) + (X2 + Y2)) ^ 2 := by
    have e : ((a ^ 2 + b ^ 2) + (X2 + Y2)) ^ 2 = 4 * ((a ^ 2 + b ^ 2) * (X2 + Y2)) +
        ((a ^ 2 + b ^ 2) - (X2 + Y2)) ^ 2 := by ring
    rw [e]; linarith [sq_nonneg ((a ^ 2 + b ^ 2) - (X2 + Y2))]
  calc (2 * (a * A + b * B)) ^ 2 ≤ 4 * ((a ^ 2 + b ^ 2) * (c ^ 2 * (X2 + Y2))) := h3
    _ = c ^ 2 * (4 * ((a ^ 2 + b ^ 2) * (X2 + Y2))) := by ring
    _ ≤ c ^ 2 * ((a ^ 2 + b ^ 2) + (X2 + Y2)) ^ 2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
    _ = (c * ((a ^ 2 + b ^ 2) + (X2 + Y2))) ^ 2 := by ring

/-- If `0 ≤ c` and `g0 ^ 2 + g1 ^ 2 + g2 ^ 2 ≤ c ^ 2`, then the absolute value of `2 * (g0 * (a *
x0 + b * y0) + g1 * (a * x1 + b * y1) + g2 * (a * x2 + b * y2))` is bounded above by `c * ((a ^ 2
+ b ^ 2) + ((x0 ^ 2 + y0 ^ 2) + (x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2)))`. -/
theorem cross_alg {a b g0 g1 g2 x0 x1 x2 y0 y1 y2 c : ℝ} (hc : 0 ≤ c)
    (hg : g0 ^ 2 + g1 ^ 2 + g2 ^ 2 ≤ c ^ 2) :
    |2 * (g0 * (a * x0 + b * y0) + g1 * (a * x1 + b * y1) + g2 * (a * x2 + b * y2))| ≤
      c * ((a ^ 2 + b ^ 2) + ((x0 ^ 2 + y0 ^ 2) + (x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2))) := by
  have hA := (cs3 g0 g1 g2 x0 x1 x2).trans (mul_le_mul_of_nonneg_right hg
    (by positivity : (0 : ℝ) ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2))
  have hB := (cs3 g0 g1 g2 y0 y1 y2).trans (mul_le_mul_of_nonneg_right hg
    (by positivity : (0 : ℝ) ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2))
  have h := cross_alg2 (a := a) (b := b) hc (by positivity) (by positivity) hA hB
  have e1 : g0 * (a * x0 + b * y0) + g1 * (a * x1 + b * y1) + g2 * (a * x2 + b * y2) =
      a * (g0 * x0 + g1 * x1 + g2 * x2) + b * (g0 * y0 + g1 * y1 + g2 * y2) := by ring
  have e2 : (x0 ^ 2 + y0 ^ 2) + (x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2) =
      (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := by ring
  rw [e1, e2]; exact h

/-- The squared norm of `z` equals `z.re ^ 2 + z.im ^ 2`. -/
theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- `|crossRe g v| ≤ c (|v_U|² + |v_P|²)` when `|g| ≤ c`. -/
theorem abs_crossRe_le {g : Fin 3 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 ≤ c ^ 2) (v : St5) :
    |crossRe g v| ≤ c * upNormSq v := by
  simp only [crossRe, upNormSq, Fin.sum_univ_three, sq_norm_eq]
  exact cross_alg hc hg

/-- The real part of `⟪Sm k v, v⟫_ℂ` equals `2 * ((v 3).re * (v (uIdx k)).re + (v 3).im * (v (uIdx
k)).im)`. -/
theorem re_inner_Sm (k : Fin 3) (v : St5) :
    RCLike.re ⟪Sm k v, v⟫_ℂ = 2 * ((v 3).re * (v (uIdx k)).re + (v 3).im * (v (uIdx k)).im) := by
  simp only [PiLp.inner_apply, Sm_apply, RCLike.inner_apply, Fin.sum_univ_five, map_add]
  fin_cases k <;> simp [uIdx] <;> ring

/-- `Σₖ nₖ Re⟨Sₖ v, v⟩ = crossRe n v`. -/
theorem sum_re_inner_Sm (n : Fin 3 → ℝ) (v : St5) :
    ∑ k, n k * RCLike.re ⟪Sm k v, v⟫_ℂ = crossRe n v := by
  simp only [re_inner_Sm, crossRe, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- `upNormSq v` is nonnegative. -/
theorem upNormSq_nonneg (v : St5) : 0 ≤ upNormSq v := by
  unfold upNormSq; positivity

end LinearStability
end FluidEquations.CompressibleEuler.Implosion
