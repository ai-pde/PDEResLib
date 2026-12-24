import PDEResLib.KineticTheory.Implosion.Bootstrap.Setup.SystemAux
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import PDEResLib.KineticTheory.Implosion.CrossTerms.Split

/-!
# The regularity of `L_{E,s}` (auxiliary for `Bootstrap/Prop95/Prop95Aux.lean`)

BCGJVY (arXiv 2602.05981) §3, (3.9c)–(3.11): `L_{E,s}` is characterized in the interface only by
the moment identity `MacroStability.macro_identity`. Here its regularity on macro-regular fields
is derived from that identity (no new interface fields).

* `moment_deriv_le_lr`: velocity moments `X ↦ ∫ G(X, V) dV` of smooth `G` with
  `|∂^α_X G| ≲ ⟨X⟩^{p−|α|} e^{−a|V − U(X)|²}` (`U` bounded) are smooth with
  `|∇ⁿ ∫ G| ≲ ⟨X⟩^{p−n}`;
* `mul_regular_lr`: products `g c` of such coefficients (order `p`) with scalar functions `c`
  having the weighted bounds of `IsMacroRegular` at `η + 2p` have them at `η`.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos bracket_rpow_le_ball contDiff_bracket_rpow continuous_bracket
  norm_le_bracket one_le_bracket)

/-! ### Velocity moments of Gaussian symbols -/

/-- The Gaussian `e^{−a|V − U|²}` is integrable, with integral `(π/a)^{3/2}`. -/
theorem integrable_gauss_lr {a : ℝ} (ha : 0 < a) (U : Vel 3) :
    Integrable (fun V : Vel 3 => Real.exp (-(a * ‖V - U‖ ^ 2))) ∧
      ∫ V : Vel 3, Real.exp (-(a * ‖V - U‖ ^ 2)) = (π / a) ^ (3 / 2 : ℝ) := by
  have hI := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel 3) ha
  have hfin : Module.finrank ℝ (Vel 3) = 3 := finrank_euclideanSpace_fin
  rw [hfin] at hI
  have hpos : 0 < (π / a) ^ ((3 : ℕ) / 2 : ℝ) := Real.rpow_pos_of_pos (div_pos pi_pos ha) _
  have hint0 : Integrable (fun V : Vel 3 => Real.exp (-a * ‖V‖ ^ 2)) := by
    by_contra h
    rw [integral_undef h] at hI
    linarith
  have e : (fun V : Vel 3 => Real.exp (-(a * ‖V - U‖ ^ 2))) =
      fun V => (fun V : Vel 3 => Real.exp (-a * ‖V‖ ^ 2)) (V - U) := by
    funext V; simp only [neg_mul]
  refine ⟨?_, ?_⟩
  · rw [e]; exact hint0.comp_sub_right U
  · rw [e, integral_sub_right_eq_self (fun V : Vel 3 => Real.exp (-a * ‖V‖ ^ 2)) U, hI]
    norm_num

/-- `e^{−a|V − U|²} ≤ e^{a K²} e^{−(a/2)|V|²}` for `|U| ≤ K`. -/
theorem gauss_shift_le_lr {a K : ℝ} (ha : 0 < a) {U : Vel 3} (hU : ‖U‖ ≤ K) (V : Vel 3) :
    Real.exp (-(a * ‖V - U‖ ^ 2)) ≤ Real.exp (a * K ^ 2) * Real.exp (-(a / 2 * ‖V‖ ^ 2)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ‖V‖ ≤ ‖V - U‖ + ‖U‖ := by
    calc ‖V‖ = ‖(V - U) + U‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖V‖ ^ 2 ≤ 2 * ‖V - U‖ ^ 2 + 2 * K ^ 2 := by
    have h0 := norm_nonneg U
    have h0' := norm_nonneg (V - U)
    have hK2 : ‖U‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ h0 hU 2
    have h3 := pow_le_pow_left₀ (norm_nonneg V) h1 2
    nlinarith [sq_nonneg (‖V - U‖ - ‖U‖)]
  nlinarith

/-- **Velocity moments of Gaussian symbols.** If `G` is smooth and
`|∂^α_X G(X, V)| ≤ K_α ⟨X⟩^{p−|α|} e^{−a_α|V − U(X)|²}` with `|U| ≤ K_U`, then
`X ↦ ∫ G(X, V) dV` is smooth and `‖∇ⁿ ∫ G(X, ·)‖ ≲ ⟨X⟩^{p−n}`. -/
theorem moment_deriv_le_lr {G : PhaseFn} (hG : PhaseCalc.Sm G) {U : Vel 3 → Vel 3} {KU : ℝ}
    (hU : ∀ X, ‖U X‖ ≤ KU) {p : ℝ}
    (hb : ∀ α : MI, ∃ K a : ℝ, 0 < a ∧ ∀ X V,
      |pdXV α 0 G X V| ≤ K * bracket X ^ (p - α.abs) * Real.exp (-(a * ‖V - U X‖ ^ 2))) :
    ContDiff ℝ ∞ (fun X => ∫ V, G X V) ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ X,
      ‖iteratedFDeriv ℝ n (fun X => ∫ V, G X V) X‖ ≤ C * bracket X ^ (p - n) := by
  choose K a ha hK using hb
  set E : ℕ → Vel 3 → Vel 3 → ℝ := fun n X V => ∑ r : Fin n → Fin 3,
    |K (PhaseCalc.cnt (List.ofFn r))| *
      Real.exp (-(a (PhaseCalc.cnt (List.ofFn r)) * ‖V - U X‖ ^ 2)) with hE
  -- the slice bound
  have hsl : ∀ (n : ℕ) X V, ‖iteratedFDeriv ℝ n (fun Y => G Y V) X‖ ≤
      bracket X ^ (p - n) * E n X V := by
    intro n X V
    refine (PhaseSpace.norm_iteratedFDeriv_slice_le_sum hG n X V).trans ?_
    rw [hE, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hr := hK (PhaseCalc.cnt (List.ofFn r)) X V
    rw [← PhaseCalc.pdXV_gen]
    have habs : (PhaseCalc.cnt (List.ofFn r)).abs = n := by
      rw [PhaseCalc.miabs_cnt, List.length_ofFn]
    rw [habs] at hr
    refine hr.trans ?_
    have h0 : 0 ≤ bracket X ^ (p - n) * Real.exp (-(a (PhaseCalc.cnt (List.ofFn r)) *
        ‖V - U X‖ ^ 2)) := by
      have := bracket_pos X; positivity
    calc K (PhaseCalc.cnt (List.ofFn r)) * bracket X ^ (p - n) *
          Real.exp (-(a (PhaseCalc.cnt (List.ofFn r)) * ‖V - U X‖ ^ 2))
        = K (PhaseCalc.cnt (List.ofFn r)) * (bracket X ^ (p - n) *
            Real.exp (-(a (PhaseCalc.cnt (List.ofFn r)) * ‖V - U X‖ ^ 2))) := by ring
      _ ≤ |K (PhaseCalc.cnt (List.ofFn r))| * (bracket X ^ (p - n) *
            Real.exp (-(a (PhaseCalc.cnt (List.ofFn r)) * ‖V - U X‖ ^ 2))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ = _ := by ring
  have hφm : AEStronglyMeasurable (fun _ : Vel 3 => (1 : ℝ)) volume :=
    aestronglyMeasurable_const
  have hφ : ∀ _V : Vel 3, |(1 : ℝ)| ≤ (1 : ℝ) * 1 := fun _ => by norm_num
  have hmom : PhaseSpace.moment volume G (fun _ => (1 : ℝ)) = fun X => ∫ V, G X V := by
    funext X
    simp [PhaseSpace.moment]
  -- local domination
  have hLD : PhaseSpace.LocDom volume (fun _ => (1 : ℝ)) G := by
    refine ⟨fun V => PhaseSpace.contDiff_slice hG V, fun n p =>
      (PhaseSpace.continuous_iteratedFDeriv_slice (G := PhaseCalc.jt G) hG n p)
        |>.aestronglyMeasurable,
      fun n X₀ => ?_⟩
    set M := (bracket X₀ + 1) ^ |p - n|
    have hM0 : 0 ≤ M := by have := one_le_bracket X₀; positivity
    set b : Vel 3 → ℝ := fun V => M * ∑ r : Fin n → Fin 3, |K (PhaseCalc.cnt (List.ofFn r))| *
      (Real.exp (a (PhaseCalc.cnt (List.ofFn r)) * KU ^ 2) *
        Real.exp (-(a (PhaseCalc.cnt (List.ofFn r)) / 2 * ‖V‖ ^ 2))) with hbdef
    refine ⟨1, one_pos, b, ?_, fun X hX V => ?_⟩
    · have hi : Integrable (fun V : Vel 3 => ∑ r : Fin n → Fin 3,
          |K (PhaseCalc.cnt (List.ofFn r))| *
          (Real.exp (a (PhaseCalc.cnt (List.ofFn r)) * KU ^ 2) *
            Real.exp (-(a (PhaseCalc.cnt (List.ofFn r)) / 2 * ‖V‖ ^ 2)))) := by
        refine integrable_finsetSum _ fun r _ => ?_
        have hg := (integrable_gauss_lr (half_pos (ha (PhaseCalc.cnt (List.ofFn r)))) 0).1
        simp only [sub_zero] at hg
        exact (hg.const_mul _).const_mul _
      exact (hi.const_mul M).congr (Eventually.of_forall fun V => by simp only [hbdef, one_mul])
    · refine (hsl n X V).trans ?_
      have hMX : bracket X ^ (p - n) ≤ M := bracket_rpow_le_ball _ hX
      have hE0 : 0 ≤ E n X V := Finset.sum_nonneg fun _ _ => by positivity
      refine (mul_le_mul_of_nonneg_right hMX hE0).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r _ => ?_) hM0)
      exact mul_le_mul_of_nonneg_left (gauss_shift_le_lr (ha _) (hU X) V) (abs_nonneg _)
  rw [← hmom]
  refine ⟨hLD.contDiff_moment hφm hφ, fun n => ?_⟩
  set S := ∑ r : Fin n → Fin 3, |K (PhaseCalc.cnt (List.ofFn r))| *
    (π / a (PhaseCalc.cnt (List.ofFn r))) ^ (3 / 2 : ℝ)
  refine ⟨S, fun X => ?_⟩
  rw [hLD.iteratedFDeriv_moment hφm hφ n, PhaseSpace.LocDom.momD]
  have hgi : ∀ r : Fin n → Fin 3, Integrable (fun V =>
      |K (PhaseCalc.cnt (List.ofFn r))| *
        Real.exp (-(a (PhaseCalc.cnt (List.ofFn r)) * ‖V - U X‖ ^ 2))) := fun r =>
    (integrable_gauss_lr (ha _) (U X)).1.const_mul _
  have hEi : Integrable (fun V => bracket X ^ (p - n) * E n X V) :=
    (integrable_finsetSum _ fun r _ => hgi r).const_mul _
  calc ‖∫ V, (fun _ : Vel 3 => (1 : ℝ)) V • iteratedFDeriv ℝ n (fun q => G q V) X‖
      ≤ ∫ V, ‖(fun _ : Vel 3 => (1 : ℝ)) V • iteratedFDeriv ℝ n (fun q => G q V) X‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ V, bracket X ^ (p - n) * E n X V := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun V => norm_nonneg _) hEi
          (Eventually.of_forall fun V => ?_)
        simp only [one_smul]
        exact hsl n X V
    _ = S * bracket X ^ (p - n) := by
        rw [integral_const_mul, hE, integral_finsetSum _ fun r _ => hgi r, mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_const_mul, (integrable_gauss_lr (ha _) (U X)).2]

/-! ### Products with weighted coefficients -/

/-- `(Σ_{i ≤ n} aᵢ)² ≤ (n + 1) Σ_{i ≤ n} aᵢ²`. -/
theorem sq_sum_range_le_lr (n : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n + 1), a i) ^ 2 ≤ (n + 1) * ∑ i ∈ Finset.range (n + 1), a i ^ 2 := by
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1)) (f := a)
  simpa using h2

/-- **Products with coefficients of order `p`**: if `|∇ʲg| ≲ ⟨X⟩^{p−j}` and
`⟨X⟩^{(η+2p)/2+j}∇ʲc ∈ L²` for all `j`, then `⟨X⟩^{η/2+n}∇ⁿ(gc) ∈ L²` for all `n`. -/
theorem mul_regular_lr {η p : ℝ} {g c : Vel 3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgb : ∀ n : ℕ, ∃ C : ℝ, ∀ X, ‖iteratedFDeriv ℝ n g X‖ ≤ C * bracket X ^ (p - n))
    (hc : ContDiff ℝ ∞ c)
    (hcb : ∀ n : ℕ, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * p + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n c X‖ ^ 2) < ⊤) (n : ℕ) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n (fun X => g X * c X) X‖ ^ 2) < ⊤ := by
  choose C hC using hgb
  set A : ℕ → ℝ := fun i => (n.choose i : ℝ) * |C i|
  -- pointwise bound
  have hpt : ∀ X : Vel 3, bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n (fun X => g X *
      c X) X‖ ^ 2 ≤
      ∑ i ∈ Finset.range (n + 1), (n + 1) * A i ^ 2 *
        (bracket X ^ (η + 2 * p + 2 * ((n - i : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ (n - i) c X‖ ^ 2) := by
    intro X
    have hJ := bracket_pos X
    have hL := norm_iteratedFDeriv_mul_le hg hc X (n := n) (mod_cast le_top)
    have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g X‖ *
        ‖iteratedFDeriv ℝ (n - i) c X‖ ≤ A i * bracket X ^ (p - i) * ‖iteratedFDeriv ℝ (n -
            i) c X‖ :=
      fun i _ => by
        have h1 : ‖iteratedFDeriv ℝ i g X‖ ≤ |C i| * bracket X ^ (p - i) :=
          (hC i X).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
            (Real.rpow_pos_of_pos hJ _).le)
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n.choose i) : (0 : ℝ) ≤ _)
        have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (iteratedFDeriv ℝ (n - i) c X))
        simp only [A]
        linarith [h3, show (n.choose i : ℝ) * (|C i| * bracket X ^ (p - i)) *
          ‖iteratedFDeriv ℝ (n - i) c X‖ = (n.choose i : ℝ) * |C i| * bracket X ^ (p - i) *
            ‖iteratedFDeriv ℝ (n - i) c X‖ by ring]
    have hsum := hL.trans (Finset.sum_le_sum hterm)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    have hcs := sq_sum_range_le_lr n (fun i =>
      A i * bracket X ^ (p - i) * ‖iteratedFDeriv ℝ (n - i) c X‖)
    have hJn : 0 ≤ bracket X ^ (η + 2 * (n : ℝ)) := (Real.rpow_pos_of_pos hJ _).le
    refine (mul_le_mul_of_nonneg_left (hsq.trans hcs) hJn).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hw : bracket X ^ (η + 2 * (n : ℝ)) * (bracket X ^ (p - i)) ^ 2 =
        bracket X ^ (η + 2 * p + 2 * ((n - i : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (bracket X ^ (p - i)) 2, ← Real.rpow_mul hJ.le, ← Real.rpow_add hJ,
        Nat.cast_sub hin]
      congr 1; push_cast; ring
    rw [← hw]; ring
  -- integrate
  have hmeas : ∀ i, Measurable fun X => ENNReal.ofReal ((n + 1) * A i ^ 2 *
      (bracket X ^ (η + 2 * p + 2 * ((n - i : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ (n - i) c X‖ ^ 2)) :=
    fun i => (continuous_const.mul ((contDiff_bracket_rpow _).continuous.mul
      ((hc.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm.pow 2))).measurable
      |>.ennreal_ofReal
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        ‖iteratedFDeriv ℝ n (fun X => g X * c X) X‖ ^ 2)
      ≤ ∫⁻ X, ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal ((n + 1) * A i ^ 2 *
          (bracket X ^ (η + 2 * p + 2 * ((n - i : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ (n - i) c X‖ ^ 2)) :=
              by
        refine lintegral_mono fun X => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by
          have := bracket_pos X; positivity]
        exact ENNReal.ofReal_le_ofReal (hpt X)
    _ = ∑ i ∈ Finset.range (n + 1), ∫⁻ X, ENNReal.ofReal ((n + 1) * A i ^ 2 *
          (bracket X ^ (η + 2 * p + 2 * ((n - i : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ (n - i) c X‖ ^ 2)) :=
        lintegral_finsetSum _ fun i _ => hmeas i
    _ < ⊤ := by
        refine ENNReal.sum_lt_top.2 fun i _ => ?_
        simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (n + 1) * A i ^ 2 by positivity)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hcb (n - i))

/-! ### The coefficient symbols of `L_{E,s}` -/

namespace LEsAux

open SymCalcT
open PhaseSpace (IsSymbol isSymbol_coordX)

variable (B : Background) (T : ℝ)

/-- `Φᵢ Φ₀ = pᵢ(V̊) M₁` on the window. -/
def Hf (i : Fin 5) : ℝ → PhaseFn := fun τ X V => B.basis i τ X V * B.basis 0 τ X V

/-- `pⱼ(V̊) (∂_τ + V·∇_X + c̄_x X·∇_X + c̄_v V·∇_V)(Φᵢ Φ₀)`, written with coordinate
derivatives (`= [∂_τ + T + d_M − (3/2)c̄_v]Φᵢ · Φⱼ`, `bridge_A_basis`). -/
def Gb (i j : Fin 5) : ℝ → PhaseFn := fun τ X V =>
  refPoly j (vrT B τ X V) * (dtBasis B i τ X V * B.basis 0 τ X V +
    B.basis i τ X V * dtBasis B 0 τ X V +
    ∑ k : Fin 3, (V k + B.cx * X k) * pdX k (Hf B i τ) X V +
    B.cv * ∑ k : Fin 3, V k * pdV k (Hf B i τ) X V)

/-- `(Vₖ + c̄_x Xₖ) Φᵢ Φⱼ`. -/
def Ga (i j : Fin 5) (k : Fin 3) : ℝ → PhaseFn := fun τ X V =>
  (V k + B.cx * X k) * (B.basis i τ X V * B.basis j τ X V)

/-- `gXt B τ X V` is positive. -/
theorem gXt_pos (τ : ℝ) (X V : Vel 3) : 0 < gXt B τ X V := by
  have := bracket_pos X; have := jvT_pos B τ X V; simp only [gXt]; positivity

/-- `gVt B τ X V` is positive. -/
theorem gVt_pos (τ : ℝ) (X V : Vel 3) : 0 < gVt B τ X V := by
  have := B.Cs_pos τ X; have := jvT_pos B τ X V; simp only [gVt]; positivity

/-- `Vₖ` at the Gaussian scales, order `C̄_τ⟨V̊⟩`. -/
theorem gsymT_coordV (k : Fin 3) : TGSym B T (fun τ X V => B.Cs τ X * jvT B τ X V)
    (fun _ _ V => V k) :=
  (symT_coordV B T k).scale_mono le_rfl (fun _ _ X _ => bracket_pos X)
    (fun τ _ X V => mul_pos (B.Cs_pos τ X) (jvT_pos B τ X V))
    (fun τ _ X V => ⟨gXt_nonneg B τ X V, by rw [one_mul]; exact gXt_le B τ X V⟩)
    (fun τ _ X V => ⟨gVt_nonneg B τ X V, by
      simp only [gVt, tVw, one_mul]
      have h1 := one_le_jvT B τ X V
      have hC := B.Cs_pos τ X
      have : (jvT B τ X V)⁻¹ ≤ jvT B τ X V :=
        (inv_le_one_of_one_le₀ h1).trans h1
      exact mul_le_mul_of_nonneg_left this hC.le⟩)

/-- `Xₖ` at the Gaussian scales, order `⟨X⟩`. -/
theorem gsymT_coordX (k : Fin 3) : TGSym B T (fun _ X _ => bracket X) (fun _ X _ => X k) :=
  isSymbol_coordX k (fun τ _ X V => gXt_nonneg B τ X V) zero_le_one
    (fun _ _ X _ => by
      rw [one_mul]
      exact (PiLp.norm_apply_le X k).trans' (le_refl _) |>.trans
        (norm_le_bracket X) |>.trans' (by rw [Real.norm_eq_abs]))
    (fun τ _ X V => by rw [one_mul]; exact gXt_le B τ X V)

/-- `Vₖ + c̄_x Xₖ` at the Gaussian scales, order `K ⟨X⟩⟨V̊⟩`. -/
theorem gsymT_coordVX (k : Fin 3) : TGSym B T (fun τ X V => bracket X * jvT B τ X V)
    (fun _ X V => V k + B.cx * X k) := by
  obtain ⟨KT, hKT, hKs⟩ := Cs_upper_T B T
  refine ((gsymT_coordV B T k).mono (C := KT) hKT.le fun τ hτ X V => ?_).add
    (((gsymT_coordX B T k).const_mul B.cx).mono (C := 1) zero_le_one fun τ _ X V => ?_)
  · have h1 := one_le_bracket X; have h2 := jvT_pos B τ X V
    have h3 := hKs τ hτ X
    calc B.Cs τ X * jvT B τ X V ≤ KT * jvT B τ X V :=
          mul_le_mul_of_nonneg_right h3 h2.le
      _ ≤ KT * (bracket X * jvT B τ X V) := by
          gcongr; exact le_mul_of_one_le_left h2.le h1
  · rw [one_mul]
    exact le_mul_of_one_le_right (bracket_pos X).le (one_le_jvT B τ X V)

/-- `pⱼ(V̊)(∂_τ + T)(ΦᵢΦ₀)` is a symbol of order `⟨V̊⟩⁹ M₁` (times a constant). -/
theorem gsymT_Gb (i j : Fin 5) : TGSym B T (fun τ X V => jvT B τ X V ^ 9 * B.M1 τ X V)
    (Gb B i j) := by
  have hb := fun l : Fin 5 => gsymT_basis B T l
  have hdt := fun l : Fin 5 => gsymT_dtBasis B T l
  have hH : TGSym B T (fun τ X V => jvT B τ X V ^ 4 * B.M1 τ X V) (Hf B i) :=
    ((hb i).mul (hb 0)).congr_order fun τ _ X V => by
      rw [show jvT B τ X V ^ 4 * B.M1 τ X V = jvT B τ X V ^ 2 * √(B.M1 τ X V) *
        (jvT B τ X V ^ 2 * √(B.M1 τ X V)) by
          rw [mul_mul_mul_comm, ← pow_add, Real.mul_self_sqrt (B.M1_pos τ X V).le]]
  have hM : ∀ τ X V, 0 ≤ B.M1 τ X V := fun τ X V => (B.M1_pos τ X V).le
  have hj1 : ∀ τ X V, 1 ≤ jvT B τ X V := one_le_jvT B
  -- the time-derivative terms, order `⟨V̊⟩⁶ M₁ ≤ ⟨V̊⟩⁷ M₁`
  have e6 : ∀ τ X V, jvT B τ X V ^ 4 * √(B.M1 τ X V) * (jvT B τ X V ^ 2 * √(B.M1 τ X V)) =
      jvT B τ X V ^ 6 * B.M1 τ X V := fun τ X V => by
    rw [mul_mul_mul_comm, ← pow_add, Real.mul_self_sqrt (hM τ X V)]
  have e6' : ∀ τ X V, jvT B τ X V ^ 2 * √(B.M1 τ X V) * (jvT B τ X V ^ 4 * √(B.M1 τ X V)) =
      jvT B τ X V ^ 6 * B.M1 τ X V := fun τ X V => by
    rw [mul_mul_mul_comm, ← pow_add, Real.mul_self_sqrt (hM τ X V)]
  have m67 : ∀ τ, AdmT T τ → ∀ X V,
      jvT B τ X V ^ 6 * B.M1 τ X V ≤ 1 * (jvT B τ X V ^ 7 * B.M1 τ X V) := fun τ _ X V => by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hj1 τ X V) (by norm_num)) (hM τ X V)
  have t1 := (((hdt i).mul (hb 0)).congr_order fun τ _ X V => e6 τ X V).mono zero_le_one m67
  have t2 := (((hb i).mul (hdt 0)).congr_order fun τ _ X V => e6' τ X V).mono zero_le_one m67
  -- the `X`-transport terms
  have t3 : TGSym B T (fun τ X V => jvT B τ X V ^ 7 * B.M1 τ X V)
      (fun τ X V => ∑ k : Fin 3, (V k + B.cx * X k) * pdX k (Hf B i τ) X V) := by
    refine IsSymbol.sum _ fun k _ => ?_
    have hp := hH.pdX k fun τ _ X V => gXt_pos B τ X V
    refine ((gsymT_coordVX B T k).mul hp).congr_order fun τ _ X V => ?_
    have := bracket_pos X; have := jvT_pos B τ X V
    simp only [gXt]; field_simp
  -- the `V`-transport terms
  have t4 : TGSym B T (fun τ X V => jvT B τ X V ^ 7 * B.M1 τ X V)
      (fun τ X V => B.cv * ∑ k : Fin 3, V k * pdV k (Hf B i τ) X V) := by
    refine (IsSymbol.sum _ fun k _ => ?_).const_mul B.cv
    have hp := hH.pdV k fun τ _ X V => gVt_pos B τ X V
    refine (((gsymT_coordV B T k).mul hp).congr_order (m' := fun τ X V =>
      jvT B τ X V ^ 6 * B.M1 τ X V) fun τ _ X V => ?_).mono zero_le_one m67
    have := B.Cs_pos τ X; have := jvT_pos B τ X V
    simp only [gVt]; field_simp
  have hsum := ((t1.add t2).add t3).add t4
  refine ((gsymT_refPoly B T j).mul hsum).congr_order fun τ _ X V => by ring

/-- `(Vₖ + c̄_x Xₖ)ΦᵢΦⱼ` is a symbol of order `⟨X⟩⟨V̊⟩⁵ M₁`. -/
theorem gsymT_Ga (i j : Fin 5) (k : Fin 3) :
    TGSym B T (fun τ X V => bracket X * (jvT B τ X V ^ 5 * B.M1 τ X V)) (Ga B i j k) := by
  have hb := fun l : Fin 5 => gsymT_basis B T l
  refine ((gsymT_coordVX B T k).mul ((hb i).mul (hb j))).congr_order fun τ _ X V => ?_
  rw [show jvT B τ X V ^ 2 * √(B.M1 τ X V) * (jvT B τ X V ^ 2 * √(B.M1 τ X V)) =
    jvT B τ X V ^ 4 * B.M1 τ X V by
      rw [mul_mul_mul_comm, ← pow_add, Real.mul_self_sqrt (B.M1_pos τ X V).le]]
  ring

/-- **Bridge to coordinate derivatives** for symbols of order `⟨X⟩^q ⟨V̊⟩^N M₁` on the window:
`|∂^α_X f| ≤ K ⟨X⟩^{q−|α|} e^{−a|V − Ū|²}`. -/
theorem pdX_gauss_le {f : ℝ → PhaseFn} (q N : ℕ)
    (hf : TGSym B T (fun τ X V => bracket X ^ q * (jvT B τ X V ^ N * B.M1 τ X V)) f) (α : MI) :
    ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∀ τ, AdmT T τ → ∀ X V,
      |pdXV α 0 (f τ) X V| ≤ K * bracket X ^ ((q : ℝ) - α.abs) *
        Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
  obtain ⟨C, hC0, h⟩ := hf.pdXV_le α 0
  obtain ⟨K0, a0, hK00, ha0, hK0⟩ := jvT_pow_sqrtM1_le B T 0
  set na := α.abs
  obtain ⟨K, a, hK0', ha, hK⟩ := jvT_pow_sqrtM1_le B T (N + 2 * na)
  refine ⟨C * K0 * K, a, by positivity, ha, fun τ hτ X V => ?_⟩
  have h1 := h τ hτ X V
  rw [← PhaseCalc.pdXV_gen, ← PhaseCalc.abs_gen, ← PhaseCalc.abs_gen] at h1
  have hJ := bracket_pos X
  have hv := jvT_pos B τ X V
  have hb0 : (0 : MI).abs = 0 := by simp [MI.abs]
  rw [hb0, pow_zero, mul_one] at h1
  have hG : gXt B τ X V ^ na = bracket X ^ na * (jvT B τ X V ^ (2 * na))⁻¹ := by
    simp only [gXt, mul_pow, inv_pow, ← pow_mul]
  have hGpos : 0 < bracket X ^ na * (jvT B τ X V ^ (2 * na))⁻¹ := by positivity
  rw [hG, abs_mul, abs_of_pos hGpos] at h1
  have hsq : √(B.M1 τ X V) ≤ K0 := by
    have := hK0 τ hτ X V
    rw [pow_zero, one_mul] at this
    exact this.trans (mul_le_of_le_one_right hK00 (Real.exp_le_one_iff.2 (by
      have := sq_nonneg ‖V - B.Ubar X‖; nlinarith)))
  have hM : B.M1 τ X V ≤ K0 * √(B.M1 τ X V) :=
    calc B.M1 τ X V = √(B.M1 τ X V) * √(B.M1 τ X V) :=
          (Real.mul_self_sqrt (B.M1_pos τ X V).le).symm
      _ ≤ K0 * √(B.M1 τ X V) := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
  have hq : bracket X ^ q * (bracket X ^ na)⁻¹ = bracket X ^ ((q : ℝ) - na) := by
    rw [Real.rpow_sub hJ, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]
  have hE := hK τ hτ X V
  have h2 : |pdXV α 0 (f τ) X V| ≤ C * (bracket X ^ q * (jvT B τ X V ^ N * B.M1 τ X V)) /
      (bracket X ^ na * (jvT B τ X V ^ (2 * na))⁻¹) := by
    rw [le_div_iff₀ hGpos, mul_comm]; exact h1
  have e : C * (bracket X ^ q * (jvT B τ X V ^ N * B.M1 τ X V)) /
      (bracket X ^ na * (jvT B τ X V ^ (2 * na))⁻¹) =
      C * (bracket X ^ q * (bracket X ^ na)⁻¹) * (jvT B τ X V ^ (N + 2 * na) * B.M1 τ X V) := by
    rw [pow_add]; field_simp
  have hM' : jvT B τ X V ^ (N + 2 * na) * B.M1 τ X V ≤
      K0 * (K * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2))) := by
    calc jvT B τ X V ^ (N + 2 * na) * B.M1 τ X V
        ≤ jvT B τ X V ^ (N + 2 * na) * (K0 * √(B.M1 τ X V)) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = K0 * (jvT B τ X V ^ (N + 2 * na) * √(B.M1 τ X V)) := by ring
      _ ≤ K0 * (K * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hE hK00
  have hc0 : 0 ≤ C * (bracket X ^ q * (bracket X ^ na)⁻¹) := by positivity
  calc |pdXV α 0 (f τ) X V|
      ≤ C * (bracket X ^ q * (bracket X ^ na)⁻¹) * (jvT B τ X V ^ (N + 2 * na) * B.M1 τ X V) := by
        rw [← e]; exact h2
    _ ≤ C * (bracket X ^ q * (bracket X ^ na)⁻¹) * (K0 * (K * Real.exp (-(a * ‖V -
        B.Ubar X‖ ^ 2)))) :=
        mul_le_mul_of_nonneg_left hM' hc0
    _ = C * K0 * K * bracket X ^ ((q : ℝ) - na) * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
        rw [← hq]; ring

end LEsAux

/-! ### The pointwise identities -/

namespace LEsAux

open SymCalcT

variable (B : Background)

/-- `Φ₀ = M₁^{1/2}`. -/
theorem basis_zero_eq (τ : ℝ) (X V : Vel 3) : B.basis 0 τ X V = √(B.M1 τ X V) := by
  simp [Background.basis, refPoly]

/-- Slices of jointly smooth phase functions. -/
theorem sm_slices {g : PhaseFn} (hg : PhaseCalc.Sm g) (X V : Vel 3) :
    DifferentiableAt ℝ (fun Y => g Y V) X ∧ DifferentiableAt ℝ (g X) V := by
  refine ⟨(PhaseSpace.contDiff_slice hg V).differentiable (by simp) X, ?_⟩
  have h : ContDiff ℝ ∞ (g X) :=
    ContDiff.comp (g := PhaseCalc.jt g) hg (contDiff_const.prodMk contDiff_id)
  exact h.differentiable (by simp) V

/-- `Dg(v) = Σₖ vₖ ∂ₖg`. -/
theorem fderiv_eq_sum (L : Vel 3 →L[ℝ] ℝ) (v : Vel 3) :
    L v = ∑ k : Fin 3, v k * L (EuclideanSpace.single k 1) := by
  conv_lhs => rw [Background.vec_eq_sum v]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- **`(∂_τ + T) M₁^{1/2} = (d_M − (3/2)c̄_v) M₁^{1/2}`** (the definition of `d_M`). -/
theorem ss_sqrtM1 (τ : ℝ) (X V : Vel 3) :
    deriv (fun σ => √(B.M1 σ X V)) τ + fderiv ℝ (fun Y => √(B.M1 τ Y V)) X (V + B.cx • X) +
      fderiv ℝ (fun W => √(B.M1 τ X W)) V (B.cv • V) =
      (B.dM τ X V - 3 / 2 * B.cv) * √(B.M1 τ X V) := by
  set L : ℝ × Vel 3 × Vel 3 → ℝ := fun p => Real.log (B.M1 p.1 p.2.1 p.2.2) with hLdef
  have hL : ContDiff ℝ ∞ L := B.contDiff_M1.log fun p => (B.M1_pos p.1 p.2.1 p.2.2).ne'
  have hsq : ∀ σ Y W, √(B.M1 σ Y W) = Real.exp (1 / 2 * L (σ, Y, W)) := fun σ Y W => by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (B.M1_pos σ Y W)]; simp only [hLdef]; ring_nf
  have hd : Differentiable ℝ L := hL.differentiable (by simp)
  have h1 : HasDerivAt (fun σ => L (σ, X, V)) (deriv (fun σ => Real.log (B.M1 σ X V)) τ) τ :=
    ((hd.comp (differentiable_id.prodMk (differentiable_const _))) τ).hasDerivAt
  have h2 : HasFDerivAt (fun Y => L (τ, Y, V)) (fderiv ℝ (fun Y => Real.log (B.M1 τ Y V)) X) X :=
    ((hd.comp ((differentiable_const _).prodMk (differentiable_id.prodMk
      (differentiable_const _)))) X).hasFDerivAt
  have h3 : HasFDerivAt (fun W => L (τ, X, W)) (fderiv ℝ (fun W => Real.log (B.M1 τ X W)) V) V :=
    ((hd.comp ((differentiable_const _).prodMk ((differentiable_const _).prodMk
      differentiable_id))) V).hasFDerivAt
  have e1 : (fun σ => √(B.M1 σ X V)) = fun σ => Real.exp (1 / 2 * L (σ, X, V)) :=
    funext fun σ => hsq σ X V
  have e2 : (fun Y => √(B.M1 τ Y V)) = fun Y => Real.exp (1 / 2 * L (τ, Y, V)) :=
    funext fun Y => hsq τ Y V
  have e3 : (fun W => √(B.M1 τ X W)) = fun W => Real.exp (1 / 2 * L (τ, X, W)) :=
    funext fun W => hsq τ X W
  rw [e1, e2, e3, (h1.const_mul (1 / 2)).exp.deriv, ((h2.const_mul (1 / 2)).exp).fderiv,
    ((h3.const_mul (1 / 2)).exp).fderiv, hsq τ X V]
  simp only [smul_apply, smul_eq_mul, Background.dM, Background.transport]
  ring

/-- `(∂_τ + T)Φ₀ = (d_M − (3/2)c̄_v)Φ₀` in coordinates. -/
theorem ss_basis_zero (τ : ℝ) (X V : Vel 3) :
    dtBasis B 0 τ X V + ∑ k : Fin 3, (V k + B.cx * X k) * pdX k (B.basis 0 τ) X V +
      B.cv * ∑ k : Fin 3, V k * pdV k (B.basis 0 τ) X V =
      (B.dM τ X V - 3 / 2 * B.cv) * B.basis 0 τ X V := by
  have h0 := ss_sqrtM1 B τ X V
  have eb : ∀ σ, B.basis 0 σ = fun Y W => √(B.M1 σ Y W) :=
    fun σ => funext fun Y => funext fun W => basis_zero_eq B σ Y W
  have hdt : deriv (fun σ => √(B.M1 σ X V)) τ = dtBasis B 0 τ X V := by
    rw [← (hasDerivAt_basis_T B 0 τ X V).deriv]; simp only [eb]
  rw [hdt, fderiv_eq_sum, fderiv_eq_sum] at h0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h0
  simp only [eb, pdX, pdV, Fin.sum_univ_three]
  linear_combination h0

/-- `[∂_τ + T + d_M − (3/2)c̄_v]Φᵢ` at time `s`. -/
def Ai (s : ℝ) (i : Fin 5) : PhaseFn := fun X V =>
  dtBasis B i s X V + fderiv ℝ (fun Y => B.basis i s Y V) X (V + B.cx • X) +
    fderiv ℝ (B.basis i s X) V (B.cv • V) + (B.dM s X V - 3 / 2 * B.cv) * B.basis i s X V

/-- **`[∂_τ + T + d_M − (3/2)c̄_v]Φᵢ · Φⱼ = pⱼ(V̊)(∂_τ + T)(ΦᵢΦ₀)`** (`Gb`). -/
theorem Ai_mul_basis (s : ℝ) (i j : Fin 5) (X V : Vel 3) :
    Ai B s i X V * B.basis j s X V = Gb B i j s X V := by
  have hS := fun l : Fin 5 => (smT_basis B l).slice s
  obtain ⟨hiX, hiV⟩ := sm_slices (hS i) X V
  obtain ⟨h0X, h0V⟩ := sm_slices (hS 0) X V
  have hpX : ∀ k : Fin 3, pdX k (Hf B i s) X V =
      pdX k (B.basis i s) X V * B.basis 0 s X V + B.basis i s X V * pdX k (B.basis 0 s) X V := by
    intro k
    simp only [pdX, Hf]
    rw [fderiv_fun_mul hiX h0X]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hpV : ∀ k : Fin 3, pdV k (Hf B i s) X V =
      pdV k (B.basis i s) X V * B.basis 0 s X V + B.basis i s X V * pdV k (B.basis 0 s) X V := by
    intro k
    show fderiv ℝ (fun W => B.basis i s X W * B.basis 0 s X W) V _ = _
    rw [fderiv_fun_mul hiV h0V]
    simp only [add_apply, smul_apply, smul_eq_mul, pdV]
    ring
  have hz := ss_basis_zero B s X V
  have hj : B.basis j s X V = refPoly j (vrT B s X V) * B.basis 0 s X V := by
    rw [basis_zero_eq]; rfl
  have hX : fderiv ℝ (fun Y => B.basis i s Y V) X (V + B.cx • X) =
      ∑ k : Fin 3, (V k + B.cx * X k) * pdX k (B.basis i s) X V := by
    rw [fderiv_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pdX, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hV : fderiv ℝ (B.basis i s X) V (B.cv • V) =
      B.cv * ∑ k : Fin 3, V k * pdV k (B.basis i s) X V := by
    rw [fderiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pdV, PiLp.smul_apply, smul_eq_mul]; ring
  simp only [Ai, Gb, hpX, hpV, hX, hV, hj]
  simp only [Fin.sum_univ_three] at hz ⊢
  linear_combination (-(refPoly j (vrT B s X V) * B.basis i s X V)) * hz

end LEsAux

namespace LEsAux

open SymCalcT

variable (B : Background)

/-- `[∂_s + T + d_M − (3/2)c̄_v] F_M(w)` (the collisionless part of the residual of
`τ ↦ F_M(w)`). -/
def tpF (s : ℝ) (w : MacroField) : PhaseFn := fun X V =>
  deriv (fun τ => B.FM τ w X V) s + B.transport (B.FM s w) X V +
    (B.dM s X V - 3 / 2 * B.cv) * B.FM s w X V

/-- **`[∂_s + T + d_M − (3/2)c̄_v] F_M(w) = Σᵢ cᵢ(w) Aᵢ + Σᵢ ∇cᵢ(w)·(V + c̄_x X) Φᵢ`.** -/
theorem tpF_eq (s : ℝ) {w : MacroField} (hw : ContDiff ℝ ∞ w) (X V : Vel 3) :
    tpF B s w X V = ∑ i, Background.FMAux.wc w i X * Ai B s i X V +
      ∑ i, fderiv ℝ (Background.FMAux.wc w i) X (V + B.cx • X) * B.basis i s X V := by
  set c := Background.FMAux.wc w with hcdef
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := fun i => Background.FMAux.contDiff_wc hw i
  have hFM : ∀ τ Y W, B.FM τ w Y W = ∑ i, c i Y * B.basis i τ Y W := fun τ Y W =>
    B.FM_eq_sum τ w Y W
  have hS := fun l : Fin 5 => (smT_basis B l).slice s
  -- time derivative
  have hT : HasDerivAt (fun τ => B.FM τ w X V) (∑ i, c i X * dtBasis B i s X V) s := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_basis_T B i s X V).const_mul (c i X)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun τ => hFM τ X V)
  -- `X`-derivative
  have hX : HasFDerivAt (fun Y => B.FM s w Y V)
      (∑ i, (c i X • fderiv ℝ (fun Y => B.basis i s Y V) X +
        B.basis i s X V • fderiv ℝ (c i) X)) X := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hc i).differentiable (by simp) X).hasFDerivAt.mul
        ((sm_slices (hS i) X V).1.hasFDerivAt)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun Y => hFM s Y V)
  -- `V`-derivative
  have hV : HasFDerivAt (B.FM s w X)
      (∑ i, c i X • fderiv ℝ (B.basis i s X) V) V := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((sm_slices (hS i) X V).2.hasFDerivAt).const_mul (c i X)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun W => hFM s X W)
  simp only [tpF, Background.transport, hT.deriv, hX.fderiv, hV.fderiv, hFM s X V, Ai]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Fin.sum_univ_five]
  ring

end LEsAux

namespace LEsAux

open SymCalcT

variable (B : Background)

/-- The time parameter is admissible on its own time window under the stated sign condition. -/
theorem admT_self {s : ℝ} (hs : 0 ≤ s) : AdmT s s := ⟨by linarith, le_rfl⟩

/-- Gaussian bounds of `Gb`, `Ga` and their coordinate derivatives at time `s ≥ 0`. -/
theorem Gb_bound {s : ℝ} (hs : 0 ≤ s) (i j : Fin 5) (α : MI) : ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧
    ∀ X V, |pdXV α 0 (Gb B i j s) X V| ≤ K * bracket X ^ ((0 : ℕ) - (α.abs : ℝ)) *
      Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
  have h := (gsymT_Gb B s i j).congr_order (m' := fun τ X V =>
    bracket X ^ (0 : ℕ) * (jvT B τ X V ^ 9 * B.M1 τ X V)) fun τ _ X V => by simp
  obtain ⟨K, a, hK, ha, hb⟩ := pdX_gauss_le B s 0 9 h α
  exact ⟨K, a, hK, ha, fun X V => hb s (admT_self hs) X V⟩

/-- If `0 ≤ s`, then there exists `K a : ℝ` such that `K` is nonnegative and `a` is positive and
for every `X V`, the absolute value of `pdXV α 0 (Ga B i j k s) X V` is bounded above by `K *
bracket X ^ ((1 : ℕ) - (α.abs : ℝ)) * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2))`. -/
theorem Ga_bound {s : ℝ} (hs : 0 ≤ s) (i j : Fin 5) (k : Fin 3) (α : MI) :
    ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∀ X V, |pdXV α 0 (Ga B i j k s) X V| ≤
      K * bracket X ^ ((1 : ℕ) - (α.abs : ℝ)) * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
  have h := (gsymT_Ga B s i j k).congr_order (m' := fun τ X V =>
    bracket X ^ (1 : ℕ) * (jvT B τ X V ^ 5 * B.M1 τ X V)) fun τ _ X V => by simp
  obtain ⟨K, a, hK, ha, hb⟩ := pdX_gauss_le B s 1 5 h α
  exact ⟨K, a, hK, ha, fun X V => hb s (admT_self hs) X V⟩

/-- If `0 ≤ s`, then `Gb B i j s` is jointly smooth. -/
theorem sm_Gb {s : ℝ} (hs : 0 ≤ s) (i j : Fin 5) : PhaseCalc.Sm (Gb B i j s) :=
  (gsymT_Gb B s i j).smooth s (admT_self hs)

/-- If `0 ≤ s`, then `Ga B i j k s` is jointly smooth. -/
theorem sm_Ga {s : ℝ} (hs : 0 ≤ s) (i j : Fin 5) (k : Fin 3) : PhaseCalc.Sm (Ga B i j k s) :=
  (gsymT_Ga B s i j k).smooth s (admT_self hs)

/-- A smooth phase function with a Gaussian bound at `X` is integrable in `V`. -/
theorem integrable_of_gauss {G : PhaseFn} (hG : PhaseCalc.Sm G) (X : Vel 3) {K a : ℝ}
    (ha : 0 < a) (hb : ∀ V, |G X V| ≤ K * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2))) :
    Integrable (G X) := by
  have hc : Continuous (G X) :=
    (ContDiff.comp (g := PhaseCalc.jt G) hG (contDiff_const.prodMk contDiff_id)).continuous
  exact ((integrable_gauss_lr ha (B.Ubar X)).1.const_mul K).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hb V)

/-- If `0 ≤ s`, then `Gb B i j s X` is integrable. -/
theorem integrable_Gb {s : ℝ} (hs : 0 ≤ s) (i j : Fin 5) (X : Vel 3) :
    Integrable (Gb B i j s X) := by
  obtain ⟨K, a, -, ha, hb⟩ := Gb_bound B hs i j 0
  exact integrable_of_gauss B (sm_Gb B hs i j) X ha fun V => (hb X V).trans_eq rfl

/-- If `0 ≤ s`, then `Ga B i j k s X` is integrable. -/
theorem integrable_Ga {s : ℝ} (hs : 0 ≤ s) (i j : Fin 5) (k : Fin 3) (X : Vel 3) :
    Integrable (Ga B i j k s X) := by
  obtain ⟨K, a, -, ha, hb⟩ := Ga_bound B hs i j k 0
  exact integrable_of_gauss B (sm_Ga B hs i j k) X ha fun V => (hb X V).trans_eq rfl

/-- **The moments of `[∂_s + T + d_M − (3/2)c̄_v]F_M(w)`**:
`⟨·, Φⱼ⟩_V = Σᵢ cᵢ(w) bᵢⱼ + Σᵢ Σₖ ∂ₖcᵢ(w) aᵢⱼₖ`. -/
theorem pair_tpF {s : ℝ} (hs : 0 ≤ s) {w : MacroField} (hw : ContDiff ℝ ∞ w) (j : Fin 5)
    (X : Vel 3) :
    pairV (tpF B s w X) (B.basis j s X) =
      ∑ i, Background.FMAux.wc w i X * (∫ V, Gb B i j s X V) +
      ∑ i, ∑ k : Fin 3, fderiv ℝ (Background.FMAux.wc w i) X (EuclideanSpace.single k (1 : ℝ)) *
        ∫ V, Ga B i j k s X V := by
  set c := Background.FMAux.wc w
  have hpt : ∀ V, tpF B s w X V * B.basis j s X V =
      ∑ i, c i X * Gb B i j s X V +
      ∑ i, ∑ k : Fin 3, fderiv ℝ (c i) X (EuclideanSpace.single k (1 : ℝ)) *
        Ga B i j k s X V := by
    intro V
    rw [tpF_eq B s hw X V, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · rw [mul_assoc, Ai_mul_basis]
    · rw [mul_assoc, fderiv_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Ga, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have i1 : ∀ i, Integrable (fun V => c i X * Gb B i j s X V) := fun i =>
    (integrable_Gb B hs i j X).const_mul _
  have i2 : ∀ i (k : Fin 3), Integrable (fun V =>
      fderiv ℝ (c i) X (EuclideanSpace.single k (1 : ℝ)) * Ga B i j k s X V) := fun i k =>
    (integrable_Ga B hs i j k X).const_mul _
  unfold pairV
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun i _ => i1 i)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i2 i k),
    integral_finsetSum _ fun i _ => i1 i,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i2 i k]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => integral_const_mul _ _)
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum _ fun k _ => i2 i k]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

end LEsAux

/-- **`L_{E,s}` through the collisionless residual**: by `macro_identity` (`LEs_eq_bs`), the
conservation of the collision terms and `F_E(M₁^{−1/2}E_M) = (C̄_s³E_U, C̄_s³E_P, 0)`,
`L_{E,s} w = −F_E([∂_s + T + d_M − (3/2)c̄_v] F_M(w))` on macro-regular `w`. -/
theorem MacroStability.LEs_eq_tpF_lr {B : Background} {Q : CollisionOperator}
    {Wt : SpatialWeight} {P : Parameters B Q} (H : MacroStability B Q Wt P) {B' : Background}
    (hB : B.Sibling B') {s : ℝ} (hs : 0 < s) {w : MacroField}
    (hw : IsMacroRegular (etaBar B.r) w) (X : Vel 3) :
    H.LEs B' s w X = -Background.feOf (fun j => pairV (LEsAux.tpF B' s w X) (B'.basis j s X)) := by
  rw [H.LEs_eq_bs hB 1 hs hw X]
  have i₁ := B'.integrable_residual_FM_basis_bs Q 1 hw.1 s X
  have iT := B'.integrable_transportPart_FM_basis_aux_bs hw.1 s X
  have ic := B'.integrable_errorTerm_basis_bs s X
  have hM := B'.isSchwartzFn_M s X
  have hu := B'.isSchwartzFn_sqrtM1_mul s X (B'.isSchwartzFn_FM_rm s w X)
  set u := fun W => √(B'.M1 s X W) * B'.FM s w X W
  set r := B'.residual Q 1 (fun τ Y U => B'.FM τ w Y U) s
  set t := (B'.eps Q 1 s)⁻¹
  -- the collision terms vanish against `Φⱼ`
  have hcoll : ∀ j, Integrable (fun V => (B'.linColl Q s (B'.FM s w) X V +
      B'.nonlinColl Q s (B'.FM s w) (B'.FM s w) X V) * B'.basis j s X V) ∧
      ∫ V, (B'.linColl Q s (B'.FM s w) X V +
        B'.nonlinColl Q s (B'.FM s w) (B'.FM s w) X V) * B'.basis j s X V = 0 := by
    intro j
    have hinv := B'.isCollisionInvariant_refPoly_Vring_bs s X j
    have hS1 : IsSchwartzFn (fun V => Q.Q (B'.M s X) u V + Q.Q u (B'.M s X) V) := by
      obtain ⟨φ, hφ⟩ := Q.schwartz hM hu; obtain ⟨ψ, hψ⟩ := Q.schwartz hu hM
      exact ⟨φ + ψ, by funext V; simp [hφ, hψ]⟩
    have hS2 : IsSchwartzFn (fun V => Q.Q u u V + Q.Q u u V) := by
      obtain ⟨φ, hφ⟩ := Q.schwartz hu hu
      exact ⟨φ + φ, by funext V; simp [hφ]⟩
    have e : ∀ V, (B'.linColl Q s (B'.FM s w) X V +
        B'.nonlinColl Q s (B'.FM s w) (B'.FM s w) X V) * B'.basis j s X V =
        (Q.Q (B'.M s X) u V + Q.Q u (B'.M s X) V) * refPoly j (B'.Vring s X V) +
          1 / 2 * ((Q.Q u u V + Q.Q u u V) * refPoly j (B'.Vring s X V)) := by
      intro V
      have hq : √(B'.M1 s X V) ≠ 0 := (Real.sqrt_pos.2 (B'.M1_pos s X V)).ne'
      simp only [Background.linColl, Background.nonlinColl, Background.basis, u]
      field_simp
      ring
    have i1 := integrable_schwartz_mul_inv_lb hS1 hinv
    have i2 := (integrable_schwartz_mul_inv_lb hS2 hinv).const_mul (1 / 2)
    refine ⟨(i1.add i2).congr (Eventually.of_forall fun V => (e V).symm), ?_⟩
    simp_rw [e]
    rw [integral_add i1 i2, integral_const_mul, Q.conservation hM hu _ hinv,
      Q.conservation hu hu _ hinv]
    ring
  have hpair : ∀ j, pairV (r X) (B'.basis j s X) =
      pairV (LEsAux.tpF B' s w X) (B'.basis j s X) +
        pairV (fun V => (√(B'.M1 s X V))⁻¹ * B'.errorM s X V) (B'.basis j s X) -
        0 - t * 0 := by
    intro j
    have e : (fun V => r X V * B'.basis j s X V) = fun V =>
        LEsAux.tpF B' s w X V * B'.basis j s X V +
          (√(B'.M1 s X V))⁻¹ * B'.errorM s X V * B'.basis j s X V -
          t * ((B'.linColl Q s (B'.FM s w) X V +
            B'.nonlinColl Q s (B'.FM s w) (B'.FM s w) X V) * B'.basis j s X V) := by
      funext V
      simp only [r, t, Background.residual, LEsAux.tpF]
      ring
    have i₂ : Integrable (fun V => LEsAux.tpF B' s w X V * B'.basis j s X V) := iT j
    have a12 : Integrable (fun V => LEsAux.tpF B' s w X V * B'.basis j s X V +
        (√(B'.M1 s X V))⁻¹ * B'.errorM s X V * B'.basis j s X V) := i₂.add (ic j)
    unfold pairV
    rw [e, integral_sub a12 ((hcoll j).1.const_mul t), integral_add i₂ (ic j),
      integral_const_mul, (hcoll j).2]
    simp only [mul_zero, sub_zero]
  have hFr : B'.FE s r X = Background.feOf (fun j => pairV (LEsAux.tpF B' s w X)
      (B'.basis j s X)) + B'.FE s (fun Y U => (√(B'.M1 s Y U))⁻¹ * B'.errorM s Y U) X -
      0 - t • (0 : Vel 3 × ℝ × ℝ) := by
    rw [B'.FE_eq_feOf_pair_bs (s := s) (X := X) (g := r) i₁,
      B'.FE_eq_feOf_pair_bs (s := s) (X := X)
        (g := fun Y U => (√(B'.M1 s Y U))⁻¹ * B'.errorM s Y U) ic]
    simp_rw [hpair]
    rw [Background.feOf_lin_bs]
    congr 2
    all_goals (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Background.feOf])
  rw [hFr, B'.FE_errorTerm_bs s X, smul_zero, sub_zero, sub_zero]
  abel

/-! ### Assembling the regularity of `L_{E,s}` -/

namespace LEsAux

/-- Smooth functions with `⟨X⟩^{η/2+n}∇ⁿu ∈ L²` for all `n` (`IsMacroRegular` for general
codomains). -/
def WReg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (η : ℝ) (u : Vel 3 → F) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ n : ℕ, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
    ‖iteratedFDeriv ℝ n u X‖ ^ 2) < ⊤

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ}

/-- Assume `u` satisfies the weighted derivative estimates of `WReg` at exponent `η` and `v`
satisfies the weighted derivative estimates of `WReg` at exponent `η`. Then `u + v` satisfies the
weighted derivative estimates of `WReg` at exponent `η`. -/
theorem WReg.add {u v : Vel 3 → F} (hu : WReg η u) (hv : WReg η v) : WReg η (u + v) := by
  refine ⟨hu.1.add hv.1, fun n => ?_⟩
  have cj : Continuous fun X : Vel 3 => bracket X ^ (η + 2 * (n : ℝ)) :=
    continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne'
  have hm : Measurable fun X : Vel 3 => ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n u X‖ ^ 2) :=
    (cj.mul ((hu.1.continuous_iteratedFDeriv (mod_cast le_top)).norm.pow 2)).measurable
      |>.ennreal_ofReal
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n (u + v) X‖ ^ 2)
      ≤ ∫⁻ X, (2 * ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n u X‖ ^ 2) +
          2 * ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n v X‖ ^ 2)) := by
        refine lintegral_mono fun X => ?_
        have hj := Real.rpow_nonneg (bracket_pos X).le (η + 2 * (n : ℝ))
        rw [iteratedFDeriv_add_apply (hu.1.contDiffAt.of_le (mod_cast le_top))
          (hv.1.contDiffAt.of_le (mod_cast le_top))]
        set a := ‖iteratedFDeriv ℝ n u X‖
        set b := ‖iteratedFDeriv ℝ n v X‖
        have h1 := norm_add_le (iteratedFDeriv ℝ n u X) (iteratedFDeriv ℝ n v X)
        have h2 : ‖iteratedFDeriv ℝ n u X + iteratedFDeriv ℝ n v X‖ ^ 2 ≤
            2 * a ^ 2 + 2 * b ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (a - b)]
        have h3 : bracket X ^ (η + 2 * (n : ℝ)) *
            ‖iteratedFDeriv ℝ n u X + iteratedFDeriv ℝ n v X‖ ^ 2 ≤
            2 * (bracket X ^ (η + 2 * (n : ℝ)) * a ^ 2) +
              2 * (bracket X ^ (η + 2 * (n : ℝ)) * b ^ 2) := by
          have := mul_le_mul_of_nonneg_left h2 hj
          linarith
        refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
        have hA := mul_nonneg hj (sq_nonneg a)
        have hB := mul_nonneg hj (sq_nonneg b)
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num),
          ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num), ENNReal.ofReal_ofNat]
    _ = 2 * (∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n u X‖ ^ 2)) +
          2 * ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
            ‖iteratedFDeriv ℝ n v X‖ ^ 2) := by
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (hu.2 n),
          ENNReal.mul_lt_top (by simp) (hv.2 n)⟩

/-- `(0 : Vel 3 → F)` satisfies the weighted derivative estimates of `WReg` at exponent `η`. -/
theorem WReg.zero : WReg η (0 : Vel 3 → F) :=
  ⟨contDiff_const, fun n => by
    simp only [Pi.zero_def, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    simp⟩

/-- If `∀ i ∈ S, WReg η (u i)`, then `(fun X => ∑ i ∈ S, u i X)` satisfies the weighted derivative
estimates of `WReg` at exponent `η`. -/
theorem WReg.sum {ι : Type*} (S : Finset ι) {u : ι → Vel 3 → F}
    (h : ∀ i ∈ S, WReg η (u i)) : WReg η (fun X => ∑ i ∈ S, u i X) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact WReg.zero
  | insert a S ha ih =>
    have e : (fun X => ∑ i ∈ insert a S, u i X) = u a + fun X => ∑ i ∈ S, u i X := by
      funext X; simp [Finset.sum_insert ha]
    rw [e]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- If `u` satisfies the weighted derivative estimates of `WReg` at exponent `η`, then the map
`fun X => L (u X)` satisfies the weighted derivative estimates of `WReg` at exponent `η`. -/
theorem WReg.clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : Vel 3 → F}
    (hu : WReg η u) (L : F →L[ℝ] G) : WReg η (fun X => L (u X)) := by
  refine ⟨L.contDiff.comp hu.1, fun n => ?_⟩
  have hfin : ∫⁻ X, ENNReal.ofReal (‖L‖ ^ 2) * ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n u X‖ ^ 2) < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.2 n)
  refine lt_of_le_of_lt (lintegral_mono fun X => ?_) hfin
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := L.norm_iteratedFDeriv_comp_left (hu.1.contDiffAt) (n := n)
    (by exact_mod_cast le_top) (x := X)
  have hJ := Real.rpow_nonneg (bracket_pos X).le (η + 2 * (n : ℝ))
  calc bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n (fun X => L (u X)) X‖ ^ 2
      ≤ bracket X ^ (η + 2 * (n : ℝ)) * (‖L‖ * ‖iteratedFDeriv ℝ n u X‖) ^ 2 := by
        gcongr; exact h
    _ = _ := by ring

/-- If `u` satisfies the weighted derivative estimates of `WReg` at exponent `η`, then the map
`fun X => u X • v` satisfies the weighted derivative estimates of `WReg` at exponent `η`. -/
theorem WReg.smul_const {u : Vel 3 → ℝ} (hu : WReg η u) (v : F) :
    WReg η (fun X => u X • v) :=
  hu.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

/-- If `η ≤ η'` and `u` satisfies the weighted derivative estimates of `WReg` at exponent `η'`,
then `u` satisfies the weighted derivative estimates of `WReg` at exponent `η`. -/
theorem WReg.mono {η' : ℝ} (h : η ≤ η') {u : Vel 3 → F} (hu : WReg η' u) : WReg η u := by
  refine ⟨hu.1, fun n => lt_of_le_of_lt (lintegral_mono fun X => ?_) (hu.2 n)⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)

/-- `∂ₖu` gains the weight `⟨X⟩²`. -/
theorem WReg.pdX {u : Vel 3 → ℝ} (hu : WReg η u) (e : Vel 3) (he : ‖e‖ ≤ 1) :
    WReg (η + 2) (fun X => fderiv ℝ u X e) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.1.fderiv_right (by exact_mod_cast le_top)
  have hL : ‖ContinuousLinearMap.apply ℝ ℝ e‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      simp only [ContinuousLinearMap.apply_apply, one_mul]
      exact (f.le_opNorm e).trans (by
        have := norm_nonneg f; nlinarith [norm_nonneg e]))
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp hd, fun n => ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun X => ?_) (hu.2 (n + 1))
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (ContinuousLinearMap.apply ℝ ℝ e).norm_iteratedFDeriv_comp_left (f := fderiv ℝ u)
    hd.contDiffAt (n := n) (by exact_mod_cast le_top) (x := X)
  rw [norm_iteratedFDeriv_fderiv] at h
  have h' : ‖iteratedFDeriv ℝ n (fun X => fderiv ℝ u X e) X‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) u X‖ :=
    h.trans (by have := norm_nonneg (iteratedFDeriv ℝ (n + 1) u X); nlinarith)
  have hw : bracket X ^ (η + 2 + 2 * (n : ℝ)) = bracket X ^ (η + 2 * ((n + 1 : ℕ) : ℝ)) := by
    push_cast; ring_nf
  rw [hw]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h' 2)
    (Real.rpow_nonneg (bracket_pos X).le _)

/-- `feOf` in the coordinates `e ↦ Σⱼ eⱼ vⱼ`. -/
theorem feOf_eq_sum (e : Fin 5 → ℝ) :
    Background.feOf e = ∑ j, e j • Background.feOf (Pi.single j 1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Background.feOf, Fin.sum_univ_five]
    ext k
    fin_cases k <;> simp <;> ring
  · simp only [Background.feOf, Fin.sum_univ_five]
    simp; ring
  · simp only [Background.feOf, Fin.sum_univ_five]
    simp; ring

end LEsAux

open LEsAux in
/-- **`L_{E,s}` maps macro-regular fields to macro-regular fields** (derived from
`macro_identity`; see the module docstring). By `LEs_eq_tpF_lr` and `pair_tpF`,
`L_{E,s}w = −Σⱼ (Σᵢ cᵢ(w) bᵢⱼ + Σᵢₖ ∂ₖcᵢ(w) aᵢⱼₖ) vⱼ` with the velocity moments
`bᵢⱼ = ∫ Gb`, `aᵢⱼₖ = ∫ Ga` of Gaussian symbols of orders `⟨X⟩⁰`, `⟨X⟩¹`
(`moment_deriv_le_lr`), and `mul_regular_lr` gives the weighted bounds. -/
theorem MacroStability.LEs_isMacroRegular_lr {B : Background} {Q : CollisionOperator}
    {Wt : SpatialWeight} {P : Parameters B Q} (H : MacroStability B Q Wt P) {B' : Background}
    (hB : B.Sibling B') {s : ℝ} (hs : 0 < s) {w : MacroField}
    (hw : IsMacroRegular (etaBar B.r) w) : IsMacroRegular (etaBar B.r) (H.LEs B' s w) := by
  set η := etaBar B.r
  have hs0 := hs.le
  obtain ⟨KU, hKU⟩ := B'.Ubar_bounded_rf
  set c := Background.FMAux.wc w
  have hc : ∀ i, WReg η (c i) := fun i => Background.CrossAux.scalarReg_wc hw i
  set b : Fin 5 → Fin 5 → Vel 3 → ℝ := fun i j X => ∫ V, Gb B' i j s X V
  set a : Fin 5 → Fin 5 → Fin 3 → Vel 3 → ℝ := fun i j k X => ∫ V, Ga B' i j k s X V
  have hb : ∀ i j, ContDiff ℝ ∞ (b i j) ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ X,
      ‖iteratedFDeriv ℝ n (b i j) X‖ ≤ C * bracket X ^ (((0 : ℕ) : ℝ) - n) := fun i j =>
    moment_deriv_le_lr (sm_Gb B' hs0 i j) hKU fun α => by
      obtain ⟨K, a, -, ha, h⟩ := Gb_bound B' hs0 i j α
      exact ⟨K, a, ha, h⟩
  have ha : ∀ i j k, ContDiff ℝ ∞ (a i j k) ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ X,
      ‖iteratedFDeriv ℝ n (a i j k) X‖ ≤ C * bracket X ^ (((1 : ℕ) : ℝ) - n) := fun i j k =>
    moment_deriv_le_lr (sm_Ga B' hs0 i j k) hKU fun α => by
      obtain ⟨K, a, -, ha, h⟩ := Ga_bound B' hs0 i j k α
      exact ⟨K, a, ha, h⟩
  -- the scalar coefficients `mⱼ`
  set m : Fin 5 → Vel 3 → ℝ := fun j X => ∑ i, c i X * b i j X +
    ∑ i, ∑ k : Fin 3, fderiv ℝ (c i) X (EuclideanSpace.single k (1 : ℝ)) * a i j k X
  have hm : ∀ j, WReg η (m j) := by
    intro j
    have h1 : ∀ i, WReg η (fun X => c i X * b i j X) := by
      intro i
      have hr := mul_regular_lr (η := η) (p := ((0 : ℕ) : ℝ)) (hb i j).1 (hb i j).2 (hc i).1
        (fun n => by
          have := (hc i).2 n
          simpa only [Nat.cast_zero, mul_zero, add_zero] using this)
      refine ⟨(hc i).1.mul (hb i j).1, fun n => ?_⟩
      simpa only [mul_comm (c _ _)] using hr n
    have h2 : ∀ i (k : Fin 3), WReg η (fun X =>
        fderiv ℝ (c i) X (EuclideanSpace.single k (1 : ℝ)) * a i j k X) := by
      intro i k
      have hd := (hc i).pdX (EuclideanSpace.single k (1 : ℝ)) (by simp)
      have hr := mul_regular_lr (η := η) (p := ((1 : ℕ) : ℝ)) (ha i j k).1 (ha i j k).2 hd.1
        (fun n => by
          have := hd.2 n
          have e : η + 2 * ((1 : ℕ) : ℝ) + 2 * (n : ℝ) = η + 2 + 2 * (n : ℝ) := by
            push_cast; ring
          rw [e]; exact this)
      refine ⟨hd.1.mul (ha i j k).1, fun n => ?_⟩
      simpa only [mul_comm (fderiv ℝ (c _) _ _)] using hr n
    have hs1 := WReg.sum Finset.univ fun i _ => h1 i
    have hs2 := WReg.sum Finset.univ fun i _ =>
      WReg.sum (Finset.univ : Finset (Fin 3)) fun k _ => h2 i k
    exact hs1.add hs2
  -- the field
  have hfield : H.LEs B' s w = fun X => ∑ j, (-m j X) • Background.feOf (Pi.single j 1) := by
    funext X
    rw [H.LEs_eq_tpF_lr hB hs hw X, feOf_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pair_tpF B' hs0 hw.1 j X, neg_smul]
  rw [hfield]
  exact WReg.sum Finset.univ fun j _ => ((hm j).clm (-ContinuousLinearMap.id ℝ ℝ)).smul_const _

end KineticTheory.Implosion
