import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Representation.A2Eval
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Semigroup.FarField

/-!
# Representation of part B's spaces, step 3: derivatives, compatibility, weak injectivity

For `x ∈ X^{2k}_{ℂ,η}` (`XC (w.par η ϖ) (2k)`) with representation `repr x` (`A2Eval`):

* `iteratedFDeriv_repr_apply`: `∂ᵢ(repr x)(X) = evalC i X x` for `|i| + 6 ≤ 2k` (the evaluations
  of the derivatives are the derivatives of the representation;
  `∂ᵢU(X) = D^j U(X)(e_{i 0}, …, e_{i (j-1)})`);
* `evalC_incl`, `repr_incl`: compatibility with part B's inclusions `X^{2k'}_{η,ϖ'} → X^{2k}_{η,ϖ}`;
* `lintegral_densK_le`: Fatou: `∫ (φ₁^{4k}⟨X⟩^η|Δᵏx|² + ϖ⟨X⟩^η|x|²) ≤ ‖x‖²_{X^{2k}}` for the
  pointwise values of `x ∈ X^{2k'}`, `2k + 4 ≤ 2k'` (`Δᵏx(X)` through `evalC`);
* `inclK_eq_zero_of_repr`: **weak injectivity**: if `x ∈ X^{2k'}_{ℂ,η}`, `2k + 6 ≤ 2k'`, and
  `repr x = 0`, then `x = 0` in `X^{2k}_{ℂ,η}`;
* `IsSmoothX`: `x` lies in every `X^{2k'}_{ℂ,η}`; then `repr x` is `C^∞`
  (`IsSmoothX.contDiff_repr`).
-/

open MeasureTheory Real Set Filter Topology
open PDEResLib (bracket bracket_pos continuous_bracket_rpow)
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability

/-- The tuple `(e_{i 0}, …, e_{i (j-1)})` of coordinate vectors of `ℝ³`. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single ((i : Fin _ → Fin 3) l) (1 : ℝ)

variable {P : ImplodingProfile} {χ : R3 → ℝ} {w : Phi1Weight P χ} {η : ℝ}

/-! ### Derivatives of the representation -/

variable {ϖ : ℝ} {hϖ : 0 < ϖ} {k : ℕ}

/-- `dEvalR (w := w) (η := η) (hϖ := hϖ) (k := k) i X (EuclideanSpace.single a 1) x` equals `evalC
w η hϖ k (Fin.cons a i) X x`. -/
theorem evalR_cons_single {j : ℕ} (i : Fin j → Fin 3) (X : R3) (a : Fin 3)
    (x : XC (w.par η ϖ hϖ) (2 * k)) :
    dEvalR (w := w) (η := η) (hϖ := hϖ) (k := k) i X (EuclideanSpace.single a 1) x =
      evalC w η hϖ k (Fin.cons a i) X x := by
  rw [dEvalR_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, evalR_apply]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **The derivatives of the representation** are the evaluations. -/
theorem iteratedFDeriv_repr_apply : ∀ {j : ℕ} (i : Fin j → Fin 3), j + 6 ≤ 2 * k →
    ∀ (x : XC (w.par η ϖ hϖ) (2 * k)) (X : R3),
      iteratedFDeriv ℝ j (repr x) X 𝐞[i] = evalC w η hϖ k i X x := by
  intro j
  induction j with
  | zero =>
    intro i _ x X
    rw [iteratedFDeriv_zero_apply, repr, Subsingleton.elim i Fin.elim0]
  | succ j ih =>
    intro i hj x X
    rw [← Fin.cons_self_tail i]
    rw [HyperbolicEquations.iteratedFDeriv_cons_apply
      ((contDiff_repr (m := j + 1) (by omega) x).differentiable_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self j) X)]
    have hfun : (fun Y => iteratedFDeriv ℝ j (repr x) Y 𝐞[Fin.tail i]) =
        fun Y => evalR (w := w) (η := η) (hϖ := hϖ) (k := k) (Fin.tail i) Y x :=
      funext fun Y => ih _ (by omega) x Y
    rw [hfun]
    unfold HyperbolicEquations.pd
    have hd := (hasFDerivAt_evalR (w := w) (η := η) (hϖ := hϖ) (k := k) (by omega)
      (Fin.tail i) X).clm_apply (hasFDerivAt_const x X)
    rw [hd.fderiv]
    have e := evalR_cons_single (w := w) (η := η) (hϖ := hϖ) (k := k) (Fin.tail i) X (i 0) x
    rw [Fin.cons_self_tail] at e
    simpa using e

/-! ### Compatibility with the inclusions -/

variable (w η) in
/-- Part B's inclusion `X^{2k'}_{η,ϖ'} → X^{2k}_{η,ϖ}` (Lemma 4.5). -/
def inclK {ϖ ϖ' : ℝ} (hϖ : 0 < ϖ) (hϖ' : 0 < ϖ') {k k' : ℕ} (hkk : 2 * k ≤ 2 * k') :
    XC (w.par η ϖ' hϖ') (2 * k') →L[ℂ] XC (w.par η ϖ hϖ) (2 * k) :=
  w.incl P (w.par η ϖ' hϖ') (w.par η ϖ hϖ) rfl rfl hkk le_rfl

/-- If `2 * k ≤ 2 * k'`, then `inclK w η hϖ hϖ' hkk (ofRad V)` equals `ofRad V`. -/
theorem inclK_ofRad {ϖ' : ℝ} {hϖ' : 0 < ϖ'} {k' : ℕ} (hkk : 2 * k ≤ 2 * k') (V : radialTest) :
    inclK w η hϖ hϖ' hkk (ofRad V) = ofRad V := by
  rw [inclK]
  exact Phi1Weight.incl_ofRad' P w (w.par η ϖ' hϖ') (w.par η ϖ hϖ) rfl rfl hkk le_rfl V

/-- If `2 * k ≤ 2 * k'` and `j + 4 ≤ 2 * k`, then `evalC w η hϖ k i X (w.incl P (w.par η ϖ' hϖ')
(w.par η ϖ hϖ) rfl rfl hkk le_rfl x)` equals `evalC w η hϖ' k' i X x`. -/
theorem evalC_incl {ϖ' : ℝ} {hϖ' : 0 < ϖ'} {k' : ℕ} (hkk : 2 * k ≤ 2 * k') {j : ℕ}
    (hj : j + 4 ≤ 2 * k) (i : Fin j → Fin 3) (X : R3) (x : XC (w.par η ϖ' hϖ') (2 * k')) :
    evalC w η hϖ k i X (w.incl P (w.par η ϖ' hϖ') (w.par η ϖ hϖ) rfl rfl hkk le_rfl x) =
      evalC w η hϖ' k' i X x := by
  refine eq_of_ofRad ((evalC w η hϖ k i X).continuous.comp (ContinuousLinearMap.continuous _))
    (evalC w η hϖ' k' i X).continuous (fun W => ?_) x
  have e := Phi1Weight.incl_ofRad' P w (w.par η ϖ' hϖ') (w.par η ϖ hϖ) rfl rfl hkk le_rfl W
  rw [Function.comp_apply, e, evalC_ofRad hj, evalC_ofRad (by omega)]

/-- If `2 ≤ k` and `2 * k ≤ 2 * k'`, then `repr (w := w) (η := η) (hϖ := hϖ) (k := k) (w.incl P
(w.par η ϖ' hϖ') (w.par η ϖ hϖ) rfl rfl hkk le_rfl x)` equals `repr x`. -/
theorem repr_incl {ϖ' : ℝ} {hϖ' : 0 < ϖ'} {k' : ℕ} (hk : 2 ≤ k) (hkk : 2 * k ≤ 2 * k')
    (x : XC (w.par η ϖ' hϖ') (2 * k')) :
    repr (w := w) (η := η) (hϖ := hϖ) (k := k)
      (w.incl P (w.par η ϖ' hϖ') (w.par η ϖ hϖ) rfl rfl hkk le_rfl x) = repr x := by
  funext X
  exact evalC_incl hkk (by omega) _ X x

/-! ### Fatou: the `X^{2k}` density of the pointwise values -/

variable (w η ϖ) in
/-- The `X^{2k}_η` density `φ₁^{4k}⟨X⟩^η|u|² + ϖ⟨X⟩^η|v|²` at `X`, `u = ΔᵏW(X)`, `v = W(X)`. -/
def densK (k : ℕ) (X : R3) (u v : St5) : ℝ :=
  w.field X ^ (2 * (2 * k)) * bracket X ^ η * wNormSq u + ϖ * (bracket X ^ η * wNormSq v)

/-- If `0 < ϖ`, then `densK w η ϖ k X u v` is nonnegative. -/
theorem densK_nonneg (hϖ : 0 < ϖ) (k : ℕ) (X : R3) (u v : St5) :
    0 ≤ densK w η ϖ k X u v := by
  unfold densK
  have := wNormSq_nonneg u
  have := wNormSq_nonneg v
  have := (Real.rpow_pos_of_pos (bracket_pos X) η).le
  have : 0 ≤ w.field X ^ (2 * (2 * k)) := by rw [pow_mul]; positivity
  positivity

/-- `wNormSq` is continuous. -/
theorem continuous_wNormSq_fun : Continuous wNormSq := by
  unfold wNormSq
  refine continuous_finsetSum _ fun c _ => ?_
  have hc : Continuous (fun v : St5 => v c) := PiLp.continuous_apply 2 _ c
  exact continuous_const.mul (hc.norm.pow 2)

/-- `fun q : St5 × St5 => densK w η ϖ k X q.1 q.2` is continuous. -/
theorem continuous_densK (k : ℕ) (X : R3) :
    Continuous fun q : St5 × St5 => densK w η ϖ k X q.1 q.2 := by
  unfold densK
  exact (continuous_const.mul (continuous_wNormSq_fun.comp continuous_fst)).add
    (continuous_const.mul (continuous_const.mul (continuous_wNormSq_fun.comp continuous_snd)))

/-- `ladD W (2 * m) X` equals `wNormSq (lapIter m W X)`. -/
theorem ladD_two_mul (W : R3 → St5) (m : ℕ) (X : R3) :
    ladD W (2 * m) X = wNormSq (lapIter m W X) := by
  simp [ladD]

/-- `‖W‖²_{X^{2k}_η} = ∫ density` for radial test fields, `k ≥ 1`. -/
theorem xNormSq_eq_integral_densK {k : ℕ} (hk : 1 ≤ k) (W : radialTest) :
    xNormSq w.field η ϖ (2 * k) W =
      ∫ X, densK w η ϖ k X (lapIter k (W : R3 → St5) X) ((W : R3 → St5) X) := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  have hW := W.2.1
  have hWc := W.2.2.1
  have e : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by ring
  rw [e, xNormSq_succ_eq, ladN]
  have i1 : Integrable fun X => w.field X ^ (2 * ((2 * k0 + 1) + 1)) * bracket X ^ η *
      ladD (W : R3 → St5) ((2 * k0 + 1) + 1) X :=
    integrable_mul_hd hW hWc ((2 * k0 + 1) + 1)
      (g := fun X => w.field X ^ (2 * ((2 * k0 + 1) + 1)) * bracket X ^ η)
      ((w.contDiff_field'.continuous.pow _).mul (continuous_bracket_rpow η))
  have i2 : Integrable fun X => bracket X ^ (2 * ((0 : ℕ) : ℝ) + η) * ladD (W : R3 → St5) 0 X :=
    integrable_mul_hd hW hWc 0 (continuous_bracket_rpow (2 * ((0 : ℕ) : ℝ) + η))
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [densK]
  rw [← e, ladD_two_mul, hd_zero]
  simp

/-- **Fatou** for the pointwise values: for `x ∈ X^{2k'}_{ℂ,η}` (`ϖ'`) with `2k + 4 ≤ 2k'`, the
`X^{2k}_η` (`ϖ`) density of `(Δᵏx(X), x(X))` integrates to at most `‖x‖²_{X^{2k}}`. Here `Δᵏx(X)`
is `Σᵢ evalC (dᵢ) X x` for any representation `Δᵏ = Σᵢ ∂_{dᵢ}`. -/
theorem lintegral_densK_le {ϖ' : ℝ} {hϖ' : 0 < ϖ'} {k' : ℕ} (hk : 1 ≤ k)
    (hkk : 2 * k + 4 ≤ 2 * k') {ι : Type} [Fintype ι] (d : ι → Fin (2 * k) → Fin 3)
    (hd : ∀ V : R3 → St5, ContDiff ℝ ∞ V → ∀ X,
      lapIter k V X = ∑ i, iteratedFDeriv ℝ (2 * k) V X 𝐞[d i])
    (x : XC (w.par η ϖ' hϖ') (2 * k')) :
    ∫⁻ X, ENNReal.ofReal (densK w η ϖ k X (∑ i, evalC w η hϖ' k' (d i) X x)
        (repr (w := w) (η := η) (hϖ := hϖ') (k := k') x X)) ≤
      ENNReal.ofReal (‖inclK w η hϖ hϖ' (by omega : 2 * k ≤ 2 * k') x‖ ^ 2) := by
  have hkk' : 2 * k ≤ 2 * k' := by omega
  have hι : ∀ V : radialTest, inclK w η hϖ hϖ' hkk' (ofRad V) = ofRad V := inclK_ofRad hkk'
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1
    ((denseRange_ofRad (w.par η ϖ' hϖ') (2 * k')) x)
  choose W hW using hu
  have hk2 : 2 ≤ k' := by omega
  -- pointwise convergence
  have hpt : ∀ X, Tendsto (fun m => ENNReal.ofReal (densK w η ϖ k X
      (lapIter k (W m : R3 → St5) X) ((W m : R3 → St5) X))) atTop
      (𝓝 (ENNReal.ofReal (densK w η ϖ k X (∑ i, evalC w η hϖ' k' (d i) X x)
        (repr (w := w) (η := η) (hϖ := hϖ') (k := k') x X)))) := by
    intro X
    have h1 : ∀ m, lapIter k (W m : R3 → St5) X = ∑ i, evalC w η hϖ' k' (d i) X (u m) := by
      intro m
      rw [hd _ (W m).2.1, ← hW m]
      exact Finset.sum_congr rfl fun i _ => (evalC_ofRad (by omega) _ X _).symm
    have h2 : ∀ m, (W m : R3 → St5) X = repr (w := w) (η := η) (hϖ := hϖ') (k := k') (u m) X := by
      intro m
      rw [← hW m, repr_ofRad hk2]
    have hc : Tendsto (fun m => ((∑ i, evalC w η hϖ' k' (d i) X (u m) : St5),
        repr (w := w) (η := η) (hϖ := hϖ') (k := k') (u m) X)) atTop
        (𝓝 ((∑ i, evalC w η hϖ' k' (d i) X x : St5),
          repr (w := w) (η := η) (hϖ := hϖ') (k := k') x X)) := by
      refine Tendsto.prodMk_nhds ?_ ?_
      · exact tendsto_finsetSum _ fun i _ =>
          ((evalC w η hϖ' k' (d i) X).continuous.tendsto x).comp hlim
      · exact ((evalC w η hϖ' k' (Fin.elim0 : Fin 0 → Fin 3) X).continuous.tendsto x).comp hlim
    have hd' := ENNReal.tendsto_ofReal (((continuous_densK (w := w) (η := η) (ϖ := ϖ) k
      X).tendsto _).comp hc)
    simp_rw [h1, h2]
    exact hd'
  -- the integrals
  have hint : ∀ m, ∫⁻ X, ENNReal.ofReal (densK w η ϖ k X (lapIter k (W m : R3 → St5) X)
      ((W m : R3 → St5) X)) = ENNReal.ofReal (‖(inclK w η hϖ hϖ' hkk') (u m)‖ ^ 2) := by
    intro m
    have hcW := (W m).2.1
    have hi : Integrable fun X => densK w η ϖ k X (lapIter k (W m : R3 → St5) X)
        ((W m : R3 → St5) X) := by
      have hc : Continuous fun X => densK w η ϖ k X (lapIter k (W m : R3 → St5) X)
          ((W m : R3 → St5) X) := by
        unfold densK
        exact (((w.contDiff_field'.continuous.pow _).mul (continuous_bracket_rpow η)).mul
          (continuous_wNormSq' (contDiff_lapIter k hcW).continuous)).add
          (continuous_const.mul ((continuous_bracket_rpow η).mul
            (continuous_wNormSq' hcW.continuous)))
      refine hc.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro ((W m).2.2.1.isCompact.union
        (hasCompactSupport_lapIter k (W m).2.2.1).isCompact) fun X hX => ?_
      have h0 : (W m : R3 → St5) X = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hX (Or.inl h)
      have h1 : lapIter k (W m : R3 → St5) X = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hX (Or.inr h)
      simp [densK, h0, h1, wNormSq]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun X => densK_nonneg hϖ _ X _ _),
      ← xNormSq_eq_integral_densK hk, ← hW m, hι, norm_ofRad_sq]
    rfl
  have hmeas : ∀ m, Measurable fun X => ENNReal.ofReal (densK w η ϖ k X
      (lapIter k (W m : R3 → St5) X) ((W m : R3 → St5) X)) := by
    intro m
    have hcW := (W m).2.1
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold densK
    exact (((w.contDiff_field'.continuous.pow _).mul (continuous_bracket_rpow η)).mul
      (continuous_wNormSq' (contDiff_lapIter k hcW).continuous)).add
      (continuous_const.mul ((continuous_bracket_rpow η).mul (continuous_wNormSq' hcW.continuous)))
  have hF := lintegral_liminf_le (μ := volume) (u := atTop) hmeas
  have hlhs : ∫⁻ X, liminf (fun m => ENNReal.ofReal (densK w η ϖ k X
      (lapIter k (W m : R3 → St5) X) ((W m : R3 → St5) X))) atTop =
      ∫⁻ X, ENNReal.ofReal (densK w η ϖ k X (∑ i, evalC w η hϖ' k' (d i) X x)
        (repr (w := w) (η := η) (hϖ := hϖ') (k := k') x X)) :=
    lintegral_congr fun X => (hpt X).liminf_eq
  have hrhs : Tendsto (fun m => ENNReal.ofReal (‖(inclK w η hϖ hϖ' hkk') (u m)‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (‖(inclK w η hϖ hϖ' hkk') x‖ ^ 2))) :=
    ENNReal.tendsto_ofReal ((((continuous_norm.comp (inclK w η hϖ hϖ' hkk').continuous).tendsto
      x).comp hlim).pow 2)
  rw [← hlhs]
  refine hF.trans (le_of_eq ?_)
  simp_rw [hint]
  exact hrhs.liminf_eq

/-! ### Smooth elements -/

/-- If `2 ≤ k` and `2 * k ≤ 2 * k'`, then `repr (w := w) (η := η) (hϖ := hϖ) (k := k) (inclK w η
hϖ hϖ' hkk x)` equals `repr x`. -/
theorem repr_inclK {ϖ' : ℝ} {hϖ' : 0 < ϖ'} {k' : ℕ} (hk : 2 ≤ k) (hkk : 2 * k ≤ 2 * k')
    (x : XC (w.par η ϖ' hϖ') (2 * k')) :
    repr (w := w) (η := η) (hϖ := hϖ) (k := k) (inclK w η hϖ hϖ' hkk x) = repr x :=
  repr_incl hk hkk x

variable (w η hϖ k) in
/-- `x ∈ X^{2k}_{ℂ,η}` lies in every `X^{2k'}_{ℂ,η}`, `k' ≥ k` (same `ϖ`). -/
def IsSmoothX (x : XC (w.par η ϖ hϖ) (2 * k)) : Prop :=
  ∀ k' : ℕ, ∀ h : 2 * k ≤ 2 * k', ∃ y : XC (w.par η ϖ hϖ) (2 * k'), inclK w η hϖ hϖ h y = x

/-- **The representation of a smooth element is `C^∞`.** -/
theorem IsSmoothX.contDiff_repr (hk : 2 ≤ k) {x : XC (w.par η ϖ hϖ) (2 * k)}
    (hx : IsSmoothX w η hϖ k x) : ContDiff ℝ ∞ (repr x) := by
  refine contDiff_infty.2 fun m => ?_
  obtain ⟨y, hy⟩ := hx (k + m + 3) (by omega)
  rw [← hy, repr_inclK hk]
  exact KineticTheory.Landau.Implosion.A2.contDiff_repr (by omega) y

end KineticTheory.Landau.Implosion.A2
