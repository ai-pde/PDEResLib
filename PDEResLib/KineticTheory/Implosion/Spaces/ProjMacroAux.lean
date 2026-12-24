import PDEResLib.KineticTheory.Implosion.Calculus.SymbolCalculus

/-!
# Commutators with the macroscopic projection: auxiliary material

`Background.FMAux`: the basis `Φᵢ` and its weighted derivatives, the basis through
`V`-derivatives of `M₁^{1/2}` (uniform bounds, (C.20), (C.24)), slices, the Leibniz rule for
functions of `X`, parametric integrals in `V`, integration by parts in `V`; used for (C.12)–(C.15)
in `ProjMacro.lean`.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_le_one_add bracket_pos norm_le_bracket one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open FluidEquations.CompressibleEuler.Implosion (soundField velField)

namespace FMAux

/-! #### Moved here from the Lemma C.13 material (used by (C.12)) -/

/-- `dXL (ofFn r) w X = ∇ⁿw(X)(e_{r 0}, …, e_{r (n−1)})`. -/
theorem dXL_ofFn {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w) {n : ℕ} (r : Fin n → Fin 3) (X : Vel 3) :
    PhaseCalc.dXL (List.ofFn r) w X = iteratedFDeriv ℝ n w X
      (fun j => EuclideanSpace.single (r j) (1 : ℝ)) := by
  induction n generalizing X with
  | zero => simp [PhaseCalc.dXL]
  | succ n ih =>
    have hfun : PhaseCalc.dXL (List.ofFn (Fin.tail r)) w = fun Y => iteratedFDeriv ℝ n w Y
        (fun j => EuclideanSpace.single (Fin.tail r j) (1 : ℝ)) := funext (ih (Fin.tail r))
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ n w) X :=
      (hw.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) X
    rw [List.ofFn_succ]
    show fderiv ℝ (PhaseCalc.dXL (List.ofFn fun i => r i.succ) w) X
      (EuclideanSpace.single (r 0) 1) = _
    have e : (fun i : Fin n => r i.succ) = Fin.tail r := rfl
    rw [e, hfun, fderiv_continuousMultilinear_apply_const_apply hD, iteratedFDeriv_succ_apply_left]
    rfl

/-- `refPoly i` is smooth. -/
theorem contDiff_refPoly (i : Fin 5) : ContDiff ℝ ∞ (refPoly i) := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun v : Vel 3 => v j) := fun j =>
    (EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.mul (hp 0)
  · exact contDiff_const.mul (hp 1)
  · exact contDiff_const.mul (hp 2)
  · exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const _

/-- The basis functions are jointly smooth. -/
theorem sm_basis (B' : Background) (i : Fin 5) (s : ℝ) : PhaseCalc.Sm (B'.basis i s) := by
  obtain ⟨hM, hpos⟩ := SpAux.sm_M1 B' s
  exact ((contDiff_refPoly i).comp (SpAux.contDiff_Vring B' s)).mul
    (hM.sqrt fun p => (hpos p).ne')

/-- `∂^α_X ∂^β_V` of a finite sum. -/
theorem pdXV_finsum {ι : Type*} (S : Finset ι) {f : ι → PhaseFn}
    (hf : ∀ i, PhaseCalc.Sm (f i)) (α β : MI) :
    pdXV α β (fun X V => ∑ i ∈ S, f i X V) = fun X V => ∑ i ∈ S, pdXV α β (f i) X V := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ l, PhaseCalc.ddL l (fun (_ : Vel 3) (_ : Vel 3) => (0 : ℝ)) = fun _ _ => 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons u l ih => rw [PhaseCalc.ddL_cons, ih]; funext X V; simp [PhaseCalc.dd]
    have hz : PhaseCalc.Sm (fun (_ : Vel 3) (_ : Vel 3) => (0 : ℝ)) := contDiff_const
    simp only [Finset.sum_empty]
    rw [PhaseCalc.pdXV_eq hz, h0]
  | insert a S ha ih =>
    have hS : PhaseCalc.Sm (fun X V => ∑ i ∈ S, f i X V) := by
      have : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => ∑ i ∈ S, f i p.1 p.2) :=
        ContDiff.sum fun i _ => hf i
      exact this
    have e : (fun X V => ∑ i ∈ insert a S, f i X V) = f a + fun X V => ∑ i ∈ S, f i X V := by
      funext X V; simp [Finset.sum_insert ha]
    rw [e, PhaseCalc.pdXV_add (hf a) hS, ih]
    funext X V; simp [Finset.sum_insert ha]

/-- `D_{α,β}` of a finite sum. -/
theorem Dab_finsum (B' : Background) (Wt : SpatialWeight) (s : ℝ) {ι : Type*} (S : Finset ι)
    {f : ι → PhaseFn} (hf : ∀ i, PhaseCalc.Sm (f i)) (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (fun X V => ∑ i ∈ S, f i X V) X V = ∑ i ∈ S, B'.Dab Wt s α β (f i) X V := by
  show _ * pdXV α β _ X V = _
  rw [pdXV_finsum S hf, Finset.mul_sum]
  rfl

open PhaseCalc in
/-- **Leibniz for `D_{α,β}(w g)`**, `w = w(X)`: the full `X`-derivative on `w`, plus terms with
fewer `X`-derivatives on `w`, each a product `(φ₁^{|s|} ∂^s w) · D_{t,β} g`. -/
theorem Dab_mulX_eq (B' : Background) (Wt : SpatialWeight) (s : ℝ) {w : Vel 3 → ℝ}
    (hw : ContDiff ℝ ∞ w) {g : PhaseFn} (hg : Sm g) (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (mulX w g) X V =
      (Wt.φ X ^ α.abs * dXL (lX α) w X) * B'.Dab Wt s 0 β g X V +
      ∑ j : Fin (partsNR (lX α)).length,
        (Wt.φ X ^ ((partsNR (lX α))[j.1]).1.length * dXL ((partsNR (lX α))[j.1]).1 w X) *
          B'.Dab Wt s (cnt ((partsNR (lX α))[j.1]).2) β g X V := by
  have hev : ∀ (M : List (List (Fin 3) × List (Fin 3))) (F : List (Fin 3) × List (Fin 3) →
      PhaseFn), (M.map F).sum X V = (M.map fun p => F p X V).sum := by
    intro M F
    induction M with
    | nil => rfl
    | cons p M ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
  show Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs * pdXV α β (mulX w g) X V = _
  rw [pdXV_mulX' hw hg, Pi.add_apply, Pi.add_apply, hev,
    ← Fin.sum_univ_fun_getElem (partsNR (lX α))
      (fun p => mulX (dXL p.1 w) (pdXV (cnt p.2) β g) X V),
    mul_add, Finset.mul_sum]
  congr 1
  · simp only [mulX, Dab, MI.abs, Pi.zero_apply, Finset.sum_const_zero, pow_zero]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨-, h2, -⟩ := partsNR_spec (lX α) _ (List.getElem_mem j.2)
    have hab : α.abs = ((partsNR (lX α))[j.1]).1.length + (cnt ((partsNR (lX α))[j.1]).2).abs := by
      rw [← miabs_cnt, ← miabs_add, h2, cnt_lX]
    simp only [mulX, Dab]
    rw [hab, pow_add]; ring

/-- Integrating a pointwise bound by a finite sum of squares. -/
theorem lint_sum_le {ι : Type*} (S : Finset ι) (c : ι → ℝ) (g : ι → Vel 3 → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hg : ∀ i, Continuous (g i)) (f : Vel 3 → ℝ)
    (hf : ∀ V, f V ≤ ∑ i ∈ S, c i * g i V ^ 2) :
    ∫⁻ V, ENNReal.ofReal (f V) ≤
      ∑ i ∈ S, ENNReal.ofReal (c i) * ∫⁻ V, ENNReal.ofReal (g i V ^ 2) := by
  calc ∫⁻ V, ENNReal.ofReal (f V) ≤ ∫⁻ V, ∑ i ∈ S, ENNReal.ofReal (c i) *
        ENNReal.ofReal (g i V ^ 2) := by
        refine lintegral_mono fun V => ?_
        simp_rw [← ENNReal.ofReal_mul (hc _)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hf V)
    _ = _ := by
        rw [lintegral_finsetSum]
        · exact Finset.sum_congr rfl fun i _ => lintegral_const_mul _
            (ENNReal.measurable_ofReal.comp ((hg i).pow 2).measurable)
        · intro i _
          exact (ENNReal.measurable_ofReal.comp ((hg i).pow 2).measurable).const_mul _

end FMAux

/-- `(X, V) ↦ D_{α,β} f(X, V)` is continuous for jointly smooth `f`. -/
theorem SpAux.continuous_Dab (B' : Background) (Wt : SpatialWeight) (s : ℝ) (α β : MI)
    {f : PhaseFn} (hf : PhaseCalc.Sm f) :
    Continuous (fun q : Vel 3 × Vel 3 => B'.Dab Wt s α β f q.1 q.2) := by
  have hpd : Continuous (PhaseCalc.jt (pdXV α β f)) := by
    rw [PhaseCalc.pdXV_eq hf]
    exact ContDiff.continuous (f := PhaseCalc.jt (PhaseCalc.ddL _ f)) (hf.ddLs _)
  exact (((Wt.contDiff.continuous.comp continuous_fst).pow _).mul
    (((SpAux.contDiff_Cs B' s).continuous.comp continuous_fst).pow _)).mul hpd

namespace FMAux

/-! #### The basis through `V`-derivatives of `M₁^{1/2}` (uniform bounds) -/

/-- `√(B'.M1 s X V)` equals `√((2 * π * B'.thetaS s X) ^ (-(3 : ℝ) / 2)) * Real.exp (-(1 / (4 *
B'.thetaS s X)) * ‖V - B'.Ubar X‖ ^ 2)`. -/
theorem sqrtM1_exp (B' : Background) (s : ℝ) (X V : Vel 3) :
    √(B'.M1 s X V) = √((2 * π * B'.thetaS s X) ^ (-(3 : ℝ) / 2)) *
      Real.exp (-(1 / (4 * B'.thetaS s X)) * ‖V - B'.Ubar X‖ ^ 2) := by
  rw [M1, maxwellian, one_mul, Real.sqrt_mul (by have := B'.thetaS_pos s X; positivity),
    ← Real.exp_half]
  congr 2
  ring

/-- `∂_{Vⱼ} M₁^{1/2} = −(5/6) C̄_s⁻¹ V̊ⱼ M₁^{1/2}`. -/
theorem pdV_sqrtM1 (B' : Background) (s : ℝ) (j : Fin 3) (X V : Vel 3) :
    pdV j (fun X V => √(B'.M1 s X V)) X V =
      -(5 / 6) * (B'.Cs s X)⁻¹ * B'.Vring s X V j * √(B'.M1 s X V) := by
  have hθ := B'.thetaS_pos s X
  have hC := B'.Cs_pos s X
  have e : (fun W => √(B'.M1 s X W)) = fun W => √((2 * π * B'.thetaS s X) ^ (-(3 : ℝ) / 2)) *
      Real.exp (-(1 / (4 * B'.thetaS s X)) * ‖W - B'.Ubar X‖ ^ 2) :=
    funext fun W => sqrtM1_exp B' s X W
  have hd := ((((hasFDerivAt_id V).sub_const (B'.Ubar X)).norm_sq.const_mul
    (-(1 / (4 * B'.thetaS s X)))).exp).const_mul (√((2 * π * B'.thetaS s X) ^ (-(3 : ℝ) / 2)))
  simp only [id] at hd
  show fderiv ℝ (fun W => √(B'.M1 s X W)) V (EuclideanSpace.single j 1) = _
  rw [e, hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, ContinuousLinearMap.id_apply, nsmul_eq_mul, EuclideanSpace.inner_single_right,
    Vring, PiLp.smul_apply, PiLp.sub_apply]
  rw [sqrtM1_exp B' s X V]
  simp only [thetaS, conj_trivial]
  field_simp
  ring

/-- `fun X V => √(B'.M1 s X V)` is jointly smooth. -/
theorem sm_sqrtM1 (B' : Background) (s : ℝ) : PhaseCalc.Sm (fun X V => √(B'.M1 s X V)) := by
  obtain ⟨hM, hpos⟩ := SpAux.sm_M1 B' s
  exact hM.sqrt fun p => (hpos p).ne'

/-- `∂²_{Vⱼ} M₁^{1/2} = −(5/6) C̄_s⁻² (1 − (5/6) V̊ⱼ²) M₁^{1/2}`. -/
theorem pdV_pdV_sqrtM1 (B' : Background) (s : ℝ) (j : Fin 3) (X V : Vel 3) :
    pdV j (pdV j fun X V => √(B'.M1 s X V)) X V =
      -(5 / 6) * (B'.Cs s X)⁻¹ ^ 2 * (1 - 5 / 6 * B'.Vring s X V j ^ 2) * √(B'.M1 s X V) := by
  have e : (pdV j fun X V => √(B'.M1 s X V)) =
      fun X V => -(5 / 6) * (B'.Cs s X)⁻¹ * B'.Vring s X V j * √(B'.M1 s X V) :=
    funext fun X => funext fun V => pdV_sqrtM1 B' s j X V
  rw [e]
  have hSs : ContDiff ℝ ∞ (fun W => √(B'.M1 s X W)) := by
    have h : ContDiff ℝ ∞ ((fun p : Vel 3 × Vel 3 => √(B'.M1 s p.1 p.2)) ∘
        fun W : Vel 3 => (X, W)) := (sm_sqrtM1 B' s).comp (contDiff_const.prodMk contDiff_id)
    exact h
  have hS : HasFDerivAt (fun W => √(B'.M1 s X W)) (fderiv ℝ (fun W => √(B'.M1 s X W)) V) V :=
    (hSs.differentiable (by simp) V).hasFDerivAt
  have hS1 : fderiv ℝ (fun W => √(B'.M1 s X W)) V (EuclideanSpace.single j 1) =
      -(5 / 6) * (B'.Cs s X)⁻¹ * B'.Vring s X V j * √(B'.M1 s X V) := pdV_sqrtM1 B' s j X V
  have hL : HasFDerivAt (fun W : Vel 3 => -(5 / 6) * (B'.Cs s X)⁻¹ * B'.Vring s X W j)
      ((-(5 / 6) * (B'.Cs s X)⁻¹ * (B'.Cs s X)⁻¹) • (EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ))
      V := by
    have h := (((EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ).hasFDerivAt (x := V)).sub_const
      (B'.Ubar X j)).const_mul (-(5 / 6) * (B'.Cs s X)⁻¹ * (B'.Cs s X)⁻¹)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun W => ?_)
    simp only [Vring, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.proj_apply]
    ring
  have hP := hL.fun_mul hS
  show fderiv ℝ (fun W => -(5 / 6) * (B'.Cs s X)⁻¹ * B'.Vring s X W j * √(B'.M1 s X W)) V
    (EuclideanSpace.single j 1) = _
  rw [hP.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hS1,
    PiLp.proj_apply, PiLp.single_apply, if_true]
  ring

/-- The multi-indices `0, eⱼ, 2eⱼ` of the representation of the basis. -/
def bIdx : Fin 7 → MI :=
  ![0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 0 2, Pi.single 1 2, Pi.single 2 2]

/-- `MI.abs 0` vanishes. -/
theorem miabs_zero : MI.abs 0 = 0 := by simp [MI.abs]

/-- `B'.Dab Wt s 0 0 g` equals `g`. -/
theorem Dab_zero (B' : Background) (Wt : SpatialWeight) (s : ℝ) (g : PhaseFn) :
    B'.Dab Wt s 0 0 g = g := by
  funext X V; simp [Dab, miabs_zero, pdXV]

/-- `Φᵢ = Σₖ cₖ D_{0,βₖ} M₁^{1/2}`, `βₖ ∈ {0, eⱼ, 2eⱼ}`, with universal coefficients. -/
theorem basis_repr (i : Fin 5) : ∃ c : Fin 7 → ℝ, ∀ (B' : Background) (Wt : SpatialWeight) s X V,
    B'.basis i s X V = ∑ k, c k * B'.Dab Wt s 0 (bIdx k) (fun X V => √(B'.M1 s X V)) X V := by
  have hD0 : ∀ (B' : Background) (Wt : SpatialWeight) s X V,
      B'.Dab Wt s 0 0 (fun X V => √(B'.M1 s X V)) X V = √(B'.M1 s X V) :=
    fun B' Wt s X V => by rw [Dab_zero]
  have hD1 : ∀ (B' : Background) (Wt : SpatialWeight) s (j : Fin 3) X V,
      B'.Dab Wt s 0 (Pi.single j 1) (fun X V => √(B'.M1 s X V)) X V =
      -(5 / 6) * B'.Vring s X V j * √(B'.M1 s X V) := by
    intro B' Wt s j X V
    have hC := B'.Cs_pos s X
    have ha : MI.abs (Pi.single j 1) = 1 := by fin_cases j <;> simp [MI.abs]
    have hp : pdXV 0 (Pi.single j 1) (fun X V => √(B'.M1 s X V)) =
        pdV j (fun X V => √(B'.M1 s X V)) := by fin_cases j <;> simp [pdXV]
    simp only [Dab, miabs_zero, pow_zero, one_mul, ha, pow_one, hp, pdV_sqrtM1]
    field_simp
  have hD2 : ∀ (B' : Background) (Wt : SpatialWeight) s (j : Fin 3) X V,
      B'.Dab Wt s 0 (Pi.single j 2) (fun X V => √(B'.M1 s X V)) X V =
      (-(5 / 6) + 25 / 36 * B'.Vring s X V j ^ 2) * √(B'.M1 s X V) := by
    intro B' Wt s j X V
    have hC := B'.Cs_pos s X
    have ha : MI.abs (Pi.single j 2) = 2 := by fin_cases j <;> simp [MI.abs]
    have hp : pdXV 0 (Pi.single j 2) (fun X V => √(B'.M1 s X V)) =
        pdV j (pdV j (fun X V => √(B'.M1 s X V))) := by
      fin_cases j <;> simp [pdXV, Function.iterate_succ]
    simp only [Dab, miabs_zero, pow_zero, one_mul, ha, hp, pdV_pdV_sqrtM1]
    field_simp
    ring
  fin_cases i
  · refine ⟨![1, 0, 0, 0, 0, 0, 0], fun B' Wt s X V => ?_⟩
    simp [Fin.sum_univ_succ, bIdx, basis, refPoly, hD0]
  · refine ⟨![0, -(6 / 5) * √kappa, 0, 0, 0, 0, 0], fun B' Wt s X V => ?_⟩
    simp [Fin.sum_univ_succ, bIdx, basis, refPoly, hD1]
    ring
  · refine ⟨![0, 0, -(6 / 5) * √kappa, 0, 0, 0, 0], fun B' Wt s X V => ?_⟩
    simp [Fin.sum_univ_succ, bIdx, basis, refPoly, hD1]
    ring
  · refine ⟨![0, 0, 0, -(6 / 5) * √kappa, 0, 0, 0], fun B' Wt s X V => ?_⟩
    simp [Fin.sum_univ_succ, bIdx, basis, refPoly, hD1]
    ring
  · refine ⟨![(kappa * (18 / 5) - 3) / √6, 0, 0, 0, kappa * (36 / 25) / √6,
      kappa * (36 / 25) / √6, kappa * (36 / 25) / √6], fun B' Wt s X V => ?_⟩
    simp [Fin.sum_univ_succ, bIdx, basis, refPoly, hD0, hD2, EuclideanSpace.real_norm_sq_eq]
    ring

/-- If `f` is jointly smooth, then `B'.Dab Wt s t b f` is jointly smooth. -/
theorem sm_Dab (B' : Background) (Wt : SpatialWeight) (s : ℝ) (t b : MI) {f : PhaseFn}
    (hf : PhaseCalc.Sm f) : PhaseCalc.Sm (B'.Dab Wt s t b f) := by
  have hp : PhaseCalc.Sm (pdXV t b f) := by rw [PhaseCalc.pdXV_eq hf]; exact hf.ddLs _
  exact hp.mulX ((Wt.contDiff.pow _).mul ((SpAux.contDiff_Cs B' s).pow _))

open Classical in
/-- `|D_{t,b} D_{0,β} M₁^{1/2}| ≲ ⟨V̊⟩^{2(|t|+|b|+|β|)} M₁^{1/2}`, uniformly over siblings. -/
theorem Dab_Dab_sqrtM1_le (B : Background) (Wt : SpatialWeight) (t b β : MI) : ∃ K : ℝ,
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
    |B'.Dab Wt s t b (B'.Dab Wt s 0 β fun X V => √(B'.M1 s X V)) X V| ≤
      K * bracket (B'.Vring s X V) ^ (2 * (t.abs + b.abs + β.abs)) * √(B'.M1 s X V) := by
  open SymCalc in
  have hL : ∀ L : List (Fin 3), GaussSym B Wt
      (fun j X V => √(j.1.M1 j.2 X V) * (jv j X V / j.1.Cs j.2 X) ^ L.length)
      (fun j => L.foldr PhaseSpace.pdV fun X V => √(j.1.M1 j.2 X V)) := by
    intro L
    induction L with
    | nil => simpa using gsym_sqrtM1 B Wt
    | cons i L ih =>
      refine (ih.pdV i fun j _ X V => ?_).congr_order fun j _ X V => ?_ <;>
      · have := Cs_pos' j X; have := jv_pos j X V
        simp only [gV, List.length_cons, pow_succ]
        first | positivity | field_simp
  open SymCalc in
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le ((((sym_Cs B Wt (b := gV) (gX_adm Wt)).pow' β.abs).mul
    (hL (PhaseSpace.lX β))).congr (f' := fun j => j.1.Dab Wt j.2 0 β fun X V => √(j.1.M1 j.2 X V))
    fun j _ X V => by
      rw [Dab_eq, PhaseSpace.pdXV, PhaseSpace.lX_zero, List.foldr_nil]
      simp only [PhaseSpace.mabs, Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_mul]; rfl) t b
  refine ⟨C, fun B' hB' s hs X V => (h B' hB' s hs X V).trans ?_⟩
  have hJ := one_le_bracket (B'.Vring s X V)
  have := B'.Cs_pos s X
  rw [PhaseSpace.length_lX, show PhaseSpace.mabs β = β.abs from rfl]
  calc _ = C * bracket (B'.Vring s X V) ^ (b.abs + 2 * t.abs + β.abs) * √(B'.M1 s X V) := by
        simp only [SymCalc.jv, SymCalc.vr, div_pow]; field_simp; ring
    _ ≤ _ := by gcongr; first | exact hC | exact hJ | omega

/-- `|D_{t,b} Φᵢ| ≲ ⟨V̊⟩^{2(|t|+|b|+2)} M₁^{1/2}`, uniformly over siblings and `s ≥ 0`. -/
theorem Dab_basis_le (B : Background) (Wt : SpatialWeight) (i : Fin 5) (t b : MI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      |B'.Dab Wt s t b (B'.basis i s) X V| ≤
        K * bracket (B'.Vring s X V) ^ (2 * (t.abs + b.abs + 2)) * √(B'.M1 s X V) := by
  obtain ⟨C, hC, h⟩ := SymCalc.GaussSym.Dab_le (SymCalc.gsym_basis B Wt i) t b
  refine ⟨C, hC, fun B' hB' s hs X V => (h B' hB' s hs X V).trans ?_⟩
  have hJ := one_le_bracket (B'.Vring s X V)
  have hM := Real.sqrt_nonneg (B'.M1 s X V)
  have : bracket (B'.Vring s X V) ^ (b.abs + 2 * t.abs) * bracket (B'.Vring s X V) ^ 2 ≤
      bracket (B'.Vring s X V) ^ (2 * (t.abs + b.abs + 2)) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hJ (by omega)
  simp only [SymCalc.jv, SymCalc.vr]
  calc C * bracket (B'.Vring s X V) ^ (b.abs + 2 * t.abs) * (bracket (B'.Vring s X V) ^ 2 *
      √(B'.M1 s X V))
      = C * (bracket (B'.Vring s X V) ^ (b.abs + 2 * t.abs) * bracket (B'.Vring s X V) ^ 2) *
          √(B'.M1 s X V) := by ring
    _ ≤ _ := by gcongr

/-- Affine change of variables `V = U + c W` in a lower integral over `ℝ³`. -/
theorem lintegral_affine {c : ℝ} (hc : 0 < c) (U : Vel 3) (F : Vel 3 → ℝ≥0∞) :
    ∫⁻ V, F V = ENNReal.ofReal (c ^ 3) * ∫⁻ W, F (U + c • W) := by
  set e := (Homeomorph.smulOfNeZero (α := Vel 3) c hc.ne').toMeasurableEquiv
  have h1 : ∫⁻ W, F (U + c • W) = ∫⁻ W, (fun V => F (U + V)) (e W) := rfl
  rw [h1, ← lintegral_map_equiv (fun V => F (U + V)) e]
  have hmap : Measure.map (⇑e) (volume : Measure (Vel 3)) =
      ENNReal.ofReal |(c ^ 3)⁻¹| • volume := by
    have := Measure.map_addHaar_smul (volume : Measure (Vel 3)) hc.ne'
    rw [finrank_euclideanSpace_fin] at this
    exact this
  rw [hmap, lintegral_smul_measure, lintegral_add_left_eq_self, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- `∫ ⟨V̊⟩^{2N} M₁ dV = ∫ ⟨w⟩^{2N} µ(w) dw`. -/
theorem lintegral_Vring_sqrtM1 (B' : Background) (s : ℝ) (X : Vel 3) (N : ℕ) :
    ∫⁻ V, ENNReal.ofReal ((bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)) ^ 2) =
      ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w) := by
  have hC := B'.Cs_pos s X
  rw [lintegral_affine hC (B'.Ubar X)]
  have e : ∀ w : Vel 3, (bracket (B'.Vring s X (B'.Ubar X + B'.Cs s X • w)) ^ N *
      √(B'.M1 s X (B'.Ubar X + B'.Cs s X • w))) ^ 2 =
      ((B'.Cs s X)⁻¹ ^ 3) * (bracket w ^ (2 * N) * mu w) := by
    intro w
    have hv : B'.Vring s X (B'.Ubar X + B'.Cs s X • w) = w := by
      simp only [Vring, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
    rw [mul_pow, Real.sq_sqrt (B'.M1_pos _ _ _).le, B'.M1_eq_mu, hv, ← pow_mul, mul_comm N 2]
    ring
  simp_rw [e, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hC.le) 3)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hC.ne', one_pow,
    ENNReal.ofReal_one, one_mul]

/-- Gaussian moments: `∫ ⟨w⟩^{2N} µ(w) dw < ∞`. -/
theorem lintegral_bracket_pow_mu_lt_top (N : ℕ) :
    ∫⁻ W : Vel 3, ENNReal.ofReal (bracket W ^ (2 * N) * mu W) < ⊤ := by
  obtain ⟨φ, hφ⟩ := isSchwartzFn_mu
  have h1 := (SchwartzMap.integrable_pow_mul (volume : Measure (Vel 3)) φ (2 * N)).hasFiniteIntegral
  have h0 := (φ.integrable (μ := (volume : Measure (Vel 3)))).hasFiniteIntegral
  have hle : ∀ W : Vel 3, ENNReal.ofReal (bracket W ^ (2 * N) * mu W) ≤
      ENNReal.ofReal (2 ^ (2 * N)) * (‖φ W‖ₑ + ‖‖W‖ ^ (2 * N) * ‖φ W‖‖ₑ) := by
    intro W
    have hmu : mu W = φ W := by rw [hφ]
    have hm0 : 0 ≤ mu W := by unfold mu maxwellian; positivity
    rw [Real.enorm_eq_ofReal (by rw [← hmu]; exact hm0),
      Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_add (by rw [← hmu]; exact hm0)
      (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (by rw [← hmu]; exact hm0), ← hmu]
    refine ENNReal.ofReal_le_ofReal ?_
    have hj : bracket W ≤ 1 + ‖W‖ := by
      unfold bracket
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg W]
    have hj' : bracket W ^ (2 * N) ≤ (1 + ‖W‖) ^ (2 * N) := by
      gcongr; exact (bracket_pos W).le
    have hb : (1 + ‖W‖) ^ (2 * N) ≤ 2 ^ (2 * N) * (1 + ‖W‖ ^ (2 * N)) := by
      rcases le_total ‖W‖ 1 with h | h
      · calc (1 + ‖W‖) ^ (2 * N) ≤ 2 ^ (2 * N) := by gcongr; linarith
          _ ≤ 2 ^ (2 * N) * (1 + ‖W‖ ^ (2 * N)) := by
            nlinarith [pow_nonneg (norm_nonneg W) (2 * N), pow_pos (two_pos : (0 : ℝ) < 2) (2 * N)]
      · calc (1 + ‖W‖) ^ (2 * N) ≤ (2 * ‖W‖) ^ (2 * N) := by gcongr; linarith
          _ = 2 ^ (2 * N) * ‖W‖ ^ (2 * N) := mul_pow _ _ _
          _ ≤ 2 ^ (2 * N) * (1 + ‖W‖ ^ (2 * N)) := by gcongr; linarith
    calc bracket W ^ (2 * N) * mu W ≤ 2 ^ (2 * N) * (1 + ‖W‖ ^ (2 * N)) * mu W := by
          gcongr; exact hj'.trans hb
      _ = 2 ^ (2 * N) * (mu W + ‖W‖ ^ (2 * N) * mu W) := by ring
  calc ∫⁻ W : Vel 3, ENNReal.ofReal (bracket W ^ (2 * N) * mu W)
      ≤ ∫⁻ W : Vel 3, ENNReal.ofReal (2 ^ (2 * N)) * (‖φ W‖ₑ + ‖‖W‖ ^ (2 * N) * ‖φ W‖‖ₑ) :=
        lintegral_mono hle
    _ = ENNReal.ofReal (2 ^ (2 * N)) * ((∫⁻ W, ‖φ W‖ₑ) + ∫⁻ W, ‖‖W‖ ^ (2 * N) * ‖φ W‖‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left φ.continuous.enorm.measurable]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h0, h1⟩)

/-- **BCGJVY Lemma C.12, (C.20), (C.24)**: the weighted derivatives of the basis are uniformly
bounded in `L²_V`: `|D_{α,β}Φᵢ| ≲ ⟨V̊⟩^m M₁^{1/2}` (`Dab_basis_le`, from (C.21) and
Corollary C.3, through `Φᵢ = Σₖ cₖ D_{0,βₖ}M₁^{1/2}`), and
`∫ ⟨V̊⟩^{2m} M₁ dV = ∫ ⟨v⟩^{2m} µ(v) dv`. -/
theorem basis_Dab_L2 (B : Background) (Wt : SpatialWeight) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X i, ∀ p ∈ miPairs n,
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.basis i s) X V ^ 2) ≤ ENNReal.ofReal K := by
  choose K hK0 hK using fun q : Fin 5 × (MI × MI) => Dab_basis_le B Wt q.1 q.2.1 q.2.2
  set M := (∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * (2 * (n + 2))) * mu w)).toReal
  have hMf := lintegral_bracket_pow_mu_lt_top (2 * (n + 2))
  set Kmax := ∑ i : Fin 5, ∑ p ∈ miPairs n, K (i, p) ^ 2
  refine ⟨Kmax * M, mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _) ENNReal.toReal_nonneg, fun B' hB' s hs X i p hp => ?_⟩
  have hpn := PhaseCalc.mem_miPairs.1 hp
  have hKle : K (i, p) ^ 2 ≤ Kmax := by
    have h1 : K (i, p) ^ 2 ≤ ∑ q ∈ miPairs n, K (i, q) ^ 2 :=
      Finset.single_le_sum (f := fun q => K (i, q) ^ 2) (fun _ _ => sq_nonneg _) hp
    exact h1.trans (Finset.single_le_sum (f := fun j => ∑ q ∈ miPairs n, K (j, q) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  calc ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.basis i s) X V ^ 2)
      ≤ ∫⁻ V, ENNReal.ofReal (K (i, p) ^ 2) * ENNReal.ofReal
          ((bracket (B'.Vring s X V) ^ (2 * (n + 2)) * √(B'.M1 s X V)) ^ 2) := by
        refine lintegral_mono fun V => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hK (i, p) B' hB' s hs X V
        have hJ1 : 1 ≤ bracket (B'.Vring s X V) := one_le_bracket _
        have h2 : bracket (B'.Vring s X V) ^ (2 * (p.1.abs + p.2.abs + 2)) ≤
            bracket (B'.Vring s X V) ^ (2 * (n + 2)) := pow_le_pow_right₀ hJ1 (by omega)
        have h3 : |B'.Dab Wt s p.1 p.2 (B'.basis i s) X V| ≤ K (i, p) *
            (bracket (B'.Vring s X V) ^ (2 * (n + 2)) * √(B'.M1 s X V)) := by
          refine h1.trans ?_
          rw [← mul_assoc]
          gcongr
          exact hK0 _
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans (le_of_eq (by ring))
    _ = ENNReal.ofReal (K (i, p) ^ 2) * ENNReal.ofReal M := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Vring_sqrtM1,
          ENNReal.ofReal_toReal hMf.ne]
    _ ≤ ENNReal.ofReal (Kmax * M) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKle ENNReal.toReal_nonneg)

end FMAux

namespace FMAux

open PhaseCalc

/-! #### Slices, Leibniz for functions of `X`, parametric integrals in `V` -/

/-- `X`-derivatives of a phase function only see the slice `g(·, V)`. -/
theorem ddL_eX_slice {g : PhaseFn} (hg : Sm g) (l : List (Fin 3)) (X V : Vel 3) :
    ddL (l.map eX) g X V = dXL l (fun Y => g Y V) X := by
  induction l generalizing X with
  | nil => rfl
  | cons i l ih =>
    have hfun : (fun Y => ddL (l.map eX) g Y V) = dXL l (fun Y => g Y V) := funext fun Y => ih Y
    show fderiv ℝ (jt (ddL (l.map eX) g)) (X, V) (eX i) =
      fderiv ℝ (dXL l fun Y => g Y V) X (EuclideanSpace.single i 1)
    rw [eX, fderiv_jt_apply (hg.ddLs _), hfun, map_zero, add_zero]

/-- `∂^α_X g(X, V) = ∂^{lX α}` of the slice. -/
theorem pdXV_zero_eq_dXL {g : PhaseFn} (hg : Sm g) (α : MI) (X V : Vel 3) :
    pdXV α 0 g X V = dXL (lX α) (fun Y => g Y V) X := by
  rw [pdXV_eq hg, lst_eq, show lX 0 = [] by simp [lX], List.map_nil, List.append_nil,
    ddL_eX_slice hg]

/-- The derivative of a slice along a list, as a coordinate partial. -/
theorem dXL_slice_eq {g : PhaseFn} (hg : Sm g) (l : List (Fin 3)) (X V : Vel 3) :
    dXL l (fun Y => g Y V) X = pdXV (cnt l) 0 g X V := by
  have hs : ContDiff ℝ ∞ (fun Y => g Y V) := hg.comp (contDiff_id.prodMk contDiff_const)
  rw [pdXV_zero_eq_dXL hg, dXL_perm hs (perm_lX_cnt l)]

/-- `(L.map F).sum X V` equals `(L.map fun p => F p X V).sum`. -/
theorem list_sum_apply (L : List (List (Fin 3) × List (Fin 3))) (F : _ → PhaseFn) (X V : Vel 3) :
    (L.map F).sum X V = (L.map fun p => F p X V).sum := by
  induction L with
  | nil => rfl
  | cons p L ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]

/-- **Leibniz** for `∂^l(u v)`, `u, v` functions of `X`, the full derivative on `u` separated. -/
theorem dXL_mul {u v : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (l : List (Fin 3)) (X : Vel 3) :
    dXL l (fun Y => u Y * v Y) X = dXL l u X * v X +
      ((partsNR l).map fun p => dXL p.1 u X * dXL p.2 v X).sum := by
  have h := congrFun (congrFun (ddL_mulX' hu (Sm.liftX hv) l) X) 0
  rw [ddL_eX_slice ((Sm.liftX hv).mulX hu)] at h
  rw [show (fun Y => u Y * v Y) = fun Y => mulX u (liftX v) Y 0 from rfl, h, Pi.add_apply,
    Pi.add_apply, list_sum_apply]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp only [mulX, ddL_liftX hv, liftX]

/-- If `∀ p ∈ L, |F p| ≤ M`, then the absolute value of `(L.map F).sum` is bounded above by
`L.length * M`. -/
theorem abs_list_sum_le {α : Type*} (L : List α) (F : α → ℝ) {M : ℝ}
    (h : ∀ p ∈ L, |F p| ≤ M) : |(L.map F).sum| ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := h p List.mem_cons_self
    have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith [abs_add_le (F p) (L.map F).sum]

/-- If `p ∈ partsNR l`, then `(cnt p.1).abs + (cnt p.2).abs` equals `l.length`. -/
theorem cnt_le_of_parts {l : List (Fin 3)} {p : List (Fin 3) × List (Fin 3)}
    (hp : p ∈ partsNR l) : (cnt p.1).abs + (cnt p.2).abs = l.length := by
  obtain ⟨-, h2, -⟩ := partsNR_spec l p hp
  rw [← miabs_add, h2, miabs_cnt]

/-- A continuous function with `⟨W⟩⁴ |u| ≤ C` is integrable on `ℝ³`. -/
theorem integrable_of_bracket4 {u : Vel 3 → ℝ} (hu : Continuous u) {C : ℝ}
    (h : ∀ W, bracket W ^ 4 * |u W| ≤ C) : Integrable u := by
  have hi := (integrable_rpow_neg_one_add_norm_sq (E := Vel 3) (μ := volume) (r := 4)
    (by simp; norm_num)).const_mul C
  refine hi.mono' hu.aestronglyMeasurable (Filter.Eventually.of_forall fun W => ?_)
  rw [Real.norm_eq_abs]
  have hJ := bracket_pos W
  have hj : bracket W ^ 4 = (1 + ‖W‖ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, bracket, Real.sq_sqrt (by positivity)]
  have e : (1 + ‖W‖ ^ 2) ^ (-(4 : ℝ) / 2) = (bracket W ^ 4)⁻¹ := by
    rw [hj, show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h W

/-- `‖L‖ ≤ Σₖ |L eₖ|` for a linear form on `ℝ³`. -/
theorem norm_clm_le_sum (L : Vel 3 →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ k : Fin 3, |L (EuclideanSpace.single k 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    fun v => ?_
  conv_lhs => rw [Background.vec_eq_sum v, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  gcongr
  exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ _)

/-- **Locally dominated** phase functions: smooth, with all `X`-derivatives bounded by
`C ⟨W⟩⁻⁴` locally uniformly in `X`. -/
def LDX (h : PhaseFn) : Prop :=
  Sm h ∧ ∀ (l : List (Fin 3)) (X₀ : Vel 3), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
    bracket W ^ 4 * |ddL (l.map eX) h Y W| ≤ C

/-- The velocity integral `X ↦ ∫ h(X, W) dW`. -/
def Iv (h : PhaseFn) (X : Vel 3) : ℝ := ∫ W, h X W

/-- If `h` is smooth with spatial derivatives locally dominated by an integrable velocity weight,
then `PhaseCalc.dd (eX k) h` is smooth with spatial derivatives locally dominated by an integrable
velocity weight. -/
theorem LDX.dd {h : PhaseFn} (hh : LDX h) (k : Fin 3) : LDX (PhaseCalc.dd (eX k) h) := by
  refine ⟨hh.1.deriv _, fun l X₀ => ?_⟩
  obtain ⟨C, hC⟩ := hh.2 (l ++ [k]) X₀
  refine ⟨C, fun Y hY W => ?_⟩
  have := hC Y hY W
  rwa [List.map_append, ddL_append] at this

/-- If `h` is smooth with spatial derivatives locally dominated by an integrable velocity weight,
then `ddL (l.map eX) h` is smooth with spatial derivatives locally dominated by an integrable
velocity weight. -/
theorem LDX.ddLs {h : PhaseFn} (hh : LDX h) (l : List (Fin 3)) : LDX (ddL (l.map eX) h) := by
  induction l with
  | nil => exact hh
  | cons i l ih => exact ih.dd i

/-- If `h` is smooth with spatial derivatives locally dominated by an integrable velocity weight,
then `h X` is integrable. -/
theorem LDX.integrable {h : PhaseFn} (hh : LDX h) (X : Vel 3) : Integrable (h X) := by
  obtain ⟨C, hC⟩ := hh.2 [] X
  exact integrable_of_bracket4 (hh.1.continuous.comp (continuous_const.prodMk continuous_id))
    fun W => hC X (Metric.mem_ball_self one_pos) W

/-- If `h` is smooth with spatial derivatives locally dominated by an integrable velocity weight,
then the Fréchet derivative of `Iv h` at `X` is `(∫ W, fderiv ℝ (fun Z => h Z W) X)`. -/
theorem LDX.hasFDerivAt {h : PhaseFn} (hh : LDX h) (X : Vel 3) :
    HasFDerivAt (Iv h) (∫ W, fderiv ℝ (fun Z => h Z W) X) X := by
  have hj := hh.1
  have hdU_eq : ∀ Y V, fderiv ℝ (fun Z => h Z V) Y =
      (fderiv ℝ (jt h) (Y, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)) := by
    intro Y V
    have hd : HasFDerivAt (jt h) (fderiv ℝ (jt h) (Y, V)) (Y, V) :=
      (hj.differentiable (by simp) _).hasFDerivAt
    have hin : HasFDerivAt (fun Z : Vel 3 => (Z, V))
        (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)) Y :=
      (hasFDerivAt_id Y).prodMk (hasFDerivAt_const V Y)
    exact (hd.comp Y hin).fderiv
  choose C hC using fun k : Fin 3 => hh.2 [k] X
  have hdd : ∀ Y W (k : Fin 3), fderiv ℝ (fun Z => h Z W) Y (EuclideanSpace.single k 1) =
      PhaseCalc.dd (eX k) h Y W := by
    intro Y W k
    show _ = fderiv ℝ (jt h) (Y, W) (eX k)
    rw [eX, fderiv_jt_apply hj, map_zero, add_zero]
  set bound : Vel 3 → ℝ := fun W => (∑ k, C k) * (1 + ‖W‖ ^ 2) ^ (-(4 : ℝ) / 2)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (bound := bound)
    (F := fun Y W => h Y W) (F' := fun Y W => fderiv ℝ (fun Z => h Z W) Y)
    (s := Metric.ball X 1) (Metric.ball_mem_nhds X one_pos)
    (Filter.Eventually.of_forall fun Y =>
      ((hj.continuous.comp (continuous_const.prodMk continuous_id) :
        Continuous (h Y))).aestronglyMeasurable)
    (hh.integrable X) ?_ ?_ ?_ ?_
  · simp_rw [hdU_eq]
    exact (((hj.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun W Y hY => ?_
    refine (norm_clm_le_sum _).trans ?_
    simp only [bound, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hdd]
    have h1 := hC k Y hY W
    have hJ := bracket_pos W
    have hjb : bracket W ^ 4 = (1 + ‖W‖ ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, bracket, Real.sq_sqrt (by positivity)]
    have e : (1 + ‖W‖ ^ 2) ^ (-(4 : ℝ) / 2) = (bracket W ^ 4)⁻¹ := by
      rw [hjb, show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h1
  · exact (integrable_rpow_neg_one_add_norm_sq (E := Vel 3) (μ := volume) (r := 4)
      (by simp; norm_num)).const_mul _
  · refine Filter.Eventually.of_forall fun W Y _ => ?_
    have hd : DifferentiableAt ℝ (jt h) (Y, W) := hj.differentiable (by simp) _
    have hin : DifferentiableAt ℝ (fun Z : Vel 3 => (Z, W)) Y :=
      differentiableAt_id.prodMk (differentiableAt_const W)
    exact (hd.comp Y hin).hasFDerivAt

/-- If `h` is smooth with spatial derivatives locally dominated by an integrable velocity weight,
then `fderiv ℝ (Iv h) X y` expands as the sum `∑ k : Fin 3, y k * Iv (PhaseCalc.dd (eX k) h) X`.
-/
theorem LDX.fderiv_apply {h : PhaseFn} (hh : LDX h) (X y : Vel 3) :
    fderiv ℝ (Iv h) X y = ∑ k : Fin 3, y k * Iv (PhaseCalc.dd (eX k) h) X := by
  have hj := hh.1
  have hdd : ∀ Y W (k : Fin 3), fderiv ℝ (fun Z => h Z W) Y (EuclideanSpace.single k 1) =
      PhaseCalc.dd (eX k) h Y W := by
    intro Y W k
    show _ = fderiv ℝ (jt h) (Y, W) (eX k)
    rw [eX, fderiv_jt_apply hj, map_zero, add_zero]
  have hint : ∀ k : Fin 3, Integrable (fun W => fderiv ℝ (fun Z => h Z W) X
      (EuclideanSpace.single k 1)) := fun k => by
    simp_rw [hdd]; exact (hh.dd k).integrable X
  have hI : Integrable (fun W => fderiv ℝ (fun Z => h Z W) X) := by
    have hdU_eq : ∀ V, fderiv ℝ (fun Z => h Z V) X =
        (fderiv ℝ (jt h) (X, V)).comp (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)) := by
      intro V
      have hd : HasFDerivAt (jt h) (fderiv ℝ (jt h) (X, V)) (X, V) :=
        (hj.differentiable (by simp) _).hasFDerivAt
      have hin : HasFDerivAt (fun Z : Vel 3 => (Z, V))
          (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)) X :=
        (hasFDerivAt_id X).prodMk (hasFDerivAt_const V X)
      exact (hd.comp X hin).fderiv
    refine Integrable.mono' (g := fun W => ∑ k : Fin 3, |PhaseCalc.dd (eX k) h X W|)
      (integrable_finsetSum _ fun k _ => ((hh.dd k).integrable X).abs) ?_
      (Filter.Eventually.of_forall fun W => ?_)
    · simp_rw [hdU_eq]
      exact (((hj.continuous_fderiv (by simp)).comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const).aestronglyMeasurable
    · refine (norm_clm_le_sum _).trans (le_of_eq ?_)
      simp only [hdd]
  rw [(hh.hasFDerivAt X).fderiv, ContinuousLinearMap.integral_apply hI]
  have e : ∀ W, fderiv ℝ (fun Z => h Z W) X y =
      ∑ k : Fin 3, y k * fderiv ℝ (fun Z => h Z W) X (EuclideanSpace.single k 1) := by
    intro W
    conv_lhs => rw [Background.vec_eq_sum y, map_sum]
    simp_rw [map_smul, smul_eq_mul]
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  simp only [Iv, hdd]

/-- If `h` is smooth with spatial derivatives locally dominated by an integrable velocity weight,
then `Iv h` is differentiable. -/
theorem LDX.differentiable {h : PhaseFn} (hh : LDX h) : Differentiable ℝ (Iv h) :=
  fun X => (hh.hasFDerivAt X).differentiableAt

/-- The spatial derivative class gives continuous differentiability to every finite order. -/
theorem LDX.contDiff_nat : ∀ (n : ℕ) {h : PhaseFn}, LDX h → ContDiff ℝ n (Iv h)
  | 0, _, hh => contDiff_zero.2 hh.differentiable.continuous
  | n + 1, _, hh => by
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl]
    refine contDiff_succ_iff_fderiv_apply.2 ⟨hh.differentiable, fun h => absurd h (by simp),
      fun y => ?_⟩
    have e : (fun x => fderiv ℝ (Iv _) x y) = fun x =>
        ∑ k : Fin 3, y k * Iv (PhaseCalc.dd (eX k) _) x := funext fun x => hh.fderiv_apply x y
    rw [e]
    exact ContDiff.sum fun k _ => contDiff_const.mul (LDX.contDiff_nat n (hh.dd k))

/-- If `h` is smooth with spatial derivatives locally dominated by an integrable velocity weight,
then `Iv h` is smooth. -/
theorem LDX.contDiff {h : PhaseFn} (hh : LDX h) : ContDiff ℝ ∞ (Iv h) :=
  contDiff_infty.2 fun n => hh.contDiff_nat n

/-- `∂^l ∫ h(·, W) dW = ∫ ∂^l_X h(·, W) dW`. -/
theorem LDX.dXL_Iv {h : PhaseFn} (hh : LDX h) (l : List (Fin 3)) :
    dXL l (Iv h) = Iv (ddL (l.map eX) h) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext X
    show fderiv ℝ (dXL l (Iv h)) X (EuclideanSpace.single i 1) = _
    rw [ih, (hh.ddLs l).fderiv_apply]
    simp only [PiLp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rfl

end FMAux

namespace FMAux

open PhaseCalc

/-- If `g` is continuous and `∀ X, 0 < g X`, then there exists `c` such that `c` is positive and
for every `Y ∈ Metric.ball X₀ 1`, `c` is bounded above by `g Y`. -/
theorem lower_on_ball {g : Vel 3 → ℝ} (hg : Continuous g) (hpos : ∀ X, 0 < g X) (X₀ : Vel 3) :
    ∃ c, 0 < c ∧ ∀ Y ∈ Metric.ball X₀ 1, c ≤ g Y := by
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall X₀ 1).exists_isMinOn
    ⟨X₀, Metric.mem_closedBall_self zero_le_one⟩ hg.continuousOn
  exact ⟨g x, hpos x, fun Y hY => hx (Metric.ball_subset_closedBall hY)⟩

/-- `mu v` is bounded above by `muConst`. -/
theorem mu_le (v : Vel 3) : mu v ≤ muConst := by
  unfold mu maxwellian muConst
  rw [one_mul]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
    have : 0 ≤ ‖v - 0‖ ^ 2 / (2 * (3 / 5)) := by positivity
    rw [neg_div]; linarith))

/-- The derivatives of the basis grow at most polynomially in `W`, locally uniformly in `X`. -/
theorem basis_poly_bound (B' : Background) (Wt : SpatialWeight) (i : Fin 5) {s : ℝ}
    (hs : 0 ≤ s) (X₀ : Vel 3) (a b : MI) : ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a b (B'.basis i s) Y W| ≤ C * bracket W ^ (2 * (a.abs + b.abs + 2)) := by
  obtain ⟨K, hK0, hK⟩ := Dab_basis_le B' Wt i a b
  have hφpos : ∀ X, 0 < Wt.φ X := by
    obtain ⟨c, C, hc, h⟩ := Wt.comparable
    exact fun X => lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (h X).1
  obtain ⟨cφ, hcφ, hφ⟩ := lower_on_ball Wt.contDiff.continuous hφpos X₀
  obtain ⟨cC, hcC, hCs⟩ := lower_on_ball (SpAux.contDiff_Cs B' s).continuous
    (fun X => B'.Cs_pos s X) X₀
  obtain ⟨U, hU⟩ := (isCompact_closedBall X₀ 1).exists_bound_of_continuousOn
    (f := B'.Ubar) B'.P.contDiff_vel.continuous.continuousOn
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU X₀ (Metric.mem_closedBall_self zero_le_one))
  set m := 2 * (a.abs + b.abs + 2)
  set A := 1 + cC⁻¹ + cC⁻¹ * U
  set Mb := √(cC⁻¹ ^ 3 * muConst)
  refine ⟨K * A ^ m * Mb / (cφ ^ a.abs * cC ^ b.abs), fun Y hY W => ?_⟩
  have hC := B'.Cs_pos s Y
  have hφY := hφpos Y
  have h1 := hK B' ⟨rfl, rfl⟩ s hs Y W
  have hUY : ‖B'.Ubar Y‖ ≤ U := hU Y (Metric.ball_subset_closedBall hY)
  have hJ := bracket_pos W
  have hJ1 := one_le_bracket W
  have hnW := norm_le_bracket W
  have hVr : bracket (B'.Vring s Y W) ≤ A * bracket W := by
    have hn : ‖B'.Vring s Y W‖ ≤ cC⁻¹ * (‖W‖ + U) := by
      rw [Vring, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hC]
      have k1 : (B'.Cs s Y)⁻¹ ≤ cC⁻¹ := inv_anti₀ hcC (hCs Y hY)
      have k2 : ‖W - B'.Ubar Y‖ ≤ ‖W‖ + U := (norm_sub_le _ _).trans (by linarith)
      exact mul_le_mul k1 k2 (norm_nonneg _) (inv_nonneg.2 hcC.le)
    have hcinv : 0 ≤ cC⁻¹ := inv_nonneg.2 hcC.le
    calc bracket (B'.Vring s Y W) ≤ 1 + cC⁻¹ * (‖W‖ + U) :=
          (bracket_le_one_add _).trans (by linarith)
      _ ≤ A * bracket W := by
          simp only [A]
          nlinarith [mul_le_mul_of_nonneg_left hnW hcinv,
            mul_le_mul_of_nonneg_left hJ1 (mul_nonneg hcinv hU0)]
  have hM : √(B'.M1 s Y W) ≤ Mb := by
    refine Real.sqrt_le_sqrt ?_
    rw [B'.M1_eq_mu]
    have hcc : (B'.Cs s Y)⁻¹ ≤ cC⁻¹ := inv_anti₀ hcC (hCs Y hY)
    have hmu := mu_le (B'.Vring s Y W)
    have hmu0 : 0 ≤ mu (B'.Vring s Y W) := by unfold mu maxwellian; positivity
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hC.le) hcc 3) hmu hmu0 (by positivity)
  have hA0 : 0 ≤ A := by positivity
  have hDab : |B'.Dab Wt s a b (B'.basis i s) Y W| =
      Wt.φ Y ^ a.abs * B'.Cs s Y ^ b.abs * |pdXV a b (B'.basis i s) Y W| := by
    rw [Dab, abs_mul, abs_of_pos (by positivity)]
  have hden : cφ ^ a.abs * cC ^ b.abs ≤ Wt.φ Y ^ a.abs * B'.Cs s Y ^ b.abs := by
    gcongr
    · exact hφ Y hY
    · exact hCs Y hY
  have hpos : 0 < cφ ^ a.abs * cC ^ b.abs := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  calc |pdXV a b (B'.basis i s) Y W| * (cφ ^ a.abs * cC ^ b.abs)
      ≤ |pdXV a b (B'.basis i s) Y W| * (Wt.φ Y ^ a.abs * B'.Cs s Y ^ b.abs) := by gcongr
    _ = |B'.Dab Wt s a b (B'.basis i s) Y W| := by rw [hDab]; ring
    _ ≤ K * bracket (B'.Vring s Y W) ^ m * √(B'.M1 s Y W) := h1
    _ ≤ K * (A * bracket W) ^ m * Mb := by
        gcongr
        exact (bracket_pos _).le
    _ = K * A ^ m * Mb * bracket W ^ m := by ring

/-- Decay of phase-regular functions times polynomial growth: integrable. -/
theorem integrable_pdXV_mul {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) (X : Vel 3)
    (a b : MI) {g : Vel 3 → ℝ} (hg : Continuous g) {C : ℝ} {m : ℕ}
    (hgb : ∀ W, |g W| ≤ C * bracket W ^ m) : Integrable (fun W => pdXV a b f X W * g W) := by
  obtain ⟨Cf, hCf⟩ := hf.locUnif X 1 (m + 4) a b
  have hc : Continuous (fun W => pdXV a b f X W) := by
    have hfS : Sm f := hf.1
    rw [pdXV_eq hfS]
    exact (hfS.ddLs _).continuous.comp (continuous_const.prodMk continuous_id)
  refine integrable_of_bracket4 (u := fun W => pdXV a b f X W * g W) (C := |C| * Cf)
    (hc.mul hg) fun W => ?_
  have h1 := hCf X (Metric.mem_ball_self one_pos) W
  have h2 : |g W| ≤ |C| * bracket W ^ m :=
    (hgb W).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_pos (bracket_pos W) m).le)
  have hJ := bracket_pos W
  rw [abs_mul]
  calc bracket W ^ 4 * (|pdXV a b f X W| * |g W|)
      ≤ bracket W ^ 4 * (|pdXV a b f X W| * (|C| * bracket W ^ m)) := by gcongr
    _ = |C| * (bracket W ^ (m + 4) * |pdXV a b f X W|) := by rw [pow_add]; ring
    _ ≤ |C| * Cf := by gcongr

/-- `∂^{α'}_X ∂^{β'}_V ∂^α_X ∂^β_V g = ∂^{α+α'}_X ∂^{β+β'}_V g`. -/
theorem pdXV_pdXV {g : PhaseFn} (hg : Sm g) (α β α' β' : MI) :
    pdXV α' β' (pdXV α β g) = pdXV (α + α') (β + β') g := by
  have hS : Sm (pdXV α β g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  rw [pdXV_eq hS, lst_eq, ddL_append, ddL_eV_pdXV hg, ddL_eX_pdXV hg, cnt_lX, cnt_lX]

/-- `f G` is locally dominated for phase-regular `f` and `G` whose derivatives grow at most like
`⟨W⟩^{2|a| + n}`. -/
theorem LDX_mul' {η : ℝ} {f G : PhaseFn} (hf : IsPhaseRegular η f) (hG : Sm G) (n : ℕ)
    (hGb : ∀ (X₀ : Vel 3) (a : MI), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 G Y W| ≤ C * bracket W ^ (2 * a.abs + n)) :
    FMAux.LDX (fun Y W => f Y W * G Y W) := by
  have hfS : Sm f := hf.1
  refine ⟨hfS.mul hG, fun l X₀ => ?_⟩
  set L := l.length
  set M := 2 * L + n
  choose Cf hCf using fun a : MI => hf.locUnif X₀ 1 (M + 4) a 0
  choose Cg hCg using fun a : MI => hGb X₀ a
  set Sf := ∑ p ∈ miPairs L, |Cf p.1|
  set Sg := ∑ p ∈ miPairs L, |Cg p.1|
  have hmem : ∀ a : MI, a.abs ≤ L → (a, (0 : MI)) ∈ miPairs L := fun a ha =>
    mem_miPairs.2 (by simp [FMAux.miabs_zero]; exact ha)
  have hSf : ∀ a : MI, a.abs ≤ L → |Cf a| ≤ Sf := fun a ha =>
    Finset.single_le_sum (f := fun p : MI × MI => |Cf p.1|) (fun _ _ => abs_nonneg _) (hmem a ha)
  have hSg : ∀ a : MI, a.abs ≤ L → |Cg a| ≤ Sg := fun a ha =>
    Finset.single_le_sum (f := fun p : MI × MI => |Cg p.1|) (fun _ _ => abs_nonneg _) (hmem a ha)
  have hterm : ∀ a₁ a₂ : MI, a₁.abs ≤ L → a₂.abs ≤ L → ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a₁ 0 f Y W * pdXV a₂ 0 G Y W| ≤ Sf * Sg * (bracket W ^ 4)⁻¹ := by
    intro a₁ a₂ h₁ h₂ Y hY W
    have hJ := bracket_pos W
    have hJ1 := one_le_bracket W
    have e1 := (hCf a₁ Y hY W).trans (le_abs_self _) |>.trans (hSf a₁ h₁)
    have e2 : |pdXV a₂ 0 G Y W| ≤ Sg * bracket W ^ M := by
      refine (hCg a₂ Y hY W).trans ?_
      have k1 : Cg a₂ ≤ Sg := (le_abs_self _).trans (hSg a₂ h₂)
      have k2 : bracket W ^ (2 * a₂.abs + n) ≤ bracket W ^ M := pow_le_pow_right₀ hJ1 (by omega)
      have k3 : 0 ≤ Sg := (abs_nonneg _).trans (hSg a₂ h₂)
      exact mul_le_mul k1 k2 (by positivity) k3
    have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [abs_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have k1 : |pdXV a₁ 0 f Y W| * |pdXV a₂ 0 G Y W| * bracket W ^ 4 ≤
        |pdXV a₁ 0 f Y W| * (Sg * bracket W ^ M) * bracket W ^ 4 := by gcongr
    have k2 : |pdXV a₁ 0 f Y W| * (Sg * bracket W ^ M) * bracket W ^ 4 =
        Sg * (bracket W ^ (M + 4) * |pdXV a₁ 0 f Y W|) := by rw [pow_add]; ring
    have k3 : Sg * (bracket W ^ (M + 4) * |pdXV a₁ 0 f Y W|) ≤ Sg * Sf := by gcongr
    linarith
  refine ⟨2 ^ L * (Sf * Sg), fun Y hY W => ?_⟩
  have hfW : ContDiff ℝ ∞ (fun Y => f Y W) := hfS.comp (contDiff_id.prodMk contDiff_const)
  have hGW : ContDiff ℝ ∞ (fun Y => G Y W) := hG.comp (contDiff_id.prodMk contDiff_const)
  have hS : Sm (fun Y W => f Y W * G Y W) := hfS.mul hG
  rw [FMAux.ddL_eX_slice hS, FMAux.dXL_mul hfW hGW]
  have hfirst : |dXL l (fun Y => f Y W) Y * G Y W| ≤ Sf * Sg * (bracket W ^ 4)⁻¹ := by
    have h := hterm (cnt l) 0 (by rw [miabs_cnt]) (by simp [FMAux.miabs_zero]) Y hY W
    rwa [← FMAux.dXL_slice_eq hfS, show pdXV 0 0 G = G by simp [pdXV]] at h
  have hrest : |((partsNR l).map fun p => dXL p.1 (fun Y => f Y W) Y *
      dXL p.2 (fun Y => G Y W) Y).sum| ≤ (partsNR l).length * (Sf * Sg * (bracket W ^ 4)⁻¹) := by
    refine FMAux.abs_list_sum_le _ _ fun p hp => ?_
    have hc := FMAux.cnt_le_of_parts hp
    have h := hterm (cnt p.1) (cnt p.2) (by omega) (by omega) Y hY W
    rwa [← FMAux.dXL_slice_eq hfS, ← FMAux.dXL_slice_eq hG] at h
  have hlen : ((partsNR l).length : ℝ) + 1 = 2 ^ L := by
    exact_mod_cast length_partsNR l
  have hJ := bracket_pos W
  have h4 : 0 < bracket W ^ 4 := pow_pos hJ 4
  calc bracket W ^ 4 * |dXL l (fun Y => f Y W) Y * G Y W + ((partsNR l).map fun p =>
        dXL p.1 (fun Y => f Y W) Y * dXL p.2 (fun Y => G Y W) Y).sum|
      ≤ bracket W ^ 4 * ((1 + (partsNR l).length) * (Sf * Sg * (bracket W ^ 4)⁻¹)) := by
        gcongr
        refine (abs_add_le _ _).trans ?_
        linarith
    _ = 2 ^ L * (Sf * Sg) := by
        rw [add_comm (1 : ℝ), hlen]
        field_simp

/-- `f Φ` is locally dominated for phase-regular `f` and `Φ` with polynomially bounded
derivatives (`LDX_mul'` with `n = 4`). -/
theorem LDX_mul {η : ℝ} {f G : PhaseFn} (hf : IsPhaseRegular η f) (hG : Sm G)
    (hGb : ∀ (X₀ : Vel 3) (a : MI), ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 G Y W| ≤ C * bracket W ^ (2 * (a.abs + 2))) :
    LDX (fun Y W => f Y W * G Y W) :=
  LDX_mul' hf hG 4 fun X₀ a => (hGb X₀ a).imp fun _ hC Y hY W => by
    rw [show 2 * a.abs + 4 = 2 * (a.abs + 2) by omega]; exact hC Y hY W

end FMAux

namespace FMAux

open PhaseCalc

/-- If `g` is jointly smooth, then `PhaseCalc.dd (eV j) g X W` equals `fderiv ℝ (g X) W
(EuclideanSpace.single j 1)`. -/
theorem dd_eV_eq {g : PhaseFn} (hg : Sm g) (j : Fin 3) (X W : Vel 3) :
    PhaseCalc.dd (eV j) g X W = fderiv ℝ (g X) W (EuclideanSpace.single j 1) := by
  show fderiv ℝ (jt g) (X, W) (eV j) = _
  rw [eV, fderiv_jt_apply hg, map_zero, zero_add]

/-- `cnt [j]` equals `Pi.single j 1`. -/
theorem cnt_single (j : Fin 3) : cnt [j] = Pi.single j 1 := by
  rw [cnt_cons, cnt_nil, zero_add]

/-- If `g` is jointly smooth, then `g X` is smooth. -/
theorem contDiff_slice {g : PhaseFn} (hg : Sm g) (X : Vel 3) : ContDiff ℝ ∞ (g X) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

/-- If `g` is jointly smooth, then the map `fun Y => g Y W` is smooth. -/
theorem contDiff_sliceX {g : PhaseFn} (hg : Sm g) (W : Vel 3) :
    ContDiff ℝ ∞ (fun Y => g Y W) :=
  hg.comp (contDiff_id.prodMk contDiff_const)

/-- **Integration by parts in `V`** against a function with polynomially bounded
`V`-derivatives: `∫ ∂^α_X ∂^{cnt t}_V f · G = (−1)^{|t|} ∫ ∂^α_X f · ∂^t_V G`. -/
theorem ibp_V {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) (X : Vel 3) (α : MI)
    (t : List (Fin 3)) : ∀ {G : PhaseFn}, Sm G →
      (∀ l : List (Fin 3), ∃ C : ℝ, ∃ m : ℕ, ∀ W, |ddL (l.map eV) G X W| ≤ C * bracket W ^ m) →
      ∫ W, pdXV α (cnt t) f X W * G X W =
        (-1) ^ t.length * ∫ W, pdXV α 0 f X W * ddL (t.map eV) G X W := by
  have hfS : Sm f := hf.1
  induction t with
  | nil =>
    intro G _ _
    simp only [cnt_nil, List.length_nil, pow_zero, one_mul, List.map_nil]
    rfl
  | cons j t ih =>
    intro G hG hGb
    have hG' : Sm (PhaseCalc.dd (eV j) G) := hG.deriv _
    have hGb' : ∀ l : List (Fin 3), ∃ C : ℝ, ∃ m : ℕ, ∀ W,
        |ddL (l.map eV) (PhaseCalc.dd (eV j) G) X W| ≤ C * bracket W ^ m := by
      intro l
      obtain ⟨C, m, h⟩ := hGb (l ++ [j])
      exact ⟨C, m, fun W => by have := h W; rw [List.map_append, ddL_append] at this; exact this⟩
    have hF : pdXV α (cnt (j :: t)) f = PhaseCalc.dd (eV j) (pdXV α (cnt t) f) := by
      have h := ddL_eV_pdXV hfS [j] α (cnt t)
      rw [cnt_single] at h
      rw [cnt_cons, ← h]; rfl
    have hFS : Sm (pdXV α (cnt t) f) := by rw [pdXV_eq hfS]; exact hfS.ddLs _
    -- the single integration by parts
    obtain ⟨C0, m0, hC0⟩ := hGb []
    obtain ⟨C1, m1, hC1⟩ := hGb [j]
    have hcG : Continuous (G X) := (contDiff_slice hG X).continuous
    have hcG1 : Continuous (fun W => PhaseCalc.dd (eV j) G X W) :=
      (contDiff_slice hG' X).continuous
    have i1 : Integrable (fun W => fderiv ℝ (pdXV α (cnt t) f X) W
        (EuclideanSpace.single j 1) * G X W) := by
      have h := integrable_pdXV_mul hf X α (cnt (j :: t)) hcG (C := C0) (m := m0)
        (fun W => hC0 W)
      simpa only [hF, dd_eV_eq hFS] using h
    have i2 : Integrable (fun W => pdXV α (cnt t) f X W *
        fderiv ℝ (G X) W (EuclideanSpace.single j 1)) := by
      have h := integrable_pdXV_mul hf X α (cnt t) hcG1 (C := C1) (m := m1)
        (fun W => hC1 W)
      simpa only [dd_eV_eq hG] using h
    have i3 : Integrable (fun W => pdXV α (cnt t) f X W * G X W) :=
      integrable_pdXV_mul hf X α (cnt t) hcG (C := C0) (m := m0)
        (fun W => hC0 W)
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (Vel 3))) (f := pdXV α (cnt t) f X) (g := G X)
      (v := EuclideanSpace.single j 1) i1 i2 i3
      (fun W _ => ((contDiff_slice hFS X).differentiable (by simp)) W)
      (fun W _ => ((contDiff_slice hG X).differentiable (by simp)) W)
    have e1 : ∫ W, pdXV α (cnt (j :: t)) f X W * G X W =
        -∫ W, pdXV α (cnt t) f X W * PhaseCalc.dd (eV j) G X W := by
      rw [hF]
      simp only [dd_eV_eq hFS, dd_eV_eq hG]
      rw [key, neg_neg]
    rw [e1, ih hG' hGb']
    have hperm : ddL (t.map eV) (PhaseCalc.dd (eV j) G) = ddL ((j :: t).map eV) G := by
      have e : ddL (t.map eV) (PhaseCalc.dd (eV j) G) = ddL ((t ++ [j]).map eV) G := by
        rw [List.map_append, ddL_append]; rfl
      rw [e]
      exact ddL_perm hG ((List.perm_append_singleton j t).map eV)
    rw [hperm, List.length_cons, pow_succ]
    ring

/-- Cauchy–Schwarz in `L²_V` (lower integrals). -/
theorem ofReal_sq_integral_mul_le {g h : Vel 3 → ℝ} (hg : Continuous g) (hh : Continuous h) :
    ENNReal.ofReal ((∫ W, g W * h W) ^ 2) ≤
      (∫⁻ W, ENNReal.ofReal (g W ^ 2)) * ∫⁻ W, ENNReal.ofReal (h W ^ 2) := by
  have hsq : ∀ x : ℝ, ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [Real.enorm_eq_ofReal_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.rpow_two]
  have h1 : ‖∫ W, g W * h W‖ₑ ≤ (∫⁻ W, ‖g W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (∫⁻ W, ‖h W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have e : ∀ W, ‖g W * h W‖ₑ = (‖g W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (‖h W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      intro W
      rw [enorm_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num
    simp_rw [e]
    exact ENNReal.lintegral_mul_norm_pow_le (hg.enorm.measurable.pow_const _).aemeasurable
      (hh.enorm.measurable.pow_const _).aemeasurable (by norm_num) (by norm_num) (by norm_num)
  rw [hsq]
  simp_rw [hsq]
  calc ‖∫ W, g W * h W‖ₑ ^ (2 : ℝ)
      ≤ ((∫⁻ W, ‖g W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ W, ‖h W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- Cauchy–Schwarz for a finite sum of products. -/
theorem ofReal_sq_integral_sum_le {ι : Type*} (s : Finset ι) (g h : ι → Vel 3 → ℝ)
    (hg : ∀ t, Continuous (g t)) (hh : ∀ t, Continuous (h t)) :
    ENNReal.ofReal ((∫ W, ∑ t ∈ s, g t W * h t W) ^ 2) ≤ (s.card : ℝ≥0∞) *
      ∑ t ∈ s, (∫⁻ W, ENNReal.ofReal (g t W ^ 2)) * ∫⁻ W, ENNReal.ofReal (h t W ^ 2) := by
  have hsq : ∀ x : ℝ, ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [Real.enorm_eq_ofReal_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.rpow_two]
  set x : ι → ℝ≥0∞ := fun t => (∫⁻ W, ‖g t W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (∫⁻ W, ‖h t W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hx : ∀ t, ∫⁻ W, ‖g t W * h t W‖ₑ ≤ x t := by
    intro t
    have e : ∀ W, ‖g t W * h t W‖ₑ = (‖g t W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (‖h t W‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      intro W
      rw [enorm_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num
    simp_rw [e]
    exact ENNReal.lintegral_mul_norm_pow_le ((hg t).enorm.measurable.pow_const _).aemeasurable
      ((hh t).enorm.measurable.pow_const _).aemeasurable (by norm_num) (by norm_num) (by norm_num)
  have h1 : ‖∫ W, ∑ t ∈ s, g t W * h t W‖ₑ ≤ ∑ t ∈ s, x t := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ W, ‖∑ t ∈ s, g t W * h t W‖ₑ ≤ ∫⁻ W, ∑ t ∈ s, ‖g t W * h t W‖ₑ :=
          lintegral_mono fun W => enorm_sum_le _ _
      _ = ∑ t ∈ s, ∫⁻ W, ‖g t W * h t W‖ₑ :=
          lintegral_finsetSum _ fun t _ => (((hg t).mul (hh t)).enorm).measurable
      _ ≤ _ := Finset.sum_le_sum fun t _ => hx t
  have hxx : ∀ t, x t ^ (2 : ℝ) = (∫⁻ W, ENNReal.ofReal (g t W ^ 2)) *
      ∫⁻ W, ENNReal.ofReal (h t W ^ 2) := by
    intro t
    simp_rw [hsq]
    simp only [x]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  rw [hsq]
  calc ‖∫ W, ∑ t ∈ s, g t W * h t W‖ₑ ^ (2 : ℝ) ≤ (∑ t ∈ s, x t) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ ≤ (s.card : ℝ≥0∞) ^ ((2 : ℝ) - 1) * ∑ t ∈ s, x t ^ (2 : ℝ) :=
        ENNReal.rpow_sum_le_const_mul_sum_rpow s x (by norm_num)
    _ = _ := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
        simp_rw [hxx]

/-- The `L²_V` norm of a finite combination. -/
theorem lint_sq_sum_le {ι : Type*} [Fintype ι] (c : ι → ℝ) (ψ : ι → Vel 3 → ℝ)
    (hψ : ∀ t, Continuous (ψ t)) {K : ℝ} (_hK0 : 0 ≤ K)
    (hK : ∀ t, ∫⁻ V, ENNReal.ofReal (ψ t V ^ 2) ≤ ENNReal.ofReal K) {E : ℝ≥0∞}
    (hc : ∀ t, ENNReal.ofReal (c t ^ 2) ≤ E) :
    ∫⁻ V, ENNReal.ofReal ((∑ t, c t * ψ t V) ^ 2) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * K) * E := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have h1 := lint_sum_le Finset.univ (fun t => n * c t ^ 2) ψ (fun t => by positivity) hψ
    (fun V => (∑ t, c t * ψ t V) ^ 2) (fun V => by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
        (f := fun t => c t * ψ t V)
      simp only [Finset.card_univ] at this
      refine this.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring)
  refine h1.trans ?_
  calc ∑ t, ENNReal.ofReal (n * c t ^ 2) * ∫⁻ V, ENNReal.ofReal (ψ t V ^ 2)
      ≤ ∑ _t : ι, ENNReal.ofReal n * E * ENNReal.ofReal K := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        gcongr
        · exact hc t
        · exact hK t
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          show (n ^ 2 * K) = n * (n * K) by ring, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        ring

/-- If `F` is continuous, then `∫⁻ V, ENNReal.ofReal ((F V + G V) ^ 2)` is bounded above by `2 *
(∫⁻ V, ENNReal.ofReal (F V ^ 2)) + 2 * ∫⁻ V, ENNReal.ofReal (G V ^ 2)`. -/
theorem lint_sq_add_le {F G : Vel 3 → ℝ} (hF : Continuous F) :
    ∫⁻ V, ENNReal.ofReal ((F V + G V) ^ 2) ≤
      2 * (∫⁻ V, ENNReal.ofReal (F V ^ 2)) + 2 * ∫⁻ V, ENNReal.ofReal (G V ^ 2) := by
  calc ∫⁻ V, ENNReal.ofReal ((F V + G V) ^ 2)
      ≤ ∫⁻ V, (2 * ENNReal.ofReal (F V ^ 2) + 2 * ENNReal.ofReal (G V ^ 2)) := by
        refine lintegral_mono fun V => ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (F V - G V)])
    _ = _ := by
        have hm : Measurable fun V => 2 * ENNReal.ofReal (F V ^ 2) :=
          (ENNReal.measurable_ofReal.comp ((hF.pow 2).measurable)).const_mul _
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]

end FMAux

namespace FMAux

open PhaseCalc

/-- If `g` is jointly smooth, then `B'.Dab Wt s a b g X` is continuous. -/
theorem cont_Dab_slice (B' : Background) (Wt : SpatialWeight) (s : ℝ) (a b : MI) {g : PhaseFn}
    (hg : Sm g) (X : Vel 3) : Continuous (B'.Dab Wt s a b g X) := by
  have hslice : Continuous (fun V : Vel 3 => (X, V)) :=
    (continuous_const (y := X)).prodMk (continuous_id (X := Vel 3))
  change Continuous ((fun q : Vel 3 × Vel 3 => B'.Dab Wt s a b g q.1 q.2) ∘
    (fun V : Vel 3 => (X, V)))
  exact (SpAux.continuous_Dab B' Wt s a b (f := g) hg).comp hslice

/-- If `0 ≤ s`, then there exists `C` such that for every `Y ∈ Metric.ball X₀ 1`, for every `W`,
the absolute value of `pdXV a 0 (B'.basis i s) Y W` is bounded above by `C * bracket W ^ (2 *
(a.abs + 2))`. -/
theorem basis_bound_X (B' : Background) (Wt : SpatialWeight) (i : Fin 5) {s : ℝ} (hs : 0 ≤ s)
    (X₀ : Vel 3) (a : MI) : ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      |pdXV a 0 (B'.basis i s) Y W| ≤ C * bracket W ^ (2 * (a.abs + 2)) := by
  obtain ⟨C, hC⟩ := basis_poly_bound B' Wt i hs X₀ a 0
  exact ⟨C, fun Y hY W => by simpa [miabs_zero] using hC Y hY W⟩

/-- If `0 ≤ s` and `f` belongs to the phase regularity class of spatial weight exponent `η`, then
`fun Y W => f Y W * B'.basis i s Y W` is smooth with spatial derivatives locally dominated by an
integrable velocity weight. -/
theorem LDX_basis (B' : Background) (Wt : SpatialWeight) (i : Fin 5) {s : ℝ} (hs : 0 ≤ s)
    {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) :
    LDX (fun Y W => f Y W * B'.basis i s Y W) :=
  LDX_mul hf (sm_basis B' i s) (basis_bound_X B' Wt i hs)

/-- If `0 ≤ s` and `f` belongs to the phase regularity class of spatial weight exponent `η`, then
`fun W => B'.Dab Wt s a 0 f X W * B'.Dab Wt s b 0 (B'.basis i s) X W` is integrable. -/
theorem integrable_Dab_mul (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) (i : Fin 5) (X : Vel 3) (a b : MI) :
    Integrable (fun W => B'.Dab Wt s a 0 f X W * B'.Dab Wt s b 0 (B'.basis i s) X W) := by
  obtain ⟨C, hC⟩ := basis_bound_X B' Wt i hs X b
  have hc : Continuous (fun W => pdXV b 0 (B'.basis i s) X W) := by
    have hS := sm_basis B' i s
    rw [pdXV_eq hS]
    exact (hS.ddLs _).continuous.comp (continuous_const.prodMk continuous_id)
  have h := (integrable_pdXV_mul hf X a 0 hc
    (fun W => hC X (Metric.mem_ball_self one_pos) W)).const_mul
    (Wt.φ X ^ a.abs * B'.Cs s X ^ MI.abs 0 * (Wt.φ X ^ b.abs * B'.Cs s X ^ MI.abs 0))
  refine h.congr (Filter.Eventually.of_forall fun W => ?_)
  simp only [Dab]; ring

/-- `φ₁^{|l|} ∂^l ⟨f, Φᵢ⟩_V = ⟨D_{l,0} f, Φᵢ⟩_V + Σ (lower order)` (Leibniz under the integral). -/
theorem coef_split (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {f : PhaseFn} (hf : IsPhaseRegular η f) (i : Fin 5) (l : List (Fin 3)) (X : Vel 3) :
    Wt.φ X ^ l.length * dXL l (Iv fun Y W => f Y W * B'.basis i s Y W) X =
      (∫ W, B'.Dab Wt s (cnt l) 0 f X W * B'.basis i s X W) +
      ∫ W, ∑ j : Fin (partsNR l).length, B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (B'.basis i s) X W := by
  have hfS : Sm f := hf.1
  have hΦ := sm_basis B' i s
  have hL := LDX_basis B' Wt i hs hf
  rw [hL.dXL_Iv, Iv, ← integral_const_mul]
  have hD0 : ∀ W, B'.Dab Wt s 0 0 (B'.basis i s) X W = B'.basis i s X W := fun W => by
    rw [Dab_zero]
  have i1 : Integrable (fun W => B'.Dab Wt s (cnt l) 0 f X W * B'.basis i s X W) := by
    have h := integrable_Dab_mul B' Wt hs hf i X (cnt l) 0
    simpa only [hD0] using h
  have i2 : Integrable (fun W => ∑ j : Fin (partsNR l).length,
      B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (B'.basis i s) X W) :=
    integrable_finsetSum _ fun j _ => integrable_Dab_mul B' Wt hs hf i X _ _
  have hS : Sm (fun Y W => f Y W * B'.basis i s Y W) := hfS.mul hΦ
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show Wt.φ X ^ l.length * ddL (l.map eX) (fun Y W => f Y W * B'.basis i s Y W) X W = _
  have hfW := contDiff_sliceX hfS W
  have hGW := contDiff_sliceX hΦ W
  rw [ddL_eX_slice hS]
  beta_reduce
  rw [dXL_mul hfW hGW, mul_add,
    ← Fin.sum_univ_fun_getElem (partsNR l)
      (fun p => dXL p.1 (fun Y => f Y W) X * dXL p.2 (fun Y => B'.basis i s Y W) X),
    Finset.mul_sum]
  congr 1
  · simp only [Dab, miabs_cnt, miabs_zero, pow_zero, mul_one, ← dXL_slice_eq hfS l X W]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hc := cnt_le_of_parts (List.getElem_mem j.2)
    simp only [Dab, miabs_zero, pow_zero, mul_one, ← dXL_slice_eq hfS _ X W,
      ← dXL_slice_eq hΦ _ X W]
    rw [← hc, pow_add]
    ring

end FMAux

namespace FMAux

open PhaseCalc

/-- If `m ≤ m'`, then `miPairs m` is contained in `miPairs m'`. -/
theorem miPairs_mono {m m' : ℕ} (h : m ≤ m') : miPairs m ⊆ miPairs m' := fun _ hp =>
  mem_miPairs.2 ((mem_miPairs.1 hp).trans h)

/-- The lower-order part of `φ₁^{|l|} ∂^l ⟨f, Φᵢ⟩_V` is bounded by `‖D^{<|l|} f‖_{L²_V}`. -/
theorem coef_rest_le (B' : Background) (Wt : SpatialWeight) (s : ℝ) (f : PhaseFn) {i : Fin 5}
    (l : List (Fin 3)) (X : Vel 3) {n : ℕ} (hl : l.length ≤ n) {K : ℝ} (_hK0 : 0 ≤ K)
    (hfS : Sm f) (hΦ : Sm (B'.basis i s))
    (hK : ∀ p ∈ miPairs n, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.basis i s) X V ^ 2) ≤
      ENNReal.ofReal K) :
    ENNReal.ofReal ((∫ W, ∑ j : Fin (partsNR l).length,
        B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X W *
          B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (B'.basis i s) X W) ^ 2) ≤
      ENNReal.ofReal (4 ^ l.length * K) * ∑ p ∈ miPairs (l.length - 1),
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2) := by
  set T := ∑ p ∈ miPairs (l.length - 1), ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)
  refine (ofReal_sq_integral_sum_le Finset.univ _ _
    (fun j => cont_Dab_slice B' Wt s _ 0 hfS X) (fun j => cont_Dab_slice B' Wt s _ 0 hΦ X)).trans ?_
  have hA : ∀ j : Fin (partsNR l).length, ∫⁻ V, ENNReal.ofReal
      (B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X V ^ 2) ≤ T := by
    intro j
    obtain ⟨-, -, h3⟩ := partsNR_spec l _ (List.getElem_mem j.2)
    have hmem : (cnt (partsNR l)[j.1].1, (0 : MI)) ∈ miPairs (l.length - 1) := by
      refine mem_miPairs.2 ?_
      rw [miabs_zero, miabs_cnt]; omega
    have h := Finset.single_le_sum (f := fun p : MI × MI => ∫⁻ V,
      ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)) (fun _ _ => zero_le) hmem
    exact h
  have hB : ∀ j : Fin (partsNR l).length, ∫⁻ V, ENNReal.ofReal
      (B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (B'.basis i s) X V ^ 2) ≤ ENNReal.ofReal K := by
    intro j
    have hc := cnt_le_of_parts (List.getElem_mem j.2)
    have hmem : (cnt (partsNR l)[j.1].2, (0 : MI)) ∈ miPairs n := by
      refine mem_miPairs.2 ?_
      show (cnt (partsNR l)[j.1].2).abs + MI.abs 0 ≤ n
      rw [miabs_zero]; omega
    exact hK (cnt (partsNR l)[j.1].2, 0) hmem
  have hN : (partsNR l).length * (partsNR l).length ≤ 4 ^ l.length := by
    have h := length_partsNR l
    rw [show 4 ^ l.length = 2 ^ l.length * 2 ^ l.length by rw [← mul_pow]; norm_num]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc (Finset.univ.card : ℝ≥0∞) * ∑ j : Fin (partsNR l).length, (∫⁻ V, ENNReal.ofReal
        (B'.Dab Wt s (cnt (partsNR l)[j.1].1) 0 f X V ^ 2)) * ∫⁻ V, ENNReal.ofReal
        (B'.Dab Wt s (cnt (partsNR l)[j.1].2) 0 (B'.basis i s) X V ^ 2)
      ≤ ((partsNR l).length : ℝ≥0∞) * ∑ _j : Fin (partsNR l).length, T * ENNReal.ofReal K := by
        rw [Finset.card_univ, Fintype.card_fin]
        gcongr with j
        · exact hA j
        · exact hB j
    _ = (((partsNR l).length * (partsNR l).length : ℕ) : ℝ≥0∞) * ENNReal.ofReal K * T := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ((4 ^ l.length : ℕ) : ℝ≥0∞) * ENNReal.ofReal K * T := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl

/-- The leading part: `|⟨D_{a,0} f, Φᵢ⟩_V|² ≤ ‖Φᵢ‖² ‖D_{a,0} f‖²`. -/
theorem coef_first_le (B' : Background) (Wt : SpatialWeight) (s : ℝ) {f : PhaseFn} {i : Fin 5}
    (a : MI) (X : Vel 3) {K : ℝ} (hfS : Sm f) (hΦ : Sm (B'.basis i s))
    (hK : ∫⁻ V, ENNReal.ofReal (B'.basis i s X V ^ 2) ≤ ENNReal.ofReal K) :
    ENNReal.ofReal ((∫ W, B'.Dab Wt s a 0 f X W * B'.basis i s X W) ^ 2) ≤
      ENNReal.ofReal K * ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s a 0 f X V ^ 2) := by
  refine (ofReal_sq_integral_mul_le (cont_Dab_slice B' Wt s a 0 hfS X)
    (contDiff_slice hΦ X).continuous).trans ?_
  rw [mul_comm]
  gcongr

/-- **Integration by parts in `V`**: `⟨D_{α,β} f, Φᵢ⟩_V = (−1)^{|β|} ⟨D_{α,0} f, D_{0,β}Φᵢ⟩_V`. -/
theorem ibp_Dab (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {f : PhaseFn} (hf : IsPhaseRegular η f) (i : Fin 5) (α β : MI) (X : Vel 3) :
    ∫ W, B'.Dab Wt s α β f X W * B'.basis i s X W =
      (-1) ^ β.abs * ∫ W, B'.Dab Wt s α 0 f X W * B'.Dab Wt s 0 β (B'.basis i s) X W := by
  have hΦ := sm_basis B' i s
  have hpd : ∀ l : List (Fin 3), ddL (l.map eV) (B'.basis i s) = pdXV 0 (cnt l) (B'.basis i s) := by
    intro l
    have h := ddL_eV_pdXV hΦ l 0 0
    rw [zero_add] at h
    rw [← h]; rfl
  have hGb : ∀ l : List (Fin 3), ∃ C : ℝ, ∃ m : ℕ, ∀ W,
      |ddL (l.map eV) (B'.basis i s) X W| ≤ C * bracket W ^ m := by
    intro l
    obtain ⟨C, hC⟩ := basis_poly_bound B' Wt i hs X 0 (cnt l)
    exact ⟨C, _, fun W => by rw [hpd]; exact hC X (Metric.mem_ball_self one_pos) W⟩
  have h := ibp_V hf X α (lX β) hΦ hGb
  rw [cnt_lX, length_lX, hpd, cnt_lX] at h
  simp only [Dab, miabs_zero, pow_zero, one_mul, mul_one]
  have e1 : ∀ W, Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs * pdXV α β f X W * B'.basis i s X W =
      (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) * (pdXV α β f X W * B'.basis i s X W) :=
    fun W => by ring
  have e2 : ∀ W, Wt.φ X ^ α.abs * pdXV α 0 f X W * (B'.Cs s X ^ β.abs *
      pdXV 0 β (B'.basis i s) X W) = (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) *
        (pdXV α 0 f X W * pdXV 0 β (B'.basis i s) X W) := fun W => by ring
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul, h]
  ring

end FMAux

namespace FMAux

open PhaseCalc

/-- If `α.abs = 0`, then `α` vanishes. -/
theorem MI_eq_zero {α : MI} (h : α.abs = 0) : α = 0 := by
  funext k
  have := (Finset.sum_eq_zero_iff.1 h) k (Finset.mem_univ k)
  simpa using this

/-- The pointwise expansion of the commutator `D_{α,β} P_M f − P_M D_{α,β} f`. -/
theorem comm_expand (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {f : PhaseFn} (hf : IsPhaseRegular η f) (α β : MI) (X V : Vel 3) :
    B'.Dab Wt s α β (B'.projMacro s f) X V - B'.projMacro s (B'.Dab Wt s α β f) X V =
      (∑ i, (∫ W, ∑ j : Fin (partsNR (lX α)).length,
          B'.Dab Wt s (cnt (partsNR (lX α))[j.1].1) 0 f X W *
            B'.Dab Wt s (cnt (partsNR (lX α))[j.1].2) 0 (B'.basis i s) X W) *
          B'.Dab Wt s 0 β (B'.basis i s) X V) +
      ((∑ q : Fin 5 × Fin (partsNR (lX α)).length,
        ((∫ W, B'.Dab Wt s (cnt (partsNR (lX α))[q.2.1].1) 0 f X W * B'.basis q.1 s X W) +
          ∫ W, ∑ j : Fin (partsNR (partsNR (lX α))[q.2.1].1).length,
            B'.Dab Wt s (cnt (partsNR (partsNR (lX α))[q.2.1].1)[j.1].1) 0 f X W *
              B'.Dab Wt s (cnt (partsNR (partsNR (lX α))[q.2.1].1)[j.1].2) 0
                (B'.basis q.1 s) X W) *
          B'.Dab Wt s (cnt (partsNR (lX α))[q.2.1].2) β (B'.basis q.1 s) X V) +
       (∑ i, (∫ W, B'.Dab Wt s α 0 f X W * B'.basis i s X W) *
          B'.Dab Wt s 0 β (B'.basis i s) X V -
        ∑ i, (∫ W, B'.Dab Wt s α β f X W * B'.basis i s X W) * B'.basis i s X V)) := by
  have hc : ∀ i, ContDiff ℝ ∞ (Iv fun Y W => f Y W * B'.basis i s Y W) := fun i =>
    (LDX_basis B' Wt i hs hf).contDiff
  have hPM : B'.projMacro s f = fun Y V => ∑ i,
      mulX (Iv fun Y W => f Y W * B'.basis i s Y W) (B'.basis i s) Y V := rfl
  have hsm : ∀ i, Sm (mulX (Iv fun Y W => f Y W * B'.basis i s Y W) (B'.basis i s)) :=
    fun i => (sm_basis B' i s).mulX (hc i)
  rw [hPM, Dab_finsum B' Wt s Finset.univ hsm]
  simp_rw [Dab_mulX_eq B' Wt s (hc _) (sm_basis B' _ s) α β X V]
  have hsplit := fun i l => coef_split B' Wt hs hf i l X
  rw [← length_lX α] at *
  simp_rw [hsplit]
  rw [cnt_lX]
  show _ - ∑ i, (∫ W, B'.Dab Wt s α β f X W * B'.basis i s X W) * B'.basis i s X V = _
  rw [Fintype.sum_prod_type]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

end FMAux

namespace FMAux

open PhaseCalc

/-- The nonnegative extended-real value of `(a + b) ^ 2` is bounded above by `2 * ENNReal.ofReal
(a ^ 2) + 2 * ENNReal.ofReal (b ^ 2)`. -/
theorem ofReal_sq_add_le (a b : ℝ) :
    ENNReal.ofReal ((a + b) ^ 2) ≤ 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b)])

end FMAux

end Background

end KineticTheory.Implosion
