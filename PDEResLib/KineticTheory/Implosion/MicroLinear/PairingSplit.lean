import PDEResLib.KineticTheory.Implosion.MicroLinear.ProjTransport
import PDEResLib.KineticTheory.Implosion.Spaces.ProjMacroRegular

/-!
# Splitting the `L_mic` pairing (BCGJVY (6.7a), Theorem 6.3): regularity of the pieces

For a regular family `g`, the four parts of `(∂_s − L_mic) g` (BCGJVY (6.7a), corrected `L_mic`)

  `(∂_s + T + d_M − (3/2)c̄_v) g`,  `ε_s⁻¹ L_M g`,  `P_M[V·∇_X g]`,  `P_M[d̃_M g]`

must have finite `Y_η` norms of all weighted derivatives for the pairing `⟨·, g⟩_{Y^k_η}` to be
additive on them. This file proves it for the three parts that do not involve the collision
operator (`isPhaseRegular_transportPart`, `isPhaseRegular_projMacro_freeTransport`,
`isPhaseRegular_projMacro_dMtilde`) and derives the splitting of `Lmic_pairing_split`
(`Theorem63.lean`) **under the hypothesis** that `L_M g(s)` is smooth with finite `Y_η` norms of
`D_{α,β}L_M g(s)`, `|α| + |β| ≤ k` (`Lmic_pairing_split_of_linColl`).

That hypothesis follows from the interface field `CollisionOperator.gamma_continuous` (added
2026-11-17): `Background.YNormSq_Dab_linColl_lt_top` (`Calculus/CollisionWeighted.lean`); the
splitting is closed in `Lmic_pairing_split` (`Theorem63.lean`). (With only `schwartz` and
`schwartz_continuous` it was not derivable: `L_M g` carries the growing factor `M₁^{−1/2}`.)

Phase-regularity is closed under sums, `∂_{Xᵢ}`, multiplication by `Vᵢ`, the scaling field
`a X·∇_X + b V·∇_V`, the time derivative of a regular family, and multiplication by a symbol of
polynomial order in `V̊` (`isPhaseRegular_symMul`, from the Leibniz bound
`abs_Dab_mul_le_of_sym`). The additivity of the pairing is `CrossAux.YkInner_add`.

The regularity of `P_M h` is `PMReg.isPhaseRegular_projMacro'` (operator-independent;
`KineticTheory/Implosion/Spaces/ProjMacroRegular.lean`, moved from the Landau folder 2026-11-17).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

open PDEResLib (bracket bracket_le_one_add bracket_pos bracket_rpow_mono contDiff_bracket_rpow
  continuous_bracket measurable_ofReal_bracket norm_le_bracket one_le_bracket)

namespace KineticTheory.Implosion


namespace Background

namespace PairSplit

open PhaseCalc

/-! ### Phase regularity: algebra -/

/-- `fun q : Vel 3 × Vel 3 => bracket q.1 ^ η * bracket q.2 ^ m` is continuous. -/
theorem continuous_weight (η : ℝ) (m : ℕ) :
    Continuous fun q : Vel 3 × Vel 3 => bracket q.1 ^ η * bracket q.2 ^ m :=
  ((continuous_bracket.comp continuous_fst).rpow_const
    fun _ => Or.inl (bracket_pos _).ne').mul
    ((continuous_bracket.comp continuous_snd).pow m)

/-- `bracket X ^ η * bracket V ^ m` is nonnegative. -/
theorem weight_nonneg (η : ℝ) (m : ℕ) (X V : Vel 3) : 0 ≤ bracket X ^ η * bracket V ^ m :=
  mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (pow_nonneg (bracket_pos V).le _)

/-- If `g` is jointly smooth, then `fun q : Vel 3 × Vel 3 => pdXV α β g q.1 q.2` is continuous. -/
theorem continuous_pdXV {g : PhaseFn} (hg : Sm g) (α β : MI) :
    Continuous fun q : Vel 3 × Vel 3 => pdXV α β g q.1 q.2 := by
  have h : Sm (pdXV α β g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  exact h.continuous

private theorem continuous_const_mul_weight_sq (c η : ℝ) (m : ℕ)
    {g : PhaseFn} (hg : Sm g) (α β : MI) :
    Continuous (fun q : Vel 3 × Vel 3 =>
      c * (bracket q.1 ^ η * bracket q.2 ^ m * pdXV α β g q.1 q.2 ^ 2)) :=
  (continuous_const (y := c)).mul ((continuous_weight η m).mul ((continuous_pdXV hg α β).pow 2))

/-- The basic finiteness: `∫∫ c ⟨X⟩^{η'} ⟨V⟩^{m'} (∂^{α'}∂^{β'} g)² < ∞` for `η' ≤ η + 2|α'|`. -/
theorem fin_term {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (c : ℝ) (α β : MI) (m : ℕ)
    {η' : ℝ} (hη : η' ≤ η + 2 * α.abs) :
    ∫⁻ X, ∫⁻ V, ENNReal.ofReal (c * (bracket X ^ η' * bracket V ^ m * pdXV α β g X V ^ 2)) < ⊤ := by
  have e : ∀ (X : Vel 3) (V : Vel 3), ENNReal.ofReal (c * (bracket X ^ η' * bracket V ^ m *
      pdXV α β g X V ^ 2)) ≤
      ENNReal.ofReal |c| * ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket V ^ m *
        pdXV α β g X V ^ 2) := by
    intro X V
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : bracket X ^ η' * bracket V ^ m * pdXV α β g X V ^ 2 ≤
        bracket X ^ (η + 2 * α.abs) * bracket V ^ m * pdXV α β g X V ^ 2 := by
      have := bracket_rpow_mono (ξ := X) hη
      have : 0 ≤ bracket V ^ m * pdXV α β g X V ^ 2 :=
        mul_nonneg (pow_nonneg (bracket_pos V).le _) (sq_nonneg _)
      nlinarith
    have h0 : 0 ≤ bracket X ^ η' * bracket V ^ m * pdXV α β g X V ^ 2 :=
      mul_nonneg (weight_nonneg η' m X V) (sq_nonneg _)
    calc c * (bracket X ^ η' * bracket V ^ m * pdXV α β g X V ^ 2)
        ≤ |c| * (bracket X ^ η' * bracket V ^ m * pdXV α β g X V ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  refine lt_of_le_of_lt (lintegral_mono fun X => lintegral_mono fun V => e X V) ?_
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg.2 α β m)

/-- If `f` belongs to the phase regularity class of spatial weight exponent `η`, then `fun X V =>
c * f X V` belongs to the phase regularity class of spatial weight exponent `η`. -/
theorem isPhaseRegular_const_mul {η : ℝ} {f : PhaseFn} (hf : IsPhaseRegular η f) (c : ℝ) :
    IsPhaseRegular η (fun X V => c * f X V) := by
  refine ⟨contDiff_const.mul hf.1, fun α β m => ?_⟩
  have e : (fun X V => c * f X V) = c • f := rfl
  rw [e, pdXV_smul hf.1]
  have h := fin_term hf (c ^ 2) α β m le_rfl
  refine lt_of_le_of_lt (lintegral_mono fun X => lintegral_mono fun V => le_of_eq ?_) h
  simp only [Pi.smul_apply, smul_eq_mul]
  ring_nf

/-- If `g` belongs to the phase regularity class of spatial weight exponent `η`, then the spatial
partial derivative of `g` in direction `i` belongs to the phase regularity class of spatial weight
exponent `η`. -/
theorem isPhaseRegular_pdX {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (i : Fin 3) :
    IsPhaseRegular η (pdX i g) := by
  have hS : Sm g := hg.1
  refine ⟨by rw [pdX_eq hS]; exact hS.deriv _, fun α β m => ?_⟩
  rw [pdXV_pdX hg.1]
  have h := fin_term hg 1 (α + Pi.single i 1) β m (η' := η + 2 * α.abs) (by
    rw [abs_add_single]; push_cast; linarith)
  simpa only [one_mul] using h

/-- If `g` belongs to the phase regularity class of spatial weight exponent `η`, then `mulV i g`
belongs to the phase regularity class of spatial weight exponent `η`. -/
theorem isPhaseRegular_mulV {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (i : Fin 3) :
    IsPhaseRegular η (mulV i g) := by
  have hS : Sm g := hg.1
  refine ⟨hS.mulV i, fun α β m => ?_⟩
  rw [pdXV_mulV hg.1]
  set F : Fin 2 → PhaseFn := ![fun X V => 2 * (bracket X ^ (η + 2 * α.abs) * bracket V ^ (m + 2) *
      pdXV α β g X V ^ 2), fun X V => 2 * (β i : ℝ) ^ 2 * (bracket X ^ (η + 2 * α.abs) *
          bracket V ^ m *
      pdXV α (β - Pi.single i 1) g X V ^ 2)] with hF
  refine lintegral_lintegral_lt_top_of_sum_ml Finset.univ F (fun j => ?_) (fun j X V => ?_)
    (fun j _ => ?_) _ (fun X V => ?_)
  · fin_cases j
    · exact continuous_const_mul_weight_sq 2 (η + 2 * α.abs) (m + 2) hg.1 α β
    · exact continuous_const_mul_weight_sq (2 * (β i : ℝ) ^ 2) (η + 2 * α.abs) m
        hg.1 α (β - Pi.single i 1)
  · fin_cases j
    · exact mul_nonneg (by norm_num) (mul_nonneg (weight_nonneg _ _ X V) (sq_nonneg _))
    · exact mul_nonneg (by positivity) (mul_nonneg (weight_nonneg _ _ X V) (sq_nonneg _))
  · fin_cases j
    · exact fin_term hg 2 α β (m + 2) le_rfl
    · exact fin_term hg _ α _ m le_rfl
  · simp only [Fin.sum_univ_two, hF, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, mulV, Pi.smul_apply, smul_eq_mul]
    have hV : V i ^ 2 ≤ bracket V ^ 2 := by
      have h1 : |V i| ≤ ‖V‖ := by
        simpa using PiLp.norm_apply_le V i
      have h2 := norm_le_bracket V
      nlinarith [abs_nonneg (V i), sq_abs (V i)]
    have hw := weight_nonneg (η + 2 * α.abs) m X V
    have e : bracket X ^ (η + 2 * α.abs) * bracket V ^ (m + 2) =
        bracket X ^ (η + 2 * α.abs) * bracket V ^ m * bracket V ^ 2 := by ring
    rw [e]
    set a := pdXV α β g X V
    set b := pdXV α (β - Pi.single i 1) g X V
    set w := bracket X ^ (η + 2 * α.abs) * bracket V ^ m
    have h1 : w * (V i * a + (β i : ℝ) * b) ^ 2 ≤ w * (2 * (V i ^ 2 * a ^ 2) +
        2 * ((β i : ℝ) ^ 2 * b ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (V i * a - (β i : ℝ) * b)]) hw
    have h2 : w * (V i ^ 2 * a ^ 2) ≤ w * (bracket V ^ 2 * a ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV (sq_nonneg a)) hw
    nlinarith


/-! ### The scaling field and the transport operator -/

/-- If `g` is jointly smooth, then the spatial partial derivative of `pdXV α β g` in direction `j`
equals `pdXV (α + Pi.single j 1) β g`. -/
theorem pdX_pdXV {g : PhaseFn} (hg : Sm g) (α β : MI) (j : Fin 3) :
    pdX j (pdXV α β g) = pdXV (α + Pi.single j 1) β g := by
  have hS : Sm (pdXV α β g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  rw [pdX_eq hS, dd_eX_pdXV hg]

/-- If `g` is jointly smooth, then the velocity partial derivative of `pdXV α β g` in direction
`j` equals `pdXV α (β + Pi.single j 1) g`. -/
theorem pdV_pdXV {g : PhaseFn} (hg : Sm g) (α β : MI) (j : Fin 3) :
    pdV j (pdXV α β g) = pdXV α (β + Pi.single j 1) g := by
  have hS : Sm (pdXV α β g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  have h := ddL_eV_pdXV hg [j] α β
  rw [cnt_cons, cnt_nil, zero_add] at h
  rw [pdV_eq hS, ← h]
  rfl

/-- `(a X·∇_X + b V·∇_V) u = Σⱼ (a Xⱼ ∂_{Xⱼ} u + b Vⱼ ∂_{Vⱼ} u)`. -/
theorem sc_eq_sum {u : PhaseFn} (hu : Sm u) (a b : ℝ) (X V : Vel 3) :
    sc a b u X V = ∑ j, (a * X j * pdX j u X V + b * V j * pdV j u X V) := by
  have hL : Lr a b (X, V) = (a • X, b • V) := by simp [Lr]
  have hX : a • X = ∑ j : Fin 3, (a * X j) • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [vec_eq_sum X]
    simp [Finset.smul_sum, smul_smul]
  have hV : b • V = ∑ j : Fin 3, (b * V j) • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [vec_eq_sum V]
    simp [Finset.smul_sum, smul_smul]
  rw [sc, hL, fderiv_jt_apply hu, hX, hV]
  simp only [map_sum, map_smul, smul_eq_mul, pdX, pdV, ← Finset.sum_add_distrib]

/-- `(∑ i, t i) ^ 2` is bounded above by `Fintype.card ι * ∑ i, t i ^ 2`. -/
theorem sq_sum_le_card {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    (∑ i, t i) ^ 2 ≤ Fintype.card ι * ∑ i, t i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) t
  simpa [Finset.card_univ] using this

/-- If `g` belongs to the phase regularity class of spatial weight exponent `η`, then `sc a b g`
belongs to the phase regularity class of spatial weight exponent `η`. -/
theorem isPhaseRegular_sc {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (a b : ℝ) :
    IsPhaseRegular η (sc a b g) := by
  have hS : Sm g := hg.1
  refine ⟨hS.sc a b, fun α β m => ?_⟩
  have hpS : Sm (pdXV α β g) := by rw [pdXV_eq hS]; exact hS.ddLs _
  rw [pdXV_sc hS]
  set c := a * α.abs + b * β.abs
  set ι := Fin 3 ⊕ Fin 3 ⊕ Unit
  set t : ι → PhaseFn := fun i X V => Sum.elim (fun j => a * X j * pdXV (α + Pi.single j 1) β g X V)
    (Sum.elim (fun j => b * V j * pdXV α (β + Pi.single j 1) g X V)
      fun _ => c * pdXV α β g X V) i with ht
  let fX (j : Fin 3) : PhaseFn := fun X V =>
    7 * a ^ 2 * (bracket X ^ (η + 2 * (α + Pi.single j 1).abs) * bracket V ^ m *
      pdXV (α + Pi.single j 1) β g X V ^ 2)
  let fV (j : Fin 3) : PhaseFn := fun X V =>
    7 * b ^ 2 * (bracket X ^ (η + 2 * α.abs) * bracket V ^ (m + 2) *
      pdXV α (β + Pi.single j 1) g X V ^ 2)
  let fZ : PhaseFn := fun X V =>
    7 * c ^ 2 * (bracket X ^ (η + 2 * α.abs) * bracket V ^ m * pdXV α β g X V ^ 2)
  let F : ι → PhaseFn := Sum.elim fX (Sum.elim fV (fun _ => fZ))
  have hsum : ∀ X V, (sc a b (pdXV α β g) + c • pdXV α β g) X V = ∑ i, t i X V := by
    intro X V
    show sc a b (pdXV α β g) X V + c * pdXV α β g X V = _
    rw [sc_eq_sum hpS, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [ht, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      pdX_pdXV hS, pdV_pdXV hS]
    ring
  have hcard : (Fintype.card ι : ℝ) = 7 := by simp [ι]
  have hfX (j : Fin 3) : Continuous (fun p : Vel 3 × Vel 3 => fX j p.1 p.2) := by
    have h := continuous_const_mul_weight_sq (7 * a ^ 2) (η + 2 * (α + Pi.single j 1).abs) m
      (g := g) hS (α + Pi.single j 1) β
    dsimp only [fX]
    with_reducible
      exact h
  have hfV (j : Fin 3) : Continuous (fun p : Vel 3 × Vel 3 => fV j p.1 p.2) := by
    have h := continuous_const_mul_weight_sq (7 * b ^ 2) (η + 2 * α.abs) (m + 2)
      (g := g) hS α (β + Pi.single j 1)
    dsimp only [fV]
    with_reducible
      exact h
  have hfZ : Continuous (fun p : Vel 3 × Vel 3 => fZ p.1 p.2) := by
    have h := continuous_const_mul_weight_sq (7 * c ^ 2) (η + 2 * α.abs) m (g := g) hS α β
    dsimp only [fZ]
    with_reducible
      exact h
  have hcont (i : ι) : Continuous (fun p : Vel 3 × Vel 3 => F i p.1 p.2) := by
    rcases i with j | j | z
    · exact hfX j
    · exact hfV j
    · exact hfZ
  have hnonneg (i : ι) (X V : Vel 3) : 0 ≤ F i X V := by
    rcases i with j | j | z
    · change 0 ≤ fX j X V
      exact mul_nonneg (by positivity) (mul_nonneg (weight_nonneg _ _ X V) (sq_nonneg _))
    · change 0 ≤ fV j X V
      exact mul_nonneg (by positivity) (mul_nonneg (weight_nonneg _ _ X V) (sq_nonneg _))
    · change 0 ≤ fZ X V
      exact mul_nonneg (by positivity) (mul_nonneg (weight_nonneg _ _ X V) (sq_nonneg _))
  have hfinite (i : ι) : (∫⁻ X, ∫⁻ V, ENNReal.ofReal (F i X V)) < ⊤ := by
    rcases i with j | j | z
    · exact fin_term hg (7 * a ^ 2) (α + Pi.single j 1) β m le_rfl
    · exact fin_term hg (7 * b ^ 2) α (β + Pi.single j 1) (m + 2) le_rfl
    · exact fin_term hg (7 * c ^ 2) α β m le_rfl
  let G : PhaseFn := fun X V => bracket X ^ (η + 2 * α.abs) * bracket V ^ m *
    (sc a b (pdXV α β g) + c • pdXV α β g) X V ^ 2
  change (∫⁻ X, ∫⁻ V, ENNReal.ofReal (G X V)) < ⊤
  refine lintegral_lintegral_lt_top_of_sum_ml Finset.univ F hcont hnonneg
    (fun i _ => hfinite i) G (fun X V => ?_)
  · dsimp only [G]
    rw [hsum]
    have hw := weight_nonneg (η + 2 * α.abs) m X V
    have h1 := mul_le_mul_of_nonneg_left (sq_sum_le_card fun i => t i X V) hw
    rw [hcard, Finset.mul_sum, Finset.mul_sum] at h1
    refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
    have hJX := bracket_pos X
    have hJV := bracket_pos V
    rcases i with j | j | u
    · simp only [ht, F, fX, Sum.elim_inl]
      have hX : X j ^ 2 ≤ bracket X ^ 2 := by
        have h1 : |X j| ≤ ‖X‖ := by simpa using PiLp.norm_apply_le X j
        have h2 := norm_le_bracket X
        nlinarith [abs_nonneg (X j), sq_abs (X j)]
      have e : bracket X ^ (η + 2 * ((α + Pi.single j 1).abs : ℝ)) =
          bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket X ^ 2 := by
        rw [abs_add_single, ← Real.rpow_natCast (bracket X) 2, ← Real.rpow_add hJX]
        push_cast; ring_nf
      rw [e]
      set p := pdXV (α + Pi.single j 1) β g X V
      have : 0 ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (a ^ 2 * p ^ 2) :=
          by positivity
      calc bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (7 * (a * X j * p) ^ 2)
          = 7 * (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (a ^ 2 * p ^ 2)) * X j ^ 2 :=
              by
            ring
        _ ≤ 7 * (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (a ^ 2 * p ^ 2)) *
            bracket X ^ 2 := by
            gcongr
        _ = _ := by ring
    · simp only [ht, F, fV, Sum.elim_inl, Sum.elim_inr]
      have hV : V j ^ 2 ≤ bracket V ^ 2 := by
        have h1 : |V j| ≤ ‖V‖ := by simpa using PiLp.norm_apply_le V j
        have h2 := norm_le_bracket V
        nlinarith [abs_nonneg (V j), sq_abs (V j)]
      set p := pdXV α (β + Pi.single j 1) g X V
      have : 0 ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (b ^ 2 * p ^ 2) :=
          by positivity
      calc bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (7 * (b * V j * p) ^ 2)
          = 7 * (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (b ^ 2 * p ^ 2)) * V j ^ 2 :=
              by
            ring
        _ ≤ 7 * (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (b ^ 2 * p ^ 2)) *
            bracket V ^ 2 := by
            gcongr
        _ = _ := by ring
    · simp only [ht, F, fZ, Sum.elim_inr]
      exact le_of_eq (by ring)

/-- If `g` belongs to the phase regularity class of spatial weight exponent `η`, then
`freeTransport g` belongs to the phase regularity class of spatial weight exponent `η`. -/
theorem isPhaseRegular_freeTransport {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    IsPhaseRegular η (freeTransport g) := by
  rw [freeTransport_eq_mulV]
  exact isPhaseRegular_add (isPhaseRegular_add (isPhaseRegular_mulV (isPhaseRegular_pdX hg 0) 0)
    (isPhaseRegular_mulV (isPhaseRegular_pdX hg 1) 1))
    (isPhaseRegular_mulV (isPhaseRegular_pdX hg 2) 2)

/-- If `g` belongs to the phase regularity class of spatial weight exponent `η`, then
`B'.transport g` belongs to the phase regularity class of spatial weight exponent `η`. -/
theorem isPhaseRegular_transport (B' : Background) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) : IsPhaseRegular η (B'.transport g) := by
  have e : B'.transport g = fun X V => freeTransport g X V + sc B'.cx B'.cv g X V := by
    funext X V; rw [← SpAux.transport_sub_free B' hg.1]; ring
  rw [e]
  exact isPhaseRegular_add (isPhaseRegular_freeTransport hg) (isPhaseRegular_sc hg _ _)


/-! ### The time derivative and symbol multipliers -/

/-- If `IsRegularFamily η g`, then `fun X V => deriv (fun τ => g τ X V) s` belongs to the phase
regularity class of spatial weight exponent `η`. -/
theorem isPhaseRegular_dt {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) (s : ℝ) :
    IsPhaseRegular η (fun X V => deriv (fun τ => g τ X V) s) := by
  have hT : SmT g := hg.1
  have e : (fun X V => deriv (fun τ => g τ X V) s) = dt g s := rfl
  rw [e]
  refine ⟨(hT.dts s).slice s, fun α β m => ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun X => lintegral_mono fun V => ?_)
    (hg.2 |s| α β m 1)
  rw [pdXV_dt hT]
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun τ (_ : τ ∈ Icc (-|s|) |s|) =>
    ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket V ^ m *
      iteratedDeriv 1 (fun τ => pdXV α β (g τ) X V) τ ^ 2)) s ⟨neg_abs_le s, le_abs_self s⟩)
  simp only [iteratedDeriv_one]
  rfl

/-- `⟨V̊⟩ ≤ A_s ⟨V⟩` at fixed `s ≥ 0` (`C̄_s ≳_s 1`, `|Ū| ≲ C̄_s`). -/
theorem bracket_Vring_le (B : Background) {s : ℝ} (hs : 0 ≤ s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ X V, bracket (B.Vring s X V) ≤ A * bracket V := by
  obtain ⟨cs, hcs, hcsb⟩ := Landau.Implosion.PMReg.Cs_lower_fixed B hs
  obtain ⟨KU, hKU, hU⟩ := SpAux.Ubar_le B
  refine ⟨1 + KU + cs⁻¹, by positivity, fun X V => ?_⟩
  have hC := B.Cs_pos s X
  have hJ1 := one_le_bracket V
  have hJV := norm_le_bracket V
  have hUb := hU B ⟨rfl, rfl⟩ s X
  have h1 : ‖B.Vring s X V‖ ≤ ‖V‖ / B.Cs s X + KU := by
    rw [Background.Vring, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hC]
    calc (B.Cs s X)⁻¹ * ‖V - B.Ubar X‖ ≤ (B.Cs s X)⁻¹ * (‖V‖ + KU * B.Cs s X) := by
          gcongr
          exact (norm_sub_le _ _).trans (by linarith)
      _ = ‖V‖ / B.Cs s X + KU := by field_simp
  have h2 : ‖V‖ / B.Cs s X ≤ cs⁻¹ * bracket V := by
    rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hcs (hcsb X)) hJV (norm_nonneg _) (by positivity)
  calc bracket (B.Vring s X V) ≤ 1 + ‖B.Vring s X V‖ := bracket_le_one_add _
    _ ≤ 1 + KU + cs⁻¹ * bracket V := by linarith
    _ ≤ (1 + KU + cs⁻¹) * bracket V := by nlinarith

/-- **Multiplication by a symbol** of order `≲ ⟨V̊⟩^N` preserves phase regularity at fixed
`s ≥ 0` (Leibniz bound `abs_Dab_mul_le_of_sym`; `D_{α,β}` and `⟨X⟩^{|α|}∂^α_X∂^β_V` are comparable
at fixed `s`). -/
theorem isPhaseRegular_symMul {B : Background} {Wt : SpatialWeight}
    {m c : SymCalc.Idx → PhaseFn} (hc : SymCalc.ImpSym B Wt m c) {s : ℝ} (hs : 0 ≤ s)
    {Km : ℝ} {N : ℕ} (hm0 : ∀ X V, 0 ≤ m (B, s) X V)
    (hm : ∀ X V, m (B, s) X V ≤ Km * bracket (B.Vring s X V) ^ N)
    {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    IsPhaseRegular η (fun Y W => c (B, s) Y W * g Y W) := by
  have hadm : SpAux.Adm B (B, s) := ⟨⟨rfl, rfl⟩, hs⟩
  have hcS : Sm (c (B, s)) := hc.smooth (B, s) hadm
  have hgS : Sm g := hg.1
  have hcg : Sm (fun Y W => c (B, s) Y W * g Y W) := ContDiff.mul hcS hgS
  refine ⟨hcg, fun α β M => ?_⟩
  set n := α.abs + β.abs
  obtain ⟨K, hK0, hK⟩ := B.abs_Dab_mul_le_of_sym Wt hc α β
  obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
  obtain ⟨cs, hcs, hcsb⟩ := Landau.Implosion.PMReg.Cs_lower_fixed B hs
  obtain ⟨A, hA0, hA⟩ := bracket_Vring_le B hs
  have hKm : 0 ≤ Km := by
    have h1 := (hm0 0 0).trans (hm 0 0)
    have h2 : 0 < bracket (B.Vring s 0 0) ^ N := pow_pos (bracket_pos _) N
    by_contra h; push Not at h; nlinarith
  set E := ((cφ ^ α.abs * cs ^ β.abs) ^ 2)⁻¹
  set Ct := E * (K * (Km * A ^ N)) ^ 2 * (miPairs n).card
  set F : MI × MI → PhaseFn := fun q X V =>
    Ct * (bracket X ^ η * bracket V ^ (M + 2 * N) * B.Dab Wt s q.1 q.2 g X V ^ 2) with hF
  have hDreg : ∀ q : MI × MI, IsPhaseRegular η (B.Dab Wt s q.1 q.2 g) := fun q =>
    B.isPhaseRegular_Dab Wt hg hs q.1 q.2
  refine lintegral_lintegral_lt_top_of_sum_ml (miPairs n) F (fun q => ?_) (fun q X V => ?_)
    (fun q _ => ?_) _ (fun X V => ?_)
  · exact continuous_const.mul ((continuous_weight _ _).mul
      ((SpAux.continuous_Dab B Wt s q.1 q.2 hgS).pow 2))
  · exact mul_nonneg (by positivity) (mul_nonneg (weight_nonneg _ _ X V) (sq_nonneg _))
  · have h := fin_term (hDreg q) Ct 0 0 (M + 2 * N) (η' := η) (by simp [FMAux.miabs_zero])
    simpa only [pdXV_zero_ml, hF] using h
  · -- the pointwise bound
    have hJX := bracket_pos X
    have hJV := bracket_pos V
    set P := pdXV α β (fun Y W => c (B, s) Y W * g Y W) X V
    set D := B.Dab Wt s α β (fun Y W => c (B, s) Y W * g Y W) X V
    set S := ∑ q ∈ miPairs n, |B.Dab Wt s q.1 q.2 g X V|
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hD : D = Wt.φ X ^ α.abs * B.Cs s X ^ β.abs * P := rfl
    have hφX : cφ * bracket X ≤ Wt.φ X := (hφ X).1
    have hlow : cφ ^ α.abs * cs ^ β.abs * (bracket X ^ α.abs * |P|) ≤ |D| := by
      rw [hD, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (B.Cs_pos s X),
        abs_of_pos (lt_of_lt_of_le (by positivity) hφX)]
      have h1 : (cφ * bracket X) ^ α.abs ≤ Wt.φ X ^ α.abs := pow_le_pow_left₀ (by positivity) hφX _
      have h2 : cs ^ β.abs ≤ B.Cs s X ^ β.abs := pow_le_pow_left₀ hcs.le (hcsb X) _
      calc cφ ^ α.abs * cs ^ β.abs * (bracket X ^ α.abs * |P|)
          = (cφ * bracket X) ^ α.abs * cs ^ β.abs * |P| := by rw [mul_pow]; ring
        _ ≤ Wt.φ X ^ α.abs * B.Cs s X ^ β.abs * |P| :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity)
            (pow_nonneg (le_trans (by positivity) hφX) _)) (abs_nonneg _)
    have hup : |D| ≤ K * (Km * A ^ N) * bracket V ^ N * S := by
      refine (hK B ⟨rfl, rfl⟩ s hs g hgS X V).trans ?_
      have hmV : m (B, s) X V ≤ Km * A ^ N * bracket V ^ N := by
        refine (hm X V).trans ?_
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos _).le (hA X V) N) hKm
      calc K * m (B, s) X V * S ≤ K * (Km * A ^ N * bracket V ^ N) * S := by gcongr
        _ = _ := by ring
    have hS2 : S ^ 2 ≤ (miPairs n).card * ∑ q ∈ miPairs n, B.Dab Wt s q.1 q.2 g X V ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (miPairs n) (fun _ => (1 : ℝ))
        (fun q => |B.Dab Wt s q.1 q.2 g X V|)
      simpa [sq_abs] using this
    have hc0 : 0 < cφ ^ α.abs * cs ^ β.abs := by positivity
    have hP2 : bracket X ^ (2 * α.abs) * P ^ 2 ≤ E * D ^ 2 := by
      have h1 := mul_self_le_mul_self (by positivity) hlow
      have e1 : |D| * |D| = D ^ 2 := by rw [← sq, sq_abs]
      have e2 : cφ ^ α.abs * cs ^ β.abs * (bracket X ^ α.abs * |P|) *
          (cφ ^ α.abs * cs ^ β.abs * (bracket X ^ α.abs * |P|)) =
          (cφ ^ α.abs * cs ^ β.abs) ^ 2 * ((bracket X ^ α.abs) ^ 2 * P ^ 2) := by
        rw [← sq_abs P]; ring
      rw [e1, e2] at h1
      rw [show E = ((cφ ^ α.abs * cs ^ β.abs) ^ 2)⁻¹ from rfl, le_inv_mul_iff₀ (by positivity),
        pow_mul']
      exact h1
    have hD2 : D ^ 2 ≤ (K * (Km * A ^ N)) ^ 2 * bracket V ^ (2 * N) * S ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hup 2
      rw [sq_abs] at h1
      refine h1.trans (le_of_eq ?_)
      ring
    have ew : bracket X ^ (η + 2 * (α.abs : ℝ)) = bracket X ^ η * bracket X ^ (2 * α.abs) := by
      rw [Real.rpow_add hJX, ← Real.rpow_natCast]; push_cast; ring_nf
    rw [ew]
    have hw : 0 ≤ bracket X ^ η * bracket V ^ M := weight_nonneg η M X V
    have hE0 : 0 ≤ E := by positivity
    calc bracket X ^ η * bracket X ^ (2 * α.abs) * bracket V ^ M * P ^ 2
        = (bracket X ^ η * bracket V ^ M) * (bracket X ^ (2 * α.abs) * P ^ 2) := by ring
      _ ≤ (bracket X ^ η * bracket V ^ M) * (E * ((K * (Km * A ^ N)) ^ 2 * bracket V ^ (2 * N) *
            ((miPairs n).card * ∑ q ∈ miPairs n, B.Dab Wt s q.1 q.2 g X V ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (hP2.trans (mul_le_mul_of_nonneg_left
            (hD2.trans ?_) hE0)) hw
          exact mul_le_mul_of_nonneg_left hS2 (by positivity)
      _ = ∑ q ∈ miPairs n, F q X V := by
          simp only [hF, ← Finset.mul_sum, pow_add, Ct]
          ring


/-! ### The pieces of `(∂_s − L_mic) g` -/

/-- The transport part `(∂_s + T + d_M − (3/2)c̄_v) g` is phase regular. -/
theorem isPhaseRegular_transportPart (B : Background) (Wt : SpatialWeight) {η : ℝ}
    {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) {s : ℝ} (hs : 0 ≤ s) :
    IsPhaseRegular η (fun X V => deriv (fun τ => g τ X V) s + B.transport (g s) X V +
      (B.dM s X V - 3 / 2 * B.cv) * g s X V) := by
  have hgs := hg.isPhaseRegular s
  have hr : 0 ≤ B.r := by have := B.P.one_lt_r; simp only [Background.r]; positivity
  have hdM : IsPhaseRegular η (fun Y W => B.dM s Y W * g s Y W) :=
    isPhaseRegular_symMul (m := fun j X V => bracket X ^ (-B.r) * bracket (j.1.Vring j.2 X V) ^ 3)
      (B.sym_dM Wt) hs (Km := 1) (N := 3) (fun X V => by
        dsimp only
        exact mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _)
          (pow_nonneg (bracket_pos _).le _)) (fun X V => by
        dsimp only
        rw [one_mul]
        exact mul_le_of_le_one_left (pow_nonneg (bracket_pos _).le _)
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by linarith))) hgs
  have e : (fun X V => deriv (fun τ => g τ X V) s + B.transport (g s) X V +
      (B.dM s X V - 3 / 2 * B.cv) * g s X V) = fun X V =>
      (deriv (fun τ => g τ X V) s + B.transport (g s) X V) +
        (B.dM s X V * g s X V + (-(3 / 2 * B.cv)) * g s X V) := by
    funext X V; ring
  rw [e]
  exact isPhaseRegular_add (isPhaseRegular_add (isPhaseRegular_dt hg s)
    (isPhaseRegular_transport B hgs)) (isPhaseRegular_add hdM (isPhaseRegular_const_mul hgs _))

/-- If `h` belongs to the phase regularity class of spatial weight exponent `η` and `0 ≤ s`, then
`fun X V => B.dMtilde s X V * h X V` belongs to the phase regularity class of spatial weight
exponent `η`. -/
theorem isPhaseRegular_dMtilde_mul (B : Background) (Wt : SpatialWeight) {η : ℝ} {h : PhaseFn}
    (hh : IsPhaseRegular η h) {s : ℝ} (hs : 0 ≤ s) :
    IsPhaseRegular η (fun X V => B.dMtilde s X V * h X V) := by
  obtain ⟨c, Kc, hc, hKc, hb⟩ := SpAux.Cs_bounds B
  exact isPhaseRegular_symMul
    (m := fun j X V => j.1.Cs j.2 X * (bracket X)⁻¹ * bracket (j.1.Vring j.2 X V) ^ 3)
    (B.sym_dMtilde Wt) hs (Km := Kc) (N := 3)
    (fun X V => by
      dsimp only
      exact mul_nonneg (mul_nonneg (B.Cs_pos s X).le (inv_nonneg.2 (bracket_pos X).le))
        (pow_nonneg (bracket_pos _).le _))
    (fun X V => by
      dsimp only
      have hC := (hb B ⟨rfl, rfl⟩ s X).2 hs
      have hJ : (bracket X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_bracket X)
      have h0 := B.Cs_pos s X
      have h3 : 0 ≤ bracket (B.Vring s X V) ^ 3 := by
        have := bracket_pos (B.Vring s X V); positivity
      have : B.Cs s X * (bracket X)⁻¹ ≤ Kc := by
        calc B.Cs s X * (bracket X)⁻¹ ≤ B.Cs s X * 1 := by gcongr
          _ ≤ Kc := by linarith
      exact mul_le_mul_of_nonneg_right this h3) hh

/-- `P_M` is linear on functions with Schwartz slices. -/
theorem projMacro_sub (B : Background) {η : ℝ} {F G : PhaseFn} (hF : IsPhaseRegular η F)
    (hG : IsPhaseRegular η G) (s : ℝ) (X V : Vel 3) :
    B.projMacro s (fun Y W => F Y W - G Y W) X V =
      B.projMacro s F X V - B.projMacro s G X V := by
  unfold Background.projMacro pairV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  congr 1
  rw [← integral_sub (B.integrable_mul_basis_of_schwartz (hF.schwartzFn X) i s X)
    (B.integrable_mul_basis_of_schwartz (hG.schwartzFn X) i s X)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W => by simp only; ring)

/-! ### Additivity of the pairing -/

end PairSplit

namespace CrossAux

open PhaseCalc PairSplit

/-- **Additivity of the `Y^k_η` pairing** in the first argument, for summands with finite `Y_η`
norms of all `D_{a,b}`, `|a| + |b| ≤ k`. -/
theorem YkInner_add (Wt : SpatialWeight) (B' : Background) (s ν : ℝ) (k : ℕ) {η : ℝ}
    {f₁ f₂ g : PhaseFn}
    (h₁ : Sm f₁) (h₂ : Sm f₂) (hg : IsPhaseRegular η g) (hs : 0 ≤ s)
    (y₁ : ∀ p ∈ miPairs k, YNormSq η (B'.Dab Wt s p.1 p.2 f₁) < ⊤)
    (y₂ : ∀ p ∈ miPairs k, YNormSq η (B'.Dab Wt s p.1 p.2 f₂) < ⊤) :
    B'.YkInner Wt s ν k η (fun X V => f₁ X V + f₂ X V) g =
      B'.YkInner Wt s ν k η f₁ g + B'.YkInner Wt s ν k η f₂ g := by
  unfold YkInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mul_add]
  congr 1
  set Dg := B'.Dab Wt s p.1 p.2 g
  have hgD : YNormSq η Dg < ⊤ := YNormSq_lt_top_ml (B'.isPhaseRegular_Dab Wt hg hs p.1 p.2)
  have hDgc : Continuous fun q : Vel 3 × Vel 3 => Dg q.1 q.2 :=
    SpAux.continuous_Dab B' Wt s p.1 p.2 hg.1
  have hadd : ∀ X V, B'.Dab Wt s p.1 p.2 (fun X V => f₁ X V + f₂ X V) X V =
      B'.Dab Wt s p.1 p.2 f₁ X V + B'.Dab Wt s p.1 p.2 f₂ X V := by
    intro X V
    have := PhaseCalc.pdXV_add h₁ h₂ p.1 p.2
    simp only [Dab]
    rw [show (fun X V => f₁ X V + f₂ X V) = f₁ + f₂ from rfl, this]
    simp only [Pi.add_apply]; ring
  -- the generic facts for one summand
  have key : ∀ f : PhaseFn, Sm f → YNormSq η (B'.Dab Wt s p.1 p.2 f) < ⊤ →
      (∀ᵐ X, Integrable fun V => B'.Dab Wt s p.1 p.2 f X V * Dg X V) ∧
      Integrable fun X => bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2 f X V * Dg X V := by
    intro f hf hy
    set D := B'.Dab Wt s p.1 p.2 f
    have hDc : Continuous fun q : Vel 3 × Vel 3 => D q.1 q.2 :=
      SpAux.continuous_Dab B' Wt s p.1 p.2 hf
    have hm : ∀ F : PhaseFn, (Continuous fun q : Vel 3 × Vel 3 => F q.1 q.2) →
        Measurable fun X => ∫⁻ V, ENNReal.ofReal (F X V ^ 2) := fun F hF =>
      (ENNReal.measurable_ofReal.comp (hF.pow 2).measurable).lintegral_prod_right'
    have hfinX : ∀ F : PhaseFn, (Continuous fun q : Vel 3 × Vel 3 => F q.1 q.2) →
        YNormSq η F < ⊤ → ∀ᵐ X, ∫⁻ V, ENNReal.ofReal (F X V ^ 2) < ⊤ := by
      intro F hF hy
      have h := ae_lt_top ((measurable_ofReal_bracket η).mul (hm F hF)) hy.ne
      refine h.mono fun X hX => ?_
      have hJ : ENNReal.ofReal (bracket X ^ η) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (bracket_pos X) _)).ne'
      exact ENNReal.lt_top_of_mul_ne_top_right hX.ne hJ
    have hpt : ∀ X V, ‖D X V * Dg X V‖ₑ ≤
        ENNReal.ofReal (D X V ^ 2) + ENNReal.ofReal (Dg X V ^ 2) := by
      intro X V
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|D X V| - |Dg X V|), sq_abs (D X V), sq_abs (Dg X V),
        abs_nonneg (D X V), abs_nonneg (Dg X V)]
    have hmV : ∀ X, Measurable fun V => ENNReal.ofReal (D X V ^ 2) := fun X =>
      ENNReal.measurable_ofReal.comp ((hDc.pow 2).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hsplit : ∀ X, ∫⁻ V, ‖D X V * Dg X V‖ₑ ≤
        (∫⁻ V, ENNReal.ofReal (D X V ^ 2)) + ∫⁻ V, ENNReal.ofReal (Dg X V ^ 2) := fun X =>
      (lintegral_mono fun V => hpt X V).trans (le_of_eq (lintegral_add_left (hmV X) _))
    have hcV : ∀ X, Continuous fun V => D X V * Dg X V := fun X =>
      ((hDc.mul hDgc).comp (continuous_const.prodMk continuous_id) : _)
    refine ⟨((hfinX D hDc hy).and (hfinX Dg hDgc hgD)).mono fun X hX =>
      ⟨(hcV X).aestronglyMeasurable, (hsplit X).trans_lt (ENNReal.add_lt_top.2 hX)⟩, ?_⟩
    refine ⟨?_, ?_⟩
    · have hsm : StronglyMeasurable fun X => ∫ V, D X V * Dg X V :=
        (hDc.mul hDgc).stronglyMeasurable.integral_prod_right'
      exact ((contDiff_bracket_rpow η).continuous.aestronglyMeasurable).mul
        hsm.aestronglyMeasurable
    · unfold HasFiniteIntegral
      calc ∫⁻ X, ‖bracket X ^ η * ∫ V, D X V * Dg X V‖ₑ
          ≤ ∫⁻ X, (ENNReal.ofReal (bracket X ^ η) * (∫⁻ V, ENNReal.ofReal (D X V ^ 2)) +
              ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (Dg X V ^ 2)) := by
            refine lintegral_mono fun X => ?_
            rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg
              (bracket_pos X).le _), ← mul_add]
            gcongr
            exact (enorm_integral_le_lintegral_enorm _).trans (hsplit X)
        _ = YNormSq η D + YNormSq η Dg := by
            unfold YNormSq
            exact lintegral_add_left (f := fun X => ENNReal.ofReal (bracket X ^ η) *
              ∫⁻ V, ENNReal.ofReal (D X V ^ 2)) ((measurable_ofReal_bracket η).mul (hm D hDc)) _
        _ < ⊤ := ENNReal.add_lt_top.2 ⟨hy, hgD⟩
  obtain ⟨a₁, i₁⟩ := key f₁ h₁ (y₁ p hp)
  obtain ⟨a₂, i₂⟩ := key f₂ h₂ (y₂ p hp)
  rw [← integral_add i₁ i₂]
  refine integral_congr_ae ((a₁.and a₂).mono fun X hX => ?_)
  simp only [hadd, add_mul]
  rw [integral_add hX.1 hX.2, mul_add]

end CrossAux

namespace PairSplit

open PhaseCalc

/-- `YNormSq η (fun X V => c * u X V)` equals `ENNReal.ofReal (c ^ 2) * YNormSq η u`. -/
theorem YNormSq_const_mul (η c : ℝ) (u : PhaseFn) :
    YNormSq η (fun X V => c * u X V) = ENNReal.ofReal (c ^ 2) * YNormSq η u := by
  unfold YNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun X => ?_
  have h : ∫⁻ V, ENNReal.ofReal ((c * u X V) ^ 2) =
      ENNReal.ofReal (c ^ 2) * ∫⁻ V, ENNReal.ofReal (u X V ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun V => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg c), mul_pow]
  simp only [h]
  ring

/-- If `f` is jointly smooth, then `B'.YkInner Wt s ν k η (fun X V => c * f X V) g` equals `c *
B'.YkInner Wt s ν k η f g`. -/
theorem YkInner_const_mul_ps (Wt : SpatialWeight) (B' : Background) (s ν : ℝ) (k : ℕ) (η : ℝ)
    {f : PhaseFn} (hf : Sm f) (c : ℝ) (g : PhaseFn) :
    B'.YkInner Wt s ν k η (fun X V => c * f X V) g = c * B'.YkInner Wt s ν k η f g := by
  unfold YkInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [B'.Dab_const_mul_ml Wt s hf c, mul_assoc, integral_const_mul]
  have key : ∀ (F : Vel 3 → ℝ) (y : ℝ), c * (y * ∫ X, F X) = ∫ X, y * (c * F X) := by
    intro F y; rw [integral_const_mul, integral_const_mul]; ring
  rw [key, ← integral_const_mul]
  congr 1; funext X; ring

/-- **The splitting of `Lmic_pairing_split`** (`Theorem63.lean`), under the hypothesis that
`L_M g(s)` is smooth with finite `Y_η` norms of `D_{α,β} L_M g(s)`, `|α| + |β| ≤ k` (supplied
there by `contDiff_linColl_of_regular` and `YNormSq_Dab_linColl_lt_top`). -/
theorem Lmic_pairing_split_of_linColl (B : Background) (Q : CollisionOperator)
    (Wt : SpatialWeight) {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) {s : ℝ}
    (hs : 0 < s) (ε₀ ν : ℝ) (k : ℕ) (hLS : Sm (B.linColl Q s (g s)))
    (hLY : ∀ p ∈ miPairs k, YNormSq η (B.Dab Wt s p.1 p.2 (B.linColl Q s (g s))) < ⊤) :
    B.YkInner Wt s ν k η
        (fun X V => deriv (fun τ => g τ X V) s - B.Lmic Q ε₀ s (g s) X V) (g s) =
      B.YkInner Wt s ν k η (fun X V => deriv (fun τ => g τ X V) s + B.transport (g s) X V +
          (B.dM s X V - 3 / 2 * B.cv) * g s X V) (g s) -
        (B.eps Q ε₀ s)⁻¹ * B.YkInner Wt s ν k η (B.linColl Q s (g s)) (g s) -
        B.YkInner Wt s ν k η (B.projMacro s (freeTransport (g s))) (g s) +
        B.YkInner Wt s ν k η
          (B.projMacro s fun X V => B.dMtilde s X V * g s X V) (g s) := by
  have hgs := hg.isPhaseRegular s
  set A : PhaseFn := fun X V => deriv (fun τ => g τ X V) s + B.transport (g s) X V +
    (B.dM s X V - 3 / 2 * B.cv) * g s X V with hA
  set L := B.linColl Q s (g s)
  set P1 := B.projMacro s (freeTransport (g s))
  set P2 := B.projMacro s fun X V => B.dMtilde s X V * g s X V
  set e := (B.eps Q ε₀ s)⁻¹
  have hFT := isPhaseRegular_freeTransport hgs
  have hDT := isPhaseRegular_dMtilde_mul B Wt hgs hs.le
  have rA : IsPhaseRegular η A := isPhaseRegular_transportPart B Wt hg hs.le
  have r1 : IsPhaseRegular η P1 :=
    Landau.Implosion.PMReg.isPhaseRegular_projMacro' hFT B hs.le
  have r2 : IsPhaseRegular η P2 :=
    Landau.Implosion.PMReg.isPhaseRegular_projMacro' hDT B hs.le
  have rR : IsPhaseRegular η (fun X V => A X V + (P2 X V + (-1) * P1 X V)) :=
    isPhaseRegular_add rA (isPhaseRegular_add r2 (isPhaseRegular_const_mul r1 _))
  have yfin : ∀ {f : PhaseFn}, IsPhaseRegular η f → ∀ p ∈ miPairs k,
      YNormSq η (B.Dab Wt s p.1 p.2 f) < ⊤ := fun hf p _ =>
    YNormSq_lt_top_ml (B.isPhaseRegular_Dab Wt hf hs.le p.1 p.2)
  have hLc : ∀ p ∈ miPairs k, YNormSq η (B.Dab Wt s p.1 p.2 (fun X V => (-e) * L X V)) < ⊤ := by
    intro p hp
    have e1 : B.Dab Wt s p.1 p.2 (fun X V => (-e) * L X V) =
        fun X V => (-e) * B.Dab Wt s p.1 p.2 L X V := by
      funext X V; exact B.Dab_const_mul_ml Wt s hLS _ p.1 p.2 X V
    rw [e1, YNormSq_const_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hLY p hp)
  -- the pointwise decomposition
  have hpt : (fun X V => deriv (fun τ => g τ X V) s - B.Lmic Q ε₀ s (g s) X V) =
      fun X V => (A X V + (P2 X V + (-1) * P1 X V)) + (-e) * L X V := by
    funext X V
    simp only [Background.Lmic, hA, P1, P2, L, e]
    rw [projMacro_sub B hFT hDT s X V]
    ring
  have hRS : Sm (fun X V => A X V + (P2 X V + (-1) * P1 X V)) := rR.1
  have hAS : Sm A := rA.1
  have h2S : Sm P2 := r2.1
  have h21S : Sm (fun X V => P2 X V + (-1) * P1 X V) :=
    (isPhaseRegular_add r2 (isPhaseRegular_const_mul r1 _)).1
  have hLS' : Sm (fun X V => (-e) * L X V) := ContDiff.mul contDiff_const hLS
  have hPS : Sm (fun X V => (-1) * P1 X V) := ContDiff.mul contDiff_const r1.1
  rw [hpt, CrossAux.YkInner_add Wt B s ν k hRS hLS' hgs hs.le (yfin rR) hLc,
    CrossAux.YkInner_add Wt B s ν k hAS h21S hgs
      hs.le (yfin rA) (yfin (isPhaseRegular_add r2 (isPhaseRegular_const_mul r1 _))),
    CrossAux.YkInner_add Wt B s ν k h2S hPS hgs hs.le (yfin r2)
      (yfin (isPhaseRegular_const_mul r1 _)),
    YkInner_const_mul_ps Wt B s ν k η hLS, YkInner_const_mul_ps Wt B s ν k η r1.1]
  ring

end PairSplit

end Background

end KineticTheory.Implosion
