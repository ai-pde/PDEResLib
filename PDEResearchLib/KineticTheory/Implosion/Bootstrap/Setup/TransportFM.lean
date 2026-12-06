import PDEResearchLib.KineticTheory.Implosion.Spaces.DerivDM
import PDEResearchLib.KineticTheory.Implosion.Spaces.ProjMacroAux

/-!
# The transport part of `F_M(w)` against the basis (auxiliary for `Bootstrap.lean`)

At a fixed point `(s, X)` and for a smooth macro field `w`,
`[∂_s + T + d_M − (3/2)c̄_v] F_M(w) · Φⱼ = M₁ · P` with `P` of polynomial growth in `V`
(`transportPart_FM_basis_eq_bs`), hence it is integrable in `V`
(`integrable_transportPart_FM_basis_aux_bs`).

The computation runs along the characteristic line `t ↦ (s + t, X + t(c̄_x X + V), V + t c̄_v V)`
(`ssDeriv_eq_line`): with `F_M(w) = Σᵢ cᵢ(w) pᵢ(V̊) M₁^{1/2}`,
`d/dt M₁^{1/2} = M₁^{1/2}(d_M − (3/2)c̄_v)` (definition of `d_M`), and
`d/dt V̊ = −C̄_s⁻² (d/dt C̄_s)(V − Ū) + C̄_s⁻¹(c̄_v V − ∇Ū (c̄_x X + V))` is polynomial in `V`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Implosion

/-- `pᵢ(v) = aᵢ + ⟪bᵢ, v⟫ + cᵢ|v|²` (the basis polynomials are quadratic). -/
theorem refPoly_quad_bs (i : Fin 5) :
    ∃ (a : ℝ) (b : Vel 3) (c : ℝ), ∀ v, refPoly i v = a + ⟪b, v⟫ + c * ‖v‖ ^ 2 := by
  fin_cases i
  · exact ⟨1, 0, 0, fun v => by simp [refPoly]⟩
  · exact ⟨0, √kappa • EuclideanSpace.single 0 (1 : ℝ), 0, fun v => by
      simp [refPoly, inner_smul_left, EuclideanSpace.inner_single_left]⟩
  · exact ⟨0, √kappa • EuclideanSpace.single 1 (1 : ℝ), 0, fun v => by
      simp [refPoly, inner_smul_left, EuclideanSpace.inner_single_left]⟩
  · exact ⟨0, √kappa • EuclideanSpace.single 2 (1 : ℝ), 0, fun v => by
      simp [refPoly, inner_smul_left, EuclideanSpace.inner_single_left]⟩
  · exact ⟨-3 / √6, 0, kappa / √6, fun v => by simp [refPoly]; ring⟩

/-- Continuous linear images of polynomially growing functions grow polynomially. -/
theorem PolyGrowth.clm_comp_bs {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {G : Vel 3 → E}
    (hG : PolyGrowth G) : PolyGrowth (fun v => L (G v)) := by
  obtain ⟨C, k, hC, h⟩ := hG.exists_nonneg
  refine ⟨L.continuous.comp hG.1, ‖L‖ * C, k, fun v => ?_⟩
  calc ‖L (G v)‖ ≤ ‖L‖ * ‖G v‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * (1 + ‖v‖) ^ k) := mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)
    _ = ‖L‖ * C * (1 + ‖v‖) ^ k := by ring

/-- The coordinate `cᵢ` of (3.13) as a continuous linear functional. -/
def fmCoefL_bs (i : Fin 5) : (Vel 3 × ℝ × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Background.fmCoef w i
      map_add' := by intro x y; fin_cases i <;> simp [Background.fmCoef] <;> ring
      map_smul' := by intro r x; fin_cases i <;> simp [Background.fmCoef] <;> ring }

/-- The derivative along the characteristic line is the self-similar transport derivative. -/
theorem hasDerivAt_ssDeriv_line_bs {f : ℝ → Vel 3 → Vel 3 → ℝ} {s : ℝ} {X V : Vel 3}
    (cx cv : ℝ) (hf : DifferentiableAt ℝ (unc3 f) (s, X, V)) :
    HasDerivAt (fun t => f (s + t) (X + t • (cx • X + V)) (V + t • (cv • V)))
      (ssDeriv cx cv f s X V) 0 := by
  rw [ssDeriv_eq hf.hasFDerivAt]
  have hγ : HasDerivAt (fun t : ℝ => (s + t, X + t • (cx • X + V), V + t • (cv • V)))
      ((1 : ℝ), cx • X + V, cv • V) 0 :=
    (hasDerivAt_shift s).prodMk ((hasDerivAt_line X _).prodMk (hasDerivAt_line V _))
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)

namespace Background

variable (B : Background)

/-- `C̄` along a line in `(s, X)`. -/
theorem hasDerivAt_Cs_line_bs (s : ℝ) (X ξ : Vel 3) :
    HasDerivAt (fun t : ℝ => B.Cs (s + t) (X + t • ξ))
      (fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, ξ)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => (s + t, X + t • ξ)) ((1 : ℝ), ξ) 0 :=
    (hasDerivAt_shift s).prodMk (hasDerivAt_line X ξ)
  have h := (B.hasFDerivAt_Cs s X).comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h

/-- `V̊` along a line in `(s, X, V)`. -/
theorem hasDerivAt_Vring_line_bs (s : ℝ) (X V ξ ζ : Vel 3) :
    HasDerivAt (fun t : ℝ => B.Vring (s + t) (X + t • ξ) (V + t • ζ))
      ((-(fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, ξ) / B.Cs s X ^ 2)) •
          (V - B.Ubar X) + (B.Cs s X)⁻¹ • (ζ - fderiv ℝ B.Ubar X ξ)) 0 := by
  have hC := B.hasDerivAt_Cs_line_bs s X ξ
  have hC0 : B.Cs (s + 0) (X + (0 : ℝ) • ξ) ≠ 0 := by simpa using (B.Cs_pos s X).ne'
  have hU : HasDerivAt (fun t : ℝ => B.Ubar (X + t • ξ)) (fderiv ℝ B.Ubar X ξ) 0 := by
    have h := ((B.contDiff_Ubar.differentiable (by simp) X).hasFDerivAt).comp_hasDerivAt_of_eq
      0 (hasDerivAt_line X ξ) (by simp)
    exact h
  have hW := (hasDerivAt_line V ζ).sub hU
  have h := (hC.inv hC0).smul hW
  unfold Vring
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply, Pi.sub_apply, add_zero, zero_smul, neg_div]
  abel

/-- `log M₁` along the characteristic line: its derivative is `2(d_M − (3/2)c̄_v)`. -/
theorem hasDerivAt_logM1_ss_bs (s : ℝ) (X V : Vel 3) :
    HasDerivAt (fun t : ℝ => Real.log (B.M1 (s + t) (X + t • (B.cx • X + V))
      (V + t • (B.cv • V)))) (2 * (B.dM s X V - 3 / 2 * B.cv)) 0 := by
  have hdiff : DifferentiableAt ℝ (unc3 fun τ Y W => Real.log (B.M1 τ Y W)) (s, X, V) := by
    have h : ContDiff ℝ ∞ (unc3 fun τ Y W => Real.log (B.M1 τ Y W)) :=
      B.contDiff_M1.log fun p => (B.M1_pos p.1 p.2.1 p.2.2).ne'
    exact h.differentiable (by simp) _
  refine (hasDerivAt_ssDeriv_line_bs B.cx B.cv hdiff).congr_deriv ?_
  simp only [dM, transport, ssDeriv, add_comm V]
  ring

/-- `M₁^{1/2}` along the characteristic line. -/
theorem hasDerivAt_sqrtM1_ss_bs (s : ℝ) (X V : Vel 3) :
    HasDerivAt (fun t : ℝ => √(B.M1 (s + t) (X + t • (B.cx • X + V)) (V + t • (B.cv • V))))
      (√(B.M1 s X V) * (B.dM s X V - 3 / 2 * B.cv)) 0 := by
  have e : ∀ x : ℝ, 0 < x → √x = Real.exp (Real.log x * (1 / 2)) := fun x hx => by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  have hf : (fun t : ℝ => √(B.M1 (s + t) (X + t • (B.cx • X + V)) (V + t • (B.cv • V)))) =
      fun t => Real.exp (Real.log (B.M1 (s + t) (X + t • (B.cx • X + V))
        (V + t • (B.cv • V))) * (1 / 2)) := funext fun t => e _ (B.M1_pos _ _ _)
  rw [hf]
  refine ((B.hasDerivAt_logM1_ss_bs s X V).mul_const (1 / 2)).exp.congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [← e _ (B.M1_pos s X V)]
  ring

/-- The basis function `Φᵢ` along the characteristic line, with `pᵢ = a + ⟪b, ·⟫ + c|·|²`. -/
theorem hasDerivAt_basis_ss_bs (s : ℝ) (X V : Vel 3) (i : Fin 5) {a c : ℝ} {b : Vel 3}
    (hp : ∀ v, refPoly i v = a + ⟪b, v⟫ + c * ‖v‖ ^ 2) :
    HasDerivAt (fun t : ℝ => B.basis i (s + t) (X + t • (B.cx • X + V)) (V + t • (B.cv • V)))
      ((⟪b, (-(fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, B.cx • X + V) /
          B.Cs s X ^ 2)) • (V - B.Ubar X) + (B.Cs s X)⁻¹ • (B.cv • V -
            fderiv ℝ B.Ubar X (B.cx • X + V))⟫ +
        c * (2 * ⟪B.Vring s X V, (-(fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X)
          (1, B.cx • X + V) / B.Cs s X ^ 2)) • (V - B.Ubar X) + (B.Cs s X)⁻¹ • (B.cv • V -
            fderiv ℝ B.Ubar X (B.cx • X + V))⟫)) * √(B.M1 s X V) +
        refPoly i (B.Vring s X V) * (√(B.M1 s X V) * (B.dM s X V - 3 / 2 * B.cv))) 0 := by
  have hv := B.hasDerivAt_Vring_line_bs s X V (B.cx • X + V) (B.cv • V)
  set v := fun t : ℝ => B.Vring (s + t) (X + t • (B.cx • X + V)) (V + t • (B.cv • V))
  have hpol := ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_const (0 : ℝ) b).inner ℝ hv)).add
    (hv.norm_sq.const_mul c)
  have hpol' := hpol.congr_of_eventuallyEq (f₁ := fun t => refPoly i (v t))
    (Filter.Eventually.of_forall fun t => by simp only [hp, Pi.add_apply])
  have h := hpol'.mul (B.hasDerivAt_sqrtM1_ss_bs s X V)
  refine h.congr_deriv ?_
  simp only [v, zero_add, zero_smul, add_zero, inner_zero_left]

/-- `F_M(w)` is jointly smooth in `(s, X, V)` for a smooth macro field `w`. -/
theorem contDiff_FM_const_bs {w : MacroField} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (unc3 fun τ Y W => B.FM τ w Y W) := by
  have hV : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.Vring p.1 p.2.1 p.2.2) := by
    unfold Vring
    exact (B.contDiff_Cs3.inv fun p => (B.Cs_pos _ _).ne').smul
      (contDiff_snd.snd.sub (B.contDiff_Ubar.comp contDiff_snd.fst))
  have hb : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.basis i p.1 p.2.1 p.2.2) :=
    fun i => ((FMAux.contDiff_refPoly i).comp hV).mul B.contDiff_sqrtM1
  have hc : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => fmCoef (w p.2.1) i) :=
    fun i => (fmCoefL_bs i).contDiff.comp (hw.comp contDiff_snd.fst)
  have e : (unc3 fun τ Y W => B.FM τ w Y W) =
      fun p => ∑ i, fmCoef (w p.2.1) i * B.basis i p.1 p.2.1 p.2.2 := by
    funext p; exact B.FM_eq_sum _ _ _ _
  rw [e]
  exact ContDiff.sum fun i _ => (hc i).mul (hb i)

/-- `PolyGrowth` is invariant under pointwise equality. -/
theorem _root_.KineticTheory.PolyGrowth.congr_bs {E : Type*} [NormedAddCommGroup E]
    {F G : Vel 3 → E} (hF : PolyGrowth F) (h : ∀ v, F v = G v) : PolyGrowth G := by
  rwa [show G = F from funext fun v => (h v).symm]

/-- `V ↦ V̊` grows polynomially (it is affine). -/
theorem polyGrowth_Vring_bs (s : ℝ) (X : Vel 3) : PolyGrowth (fun V => B.Vring s X V) := by
  unfold Vring; poly_growth

/-- `d_M(s, X, ·)` grows polynomially (`SpAux.dM_eq`: a cubic polynomial in `V̊`). -/
theorem polyGrowth_dM_bs (s : ℝ) (X : Vel 3) : PolyGrowth (fun V => B.dM s X V) := by
  have hv := B.polyGrowth_Vring_bs s X
  refine PolyGrowth.congr_bs ?_ fun V => (SpAux.dM_eq B s X V).symm
  refine PolyGrowth.mul (PolyGrowth.const _) ?_
  refine ((((PolyGrowth.const _).add ((PolyGrowth.const _).inner hv)).add
    ((PolyGrowth.const _).mul (hv.norm.pow 2))).add
    ((hv.norm.pow 2).mul ((PolyGrowth.const _).inner hv))).add
    (hv.inner (PolyGrowth.clm_comp_bs _ hv))

/-- **The transport part of `F_M(w)` against `Φⱼ` is `M₁` times a polynomially growing
function** (at fixed `(s, X)`). -/
theorem transportPart_FM_basis_eq_bs {w : MacroField} (hw : ContDiff ℝ ∞ w) (s : ℝ)
    (X : Vel 3) (j : Fin 5) : ∃ P : Vel 3 → ℝ, PolyGrowth P ∧ ∀ V,
      (deriv (fun τ => B.FM τ w X V) s + B.transport (B.FM s w) X V +
        (B.dM s X V - 3 / 2 * B.cv) * B.FM s w X V) * B.basis j s X V = B.M1 s X V * P V := by
  choose a b c hq using refPoly_quad_bs
  set LC := fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) with hLC
  set A := fderiv ℝ B.Ubar X with hA
  set A' := fderiv ℝ w X with hA'
  set vd : Vel 3 → Vel 3 := fun V => (-(LC (1, B.cx • X + V) / B.Cs s X ^ 2)) •
    (V - B.Ubar X) + (B.Cs s X)⁻¹ • (B.cv • V - A (B.cx • X + V)) with hvd
  set pd : Fin 5 → Vel 3 → ℝ := fun i V =>
    ⟪b i, vd V⟫ + c i * (2 * ⟪B.Vring s X V, vd V⟫) with hpd
  set dm : Vel 3 → ℝ := fun V => B.dM s X V - 3 / 2 * B.cv with hdm
  refine ⟨fun V => (∑ i, (fmCoefL_bs i (A' (B.cx • X + V)) * refPoly i (B.Vring s X V) +
      fmCoef (w X) i * pd i V + 2 * fmCoef (w X) i * refPoly i (B.Vring s X V) * dm V)) *
      refPoly j (B.Vring s X V), ?_, fun V => ?_⟩
  · -- polynomial growth
    have hv := B.polyGrowth_Vring_bs s X
    have hp : ∀ i, PolyGrowth (fun V => refPoly i (B.Vring s X V)) := fun i =>
      PolyGrowth.congr_bs (((PolyGrowth.const (a i)).add ((PolyGrowth.const (b i)).inner hv)).add
        ((PolyGrowth.const (c i)).mul (hv.norm.pow 2))) fun V => (hq i _).symm
    have hξ : PolyGrowth (fun V : Vel 3 => B.cx • X + V) := by poly_growth
    have hlam : PolyGrowth (fun V => LC (1, B.cx • X + V)) := by
      refine PolyGrowth.congr_bs ((PolyGrowth.const (LC (1, B.cx • X))).add
        (PolyGrowth.clm_comp_bs (LC.comp (ContinuousLinearMap.inr ℝ ℝ (Vel 3)))
          PolyGrowth.id)) fun V => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add,
        Prod.mk_add_mk, add_zero]
    have h1 : PolyGrowth (fun V : Vel 3 => V - B.Ubar X) := by poly_growth
    have h2 : PolyGrowth (fun V : Vel 3 => B.cv • V - A (B.cx • X + V)) :=
      ((PolyGrowth.const B.cv).smul PolyGrowth.id).sub (PolyGrowth.clm_comp_bs A hξ)
    have hvd' : PolyGrowth vd :=
      (((hlam.mul (PolyGrowth.const ((B.Cs s X ^ 2)⁻¹))).neg.smul h1).add
        ((PolyGrowth.const (B.Cs s X)⁻¹).smul h2)).congr_bs fun V => by
          simp only [hvd, div_eq_mul_inv]
    have hpd' : ∀ i, PolyGrowth (pd i) := fun i =>
      ((PolyGrowth.const (b i)).inner hvd').add
        ((PolyGrowth.const (c i)).mul ((PolyGrowth.const 2).mul (hv.inner hvd')))
    have hdm' : PolyGrowth dm := (B.polyGrowth_dM_bs s X).sub (PolyGrowth.const _)
    refine PolyGrowth.mul (PolyGrowth.sum _ fun i _ => ?_) (hp j)
    exact (((PolyGrowth.clm_comp_bs (fmCoefL_bs i) (PolyGrowth.clm_comp_bs A' hξ)).mul
      (hp i)).add ((PolyGrowth.const _).mul (hpd' i))).add
      ((((PolyGrowth.const _).mul (PolyGrowth.const _)).mul (hp i)).mul hdm')
  · -- the identity at `V`
    set ξ := B.cx • X + V with hξ
    have hdiff : DifferentiableAt ℝ (unc3 fun τ Y W => B.FM τ w Y W) (s, X, V) :=
      (B.contDiff_FM_const_bs hw).differentiable (by simp) _
    have hS := hasDerivAt_ssDeriv_line_bs B.cx B.cv hdiff
    have hc : ∀ i, HasDerivAt (fun t : ℝ => fmCoef (w (X + t • ξ)) i)
        (fmCoefL_bs i (A' ξ)) 0 := fun i => by
      have h1 : HasDerivAt (fun t : ℝ => w (X + t • ξ)) (A' ξ) 0 := by
        have h := ((hw.differentiable (by simp) X).hasFDerivAt).comp_hasDerivAt_of_eq 0
          (hasDerivAt_line X ξ) (by simp)
        exact h
      exact (fmCoefL_bs i).hasFDerivAt.comp_hasDerivAt 0 h1
    have hF := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hc i).mul (B.hasDerivAt_basis_ss_bs s X V i (hq i))
    have hF' := hF.congr_of_eventuallyEq
      (f₁ := fun t => B.FM (s + t) w (X + t • ξ) (V + t • (B.cv • V)))
      (Filter.Eventually.of_forall fun t => by simp only [B.FM_eq_sum, Pi.mul_apply, hξ])
    have hu := hS.unique hF'
    have hss : deriv (fun τ => B.FM τ w X V) s + B.transport (B.FM s w) X V =
        ssDeriv B.cx B.cv (fun τ Y W => B.FM τ w Y W) s X V := by
      simp only [ssDeriv, transport, add_comm V]; ring
    have hM := Real.mul_self_sqrt (B.M1_pos s X V).le
    rw [hss, hu, B.FM_eq_sum]
    simp only [zero_smul, add_zero, basis, hpd, hdm, ← hξ, Fin.sum_univ_five]
    conv_rhs => rw [← hM]
    ring

/-- **`[∂_s + T + d_M − (3/2)c̄_v] F_M(w) · Φⱼ` is integrable in `V`.** -/
theorem integrable_transportPart_FM_basis_aux_bs {w : MacroField} (hw : ContDiff ℝ ∞ w)
    (s : ℝ) (X : Vel 3) (j : Fin 5) :
    Integrable (fun V => (deriv (fun τ => B.FM τ w X V) s + B.transport (B.FM s w) X V +
      (B.dM s X V - 3 / 2 * B.cv) * B.FM s w X V) * B.basis j s X V) := by
  obtain ⟨P, hP, hE⟩ := B.transportPart_FM_basis_eq_bs hw s X j
  refine (hP.integrable_maxwellian_mul (ρ := 1) (u := B.Ubar X) (B.thetaS_pos s X)).congr
    (Filter.Eventually.of_forall fun V => (hE V).symm)

end Background

end KineticTheory.Implosion
