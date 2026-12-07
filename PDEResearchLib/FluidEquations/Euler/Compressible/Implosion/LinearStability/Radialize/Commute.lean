import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Radialize.Average

/-!
# The rotation average commutes with `L_{E,s}`

For a rotation-equivariant smooth background (`BgEqv`, `BgSmooth`; e.g. `limBg`), the operator
`L_{E,s}` (`opE`) commutes with every rotation of fields, `L(ρ(Q) W(Q⁻¹·)) = ρ(Q) (LW)(Q⁻¹·)`
(`opE_rot`; general `W`, not only equivariant ones), and therefore with the rotation average:
`L(ΠW) = Π(LW)` (`opE_avgR`, `LE_avgR`).

* `fderiv_vec_pair`, `fderiv_scal_pair`, `gradient_pair`, `div3_pair`: transformation rules of
  `D`, `∇`, `∇·` for pairs of fields related by `U'(QX) = QU(X)`, `f'(QX) = f(X)` (the
  `Operator.lean` rules `fderiv_vec_eqv`, … are the case `U' = U`);
* `BgEqv.LU_pair`, `LP_pair`, `LB_pair`: the same for `L_{U,s}, L_{P,s}, L_{B,s}` (3.9c);
* `opE_split`: `opE` on `embed(U₁,P₁,B₁) + i embed(U₂,P₂,B₂)` (real and imaginary parts).
-/

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open HyperbolicEquations (pd)

/-! ### Transformation rules for pairs of fields -/

section Pair

variable (Q : R3 ≃ₗᵢ[ℝ] R3)

/-- Assume `U` is differentiable, `U'` is differentiable, and `∀ X, U' (Q X) = Q (U X)`. Then
`fderiv ℝ U' (Q X) (Q v)` equals `Q (fderiv ℝ U X v)`. -/
theorem fderiv_vec_pair {U U' : R3 → R3} (hU : Differentiable ℝ U) (hU' : Differentiable ℝ U')
    (hQ : ∀ X, U' (Q X) = Q (U X)) (X v : R3) :
    fderiv ℝ U' (Q X) (Q v) = Q (fderiv ℝ U X v) := by
  rw [← fderiv_comp_isom Q hU']
  have he : (fun Y => U' (Q Y)) = fun Y => Q (U Y) := funext hQ
  rw [he]
  have h := (Q.toContinuousLinearEquiv.hasFDerivAt (x := U X)).comp X (hU X).hasFDerivAt
  exact congrArg (fun L => L v) h.fderiv

/-- If `f'` is differentiable and `∀ X, f' (Q X) = f X`, then `fderiv ℝ f' (Q X) (Q v)` equals
`fderiv ℝ f X v`. -/
theorem fderiv_scal_pair {f f' : R3 → ℝ} (hf' : Differentiable ℝ f') (hQ : ∀ X, f' (Q X) = f X)
    (X v : R3) : fderiv ℝ f' (Q X) (Q v) = fderiv ℝ f X v := by
  rw [← fderiv_comp_isom Q hf', show (fun Y => f' (Q Y)) = f from funext hQ]

/-- If `f'` is differentiable and `∀ X, f' (Q X) = f X`, then the gradient of `f'` at `Q X` equals
`Q (gradient f X)`. -/
theorem gradient_pair {f f' : R3 → ℝ} (hf' : Differentiable ℝ f') (hQ : ∀ X, f' (Q X) = f X)
    (X : R3) : gradient f' (Q X) = Q (gradient f X) := by
  refine ext_inner_right ℝ fun w => ?_
  have h1 : ⟪gradient f' (Q X), w⟫ = fderiv ℝ f' (Q X) w := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h2 : ⟪gradient f X, Q.symm w⟫ = fderiv ℝ f X (Q.symm w) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [h1, show w = Q (Q.symm w) by simp, fderiv_scal_pair Q hf' hQ, ← h2,
    LinearIsometryEquiv.inner_map_map]

/-- Assume `U` is differentiable, `U'` is differentiable, and `∀ X, U' (Q X) = Q (U X)`. Then
`div3 U' (Q X)` equals `div3 U X`. -/
theorem div3_pair {U U' : R3 → R3} (hU : Differentiable ℝ U) (hU' : Differentiable ℝ U')
    (hQ : ∀ X, U' (Q X) = Q (U X)) (X : R3) : div3 U' (Q X) = div3 U X := by
  rw [div3_eq_trace, div3_eq_trace]
  have h : (fderiv ℝ U' (Q X) : R3 →ₗ[ℝ] R3) =
      Q.toLinearEquiv.conj (fderiv ℝ U X : R3 →ₗ[ℝ] R3) := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, ContinuousLinearMap.coe_coe]
    have := fderiv_vec_pair Q hU hU' hQ X (Q.symm v)
    simp only [LinearIsometryEquiv.apply_symm_apply] at this
    rw [this]; rfl
  rw [h, LinearMap.trace_conj']

/-- The pair hypotheses: `(U', P', B')(QX) = (QU, P, B)(X)`, all fields differentiable. -/
structure PairRel (U U' : R3 → R3) (Pf Pf' Bf Bf' : R3 → ℝ) : Prop where
  /-- `U` is differentiable. -/
  dU : Differentiable ℝ U
  /-- `U'` is differentiable. -/
  dU' : Differentiable ℝ U'
  /-- `Pf'` is differentiable. -/
  dP' : Differentiable ℝ Pf'
  /-- `Bf'` is differentiable. -/
  dB' : Differentiable ℝ Bf'
  /-- For every `X`, `U' (Q X)` equals `Q (U X)`. -/
  hU : ∀ X, U' (Q X) = Q (U X)
  /-- For every `X`, `Pf' (Q X)` equals `Pf X`. -/
  hP : ∀ X, Pf' (Q X) = Pf X
  /-- For every `X`, `Bf' (Q X)` equals `Bf X`. -/
  hB : ∀ X, Bf' (Q X) = Bf X

variable {bg : Background} {s : ℝ} (h : BgEqv bg s)
include h

/-- If `PairRel Q U U' Pf Pf' Bf Bf'`, then `bg.LU (fun _ => U') (fun _ => Pf') (fun _ => Bf') s
(Q X)` equals `Q (bg.LU (fun _ => U) (fun _ => Pf) (fun _ => Bf) s X)`. -/
theorem BgEqv.LU_pair {U U' : R3 → R3} {Pf Pf' Bf Bf' : R3 → ℝ}
    (r : PairRel Q U U' Pf Pf' Bf Bf') (X : R3) :
    bg.LU (fun _ => U') (fun _ => Pf') (fun _ => Bf') s (Q X) =
      Q (bg.LU (fun _ => U) (fun _ => Pf) (fun _ => Bf) s X) := by
  simp only [Background.LU, h.transport Q, fderiv_vec_pair Q r.dU r.dU' r.hU,
    gradient_pair Q r.dP' r.hP, gradient_eqv Q h.diff_Cs (h.Cs_eqv Q s),
    gradient_eqv Q h.diff_C (h.C_eqv Q), div3_eqv Q h.diff_Ub (h.Ub_eqv Q), h.EC_eqv Q,
    r.hU, r.hP, r.hB, h.Cs_eqv Q, h.C_eqv Q, fderiv_vec_eqv Q h.diff_Ub (h.Ub_eqv Q),
    map_sub, map_add, map_smul, map_neg]

/-- If `PairRel Q U U' Pf Pf' Bf Bf'`, then `bg.LP (fun _ => U') (fun _ => Pf') s (Q X)` equals
`bg.LP (fun _ => U) (fun _ => Pf) s X`. -/
theorem BgEqv.LP_pair {U U' : R3 → R3} {Pf Pf' Bf Bf' : R3 → ℝ}
    (r : PairRel Q U U' Pf Pf' Bf Bf') (X : R3) :
    bg.LP (fun _ => U') (fun _ => Pf') s (Q X) = bg.LP (fun _ => U) (fun _ => Pf) s X := by
  simp only [Background.LP]
  rw [h.transport Q, fderiv_scal_pair Q r.dP' r.hP]
  simp only [gradient_eqv Q h.diff_Cs (h.Cs_eqv Q s), div3_eqv Q h.diff_Ub (h.Ub_eqv Q),
    div3_pair Q r.dU r.dU' r.hU, h.EC_eqv Q, h.EU_eqv Q, r.hU, r.hP, h.Cs_eqv Q, ← map_smul,
    ← map_add, LinearIsometryEquiv.inner_map_map]

/-- If `PairRel Q U U' Pf Pf' Bf Bf'`, then `bg.LB (fun _ => U') (fun _ => Pf') (fun _ => Bf') s
(Q X)` equals `bg.LB (fun _ => U) (fun _ => Pf) (fun _ => Bf) s X`. -/
theorem BgEqv.LB_pair {U U' : R3 → R3} {Pf Pf' Bf Bf' : R3 → ℝ}
    (r : PairRel Q U U' Pf Pf' Bf Bf') (X : R3) :
    bg.LB (fun _ => U') (fun _ => Pf') (fun _ => Bf') s (Q X) =
      bg.LB (fun _ => U) (fun _ => Pf) (fun _ => Bf) s X := by
  simp only [Background.LB, h.transport Q, fderiv_scal_pair Q r.dB' r.hB,
    div3_eqv Q h.diff_Ub (h.Ub_eqv Q), h.EC_eqv Q, h.EU_eqv Q, r.hU, r.hP, r.hB,
    LinearIsometryEquiv.inner_map_map]

end Pair

/-! ### Complex fields -/

section Complex

variable {bg : Background} {s : ℝ}

/-- `opE` on `embed(U₁,P₁,B₁) + i embed(U₂,P₂,B₂)` acts on the real and imaginary parts. -/
theorem opE_split {U1 U2 : R3 → R3} {P1 B1 P2 B2 : R3 → ℝ} (hU1 : ContDiff ℝ ∞ U1)
    (hP1 : ContDiff ℝ ∞ P1) (hB1 : ContDiff ℝ ∞ B1) (hU2 : ContDiff ℝ ∞ U2)
    (hP2 : ContDiff ℝ ∞ P2) (hB2 : ContDiff ℝ ∞ B2) (X : R3) :
    opE bg s (embed U1 P1 B1 + Complex.I • embed U2 P2 B2) X =
      embL (bg.LU (fun _ => U1) (fun _ => P1) (fun _ => B1) s X,
        bg.LP (fun _ => U1) (fun _ => P1) s X,
        bg.LB (fun _ => U1) (fun _ => P1) (fun _ => B1) s X) +
      Complex.I • embL (bg.LU (fun _ => U2) (fun _ => P2) (fun _ => B2) s X,
        bg.LP (fun _ => U2) (fun _ => P2) s X,
        bg.LB (fun _ => U2) (fun _ => P2) (fun _ => B2) s X) := by
  have hd : ∀ {g : R3 → R3}, ContDiff ℝ ∞ g → Differentiable ℝ g := fun h =>
    h.differentiable (by simp)
  have hd' : ∀ {g : R3 → ℝ}, ContDiff ℝ ∞ g → Differentiable ℝ g := fun h =>
    h.differentiable (by simp)
  have hemb : ∀ {U : R3 → R3} {Pf Bf : R3 → ℝ}, ContDiff ℝ ∞ U → ContDiff ℝ ∞ Pf →
      ContDiff ℝ ∞ Bf → Differentiable ℝ (embed U Pf Bf) := fun hU hP hB => by
    rw [embed_eq]
    exact (embL.contDiff.comp (hU.prodMk (hP.prodMk hB))).differentiable (by simp)
  rw [opE_add' bg s (hemb hU1 hP1 hB1) ((hemb hU2 hP2 hB2).const_smul _),
    opE_smul' bg s (hemb hU2 hP2 hB2)]
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [opE_embed bg s (fun _ => U1) (fun _ => P1) (fun _ => B1) (hd hU1) (hd' hP1) (hd' hB1),
    opE_embed bg s (fun _ => U2) (fun _ => P2) (fun _ => B2) (hd hU2) (hd' hP2) (hd' hB2),
    embed_eq, embed_eq]

/-- If `U` is smooth, then the map `fun Y => Q (U (Q.symm Y))` is smooth. -/
theorem contDiff_rot_vec (Q : R3 ≃ₗᵢ[ℝ] R3) {U : R3 → R3} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ fun Y => Q (U (Q.symm Y)) :=
  Q.toContinuousLinearEquiv.contDiff.comp (hU.comp Q.symm.toContinuousLinearEquiv.contDiff)

/-- If `f` is smooth, then the map `fun Y => f (Q.symm Y)` is smooth. -/
theorem contDiff_rot_scal (Q : R3 ≃ₗᵢ[ℝ] R3) {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun Y => f (Q.symm Y) :=
  hf.comp Q.symm.toContinuousLinearEquiv.contDiff

/-- **Rotation equivariance of `L_{E,s}`** for an arbitrary smooth field:
`L(ρ(Q) W(Q⁻¹·))(X) = ρ(Q) (LW)(Q⁻¹X)`. -/
theorem opE_rot (h : BgEqv bg s) (Q : R3 ≃ₗᵢ[ℝ] R3) {W : R3 → St5} (hW : ContDiff ℝ ∞ W)
    (X : R3) : opE bg s (fun Y => rhoA (Q : R3 →L[ℝ] R3) (W (Q.symm Y))) X =
      rhoA (Q : R3 →L[ℝ] R3) (opE bg s W (Q.symm X)) := by
  set U1 := partU Complex.re W
  set P1 : R3 → ℝ := fun X => (W X 3).re
  set B1 : R3 → ℝ := fun X => (W X 4).re
  set U2 := partU Complex.im W
  set P2 : R3 → ℝ := fun X => (W X 3).im
  set B2 : R3 → ℝ := fun X => (W X 4).im
  have cU1 : ContDiff ℝ ∞ U1 := contDiff_partU (f := Complex.reCLM) hW
  have cU2 : ContDiff ℝ ∞ U2 := contDiff_partU (f := Complex.imCLM) hW
  have cP1 : ContDiff ℝ ∞ P1 := contDiff_part (f := Complex.reCLM) hW 3
  have cB1 : ContDiff ℝ ∞ B1 := contDiff_part (f := Complex.reCLM) hW 4
  have cP2 : ContDiff ℝ ∞ P2 := contDiff_part (f := Complex.imCLM) hW 3
  have cB2 : ContDiff ℝ ∞ B2 := contDiff_part (f := Complex.imCLM) hW 4
  have hdec : W = embed U1 P1 B1 + Complex.I • embed U2 P2 B2 := eq_embed_add W
  have hW' : (fun Y => rhoA (Q : R3 →L[ℝ] R3) (W (Q.symm Y))) =
      embed (fun Y => Q (U1 (Q.symm Y))) (fun Y => P1 (Q.symm Y)) (fun Y => B1 (Q.symm Y)) +
      Complex.I • embed (fun Y => Q (U2 (Q.symm Y))) (fun Y => P2 (Q.symm Y))
        (fun Y => B2 (Q.symm Y)) := by
    funext Y
    conv_lhs => rw [hdec]
    simp only [Pi.add_apply, Pi.smul_apply, embed_eq, map_add, map_smul, rhoA_embL]
    rfl
  have hd : ∀ {g : R3 → R3}, ContDiff ℝ ∞ g → Differentiable ℝ g := fun h =>
    h.differentiable (by simp)
  have hd' : ∀ {g : R3 → ℝ}, ContDiff ℝ ∞ g → Differentiable ℝ g := fun h =>
    h.differentiable (by simp)
  have r : ∀ {U : R3 → R3} {Pf Bf : R3 → ℝ}, ContDiff ℝ ∞ U → ContDiff ℝ ∞ Pf →
      ContDiff ℝ ∞ Bf → PairRel Q U (fun Y => Q (U (Q.symm Y))) Pf (fun Y => Pf (Q.symm Y))
        Bf (fun Y => Bf (Q.symm Y)) := fun hU hP hB =>
    { dU := hd hU
      dU' := hd (contDiff_rot_vec Q hU)
      dP' := hd' (contDiff_rot_scal Q hP)
      dB' := hd' (contDiff_rot_scal Q hB)
      hU := fun X => by simp
      hP := fun X => by simp
      hB := fun X => by simp }
  have r1 := r cU1 cP1 cB1
  have r2 := r cU2 cP2 cB2
  have eX : X = Q (Q.symm X) := by simp
  rw [hW', opE_split (contDiff_rot_vec Q cU1) (contDiff_rot_scal Q cP1) (contDiff_rot_scal Q cB1)
    (contDiff_rot_vec Q cU2) (contDiff_rot_scal Q cP2) (contDiff_rot_scal Q cB2)]
  conv_rhs => rw [hdec, opE_split cU1 cP1 cB1 cU2 cP2 cB2]
  rw [map_add, map_smul, rhoA_embL, rhoA_embL]
  conv_lhs => rw [eX]
  rw [h.LU_pair Q r1, h.LP_pair Q r1, h.LB_pair Q r1, h.LU_pair Q r2, h.LP_pair Q r2,
    h.LB_pair Q r2]
  rfl

end Complex

/-! ### Commutation with the rotation average -/

section Average

variable {bg : Background} {s : ℝ} {W : R3 → St5}

/-- `L(Q·W) = Q·(LW)` for `Q ∈ O(3)`. -/
theorem opE_rotF (hE : BgEqv bg s) (g : Rot) (hW : ContDiff ℝ ∞ W) (X : R3) :
    opE bg s (rotF (g : R3 →L[ℝ] R3) W) X = rotF (g : R3 →L[ℝ] R3) (opE bg s W) X := by
  have h1 : ((Unitary.linearIsometryEquiv g : R3 ≃ₗᵢ[ℝ] R3) : R3 →L[ℝ] R3) =
      (g : R3 →L[ℝ] R3) := Unitary.coe_linearIsometryEquiv_apply g
  have h2 : ∀ Y, (Unitary.linearIsometryEquiv g).symm Y = star (g : R3 →L[ℝ] R3) Y :=
    fun Y => rfl
  have h := opE_rot hE (Unitary.linearIsometryEquiv g) hW X
  simp only [h1, h2] at h
  unfold rotF
  convert h using 2

/-- If `W` is smooth, then the Fréchet derivative of `rotF (g : R3 →L[ℝ] R3) W` at `X` equals
`(fderiv ℝ (fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1) (X, g)).comp (ContinuousLinearMap.inl ℝ
R3 (R3 →L[ℝ] R3))`. -/
theorem fderiv_rotF (hW : ContDiff ℝ ∞ W) (g : Rot) (X : R3) :
    fderiv ℝ (rotF (g : R3 →L[ℝ] R3) W) X =
      (fderiv ℝ (fun p : R3 × (R3 →L[ℝ] R3) => rotF p.2 W p.1) (X, g)).comp
        (ContinuousLinearMap.inl ℝ R3 (R3 →L[ℝ] R3)) :=
  CompactParam.fderiv_slice ((contDiff_rotF hW).differentiable (by simp)) X _

/-- If `W` is smooth, then `fun g : Rot => fderiv ℝ (rotF (g : R3 →L[ℝ] R3) W) X` is continuous.
-/
theorem continuous_fderiv_rotF (hW : ContDiff ℝ ∞ W) (X : R3) :
    Continuous fun g : Rot => fderiv ℝ (rotF (g : R3 →L[ℝ] R3) W) X := by
  simp only [fderiv_rotF hW]
  exact (CompactParam.continuous_comp continuous_subtype_val
    ((contDiff_rotF hW).continuous_fderiv (by simp)) X).clm_comp continuous_const

/-- `∂ₖΠW = ∫ ∂ₖ(Q·W) dQ`. -/
theorem pd_avgR (hW : ContDiff ℝ ∞ W) (k : Fin 3) (X : R3) :
    pd k (avgR W) X = ∫ g : Rot, pd k (rotF (g : R3 →L[ℝ] R3) W) X ∂haarRot := by
  simp only [pd]
  rw [fderiv_avgR hW, ContinuousLinearMap.integral_apply
    (CompactParam.integrable_of_continuous (continuous_fderiv_rotF hW X))]

/-- If `W` is smooth, then `(fun g : Rot => pd k (rotF (g : R3 →L[ℝ] R3) W) X)` is integrable with
respect to `haarRot`. -/
theorem integrable_pd_rotF (hW : ContDiff ℝ ∞ W) (k : Fin 3) (X : R3) :
    Integrable (fun g : Rot => pd k (rotF (g : R3 →L[ℝ] R3) W) X) haarRot :=
  CompactParam.integrable_of_continuous
    ((continuous_fderiv_rotF hW X).clm_apply continuous_const)

/-- **`L_{E,s}` commutes with the rotation average**: `L(ΠW) = Π(LW)` (equivariant background). -/
theorem opE_avgR (hE : BgEqv bg s) (hW : ContDiff ℝ ∞ W) :
    opE bg s (avgR W) = avgR (opE bg s W) := by
  funext X
  have hint := integrable_rotF hW.continuous X
  have e : avgR (opE bg s W) X = ∫ g : Rot, (-(∑ k, Acoef bg s k X
      (pd k (rotF (g : R3 →L[ℝ] R3) W) X)) + Zcoef bg s X (rotF (g : R3 →L[ℝ] R3) W X))
        ∂haarRot := by
    unfold avgR
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show rotF (g : R3 →L[ℝ] R3) (opE bg s W) X = opE bg s (rotF (g : R3 →L[ℝ] R3) W) X
    exact (opE_rotF hE g hW X).symm
  have hA : ∀ k, Integrable (fun g : Rot => Acoef bg s k X
      (pd k (rotF (g : R3 →L[ℝ] R3) W) X)) haarRot := fun k =>
    (Acoef bg s k X).integrable_comp (integrable_pd_rotF hW k X)
  have hN : Integrable (fun g : Rot => -∑ k, Acoef bg s k X
      (pd k (rotF (g : R3 →L[ℝ] R3) W) X)) haarRot :=
    (integrable_finsetSum (s := Finset.univ) fun k _ => hA k).neg
  have hZ : Integrable (fun g : Rot => Zcoef bg s X (rotF (g : R3 →L[ℝ] R3) W X)) haarRot :=
    (Zcoef bg s X).integrable_comp hint
  rw [e, integral_add hN hZ, integral_neg, integral_finsetSum _ fun k _ => hA k,
    ContinuousLinearMap.integral_comp_comm _ hint]
  simp only [opE, pd_avgR hW]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.integral_comp_comm _ (integrable_pd_rotF hW k X)]

/-- **`L_E` commutes with the rotation average.** -/
theorem LE_avgR (P : ImplodingProfile) (hW : ContDiff ℝ ∞ W) : LE P (avgR W) = avgR (LE P W) :=
  opE_avgR (limBg_eqv P 0) hW

end Average

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
