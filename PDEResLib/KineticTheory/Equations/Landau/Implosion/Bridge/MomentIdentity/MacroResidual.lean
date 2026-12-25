import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroMoments
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroMicro

/-!
# The moment identity (3.11): the residual of (2.23b) times `M₁^{1/2}`

BCGJVY Appendix A.2, (A.10).

* `sqrtM1_residual`: `M₁^{1/2}·(residual of (2.23b)) = (∂_s + T)(M₁^{1/2}F̃) − ε_s⁻¹ collM + E_M`
  pointwise (the factor `d_M − (3/2)c̄_v = ½(∂_s + T) log M₁` turns `M₁^{1/2}(∂_s + T + d_M −
  (3/2)c̄_v)F̃` into `(∂_s + T)(M₁^{1/2}F̃)`);
* `collM_moment`: the collision terms are orthogonal to the collision invariants
  (`CollisionOperator.conservation`);
* `errorM_moments`: the moments of `E_M` against `V̊`, `|V̊|²/3`, `1 − |V̊|²/3` are
  `C̄_s³E_U`, `C̄_s³E_P`, `0` (`E_ρ = E_P`, `errorRho_eq`);
* `residual_moment`: the moment of the residual against a quadratic weight `ψ(V̊)`, used by
  `MacroIdentity.lean` and `Construction/RegularFamily/ResidualExact.lean`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion

variable (B : KineticTheory.Implosion.Background)

/-- **(A.10), pointwise**: `M₁^{1/2}` times the residual of (2.23b). -/
theorem sqrtM1_residual (Q : CollisionOperator) (ε₀ : ℝ) {Ft : ℝ → PhaseFn}
    (hsm : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => Ft p.1 p.2.1 p.2.2)) (s : ℝ)
    (X V : Vel 3) :
    √(B.M1 s X V) * B.residual Q ε₀ Ft s X V =
      tG B Ft s X V - (B.eps Q ε₀ s)⁻¹ * collM B Q s (Ft s) X V + B.errorM s X V := by
  set p : ℝ × Vel 3 × Vel 3 := (s, X, V)
  have hm1 := B.M1_pos s X V
  have hq : 0 < √(B.M1 s X V) := Real.sqrt_pos.2 hm1
  have hq2 : √(B.M1 s X V) ^ 2 = B.M1 s X V := Real.sq_sqrt hm1.le
  have hM1 : HasFDerivAt (unc3 B.M1) (fderiv ℝ (unc3 B.M1) p) p :=
    (B.contDiff_M1.differentiable (by simp) p).hasFDerivAt
  have hFt : HasFDerivAt (unc3 Ft) (fderiv ℝ (unc3 Ft) p) p :=
    (hsm.differentiable (by simp) p).hasFDerivAt
  have hsq := hM1.sqrt hm1.ne'
  have hlog : HasFDerivAt (unc3 fun τ Y W => Real.log (B.M1 τ Y W)) _ p := hM1.log hm1.ne'
  have hG : HasFDerivAt (unc3 fun τ Y W => √(B.M1 τ Y W) * Ft τ Y W) _ p := hsq.mul hFt
  have eG : tG B Ft s X V = (√(unc3 B.M1 p) • fderiv ℝ (unc3 Ft) p + Ft p.1 p.2.1 p.2.2 •
      (1 / (2 * √(unc3 B.M1 p))) • fderiv ℝ (unc3 B.M1) p) (1, B.cx • X + V, B.cv • V) := by
    rw [← ssDeriv_eq (cx := B.cx) (cv := B.cv) hG, ssDeriv, tG, add_comm V]
  have eFt : deriv (fun τ => Ft τ X V) s + B.transport (Ft s) X V =
      fderiv ℝ (unc3 Ft) p (1, B.cx • X + V, B.cv • V) := by
    rw [Background.transport, add_comm V, ← ssDeriv_eq hFt]
    simp only [ssDeriv]; ring
  have eL : B.dM s X V - 3 / 2 * B.cv =
      1 / 2 * ((unc3 B.M1 p)⁻¹ • fderiv ℝ (unc3 B.M1) p) (1, B.cx • X + V, B.cv • V) := by
    rw [Background.dM, Background.transport, add_comm V,
      ← ssDeriv_eq (cx := B.cx) (cv := B.cv) hlog]
    simp only [ssDeriv]; ring
  rw [eG, Background.residual, eFt, eL]
  simp only [collM, Background.linColl, Background.nonlinColl,
    add_apply, smul_apply, smul_eq_mul]
  have e1 : unc3 B.M1 p = B.M1 s X V := rfl
  have e2 : unc3 Ft p = Ft s X V := rfl
  have e3 : unc3 (fun τ Y W => √(B.M1 τ Y W)) p = √(B.M1 s X V) := rfl
  simp only [e1, e2] at *
  set q := √(B.M1 s X V)
  rw [← hq2]
  field_simp
  ring

/-- Collision invariants have polynomial growth. -/
theorem polyGrowth_of_collInv {φ : Vel 3 → ℝ} (hφ : IsCollisionInvariant φ) :
    PolyGrowth φ := by
  obtain ⟨a, b, c, h⟩ := hφ
  have e : φ = fun v => a + ⟪b, v⟫ + c * ‖v‖ ^ 2 := funext h
  rw [e]
  exact ((PolyGrowth.const a).add ((PolyGrowth.const b).inner PolyGrowth.id)).add
    ((PolyGrowth.const c).mul (PolyGrowth.id.norm.pow 2))

/-- **The collision terms are orthogonal to the collision invariants**. -/
theorem collM_moment (Q : CollisionOperator) (s : ℝ) {f : PhaseFn} {X : Vel 3}
    (hf : IsSchwartzFn (f X)) {φ : Vel 3 → ℝ} (hφ : IsCollisionInvariant φ) :
    Integrable (fun V => collM B Q s f X V * φ V) ∧ ∫ V, collM B Q s f X V * φ V = 0 := by
  set u : Vel 3 → ℝ := fun W => √(B.M1 s X W) * f X W
  have hu : IsSchwartzFn u := B.isSchwartzFn_sqrtM1_mul s X hf
  have hM : IsSchwartzFn (B.M s X) := B.isSchwartzFn_M s X
  have hp := polyGrowth_of_collInv hφ
  have i1 := integrable_schwartz_mul_poly (Q.schwartz hM hu) hp
  have i2 := integrable_schwartz_mul_poly (Q.schwartz hu hM) hp
  have i3 := integrable_schwartz_mul_poly (Q.schwartz hu hu) hp
  have e : (fun V => collM B Q s f X V * φ V) =
      fun V => (Q.Q (B.M s X) u V * φ V + Q.Q u (B.M s X) V * φ V) + Q.Q u u V * φ V := by
    funext V; simp only [collM, u]; ring
  rw [e]
  refine ⟨(i1.add i2).add i3, ?_⟩
  have i12 : Integrable (fun V => Q.Q (B.M s X) u V * φ V + Q.Q u (B.M s X) V * φ V) :=
    i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2]
  have c1 := Q.conservation hM hu φ hφ
  have c2 := Q.conservation hu hu φ hφ
  have e1 : (fun v => (Q.Q (B.M s X) u v + Q.Q u (B.M s X) v) * φ v) =
      fun v => Q.Q (B.M s X) u v * φ v + Q.Q u (B.M s X) v * φ v := by funext v; ring
  have e2 : (fun v => (Q.Q u u v + Q.Q u u v) * φ v) = fun v => 2 * (Q.Q u u v * φ v) := by
    funext v; ring
  rw [e1, integral_add i1 i2] at c1
  rw [e2, integral_const_mul] at c2
  rw [c1, zero_add]
  linarith

/-- **The moments of `E_M`** (BCGJVY (A.1)): `∫ E_M V̊ⱼ = C̄_s³ E_{U,j}`. -/
theorem errorM_moment_vec (s : ℝ) (X : Vel 3) (j : Fin 3) :
    ∫ V, B.errorM s X V * B.Vring s X V j = B.Cs s X ^ 3 * B.errorU s X j := by
  have hC := B.Cs_pos s X
  have hi : ∀ k : Fin 3, Integrable (fun V => B.errorM s X V * B.Vring s X V k) := fun k =>
    B.integrable_errorM_mul_ml s X (polyGrowth_comp_affine (polyGrowth_apply k)
      (B.Cs s X)⁻¹ (B.Ubar X))
  rw [← integral_smul_Vring_coord B hi j]
  have e : (fun V => B.errorM s X V • (V - B.Ubar X)) =
      fun V => B.Cs s X • (B.errorM s X V • B.Vring s X V) := by
    funext V
    simp only [Background.Vring, smul_smul]
    congr 1
    field_simp
  have hU : B.errorU s X = (B.Cs s X)⁻¹ ^ 4 • (B.Cs s X • ∫ V, B.errorM s X V • B.Vring s X V) := by
    rw [Background.errorU, e, integral_smul]
  rw [hU, smul_smul, PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
  field_simp

/-- `∫ E_M |V̊|²/3 = C̄_s³ E_P`. -/
theorem errorM_moment_P (s : ℝ) (X : Vel 3) :
    ∫ V, B.errorM s X V * (‖B.Vring s X V‖ ^ 2 / 3) = B.Cs s X ^ 3 * B.errorP s X := by
  have hC := B.Cs_pos s X
  have e : (fun V => B.errorM s X V * (‖V - B.Ubar X‖ ^ 2 / 3)) =
      fun V => B.Cs s X ^ 2 * (B.errorM s X V * (‖B.Vring s X V‖ ^ 2 / 3)) := by
    funext V
    rw [Background.Vring, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hC]
    field_simp
  rw [Background.errorP, e, integral_const_mul]
  field_simp

/-- `∫ E_M = C̄_s³ E_ρ = C̄_s³ E_P`. -/
theorem errorM_moment_one (s : ℝ) (X : Vel 3) :
    ∫ V, B.errorM s X V = B.Cs s X ^ 3 * B.errorP s X := by
  have hC := B.Cs_pos s X
  rw [← (B.errorRho_eq s X).1, Background.errorRho]
  field_simp

/-! ### The moment of the residual against a quadratic weight -/

section ResidualMoment

open Background.FMAux PhaseCalc
open FluidEquations.CompressibleEuler.Implosion (div3)

/-- `ψ(V̊)` is a collision invariant for quadratic `ψ`. -/
theorem isCollisionInvariant_qpsi (s : ℝ) (X : Vel 3) (a : ℝ) (b : Vel 3) (c : ℝ) :
    IsCollisionInvariant (fun V => qpsi a b c (B.Vring s X V)) := by
  have h := isCollisionInvariant_quad (d := 3) a ((B.Cs s X)⁻¹ • b) (c * (B.Cs s X)⁻¹ ^ 2)
    (B.Ubar X)
  convert h using 1
  funext V
  simp only [qpsi, Background.Vring, inner_smul_right, inner_smul_left, norm_smul,
    Real.norm_eq_abs, abs_inv, mul_pow, abs_of_pos (B.Cs_pos s X), conj_trivial]
  ring

/-- **The moment of the residual against a quadratic weight** (see the module docstring). -/
theorem residual_moment (Q : CollisionOperator) (ε₀ : ℝ) {η : ℝ} {Ft : ℝ → PhaseFn}
    (hF : IsRegularFamily η Ft) {s : ℝ} (hs : 0 < s) (X : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) :
    Integrable (fun V => √(B.M1 s X V) * B.residual Q ε₀ Ft s X V *
      qpsi α β γ (B.Vring s X V)) ∧
    ∫ V, √(B.M1 s X V) * B.residual Q ε₀ Ft s X V * qpsi α β γ (B.Vring s X V) =
      deriv (fun τ => vMom B τ (Ft τ) (qpsi α β γ) X) s +
        deriv (fun τ => B.Cs τ X) s / B.Cs s X * vMom B s (Ft s) (qpsi 0 β (2 * γ)) X +
      (fderiv ℝ (vMom B s (Ft s) (qpsi α β γ)) X (B.cx • X) +
        ⟪gradient (B.Cs s) X, B.cx • X⟫ / B.Cs s X * vMom B s (Ft s) (qpsi 0 β (2 * γ)) X +
        (B.Cs s X)⁻¹ * vMom B s (Ft s)
          (qpsi ⟪β, fderiv ℝ B.Ubar X (B.cx • X)⟫ ((2 * γ) • fderiv ℝ B.Ubar X (B.cx • X)) 0)
            X) +
      tMom B s (Ft s) (qpsi α β γ) X +
      -B.cv * (3 * vMom B s (Ft s) (qpsi α β γ) X + vMom B s (Ft s) (qpsi ((B.Cs s X)⁻¹ *
        ⟪β, B.Ubar X⟫) (β + (2 * γ * (B.Cs s X)⁻¹) • B.Ubar X) (2 * γ)) X) +
      ∫ V, B.errorM s X V * qpsi α β γ (B.Vring s X V) := by
  have hg : IsPhaseRegular η (Ft s) := hF.isPhaseRegular s
  have hs0 : 0 ≤ s := hs.le
  set ψ := qpsi α β γ
  obtain ⟨-, iT, eT⟩ := time_moment B hF s X α β γ
  obtain ⟨-, iS, eS⟩ := space_moment B hs0 hg X (B.cx • X) α β γ
  obtain ⟨iV, eV⟩ := velocity_moment B (s := s) hg X α β γ
  have iF := integrable_tMom_qpsi B hs0 hg X α β γ
  obtain ⟨iC, eC⟩ := collM_moment B Q s (f := Ft s) (hg.schwartzFn X)
    (isCollisionInvariant_qpsi B s X α β γ)
  have iE := B.integrable_errorM_mul_ml s X
    (polyGrowth_comp_affine (polyGrowth_qpsi α β γ) (B.Cs s X)⁻¹ (B.Ubar X))
  set T1 : Vel 3 → ℝ := fun V => deriv (fun τ => √(B.M1 τ X V) * Ft τ X V) s * ψ (B.Vring s X V)
  set T2 : Vel 3 → ℝ := fun V =>
    fderiv ℝ (fun Y => √(B.M1 s Y V) * Ft s Y V) X (B.cx • X) * ψ (B.Vring s X V)
  set T3 : Vel 3 → ℝ := fun V =>
    fderiv ℝ (fun Y => √(B.M1 s Y V) * Ft s Y V) X V * ψ (B.Vring s X V)
  set T4 : Vel 3 → ℝ := fun V =>
    fderiv ℝ (fun W => √(B.M1 s X W) * Ft s X W) V (B.cv • V) * ψ (B.Vring s X V)
  set T5 : Vel 3 → ℝ := fun V => (B.eps Q ε₀ s)⁻¹ * (collM B Q s (Ft s) X V * ψ (B.Vring s X V))
  set T6 : Vel 3 → ℝ := fun V => B.errorM s X V * ψ (B.Vring s X V)
  have hpt : ∀ V, √(B.M1 s X V) * B.residual Q ε₀ Ft s X V * ψ (B.Vring s X V) =
      T1 V + T2 V + T3 V + T4 V - T5 V + T6 V := by
    intro V
    simp only [T1, T2, T3, T4, T5, T6]
    rw [sqrtM1_residual B Q ε₀ hF.1 s X V, tG, map_add]
    ring
  have j1 : Integrable (fun V => T1 V + T2 V) := iT.add iS
  have j2 : Integrable (fun V => T1 V + T2 V + T3 V) := j1.add iF
  have j3 : Integrable (fun V => T1 V + T2 V + T3 V + T4 V) := j2.add iV
  have i5 : Integrable T5 := iC.const_mul _
  have j4 : Integrable (fun V => T1 V + T2 V + T3 V + T4 V - T5 V) := j3.sub i5
  have i6 : Integrable T6 := iE
  have j5 : Integrable (fun V => T1 V + T2 V + T3 V + T4 V - T5 V + T6 V) := j4.add i6
  refine ⟨j5.congr (Eventually.of_forall fun V => (hpt V).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add j4 i6, integral_sub j3 i5,
    integral_add j2 iV, integral_add j1 iF, integral_add iT iS]
  simp only [T1, T2, T4, T5]
  rw [eT, eS, eV, integral_const_mul, eC]
  simp only [tMom, ψ]
  ring

end ResidualMoment

end KineticTheory.Landau.Implosion.MacroId
