import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroMicro
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroResidual
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroAlg

/-!
# The moment identity (3.11) (BCGJVY Appendix A.2)

`macro_identity_main`: for a regular family `F̃`, `s > 0` and every `X`,

  `∂_s F_E(F̃) − L_{E,s} F_E(F̃) − (−I₁, −I₂, I₂)(P_m F̃) + (C̄_s³E_U, C̄_s³E_P, 0)
     = F_E(residual of (2.23b))`.

Proof. Multiply the residual by `M₁^{1/2}` (`sqrtM1_residual`): it becomes
`(∂_s + T)(M₁^{1/2}F̃) − ε_s⁻¹(collision terms) + E_M`. Against a quadratic weight `ψ(V̊)`
(`residual_moment`), the collision terms vanish (`collM_moment`), `E_M` gives the profile errors
(`errorM_moment_*`), and `(∂_s + T)(M₁^{1/2}F̃)` splits into the time derivative
(`time_moment`), the `c̄_x X·∇_X` part (`space_moment`), the `c̄_v V·∇_V` part (`velocity_moment`)
and the free transport `tMom`, which splits into the macroscopic part (closed forms,
`tMom_projMacro`) and the micro part (`I₁, I₂`; no mass flux, `tMom_micro_one`). The remaining
algebra is `eulerOp_fst`, `eulerOp_snd`, `eulerOp_rho`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion Background.FMAux PhaseCalc
open FluidEquations.CompressibleEuler.Implosion (div3)

variable (B : KineticTheory.Implosion.Background)

/-- The moments of a quadratic weight in terms of `F_E`. -/
theorem vMom_qpsi {τ : ℝ} {f : PhaseFn} {Y : Vel 3} (hf : IsSchwartzFn (f Y)) (a : ℝ)
    (b : Vel 3) (c : ℝ) :
    vMom B τ f (qpsi a b c) Y = a * ((B.FE τ f Y).2.1 + (B.FE τ f Y).2.2) +
      ⟪b, (B.FE τ f Y).1⟫ + 3 * c * (B.FE τ f Y).2.1 := by
  have i0 := integrable_sqrtM1_mul_poly B (τ := τ) hf (PolyGrowth.const (1 : ℝ))
  have ik := fun k => integrable_sqrtM1_mul_coord B (τ := τ) hf k
  have iP := integrable_sqrtM1_mul_poly B (τ := τ) hf polyGrowth_normSq_third
  have e : (fun V => √(B.M1 τ Y V) * f Y V * qpsi a b c (B.Vring τ Y V)) = fun V =>
      (a * (√(B.M1 τ Y V) * f Y V * 1) + ∑ k : Fin 3, b k * (√(B.M1 τ Y V) * f Y V *
        B.Vring τ Y V k)) + 3 * c * (√(B.M1 τ Y V) * f Y V * (‖B.Vring τ Y V‖ ^ 2 / 3)) := by
    funext V; simp only [qpsi, TrAux.inner_coord, Fin.sum_univ_three]; ring
  have iS : Integrable (fun V => ∑ k : Fin 3, b k * (√(B.M1 τ Y V) * f Y V *
      B.Vring τ Y V k)) := integrable_finsetSum _ fun k _ => (ik k).const_mul (b k)
  have i01 : Integrable (fun V => a * (√(B.M1 τ Y V) * f Y V * 1) + ∑ k : Fin 3, b k *
      (√(B.M1 τ Y V) * f Y V * B.Vring τ Y V k)) := (i0.const_mul a).add iS
  rw [vMom, e, integral_add i01 (iP.const_mul _), integral_add (i0.const_mul a) iS,
    integral_finsetSum _ fun k _ => (ik k).const_mul (b k), integral_const_mul,
    integral_const_mul, FE_thd_eq B hf, FE_snd_eq, TrAux.inner_coord]
  simp_rw [integral_const_mul, FE_fst_eq B hf]
  simp only [vMom]
  ring

/-- `F_E` through the moments of the quadratic weights. -/
theorem FE_eq_qpsi {τ : ℝ} {f : PhaseFn} {Y : Vel 3} (hf : IsSchwartzFn (f Y)) :
    B.FE τ f Y = (∑ j : Fin 3, vMom B τ f (qpsi 0 (EuclideanSpace.single j 1) 0) Y •
        EuclideanSpace.single j (1 : ℝ),
      vMom B τ f (qpsi 0 0 (1 / 3)) Y,
      vMom B τ f (qpsi 1 0 0) Y - vMom B τ f (qpsi 0 0 (1 / 3)) Y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    fin_cases i <;> simp [Fin.sum_univ_three, FE_fst_eq B hf, qpsi_coord]
  · simp only [FE_snd_eq, qpsi_P]
  · simp only [FE_thd_eq B hf, qpsi_P, qpsi_one]

/-- The derivative of a moment of a smooth macroscopic field in a direction. -/
theorem fderiv_vMom_eq {s : ℝ} {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (hs : 0 ≤ s)
    (a : ℝ) (b : Vel 3) (c : ℝ) (X e : Vel 3) :
    fderiv ℝ (vMom B s g (qpsi a b c)) X e =
      a * fderiv ℝ (fun Y => (B.FE s g Y).2.1 + (B.FE s g Y).2.2) X e +
        ⟪b, fderiv ℝ (fun Y => (B.FE s g Y).1) X e⟫ +
        3 * c * fderiv ℝ (fun Y => (B.FE s g Y).2.1) X e := by
  have hW := contDiff_FE B hs hg
  have dW : DifferentiableAt ℝ (B.FE s g) X := hW.differentiable (by simp) X
  have e1 : vMom B s g (qpsi a b c) = fun Y => a * ((B.FE s g Y).2.1 + (B.FE s g Y).2.2) +
      ⟪b, (B.FE s g Y).1⟫ + 3 * c * (B.FE s g Y).2.1 :=
    funext fun Y => vMom_qpsi B (hg.schwartzFn Y) a b c
  have dρ : DifferentiableAt ℝ (fun Y => (B.FE s g Y).2.1 + (B.FE s g Y).2.2) X :=
    dW.snd.fst.add dW.snd.snd
  have h1 := dρ.hasFDerivAt.const_mul a
  have h2 := ((innerSL ℝ b).hasFDerivAt.comp X dW.fst.hasFDerivAt)
  have h3 := dW.snd.fst.hasFDerivAt.const_mul (3 * c)
  have h : HasFDerivAt (vMom B s g (qpsi a b c))
      (a • fderiv ℝ (fun Y => (B.FE s g Y).2.1 + (B.FE s g Y).2.2) X +
        (innerSL ℝ b).comp (fderiv ℝ (fun Y => (B.FE s g Y).1) X) +
        (3 * c) • fderiv ℝ (fun Y => (B.FE s g Y).2.1) X) X := by
    rw [e1]
    exact ((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq
      (Eventually.of_forall fun Y => rfl)
  rw [h.fderiv]
  simp [innerSL_apply_apply]

/-- **The moment identity (3.11)** (BCGJVY Appendix A.2), for every regular family. -/
theorem macro_identity_main (Q : CollisionOperator) (ε₀ : ℝ) {η : ℝ} {Ft : ℝ → PhaseFn}
    (hF : IsRegularFamily η Ft) {s : ℝ} (hs : 0 < s) (X : Vel 3) :
    deriv (fun τ => B.FE τ (Ft τ) X) s - eulerOp B.euler s (B.FE s (Ft s)) X -
        B.microForcing s (B.projMicro s (Ft s)) X + B.errorMacro s X =
      B.FE s (B.residual Q ε₀ Ft s) X := by
  have hs0 : 0 ≤ s := hs.le
  have hg : IsPhaseRegular η (Ft s) := hF.isPhaseRegular s
  have hgX : ∀ τ Y, IsSchwartzFn (Ft τ Y) := fun τ Y => (hF.isPhaseRegular τ).schwartzFn Y
  have hW := contDiff_FE B hs0 hg
  set ej : Fin 3 → Vel 3 := fun j => EuclideanSpace.single j (1 : ℝ) with hej
  -- the time derivative of `F_E`
  have hdj : ∀ j, DifferentiableAt ℝ (fun τ => vMom B τ (Ft τ) (qpsi 0 (ej j) 0) X) s :=
    fun j => (time_moment B hF s X 0 (ej j) 0).1
  have hdP := (time_moment B hF s X 0 0 (1 / 3)).1
  have hd1 := (time_moment B hF s X 1 0 0).1
  have hFE : (fun τ => B.FE τ (Ft τ) X) = fun τ =>
      (∑ j : Fin 3, vMom B τ (Ft τ) (qpsi 0 (ej j) 0) X • ej j,
        vMom B τ (Ft τ) (qpsi 0 0 (1 / 3)) X,
        vMom B τ (Ft τ) (qpsi 1 0 0) X - vMom B τ (Ft τ) (qpsi 0 0 (1 / 3)) X) :=
    funext fun τ => FE_eq_qpsi B (hgX τ X)
  have hD : HasDerivAt (fun τ => B.FE τ (Ft τ) X)
      (∑ j : Fin 3, deriv (fun τ => vMom B τ (Ft τ) (qpsi 0 (ej j) 0) X) s • ej j,
        deriv (fun τ => vMom B τ (Ft τ) (qpsi 0 0 (1 / 3)) X) s,
        deriv (fun τ => vMom B τ (Ft τ) (qpsi 1 0 0) X) s -
          deriv (fun τ => vMom B τ (Ft τ) (qpsi 0 0 (1 / 3)) X) s) s := by
    rw [hFE]
    exact (HasDerivAt.fun_sum fun j _ => (hdj j).hasDerivAt.smul_const (ej j)).prodMk
      (hdP.hasDerivAt.prodMk (hd1.hasDerivAt.sub hdP.hasDerivAt))
  rw [hD.deriv]
  set res := B.residual Q ε₀ Ft s
  have R := fun j : Fin 3 => residual_moment B Q ε₀ hF hs X 0 (ej j) 0
  have RP := residual_moment B Q ε₀ hF hs X 0 0 (1 / 3)
  have R1 := residual_moment B Q ε₀ hF hs X 1 0 0
  have hTm := fun α β γ => tMom_micro B hs0 hg X α β γ
  obtain ⟨T1, Tj, TP⟩ := tMom_projMacro B hs0 hg X
  have hv := fun a b c => vMom_qpsi B (τ := s) (hgX s X) a b c
  have hfd := fun a b c => fderiv_vMom_eq B hg hs0 a b c X (B.cx • X)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j
    -- the residual side
    have hi : ∀ k : Fin 3, Integrable (fun V => √(B.M1 s X V) * res X V * B.Vring s X V k) :=
      fun k => by simpa [hej, qpsi_coord] using (R k).1
    have hres : (B.FE s res X).1 j = ∫ V, √(B.M1 s X V) * res X V * qpsi 0 (ej j) 0
        (B.Vring s X V) := by
      rw [show (B.FE s res X).1 = ∫ V, (√(B.M1 s X V) * res X V) • B.Vring s X V from rfl,
        integral_smul_Vring_coord B hi j, hej, qpsi_coord]
    -- the micro forcing
    have hm : ∀ k : Fin 3, Integrable (fun V => fderiv ℝ (fun Z => √(B.M1 s Z V) *
        B.projMicro s (Ft s) Z V) X V * B.Vring s X V k) :=
      fun k => by simpa [hej, qpsi_coord] using integrable_tMom_micro B hs0 hg X 0 (ej k) 0
    have hmf : (B.microForcing s (B.projMicro s (Ft s)) X).1 j =
        -tMom B s (B.projMicro s (Ft s)) (qpsi 0 (ej j) 0) X := by
      rw [hej, qpsi_coord]
      show -(∫ V, fderiv ℝ (fun Z => √(B.M1 s Z V) * B.projMicro s (Ft s) Z V) X V •
        B.Vring s X V) j = _
      rw [integral_smul_Vring_coord B hm j]; rfl
    have hTj : tMom B s (B.projMacro s (Ft s)) (qpsi 0 (ej j) 0) X =
        trVec B s (B.FE s (Ft s)) X j := by
      rw [hej, qpsi_coord]; exact Tj j
    have hE : ∫ V, B.errorM s X V * qpsi 0 (ej j) 0 (B.Vring s X V) =
        B.Cs s X ^ 3 * B.errorU s X j := by
      rw [hej, qpsi_coord]; exact errorM_moment_vec B s X j
    have hsum : (∑ k : Fin 3, deriv (fun τ => vMom B τ (Ft τ) (qpsi 0 (ej k) 0) X) s • ej k) j =
        deriv (fun τ => vMom B τ (Ft τ) (qpsi 0 (ej j) 0) X) s := by
      fin_cases j <;> simp [hej, Fin.sum_univ_three]
    rw [Prod.fst_add, Prod.fst_sub, Prod.fst_sub, PiLp.add_apply, PiLp.sub_apply,
      PiLp.sub_apply, hsum, hmf, hres, (R j).2, eulerOp_fst B s X hW, hTm, hTj, hE,
      hfd 0 (ej j) 0]
    simp only [hv, hfd, Background.errorMacro, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, map_smul, inner_smul_right, hej,
      EuclideanSpace.inner_single_left, inner_zero_left, inner_add_left, inner_smul_left,
      conj_trivial, map_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, zero_smul]
    ring
  · have hres : (B.FE s res X).2.1 = ∫ V, √(B.M1 s X V) * res X V * qpsi 0 0 (1 / 3)
        (B.Vring s X V) := by rw [qpsi_P]; rfl
    have hmf : (B.microForcing s (B.projMicro s (Ft s)) X).2.1 =
        -tMom B s (B.projMicro s (Ft s)) (qpsi 0 0 (1 / 3)) X := by rw [qpsi_P]; rfl
    have hTP : tMom B s (B.projMacro s (Ft s)) (qpsi 0 0 (1 / 3)) X =
        trP B s (B.FE s (Ft s)) X := by rw [qpsi_P]; exact TP
    have hE : ∫ V, B.errorM s X V * qpsi 0 0 (1 / 3) (B.Vring s X V) =
        B.Cs s X ^ 3 * B.errorP s X := by rw [qpsi_P]; exact errorM_moment_P B s X
    have hsnd : (deriv (fun τ => B.FE τ (Ft τ) X) s).2.1 = _ := congrArg (·.2.1) hD.deriv
    rw [Prod.snd_add, Prod.snd_sub, Prod.snd_sub, Prod.fst_add, Prod.fst_sub, Prod.fst_sub,
      hmf, hres, RP.2, eulerOp_snd B s X hW, hTm, hTP, hE, hfd 0 0 (1 / 3)]
    simp only [hv, Background.errorMacro, smul_eq_mul, map_smul, inner_smul_right,
      real_inner_smul_left, inner_zero_left, zero_mul, mul_zero, add_zero, zero_add, zero_smul]
    ring
  · have hi1 := R1.1
    have hiP := RP.1
    have hres : (B.FE s res X).2.2 =
        (∫ V, √(B.M1 s X V) * res X V * qpsi 1 0 0 (B.Vring s X V)) -
          ∫ V, √(B.M1 s X V) * res X V * qpsi 0 0 (1 / 3) (B.Vring s X V) := by
      rw [← integral_sub hi1 hiP]
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      simp only [qpsi]; simp; ring
    have hmf : (B.microForcing s (B.projMicro s (Ft s)) X).2.2 =
        tMom B s (B.projMicro s (Ft s)) (qpsi 0 0 (1 / 3)) X := by rw [qpsi_P]; rfl
    have hTP : tMom B s (B.projMacro s (Ft s)) (qpsi 0 0 (1 / 3)) X =
        trP B s (B.FE s (Ft s)) X := by rw [qpsi_P]; exact TP
    have hT1 : tMom B s (Ft s) (qpsi 1 0 0) X = trOne B s (B.FE s (Ft s)) X := by
      have h0 := tMom_micro_one B hs0 hg X
      have h1 := hTm 1 0 0
      rw [qpsi_one] at h1 ⊢
      rw [h0, T1] at h1
      linarith
    have hEP : ∫ V, B.errorM s X V * qpsi 0 0 (1 / 3) (B.Vring s X V) =
        B.Cs s X ^ 3 * B.errorP s X := by rw [qpsi_P]; exact errorM_moment_P B s X
    have hE1 : ∫ V, B.errorM s X V * qpsi 1 0 0 (B.Vring s X V) =
        B.Cs s X ^ 3 * B.errorP s X := by
      rw [qpsi_one]; simpa using errorM_moment_one B s X
    have hrho := eulerOp_rho B s X hW
    rw [Prod.snd_add, Prod.snd_sub, Prod.snd_sub, Prod.snd_add, Prod.snd_sub, Prod.snd_sub,
      hmf, hres, R1.2, RP.2, show (eulerOp B.euler s (B.FE s (Ft s)) X).2.2 =
        _ - (eulerOp B.euler s (B.FE s (Ft s)) X).2.1 from eq_sub_of_add_eq' hrho,
      eulerOp_snd B s X hW, hTm, hTP, hT1, hEP, hE1, hfd 0 0 (1 / 3), hfd 1 0 0]
    simp only [hv, Background.errorMacro, smul_eq_mul, map_smul, inner_smul_right,
      real_inner_smul_left, inner_zero_left, zero_mul, mul_zero, add_zero, zero_add, zero_smul]
    ring

end KineticTheory.Landau.Implosion.MacroId
