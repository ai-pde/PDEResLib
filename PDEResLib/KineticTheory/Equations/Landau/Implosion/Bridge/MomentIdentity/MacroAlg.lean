import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroBase
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.Fields

/-!
# The moment identity (3.11): `L_{E,s}` in terms of the free-transport closed forms

BCGJVY Appendix A.2, final collection of terms. Part B's `L_{U,s}, L_{P,s}, L_{B,s}` (3.9c) of
the modified profile `B.euler` (`eulerOp`), applied to a smooth macro field `W = (u, p, b)`,
`ρ = p + b`, are written through the closed forms `trVec`, `trP`, `trOne` of the free transport
of `M₁^{1/2}F_M(W)` and the remaining terms of the moment computation (from `∂_s`,
`c̄_x X·∇_X`, `c̄_v V·∇_V`), with `a = ∂_s C̄_s / C̄_s`, `g_X = ∇C̄_s·X / C̄_s`:

  `L_{U,s}W = −a u − c̄_x ∇u X − c̄_x g_X u − c̄_x C̄_s⁻¹ ρ ∇Ū X + c̄_v (4u + C̄_s⁻¹ ρ Ū) − T_{V̊}`,
  `L_{P,s}W = −2a p − c̄_x ∇p·X − 2c̄_x g_X p − (2/3)c̄_x C̄_s⁻¹ (∇Ū X)·u
              + c̄_v (5p + (2/3)C̄_s⁻¹ Ū·u) − T_P`,
  `L_{P,s}W + L_{B,s}W = −c̄_x ∇ρ·X + 3c̄_v ρ − T₁`.

Uses `E_C`, `E_U` of the modified profile (`EU_eq_of_vel` with the profile momentum equation
`ImplodingProfile.modBg_vel`, which turns `3C̄_s⁻¹C̄∇C̄` into `Ū`-terms) and
`Background.Cs_eq_modSound`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion (div3)

variable (B : KineticTheory.Implosion.Background)

/-- The `Ũ`-component of `L_{E,s}` (see the module docstring). -/
theorem eulerOp_fst (s : ℝ) (X : Vel 3) {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    (eulerOp B.euler s W X).1 =
      -((deriv (fun τ => B.Cs τ X) s / B.Cs s X) • (W X).1) -
        B.cx • fderiv ℝ (fun Y => (W Y).1) X X -
        (B.cx * (⟪gradient (B.Cs s) X, X⟫ / B.Cs s X)) • (W X).1 -
        (B.cx * (B.Cs s X)⁻¹ * ((W X).2.1 + (W X).2.2)) • fderiv ℝ B.Ubar X X +
        B.cv • ((4 : ℝ) • (W X).1 + ((B.Cs s X)⁻¹ * ((W X).2.1 + (W X).2.2)) • B.Ubar X) -
        trVec B s W X := by
  have hC := B.Cs_pos s X
  have hCs : (B.P.modBg B.χ B.R0).Cs = B.Cs := funext fun τ => (B.Cs_eq_modSound τ).symm
  have hg : ∀ v, fderiv ℝ (B.Cs s) X v = ⟪gradient (B.Cs s) X, v⟫ := fun v => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hU : B.Ubar = FluidEquations.CompressibleEuler.Implosion.velField B.P.U := rfl
  have hcx : B.cx = B.P.cx := rfl
  have hcv : B.cv = B.P.cv := rfl
  have hvel := B.P.modBg_vel B.χ B.R0 X
  simp only [eulerOp, Background.euler, FluidEquations.CompressibleEuler.Implosion.Background.LU,
    FluidEquations.CompressibleEuler.Implosion.Background.EC,
    FluidEquations.CompressibleEuler.Implosion.dS, hCs, trVec] at hvel ⊢
  simp only [FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.modBg] at hvel ⊢
  rw [hU, hcx, hcv]
  have _hW := hW
  set U := FluidEquations.CompressibleEuler.Implosion.velField B.P.U
  set Cb := FluidEquations.CompressibleEuler.Implosion.soundField B.P.C
  set C := B.Cs s X
  set ρ := (W X).2.1 + (W X).2.2
  have hv : (3 * Cb X) • gradient Cb X = B.P.cv • U X - fderiv ℝ U X (B.P.cx • X + U X) := by
    rw [← hvel]; abel
  rw [show (3 * C⁻¹ * Cb X * ρ) • gradient Cb X = (C⁻¹ * ρ) • ((3 * Cb X) • gradient Cb X) by
    rw [smul_smul]; congr 1; ring, hv]
  simp only [map_add, map_smul, hg, inner_add_right, inner_smul_right]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  field_simp
  ring

/-- The `P̃`-component of `L_{E,s}` (see the module docstring). -/
theorem eulerOp_snd (s : ℝ) (X : Vel 3) {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    (eulerOp B.euler s W X).2.1 =
      -(2 * (deriv (fun τ => B.Cs τ X) s / B.Cs s X) * (W X).2.1) -
        B.cx * fderiv ℝ (fun Y => (W Y).2.1) X X -
        2 * B.cx * (⟪gradient (B.Cs s) X, X⟫ / B.Cs s X) * (W X).2.1 -
        2 / 3 * B.cx * (B.Cs s X)⁻¹ * ⟪fderiv ℝ B.Ubar X X, (W X).1⟫ +
        B.cv * (5 * (W X).2.1 + 2 / 3 * (B.Cs s X)⁻¹ * ⟪B.Ubar X, (W X).1⟫) -
        trP B s W X := by
  have hC := B.Cs_pos s X
  have hCs : (B.P.modBg B.χ B.R0).Cs = B.Cs := funext fun τ => (B.Cs_eq_modSound τ).symm
  have hg : ∀ v, fderiv ℝ (B.Cs s) X v = ⟪gradient (B.Cs s) X, v⟫ := fun v => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hU : B.Ubar = FluidEquations.CompressibleEuler.Implosion.velField B.P.U := rfl
  have hcx : B.cx = B.P.cx := rfl
  have hcv : B.cv = B.P.cv := rfl
  have hd : DifferentiableAt ℝ ((B.P.modBg B.χ B.R0).Cs s) X := by
    rw [hCs]; exact B.differentiableAt_Cs_space s X
  have hEU := FluidEquations.CompressibleEuler.Implosion.Background.EU_eq _ hd
    (by rw [hCs]; exact hC.ne')
  simp only [eulerOp, Background.euler, FluidEquations.CompressibleEuler.Implosion.Background.LP,
    hEU, FluidEquations.CompressibleEuler.Implosion.Background.EC,
    FluidEquations.CompressibleEuler.Implosion.dS, hCs, trP]
  simp only [FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.modBg]
  rw [hU, hcx, hcv]
  clear hEU hd
  have _hW := hW
  set U := FluidEquations.CompressibleEuler.Implosion.velField B.P.U
  set C := B.Cs s X
  simp only [map_add, map_smul, hg, inner_add_right, inner_smul_right, inner_sub_right,
    real_inner_comm (W X).1]
  field_simp
  ring

/-- The `ρ̃ = P̃ + B̃` combination of `L_{E,s}` (see the module docstring). -/
theorem eulerOp_rho (s : ℝ) (X : Vel 3) {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    (eulerOp B.euler s W X).2.1 + (eulerOp B.euler s W X).2.2 =
      -(B.cx * fderiv ℝ (fun Y => (W Y).2.1 + (W Y).2.2) X X) +
        3 * B.cv * ((W X).2.1 + (W X).2.2) - trOne B s W X := by
  have hC := B.Cs_pos s X
  have hCs : (B.P.modBg B.χ B.R0).Cs = B.Cs := funext fun τ => (B.Cs_eq_modSound τ).symm
  have hg : ∀ v, fderiv ℝ (B.Cs s) X v = ⟪gradient (B.Cs s) X, v⟫ := fun v => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hU : B.Ubar = FluidEquations.CompressibleEuler.Implosion.velField B.P.U := rfl
  have hcx : B.cx = B.P.cx := rfl
  have hcv : B.cv = B.P.cv := rfl
  have hd : DifferentiableAt ℝ ((B.P.modBg B.χ B.R0).Cs s) X := by
    rw [hCs]; exact B.differentiableAt_Cs_space s X
  have hEU := FluidEquations.CompressibleEuler.Implosion.Background.EU_eq _ hd
    (by rw [hCs]; exact hC.ne')
  have hp : DifferentiableAt ℝ (fun Y => (W Y).2.1) X :=
    ((hW.differentiable (by simp)) X).snd.fst
  have hb : DifferentiableAt ℝ (fun Y => (W Y).2.2) X :=
    ((hW.differentiable (by simp)) X).snd.snd
  have hpb : fderiv ℝ (fun Y => (W Y).2.1 + (W Y).2.2) X =
      fderiv ℝ (fun Y => (W Y).2.1) X + fderiv ℝ (fun Y => (W Y).2.2) X := fderiv_add hp hb
  simp only [eulerOp, Background.euler, FluidEquations.CompressibleEuler.Implosion.Background.LP,
    FluidEquations.CompressibleEuler.Implosion.Background.LB,
    hEU, FluidEquations.CompressibleEuler.Implosion.Background.EC,
    FluidEquations.CompressibleEuler.Implosion.dS, hCs, trOne, hpb]
  simp only [FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.modBg]
  rw [hU, hcx, hcv]
  clear hW hEU hd hpb hp hb
  set U := FluidEquations.CompressibleEuler.Implosion.velField B.P.U
  set C := B.Cs s X
  simp only [map_add, map_smul, hg, inner_add_right, inner_smul_right, inner_sub_right,
    real_inner_comm (W X).1, add_apply]
  field_simp
  ring

end KineticTheory.Landau.Implosion.MacroId
