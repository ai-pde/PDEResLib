import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroSpace
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.MomentIdentity.MacroTransport

/-!
# The moment identity (3.11): the free transport of the full and micro parts

For phase-regular `g` at `s ≥ 0`:

* `integrable_tMom_qpsi`: the free-transport integrand `∇_X(M₁^{1/2}g)·V ψ(V̊)` is integrable for
  quadratic `ψ` (conservation form: `Σₖ ∂ₖ(M₁^{1/2}g Vₖ ψ(V̊)) − M₁^{1/2}g ∇ψ(V̊)·dVr V`,
  differentiation under the integral `FMAux.LDX`);
* `tMom_one_eq`: `∫ ∇_X(M₁^{1/2}g)·V = ∇·(Ū ρ̃ + C̄_s Ũ) = T₁(F_E g)` (`trOne`), from
  `∫ M₁^{1/2}g V = Ū ρ̃ + C̄_s Ũ`; with `tMom_projMacro` the micro part has no mass flux
  (`tMom_micro_one`, (3.14));
* `tMom_micro`: `tMom` of `P_m g` is `tMom` of `g` minus `tMom` of `P_M g`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.MacroId

open KineticTheory.Implosion Background.FMAux PhaseCalc
open FluidEquations.CompressibleEuler.Implosion (div3)

variable (B : KineticTheory.Implosion.Background)

/-- The conservation form of the free-transport integrand, pointwise. -/
theorem tMom_pointwise {s : ℝ} {g : PhaseFn} (hS : Sm g) (X : Vel 3) (α : ℝ) (β : Vel 3)
    (γ : ℝ) (V : Vel 3) :
    ∑ k : Fin 3, fderiv ℝ (fun Z => V k * (√(B.M1 s Z V) * g Z V *
        qpsi α β γ (B.Vring s Z V))) X (EuclideanSpace.single k 1) =
      fderiv ℝ (fun Z => √(B.M1 s Z V) * g Z V) X V * qpsi α β γ (B.Vring s X V) +
        √(B.M1 s X V) * g X V * fderiv ℝ (qpsi α β γ) (B.Vring s X V) (dVr B s X V V) := by
  set A : PhaseFn := fun Z V => √(B.M1 s Z V) * g Z V with hAdef
  have hAS : Sm A := (sm_sqrtM1 B s).mul hS
  obtain ⟨Lv, hLv, hLve⟩ := TrAux.hasFDerivAt_Vring B s X V
  have hA : HasFDerivAt (fun Z => A Z V) (fderiv ℝ (fun Z => A Z V) X) X :=
    ((hAS.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) X).hasFDerivAt
  have hψV := (((contDiff_qpsi α β γ).differentiable (by simp))
    (B.Vring s X V)).hasFDerivAt.comp X hLv
  have hP := hA.fun_mul hψV
  simp only [Function.comp_def] at hP
  have hk : ∀ k : Fin 3, fderiv ℝ (fun Z => V k * (A Z V * qpsi α β γ (B.Vring s Z V))) X
      (EuclideanSpace.single k 1) = V k • (A X V • ((fderiv ℝ (qpsi α β γ)
        (B.Vring s X V)).comp Lv) + qpsi α β γ (B.Vring s X V) • fderiv ℝ (fun Z => A Z V) X)
        (EuclideanSpace.single k 1) := by
    intro k
    rw [(hP.const_mul (V k)).fderiv]; rfl
  simp only [hAdef] at hk
  simp_rw [hk]
  rw [TrAux.sum_coord_mul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hLve, hAdef]
  ring

/-- `g · (Vₖ M₁^{1/2}ψ(V̊))` is locally dominated. -/
theorem ldx_mulV_qpsi {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (α : ℝ) (β : Vel 3) (γ : ℝ) (k : Fin 3) :
    LDX (fun Z V => V k * (√(B.M1 s Z V) * g Z V * qpsi α β γ (B.Vring s Z V))) := by
  obtain ⟨d, hd⟩ := sqrtM1_qpsi_eq B α β γ
  have hΦS : Sm (fun Y W => ∑ i, d i * B.basis i s Y W) :=
    ContDiff.sum fun i _ => contDiff_const.mul (sm_basis B i s)
  have h := TrAux.LDX_mul_poly hg (hΦS.mulV k) 1 (TrAux.mulV_basis_bound B hs d k)
  have e : (fun Z V => V k * (√(B.M1 s Z V) * g Z V * qpsi α β γ (B.Vring s Z V))) =
      fun Z V => g Z V * mulV k (fun Y W => ∑ i, d i * B.basis i s Y W) Z V := by
    funext Z V; simp only [mulV, ← hd]; ring
  rw [e]; exact h

/-- **Integrability of the free-transport integrand** for quadratic weights. -/
theorem integrable_tMom_qpsi {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (X : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) :
    Integrable (fun V => fderiv ℝ (fun Z => √(B.M1 s Z V) * g Z V) X V *
      qpsi α β γ (B.Vring s X V)) := by
  have hint : ∀ k : Fin 3, Integrable fun V => fderiv ℝ (fun Z => V k * (√(B.M1 s Z V) * g Z V *
      qpsi α β γ (B.Vring s Z V))) X (EuclideanSpace.single k 1) := fun k => by
    have hL := ldx_mulV_qpsi B hs hg α β γ k
    exact ((hL.dd k).integrable X).congr
      (Eventually.of_forall fun V => TrAux.dd_eX_eq hL.1 k X V)
  have hD : Integrable fun V => √(B.M1 s X V) * g X V *
      fderiv ℝ (qpsi α β γ) (B.Vring s X V) (dVr B s X V V) := by
    have hp : PolyGrowth fun V => fderiv ℝ (qpsi α β γ) (B.Vring s X V) (dVr B s X V V) := by
      have e : (fun V => fderiv ℝ (qpsi α β γ) (B.Vring s X V) (dVr B s X V V)) = fun V =>
          ⟪β, dVr B s X V V⟫ + γ * (2 * ⟪B.Vring s X V, dVr B s X V V⟫) :=
        funext fun V => fderiv_qpsi α β γ _ _
      rw [e]
      exact ((PolyGrowth.const β).inner (TrAux.polyGrowth_dVr B s X)).add
        ((PolyGrowth.const γ).mul ((PolyGrowth.const 2).mul
          ((Implosion.Background.polyGrowth_Vring_bs B s X).inner (TrAux.polyGrowth_dVr B s X))))
    exact integrable_schwartz_mul_poly (B.isSchwartzFn_sqrtM1_mul s X (hg.schwartzFn X)) hp
  refine ((integrable_finsetSum Finset.univ fun k _ => hint k).sub hD).congr
    (Eventually.of_forall fun V => ?_)
  simp only [Pi.sub_apply]
  rw [tMom_pointwise B hg.1 X α β γ V]
  ring

/-- `∫ M₁^{1/2}g Vₖ = Ūₖ ρ̃ + C̄_s Ũₖ`. -/
theorem integral_sqrtM1_mul_coordV {s : ℝ} {g : PhaseFn} {Y : Vel 3} (hg : IsSchwartzFn (g Y))
    (k : Fin 3) : ∫ V, V k * (√(B.M1 s Y V) * g Y V * qpsi 1 0 0 (B.Vring s Y V)) =
      B.Ubar Y k * ((B.FE s g Y).2.1 + (B.FE s g Y).2.2) + B.Cs s Y * (B.FE s g Y).1 k := by
  have hC := (B.Cs_pos s Y).ne'
  have i1 := integrable_sqrtM1_mul_poly B (τ := s) hg (PolyGrowth.const (1 : ℝ))
  have i2 := integrable_sqrtM1_mul_coord B (τ := s) hg k
  have e : (fun V => V k * (√(B.M1 s Y V) * g Y V * qpsi 1 0 0 (B.Vring s Y V))) = fun V =>
      B.Ubar Y k * (√(B.M1 s Y V) * g Y V * 1) +
        B.Cs s Y * (√(B.M1 s Y V) * g Y V * B.Vring s Y V k) := by
    funext V
    simp only [qpsi, inner_zero_left, zero_mul, add_zero, Background.Vring, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp; ring
  rw [e, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    FE_fst_eq B hg, FE_snd_eq, FE_thd_eq B hg]
  simp only [vMom]; ring

/-- **The mass flux of the free transport**: `∫ ∇_X(M₁^{1/2}g)·V = T₁(F_E g)`. -/
theorem tMom_one_eq {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (X : Vel 3) : tMom B s g (fun _ => 1) X = trOne B s (B.FE s g) X := by
  set W := B.FE s g
  have hW : ContDiff ℝ ∞ W := contDiff_FE B hs hg
  set h : Fin 3 → PhaseFn := fun k Z V => V k * (√(B.M1 s Z V) * g Z V *
    qpsi 1 0 0 (B.Vring s Z V))
  have hL : ∀ k, LDX (h k) := fun k => ldx_mulV_qpsi B hs hg 1 0 0 k
  have hint : ∀ k : Fin 3, Integrable fun V => fderiv ℝ (fun Z => h k Z V) X
      (EuclideanSpace.single k 1) := fun k =>
    (((hL k).dd k).integrable X).congr
      (Eventually.of_forall fun V => TrAux.dd_eX_eq (hL k).1 k X V)
  -- the integrand
  have hpt : ∀ V, fderiv ℝ (fun Z => √(B.M1 s Z V) * g Z V) X V * 1 =
      ∑ k : Fin 3, fderiv ℝ (fun Z => h k Z V) X (EuclideanSpace.single k 1) := by
    intro V
    rw [tMom_pointwise B hg.1 X 1 0 0 V]
    simp [fderiv_qpsi, qpsi]
  have hT : tMom B s g (fun _ => 1) X =
      ∑ k : Fin 3, fderiv ℝ (Iv (h k)) X (EuclideanSpace.single k 1) := by
    simp only [tMom]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ => hint k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hL k).fderiv_apply]
    simp only [PiLp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Iv]
    exact integral_congr_ae (Eventually.of_forall fun V => (TrAux.dd_eX_eq (hL k).1 k X V).symm)
  -- the closed form of the fluxes
  have hIv : ∀ k, Iv (h k) = fun Y => B.Ubar Y k * ((W Y).2.1 + (W Y).2.2) +
      B.Cs s Y * (W Y).1 k := fun k => funext fun Y =>
    integral_sqrtM1_mul_coordV B (hg.schwartzFn Y) k
  have dU : ∀ k, HasFDerivAt (fun Y => B.Ubar Y k)
      ((EuclideanSpace.proj k : Vel 3 →L[ℝ] ℝ).comp (fderiv ℝ B.Ubar X)) X := fun k =>
    TrAux.hasFDerivAt_coord ((B.contDiff_Ubar.differentiable (by simp)) X) k
  have dWd : DifferentiableAt ℝ W X := hW.differentiable (by simp) X
  have dρ : HasFDerivAt (fun Y => (W Y).2.1 + (W Y).2.2)
      (fderiv ℝ (fun Y => (W Y).2.1 + (W Y).2.2) X) X :=
    (dWd.snd.fst.add dWd.snd.snd).hasFDerivAt
  have du : ∀ k, HasFDerivAt (fun Y => (W Y).1 k)
      ((EuclideanSpace.proj k : Vel 3 →L[ℝ] ℝ).comp (fderiv ℝ (fun Y => (W Y).1) X)) X :=
    fun k => TrAux.hasFDerivAt_coord dWd.fst k
  have dC : HasFDerivAt (B.Cs s) (fderiv ℝ (B.Cs s) X) X :=
    (B.differentiableAt_Cs_space s X).hasFDerivAt
  rw [hT]
  simp_rw [hIv]
  have hk : ∀ k : Fin 3, fderiv ℝ (fun Y => B.Ubar Y k * ((W Y).2.1 + (W Y).2.2) +
      B.Cs s Y * (W Y).1 k) X (EuclideanSpace.single k 1) =
      fderiv ℝ B.Ubar X (EuclideanSpace.single k 1) k * ((W X).2.1 + (W X).2.2) +
        B.Ubar X k * fderiv ℝ (fun Y => (W Y).2.1 + (W Y).2.2) X (EuclideanSpace.single k 1) +
        (fderiv ℝ (B.Cs s) X (EuclideanSpace.single k 1) * (W X).1 k +
          B.Cs s X * fderiv ℝ (fun Y => (W Y).1) X (EuclideanSpace.single k 1) k) := by
    intro k
    rw [(((dU k).fun_mul dρ).fun_add (dC.fun_mul (du k))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    ring
  simp_rw [hk]
  simp only [trOne, div3, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Implosion.LEsAux.fderiv_eq_sum (fderiv ℝ (fun Y => (W Y).2.1 + (W Y).2.2) X) (B.Ubar X),
    TrAux.inner_coord]
  simp only [← TrAux.gradient_coord]
  ring_nf

/-- The free-transport integrand of `P_m g` is that of `g` minus that of `P_M g`. -/
theorem integrand_micro_eq {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (X V : Vel 3) :
    fderiv ℝ (fun Z => √(B.M1 s Z V) * B.projMicro s g Z V) X V =
      fderiv ℝ (fun Z => √(B.M1 s Z V) * g Z V) X V -
        fderiv ℝ (fun Z => √(B.M1 s Z V) * B.projMacro s g Z V) X V := by
  have hPr : IsPhaseRegular η (B.projMacro s g) := PMReg.isPhaseRegular_projMacro' hg B hs
  have h1 : DifferentiableAt ℝ (fun Z => √(B.M1 s Z V) * g Z V) X :=
    ((((sm_sqrtM1 B s).mul hg.1).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp)) X
  have h2 : DifferentiableAt ℝ (fun Z => √(B.M1 s Z V) * B.projMacro s g Z V) X :=
    ((((sm_sqrtM1 B s).mul hPr.1).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp)) X
  have e : (fun Z => √(B.M1 s Z V) * B.projMicro s g Z V) =
      fun Z => √(B.M1 s Z V) * g Z V - √(B.M1 s Z V) * B.projMacro s g Z V := by
    funext Z; simp only [Background.projMicro]; ring
  rw [e, fderiv_fun_sub h1 h2]
  rfl

/-- Integrability of the free-transport integrand of `P_m g`. -/
theorem integrable_tMom_micro {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (X : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) :
    Integrable (fun V => fderiv ℝ (fun Z => √(B.M1 s Z V) * B.projMicro s g Z V) X V *
      qpsi α β γ (B.Vring s X V)) := by
  have hPr : IsPhaseRegular η (B.projMacro s g) := PMReg.isPhaseRegular_projMacro' hg B hs
  refine ((integrable_tMom_qpsi B hs hg X α β γ).sub
    (integrable_tMom_qpsi B hs hPr X α β γ)).congr (Eventually.of_forall fun V => ?_)
  simp only [Pi.sub_apply]
  rw [integrand_micro_eq B hs hg X V]
  ring

/-- **The micro free transport** is that of `g` minus that of `P_M g`. -/
theorem tMom_micro {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (X : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) :
    tMom B s (B.projMicro s g) (qpsi α β γ) X =
      tMom B s g (qpsi α β γ) X - tMom B s (B.projMacro s g) (qpsi α β γ) X := by
  have hPr : IsPhaseRegular η (B.projMacro s g) := PMReg.isPhaseRegular_projMacro' hg B hs
  have i1 := integrable_tMom_qpsi B hs hg X α β γ
  have i2 := integrable_tMom_qpsi B hs hPr X α β γ
  simp only [tMom]
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only
  rw [integrand_micro_eq B hs hg X V]
  ring

/-- `T₁(P_m g) = 0`. -/
theorem tMom_micro_one {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (X : Vel 3) : tMom B s (B.projMicro s g) (fun _ => 1) X = 0 := by
  have h := tMom_micro B hs hg X 1 0 0
  rw [qpsi_one] at h
  rw [h, tMom_one_eq B hs hg, (tMom_projMacro B hs hg X).1, sub_self]

end KineticTheory.Landau.Implosion.MacroId
