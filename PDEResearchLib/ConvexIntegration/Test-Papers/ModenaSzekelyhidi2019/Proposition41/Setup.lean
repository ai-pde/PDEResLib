import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Step
import PDEResearchLib.ConvexIntegration.Library.Flow.FlowFamilies
import PDEResearchLib.ConvexIntegration.Library.Transport.TimePartition
import PDEResearchLib.ConvexIntegration.Library.Transport.DefectCutoff
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Blocks
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Antidivergence
import PDEResearchLib.ConvexIntegration.Library.Operators.AntidivergenceParam
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoDerivatives
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoBlocks
import PDEResearchLib.ConvexIntegration.Library.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Library.Operators.ImprovedHolder
import PDEResearchLib.ConvexIntegration.Library.Operators.DivergenceAlgebra
import PDEResearchLib.ConvexIntegration.Library.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Library.Scheme.ParameterLimits
import PDEResearchLib.ConvexIntegration.Library.Torus.EstimateTools

/-!
# The construction of Proposition 4.1 (Sections 5.2 and 6.1)

`StepData n` collects everything of one step of the scheme that does not depend on the
oscillation and concentration parameters: the solution `s₀ = (ρ₀, u₀, R₀)` of the
continuity-defect equation, `η, δ`, the cutoff `ψ` of (54), the time scale `τ = 1/N`, the
two-time flow `X` of (a cut-off of) `u₀` and the bound `‖DΦₖ‖, ‖DΦₖ⁻¹‖ ≤ 2` on the support of
`ζₖ`. The parameters `l : Fin 2 → ℕ` (oscillations `λ', λ''`) and `m : Fin 2 → ℝ` (concentrations
`μ', μ''`) enter as arguments; the index `k` uses `(l, m) (k mod 2)`.

**The construction in Lagrangian coordinates.** With `Φₖ = X(tₖ; t, ·)` (`tₖ = (k + 1/2)τ`), the
push-forward `R̃ₖ = (DΦₖ R₀) ∘ Φₖ⁻¹` of the defect and the coefficients
`cₖⱼ = η ψ ζₖ R̃ₖ,ⱼ`, the perturbations are

  `ϑ = Σₖ θ̃ₖ(t, Φₖ)`, `θ̃ₖ = Σⱼ cₖⱼ Θʲ(λₖ ·)`,   `ϑ_c = −∫ ϑ`,
  `w = Σₖ η⁻¹ ψ ζₖ Φₖ^*(Wvec(λₖ ·))`,

and `ρ₁ = ρ₀ + ϑ + ϑ_c`, `u₁ = u₀ + w`. Compared with (55) the density coefficient is
`(DΦₖ R₀)ⱼ` instead of `R₀,ⱼ`; then `ϑ w` reproduces `ψ² Σ ζₖ² R₀` exactly in average and the
term `R_flow` of (64) does not appear. The new defect field is

  `−R₁ = R_quadr + R_int + R_ψ + R_transport + R_Nash + R_corr`

(`StepData.R₁`), with the pieces defined below in the same notation as Section 6 of the paper.
This file defines all objects and proves their smoothness; the continuity-defect equation is in
`Proposition41/Equation.lean`, the estimates in `Proposition41/Estimates.lean`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

/-- The midpoint `tₖ = (k + 1/2)/N`. -/
noncomputable def tk (N k : ℕ) : ℝ := ((k : ℝ) + 1 / 2) / N

/-- The parity of `k`, selecting the scale `(λ', μ')` or `(λ'', μ'')`. -/
def par (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt _ two_pos⟩

/-- The data of one step, except for the oscillation and concentration parameters. -/
structure StepData (n : ℕ) where
  hn : 2 ≤ n
  P : Profile
  s₀ : ClassicalDefect (Fin (n + 1))
  η : ℝ
  η_pos : 0 < η
  δ : ℝ
  δ_pos : 0 < δ
  ψ : DefectCutoff s₀.R δ
  N : ℕ
  N_pos : 0 < N
  ũ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  X : ℝ → ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  ũ_eq : ∀ t ∈ Icc (-2 : ℝ) 3, ũ t = s₀.u t
  hX : IsTwoTimeFlow ũ X
  normD_le : ∀ k < N, ∀ t, zeta N k t ≠ 0 →
    (hX.sdiff (tk N k) t).normD ≤ 2 ∧ (hX.sdiff (tk N k) t).normDinv ≤ 2

namespace StepData

variable {n : ℕ} (D : StepData n)

/-! ### The flow maps and the slow coefficients -/

/-- The inverse flow map `Φₖ(t) = X(tₖ; t, ·)`. -/
noncomputable def Φ (k : ℕ) : SFlow (Fin (n + 1)) := D.hX.inverseFlow (tk D.N k)

/-- The push-forward `R̃ₖ(t, y) = DΦₖ(t)(Φₖ⁻¹ y) R₀(t, Φₖ⁻¹ y)` of the defect. -/
noncomputable def Rt (k : ℕ) (t : ℝ) (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fderiv ℝ (D.Φ k t) ((D.Φ k t).invFun y) (D.s₀.R t ((D.Φ k t).invFun y))

/-- The slow coefficients `cₖⱼ = η ψ ζₖ R̃ₖ,ⱼ`. -/
noncomputable def coef (k : ℕ) (j : Fin (n + 1)) (t : ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  D.η * D.ψ.ψ t * zeta D.N k t * D.Rt k t y j

/-- Their time derivatives `Fₖⱼ = ∂ₜ cₖⱼ` (the coefficients of the transport term (68)). -/
noncomputable def F (k : ℕ) (j : Fin (n + 1)) (t : ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  dt (D.coef k j) t y

theorem Rt_smooth (k : ℕ) : IsSmoothPeriodic (D.Rt k) :=
  (D.Φ k).isSmoothPeriodic_pushforward D.s₀.R_smooth

theorem coef_smooth (k : ℕ) (j : Fin (n + 1)) : IsSmoothPeriodic (D.coef k j) :=
  ((IsSmoothPeriodic.ofTime (contDiff_const.mul D.ψ.smooth)).mul
    (IsSmoothPeriodic.ofTime (contDiff_zeta D.N_pos k))).mul ((D.Rt_smooth k).apply j)

theorem F_smooth (k : ℕ) (j : Fin (n + 1)) : IsSmoothPeriodic (D.F k j) := (D.coef_smooth k j).dt

/-- `R₀ = Φₖ^* R̃ₖ`. -/
theorem pullback_Rt (k : ℕ) (t : ℝ) : (D.Φ k t).pullback (D.Rt k t) = D.s₀.R t := by
  funext x
  simp only [SDiff.pullback, Rt, SDiff.invFun_apply]
  exact (D.Φ k t).fderiv_invFun_fderiv_apply x _

/-! ### The perturbations -/

variable (l : Fin 2 → ℕ) (m : Fin 2 → ℝ)

/-- `θ̃ₖ(t, y) = Σⱼ cₖⱼ(t, y) Θʲ_{μₖ}(λₖ y)`. -/
noncomputable def θt (k : ℕ) (t : ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j, D.coef k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y)

/-- `ϑₖ(t, x) = θ̃ₖ(t, Φₖ(t, x))`. -/
noncomputable def ϑk (k : ℕ) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ := D.θt l m k t (D.Φ k t x)

/-- The density perturbation `ϑ = Σₖ ϑₖ`. -/
noncomputable def ϑ (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ := ∑ k ∈ Finset.range D.N, D.ϑk l m k t x

/-- The mean correction `ϑ_c(t) = −∫ ϑ(t)`. -/
noncomputable def ϑc (t : ℝ) : ℝ := -∫ x, D.ϑ l m t x ∂(vol (Fin (n + 1)))

/-- `wₖ(t, x) = η⁻¹ ψ(t) ζₖ(t) Φₖ(t)^*(Wvec_{μₖ}(λₖ ·))(x)`. -/
noncomputable def wk (k : ℕ) (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (D.η⁻¹ * D.ψ.ψ t * zeta D.N k t) • (D.Φ k t).pullback (Wvec D.P (m (par k)) (l (par k))) x

/-- The field perturbation `w = Σₖ wₖ`. -/
noncomputable def w (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ k ∈ Finset.range D.N, D.wk l m k t x

/-- The new density `ρ₁ = ρ₀ + ϑ + ϑ_c`. -/
noncomputable def ρ₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ := D.s₀.ρ t x + D.ϑ l m t x + D.ϑc l m t

/-- The new field `u₁ = u₀ + w`. -/
noncomputable def u₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := D.s₀.u t x + D.w l m t x

/-! ### The new defect field -/

/-- In Lagrangian coordinates, the antidivergence of the quadratic term:
`Σⱼ R(∂ⱼ R̃ₖ,ⱼ · (θwⱼ(λₖ ·) − 1))`. -/
noncomputable def Rq (k : ℕ) (t : ℝ) (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ j, bilinearAntidiv (pd j fun y => D.Rt k t y j)
    (fun y => θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1) y

/-- `R_quadr = Σₖ ψ² ζₖ² Φₖ^* Rqₖ` (66). -/
noncomputable def Rquadr (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ k ∈ Finset.range D.N, (D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2) • (D.Φ k t).pullback (D.Rq l m k t) x

/-- `R_int = Σ_{k ≠ k'} ϑₖ wₖ'` (63): the interaction of different time cutoffs. -/
noncomputable def Rint (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ k ∈ Finset.range D.N, ∑ k' ∈ (Finset.range D.N).erase k, D.ϑk l m k t x • D.wk l m k' t x

/-- `R_ψ = −(1 − ψ² Σₖ ζₖ²) R₀` (65). -/
noncomputable def Rψ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  -((1 - D.ψ.ψ t ^ 2 * ∑ k ∈ Finset.range D.N, zeta D.N k t ^ 2) • D.s₀.R t x)

/-- `R_transport = Σₖⱼ Φₖ^* R(Fₖⱼ · Θʲ(λₖ ·) − mean)` (70). -/
noncomputable def Rtr (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ k ∈ Finset.range D.N, ∑ j, (D.Φ k t).pullback
    (fun y => bilinearAntidiv (D.F k j t) (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y) x

/-- `R_Nash = ρ₀ w` (60). -/
noncomputable def RNash (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  D.s₀.ρ t x • D.w l m t x

/-- `R_corr = ϑ_c w` (60). -/
noncomputable def Rcorr (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := D.ϑc l m t • D.w l m t x

/-- **The new defect field** `R₁ = −(R_quadr + R_int + R_ψ + R_transport + R_Nash + R_corr)` (62). -/
noncomputable def R₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  -(D.Rquadr l m t x + D.Rint l m t x + D.Rψ t x + D.Rtr l m t x + D.RNash l m t x
    + D.Rcorr l m t x)

/-! ### Smoothness -/

variable {l m}

omit D in
theorem two_le_m (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (i : Fin 2) : 2 ≤ m i := by
  have : (2 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    linarith
  linarith [hm i]

section smooth

variable (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i)
include hm

theorem Θnsmul_smooth (k : ℕ) (j : Fin (n + 1)) :
    IsSmoothPeriodic fun (_ : ℝ) (y : Fin (n + 1) → ℝ) => Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) :=
  IsSmoothPeriodic.ofSpace ((contDiff_Θ D.P (two_le_m hm _) j).comp (contDiff_const_smul _))
    ((isPeriodic_Θ D.P j).nsmul _)

theorem θwnsmul_smooth (k : ℕ) (j : Fin (n + 1)) :
    IsSmoothPeriodic fun (_ : ℝ) (y : Fin (n + 1) → ℝ) =>
      θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1 :=
  IsSmoothPeriodic.ofSpace
    (((contDiff_θw D.P (two_le_m hm _) j).comp (contDiff_const_smul _)).sub contDiff_const)
    (((isPeriodic_θw D.P _ j).nsmul _).sub (IsPeriodic.const 1))

theorem θt_smooth (k : ℕ) : IsSmoothPeriodic (D.θt l m k) :=
  IsSmoothPeriodic.sum Finset.univ fun j _ => (D.coef_smooth k j).mul (D.Θnsmul_smooth hm k j)

theorem ϑk_smooth (k : ℕ) : IsSmoothPeriodic (D.ϑk l m k) := (D.Φ k).isSmoothPeriodic_comp (D.θt_smooth hm k)

theorem ϑ_smooth : IsSmoothPeriodic (D.ϑ l m) :=
  IsSmoothPeriodic.sum _ fun k _ => D.ϑk_smooth hm k

theorem contDiff_ϑc : ContDiff ℝ ∞ (D.ϑc l m) := (D.ϑ_smooth hm).contDiff_integral.neg

theorem ϑc_smooth : IsSmoothPeriodic fun t (_ : Fin (n + 1) → ℝ) => D.ϑc l m t :=
  IsSmoothPeriodic.ofTime (D.contDiff_ϑc hm)

theorem Wvec_smooth (k : ℕ) :
    IsSmoothPeriodic fun (_ : ℝ) => Wvec (n := n) D.P (m (par k)) (l (par k)) :=
  IsSmoothPeriodic.ofSpace (contDiff_Wvec D.P (two_le_m hm _) _) (isPeriodic_Wvec D.P _ _)

theorem wk_smooth (k : ℕ) : IsSmoothPeriodic (D.wk l m k) :=
  (IsSmoothPeriodic.ofTime ((contDiff_const.mul D.ψ.smooth).mul (contDiff_zeta D.N_pos k))).smul
    ((D.Φ k).isSmoothPeriodic_pullback (D.Wvec_smooth hm k))

theorem w_smooth : IsSmoothPeriodic (D.w l m) := IsSmoothPeriodic.sum _ fun k _ => D.wk_smooth hm k

theorem ρ₁_smooth : IsSmoothPeriodic (D.ρ₁ l m) :=
  (D.s₀.ρ_smooth.add (D.ϑ_smooth hm)).add (D.ϑc_smooth hm)

theorem u₁_smooth : IsSmoothPeriodic (D.u₁ l m) := D.s₀.u_smooth.add (D.w_smooth hm)

theorem Rq_smooth (k : ℕ) : IsSmoothPeriodic (D.Rq l m k) where
  contDiff := by
    show ContDiff ℝ ∞ fun p : ℝ × (Fin (n + 1) → ℝ) => ∑ j, bilinearAntidiv
      (pd j fun y => D.Rt k p.1 y j) (fun y => θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1) p.2
    exact ContDiff.sum fun j _ => contDiff_bilinearAntidiv_param
      (F := fun t => pd j fun y => D.Rt k t y j)
      (H := fun _ y => θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1)
      (((D.Rt_smooth k).apply j).pd j).contDiff (D.θwnsmul_smooth hm k j).contDiff
  periodic t := IsPeriodic.sum Finset.univ fun j _ =>
    ((((D.Rt_smooth k).apply j).pd j).periodic t).bilinearAntidiv
      ((((D.Rt_smooth k).apply j).pd j).contDiff_slice t |>.of_le (by exact_mod_cast le_top))
      ((D.θwnsmul_smooth hm k j).periodic t) ((D.θwnsmul_smooth hm k j).continuous_slice t)

theorem Rquadr_smooth : IsSmoothPeriodic (D.Rquadr l m) :=
  IsSmoothPeriodic.sum _ fun k _ =>
    (IsSmoothPeriodic.ofTime ((D.ψ.smooth.pow 2).mul ((contDiff_zeta D.N_pos k).pow 2))).smul
      ((D.Φ k).isSmoothPeriodic_pullback (D.Rq_smooth hm k))

theorem Rint_smooth : IsSmoothPeriodic (D.Rint l m) :=
  IsSmoothPeriodic.sum _ fun k _ => IsSmoothPeriodic.sum _ fun k' _ =>
    (D.ϑk_smooth hm k).smul (D.wk_smooth hm k')

omit hm in
theorem Rψ_smooth : IsSmoothPeriodic D.Rψ :=
  ((IsSmoothPeriodic.ofTime (contDiff_const.sub ((D.ψ.smooth.pow 2).mul
    (ContDiff.sum fun k _ => (contDiff_zeta D.N_pos k).pow 2)))).smul D.s₀.R_smooth).neg

theorem Btr_smooth (k : ℕ) (j : Fin (n + 1)) :
    IsSmoothPeriodic fun t y => bilinearAntidiv (D.F k j t)
      (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y where
  contDiff := contDiff_bilinearAntidiv_param (D.F_smooth k j).contDiff (D.Θnsmul_smooth hm k j).contDiff
  periodic t := ((D.F_smooth k j).periodic t).bilinearAntidiv
    ((D.F_smooth k j).contDiff_slice t |>.of_le (by exact_mod_cast le_top))
    ((D.Θnsmul_smooth hm k j).periodic t) ((D.Θnsmul_smooth hm k j).continuous_slice t)

theorem Rtr_smooth : IsSmoothPeriodic (D.Rtr l m) :=
  IsSmoothPeriodic.sum _ fun k _ => IsSmoothPeriodic.sum _ fun j _ =>
    (D.Φ k).isSmoothPeriodic_pullback (D.Btr_smooth hm k j)

theorem RNash_smooth : IsSmoothPeriodic (D.RNash l m) := D.s₀.ρ_smooth.smul (D.w_smooth hm)

theorem Rcorr_smooth : IsSmoothPeriodic (D.Rcorr l m) := (D.ϑc_smooth hm).smul (D.w_smooth hm)

theorem R₁_smooth : IsSmoothPeriodic (D.R₁ l m) :=
  (((((D.Rquadr_smooth hm).add (D.Rint_smooth hm)).add D.Rψ_smooth).add (D.Rtr_smooth hm)).add
    (D.RNash_smooth hm)).add (D.Rcorr_smooth hm) |>.neg

end smooth

end StepData

end ConvexIntegration.NonRenormalized

namespace ConvexIntegration.NonRenormalized.StepData

open MeasureTheory Set Filter Topology Torus

variable {n : ℕ} (D : StepData n) (l : Fin 2 → ℕ) (m : Fin 2 → ℝ)

/-! ### Exact preservation where `ψ = 0` -/

theorem coef_eq_zero {t : ℝ} (ht : D.ψ.ψ t = 0) (k : ℕ) (j : Fin (n + 1)) : D.coef k j t = 0 := by
  funext y; simp [coef, ht]

theorem ϑk_eq_zero {t : ℝ} (ht : D.ψ.ψ t = 0) (k : ℕ) : D.ϑk l m k t = 0 := by
  funext x; simp [ϑk, θt, D.coef_eq_zero ht]

theorem ϑ_eq_zero {t : ℝ} (ht : D.ψ.ψ t = 0) : D.ϑ l m t = 0 := by
  funext x; simp [ϑ, D.ϑk_eq_zero l m ht]

theorem ϑc_eq_zero {t : ℝ} (ht : D.ψ.ψ t = 0) : D.ϑc l m t = 0 := by
  simp [ϑc, D.ϑ_eq_zero l m ht]

theorem wk_eq_zero {t : ℝ} (ht : D.ψ.ψ t = 0) (k : ℕ) : D.wk l m k t = 0 := by
  funext x; simp [wk, ht]

theorem w_eq_zero {t : ℝ} (ht : D.ψ.ψ t = 0) : D.w l m t = 0 := by
  funext x; simp [w, D.wk_eq_zero l m ht]

/-- Near a zero of `R₀` the coefficients vanish identically, hence so do their time derivatives. -/
theorem F_eq_zero {t : ℝ} (h : D.s₀.R t = 0) (k : ℕ) (j : Fin (n + 1)) : D.F k j t = 0 := by
  funext y
  have hev : (fun s => D.coef k j s y) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [D.ψ.eventually_zero t h] with s hs
    simp [coef, hs]
  simp only [F, dt, Pi.zero_apply]
  rw [hev.deriv_eq, deriv_const]

/-- **Exact preservation**: if `R₀(t) = 0` then `R₁(t) = 0`. -/
theorem R₁_eq_zero {t : ℝ} (h : D.s₀.R t = 0) : D.R₁ l m t = 0 := by
  have hψ : D.ψ.ψ t = 0 := D.ψ.eq_zero_of_R₀ h
  funext x
  have h1 : D.Rquadr l m t x = 0 := by simp [Rquadr, hψ]
  have h2 : D.Rint l m t x = 0 := by simp [Rint, D.ϑk_eq_zero l m hψ]
  have h3 : D.Rψ t x = 0 := by simp [Rψ, h]
  have h4 : D.Rtr l m t x = 0 := by
    have hz : ∀ (k : ℕ) (j : Fin (n + 1)),
        (fun y => bilinearAntidiv (D.F k j t) (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y)
          = fun _ => 0 := fun k j => by
      rw [D.F_eq_zero h k j]
      exact bilinearAntidiv_zero_fun _
    simp only [Rtr, hz]
    simp [SDiff.pullback]
  have h5 : D.RNash l m t x = 0 := by simp [RNash, D.w_eq_zero l m hψ]
  have h6 : D.Rcorr l m t x = 0 := by simp [Rcorr, D.w_eq_zero l m hψ]
  simp [R₁, h1, h2, h3, h4, h5, h6]

theorem ρ₁_eq {t : ℝ} (h : D.s₀.R t = 0) : D.ρ₁ l m t = D.s₀.ρ t := by
  have hψ : D.ψ.ψ t = 0 := D.ψ.eq_zero_of_R₀ h
  funext x; simp [ρ₁, D.ϑ_eq_zero l m hψ, D.ϑc_eq_zero l m hψ]

theorem u₁_eq {t : ℝ} (h : D.s₀.R t = 0) : D.u₁ l m t = D.s₀.u t := by
  have hψ : D.ψ.ψ t = 0 := D.ψ.eq_zero_of_R₀ h
  funext x; simp [u₁, D.w_eq_zero l m hψ]

end ConvexIntegration.NonRenormalized.StepData

namespace ConvexIntegration.NonRenormalized

open MeasureTheory Set Filter Topology Torus

/-! ### Constants of the estimates -/

/-- `‖Θʲ‖_{L¹} = ‖φ‖_{L¹}ⁿ`. -/
noncomputable def cΘ (P : Profile) (n : ℕ) : ℝ := (∫ s, |P.φ s|) ^ n

theorem cΘ_nonneg (P : Profile) {n : ℕ} : 0 ≤ cΘ P n :=
  pow_nonneg (integral_nonneg fun _ => abs_nonneg _) _

/-- The `W^{1,p}` size of the oscillating Mikado field at scales `(λ, μ)`. -/
noncomputable def Sw (P : Profile) (n : ℕ) (p : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * (μ⁻¹ * ∫ s, |P.φ s| ^ p) ^ ((n : ℝ) / p)
    + ((n + 1 : ℕ) : ℝ) ^ 2 * l * (μ ^ (1 - (n : ℝ) / p) * cpd P n p)

/-- The interaction constant at concentration `μ`. -/
noncomputable def Kint (P : Profile) (n : ℕ) (μ : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), (supNorm (fderiv ℝ (Θ P μ j)) + supNorm (fderiv ℝ (pipe P μ j)))

namespace StepData

variable {n : ℕ} (D : StepData n)

/-- `‖R₀(t)‖_{L¹}`. -/
noncomputable def N0 (t : ℝ) : ℝ := (eLpNorm (D.s₀.R t) 1 (vol (Fin (n + 1)))).toReal

/-- **Lemma 5.5**: `|w(t, x)| ≤ 4 ‖pipe‖_∞ / η` on `[0, 1]`. -/
theorem norm_w_le (l : Fin 2 → ℕ) (m : Fin 2 → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : Fin (n + 1) → ℝ) : ‖D.w l m t x‖ ≤ 4 * pipeMax D.P (n + 1) / D.η := by
  have hη := D.η_pos
  have hP := pipeMax_nonneg D.P (n + 1)
  have hk : ∀ k ∈ Finset.range D.N, ‖D.wk l m k t x‖
      ≤ zeta D.N k t * (2 * pipeMax D.P (n + 1) / D.η) := by
    intro k hk
    have hζ0 := zeta_nonneg (N := D.N) k t
    by_cases hζ : zeta D.N k t = 0
    · simp [wk, hζ]
    have hD := (D.normD_le k (Finset.mem_range.1 hk) t hζ).2
    rw [wk, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
      have := D.ψ.nonneg t; positivity)]
    have hpb : ‖(D.Φ k t).pullback (Wvec D.P (m (par k)) (l (par k))) x‖ ≤ 2 * pipeMax D.P (n + 1) :=
      ((D.Φ k t).norm_pullback_le _ x).trans
        (mul_le_mul hD (norm_Wvec_le D.P _ _ _) (norm_nonneg _) (by norm_num))
    have hψ1 := D.ψ.le_one t
    have hψ0 := D.ψ.nonneg t
    calc D.η⁻¹ * D.ψ.ψ t * zeta D.N k t * ‖(D.Φ k t).pullback (Wvec D.P (m (par k)) (l (par k))) x‖
        ≤ D.η⁻¹ * 1 * zeta D.N k t * (2 * pipeMax D.P (n + 1)) := by gcongr
      _ = zeta D.N k t * (2 * pipeMax D.P (n + 1) / D.η) := by field_simp
  calc ‖D.w l m t x‖ ≤ ∑ k ∈ Finset.range D.N, ‖D.wk l m k t x‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range D.N, zeta D.N k t * (2 * pipeMax D.P (n + 1) / D.η) :=
        Finset.sum_le_sum hk
    _ = (∑ k ∈ Finset.range D.N, zeta D.N k t) * (2 * pipeMax D.P (n + 1) / D.η) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (2 * pipeMax D.P (n + 1) / D.η) := by
        gcongr; exact sum_zeta_le_two D.N_pos ht
    _ = 4 * pipeMax D.P (n + 1) / D.η := by ring

end StepData

end ConvexIntegration.NonRenormalized
