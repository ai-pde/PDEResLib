import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Setup
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoDerivatives
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoBlocks
import PDEResearchLib.ConvexIntegration.Library.Operators.AntidivergenceParam
import PDEResearchLib.ConvexIntegration.Library.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Library.Operators.ImprovedHolder
import PDEResearchLib.ConvexIntegration.Library.Operators.DivergenceAlgebra
import PDEResearchLib.ConvexIntegration.Library.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Library.Scheme.ParameterLimits

/-!
# Ingredients of the continuity-defect equation for the new triple

The pieces of the computation (59)–(62) of Modena–Székelyhidi (2019), for the construction of
`Proposition41/Setup.lean`; assembled in `Proposition41/Equation.lean`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized.StepData

variable {n : ℕ} (D : StepData n) {l : Fin 2 → ℕ} {m : Fin 2 → ℝ}

/-! ### The divergence-free field -/

theorem div_wk (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (k : ℕ) (t : ℝ) :
    div (D.wk l m k t) = 0 := by
  have hW := contDiff_Wvec (n := n) D.P (two_le_m hm (par k)) (l (par k))
  have h : D.wk l m k t = (D.η⁻¹ * D.ψ.ψ t * zeta D.N k t) •
      (D.Φ k t).pullback (Wvec D.P (m (par k)) (l (par k))) := rfl
  rw [h, div_const_smul (((D.Φ k t).contDiff_pullback_smooth hW).differentiable (by simp)),
    (D.Φ k t).div_pullback_eq_zero (isPeriodic_Wvec _ _ _) hW (div_Wvec D.P (two_le_m hm _) _)]
  simp

theorem div_w (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (D.w l m t) x = 0 := by
  have h : D.w l m t = fun x => ∑ k ∈ Finset.range D.N, D.wk l m k t x := rfl
  rw [h, div_sum _ fun k _ => ((D.wk_smooth hm k).contDiff_slice t).differentiable (by simp)]
  simp [D.div_wk hm]

/-! ### The transport term -/

/-- The transport identity for one time slab. -/
theorem dt_add_div_ϑk (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) {k : ℕ} (hk : k < D.N) (t : ℝ)
    (x : Fin (n + 1) → ℝ) :
    dt (D.ϑk l m k) t x + div (fun y => D.ϑk l m k t y • D.s₀.u t y) x
      = dt (D.θt l m k) t (D.Φ k t x) := by
  refine (D.Φ k).dt_add_div_comp (D.θt_smooth hm k) D.s₀.u_smooth
    (fun t x => D.s₀.sol.divFree t x) (fun t => ?_) t x
  by_cases hz : zeta D.N k t = 0
  · left; funext y; simp [θt, coef, hz]
  · right
    have ht := mem_Ioo_of_zeta_ne_zero D.N_pos hk hz
    have hu := D.ũ_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    intro x
    rw [← hu]
    exact D.hX.inverseFlow_transport (tk D.N k) t x

/-- `∂ₜ θ̃ₖ = Σⱼ Fₖⱼ Θʲ(λₖ ·)`. -/
theorem dt_θt (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (k : ℕ) (t : ℝ) (y : Fin (n + 1) → ℝ) :
    dt (D.θt l m k) t y = ∑ j, D.F k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) := by
  have e : D.θt l m k = fun t y => ∑ j, D.coef k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) :=
    rfl
  rw [e, IsSmoothPeriodic.dt_sum (F := fun j t y =>
      D.coef k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y)) Finset.univ
    (fun j _ => (D.coef_smooth k j).mul (D.Θnsmul_smooth hm k j)) t y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsSmoothPeriodic.dt_mul (D.coef_smooth k j) (D.Θnsmul_smooth hm k j),
    IsSmoothPeriodic.dt_ofSpace, mul_zero, add_zero]
  rfl

/-- The total transport term `T(t, x) = Σₖⱼ Fₖⱼ(t, Φₖ x) Θʲ(λₖ Φₖ x)`. -/
noncomputable def Ttr (l : Fin 2 → ℕ) (m : Fin 2 → ℝ) (t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k ∈ Finset.range D.N, ∑ j, D.F k j t (D.Φ k t x) *
    Θ D.P (m (par k)) j ((l (par k) : ℝ) • D.Φ k t x)

/-- Its mean `c(t) = Σₖⱼ ∫ Fₖⱼ(t, y) Θʲ(λₖ y) dy`. -/
noncomputable def ctr (l : Fin 2 → ℕ) (m : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range D.N, ∑ j, ∫ y, D.F k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y)
    ∂(vol (Fin (n + 1)))

theorem dt_add_div_ϑ (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt (D.ϑ l m) t x + div (fun y => D.ϑ l m t y • D.s₀.u t y) x = D.Ttr l m t x := by
  have e1 : D.ϑ l m = fun t x => ∑ k ∈ Finset.range D.N, D.ϑk l m k t x := rfl
  have e2 : (fun y => D.ϑ l m t y • D.s₀.u t y)
      = fun y => ∑ k ∈ Finset.range D.N, D.ϑk l m k t y • D.s₀.u t y := by
    funext y; simp only [ϑ, Finset.sum_smul]
  rw [e2, div_sum _ fun k _ => (((D.ϑk_smooth hm k).smul D.s₀.u_smooth).contDiff_slice t).differentiable
    (by simp), e1, IsSmoothPeriodic.dt_sum _ (fun k _ => D.ϑk_smooth hm k), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [D.dt_add_div_ϑk hm (Finset.mem_range.1 hk), D.dt_θt hm]

/-- `∫ Θʲ(λ ·) = 0`. -/
theorem integral_Θnsmul (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0) (k : ℕ)
    (j : Fin (n + 1)) :
    ∫ y, Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) ∂(vol (Fin (n + 1))) = 0 := by
  rw [show (∫ y, Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) ∂(vol (Fin (n + 1))))
      = ∫ y in cube (Fin (n + 1)), Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) from rfl,
    setIntegral_cube_nsmul (isPeriodic_Θ D.P j)
      (contDiff_Θ D.P (two_le_m hm _) j).continuous.aestronglyMeasurable (hl _)]
  exact integral_Θ D.P (by have := D.hn; omega) (two_le_m hm _) j

/-- `div R_transport = T − c`. -/
theorem div_Rtr (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0) (t : ℝ)
    (x : Fin (n + 1) → ℝ) : div (D.Rtr l m t) x = D.Ttr l m t x - D.ctr l m t := by
  have hB := fun k j => D.Btr_smooth (l := l) hm k j
  have e : D.Rtr l m t = fun x => ∑ k ∈ Finset.range D.N, ∑ j, (D.Φ k t).pullback
      (fun y => bilinearAntidiv (D.F k j t)
        (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y) x := rfl
  have hd : ∀ k j, Differentiable ℝ ((D.Φ k t).pullback (fun y => bilinearAntidiv (D.F k j t)
      (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y)) := fun k j =>
    ((D.Φ k t).contDiff_pullback_smooth ((hB k j).contDiff_slice t)).differentiable (by simp)
  rw [e, div_sum _ fun k _ => Differentiable.fun_sum fun j _ => hd k j]
  simp only [Ttr, ctr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_sum _ fun j _ => hd k j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(D.Φ k t).div_pullback ((hB k j).periodic t) ((hB k j).contDiff_slice t)]
  have hF := D.F_smooth k j
  have hΘ := D.Θnsmul_smooth (l := l) hm k j
  have h := div_bilinearAntidiv_eq_sub_integral (hF.periodic t)
    ((hF.contDiff_slice t).of_le (WithTop.coe_le_coe.2 le_top)) (hΘ.periodic t)
    ((hΘ.contDiff_slice t).of_le (by exact_mod_cast le_top)) (D.integral_Θnsmul hm hl k j)
  exact congrFun h _

/-- `∂ₜ ϑ_c = −c`. -/
theorem deriv_ϑc (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (t : ℝ) :
    deriv (D.ϑc l m) t = -D.ctr l m t := by
  have hϑ := D.ϑ_smooth (l := l) hm
  have h1 : deriv (D.ϑc l m) t = -∫ x, dt (D.ϑ l m) t x ∂(vol (Fin (n + 1))) :=
    (hϑ.hasDerivAt_integral t).neg.deriv
  rw [h1]
  congr 1
  -- `∫ dt ϑ = ∫ T`, the divergence integrating to zero
  have hFc : ContDiff ℝ 1 fun y => D.ϑ l m t y • D.s₀.u t y :=
    ((hϑ.smul D.s₀.u_smooth).contDiff_slice t).of_le (by exact_mod_cast le_top)
  have hFp : IsPeriodic fun y => D.ϑ l m t y • D.s₀.u t y := (hϑ.smul D.s₀.u_smooth).periodic t
  have hdiv0 := integral_div_eq_zero hFc hFp
  have hT : ∀ x, dt (D.ϑ l m) t x
      = D.Ttr l m t x - div (fun y => D.ϑ l m t y • D.s₀.u t y) x := fun x => by
    rw [← D.dt_add_div_ϑ hm t x]; ring
  have hi1 : Integrable (fun x => D.Ttr l m t x) (vol (Fin (n + 1))) := by
    refine integrable_vol_of_continuous ?_
    have : Continuous fun x => dt (D.ϑ l m) t x
        + div (fun y => D.ϑ l m t y • D.s₀.u t y) x :=
      (hϑ.dt.continuous_slice t).add (continuous_div hFc)
    refine this.congr fun x => D.dt_add_div_ϑ hm t x
  have hi2 : Integrable (fun x => div (fun y => D.ϑ l m t y • D.s₀.u t y) x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (continuous_div hFc)
  simp_rw [hT]
  rw [integral_sub hi1 hi2, hdiv0, sub_zero]
  -- change of variables in each term
  have hterm : ∀ k j, Integrable (fun x => D.F k j t (D.Φ k t x) *
      Θ D.P (m (par k)) j ((l (par k) : ℝ) • D.Φ k t x)) (vol (Fin (n + 1))) := fun k j =>
    integrable_vol_of_continuous
      (((D.F_smooth k j).mul (D.Θnsmul_smooth (l := l) hm k j)).continuous_slice t |>.comp
        (D.Φ k t).continuous)
  simp only [Ttr, ctr]
  rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun j _ => hterm k j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finset_sum _ fun j _ => hterm k j]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (D.Φ k t).integral_comp (f := fun y => D.F k j t y *
    Θ D.P (m (par k)) j ((l (par k) : ℝ) • y))
    (((D.F_smooth k j).mul (D.Θnsmul_smooth (l := l) hm k j)).periodic t)


/-! ### The quadratic term -/

/-- `Qₖ(t, y) = Σⱼ R̃ₖⱼ(t, y) (θwⱼ(λₖ y) − 1) eⱼ`. -/
noncomputable def Q (l : Fin 2 → ℕ) (m : Fin 2 → ℝ) (k : ℕ) (t : ℝ) (y : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  ∑ j, (D.Rt k t y j * (θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1)) • unitVec j

/-- `S(t, x) = Σₖ ψ² ζₖ² Φₖ^* Qₖ`, whose divergence is that of `R_quadr`. -/
noncomputable def Squadr (l : Fin 2 → ℕ) (m : Fin 2 → ℝ) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  ∑ k ∈ Finset.range D.N, (D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2) • (D.Φ k t).pullback (D.Q l m k t) x

theorem contDiff_Q (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (k : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (D.Q l m k t) :=
  ContDiff.sum fun j _ => ((((D.Rt_smooth k).apply j).contDiff_slice t).mul
    ((D.θwnsmul_smooth (l := l) hm k j).contDiff_slice t)).smul contDiff_const

theorem isPeriodic_Q (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (k : ℕ) (t : ℝ) :
    IsPeriodic (D.Q l m k t) :=
  IsPeriodic.sum Finset.univ fun j _ => fun p y => by
    simp only [(((D.Rt_smooth k).apply j).periodic t) p y,
      ((D.θwnsmul_smooth (l := l) hm k j).periodic t) p y]

/-- `div Qₖ = div Rqₖ = Σⱼ ∂ⱼ R̃ₖⱼ (θwⱼ(λₖ ·) − 1)`. -/
theorem div_Q (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0) (k : ℕ) (t : ℝ) :
    div (D.Q l m k t) = div (D.Rq l m k t) := by
  have hμ := two_le_m hm (par k)
  have hR : ∀ j, IsSmoothPeriodic fun t y => D.Rt k t y j := fun j => (D.Rt_smooth k).apply j
  have hθ := fun j => D.θwnsmul_smooth (l := l) hm k j
  have e1 : D.Q l m k t = fun y => ∑ j,
      (D.Rt k t y j * (θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1)) • unitVec j := rfl
  have e2 : D.Rq l m k t = fun y => ∑ j, bilinearAntidiv (pd j fun y => D.Rt k t y j)
      (fun y => θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1) y := rfl
  have hd1 : ∀ j, Differentiable ℝ fun y =>
      (D.Rt k t y j * (θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1)) • unitVec j := fun j =>
    (((((hR j).contDiff_slice t).mul ((hθ j).contDiff_slice t)).smul contDiff_const)).differentiable
      (by simp)
  have hd2 : ∀ j, Differentiable ℝ fun y => bilinearAntidiv (pd j fun y => D.Rt k t y j)
      (fun y => θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1) y := fun j =>
    (contDiff_bilinearAntidiv_smooth (((hR j).pd j).contDiff_slice t)
      ((hθ j).contDiff_slice t)).differentiable (by simp)
  rw [e1, e2, div_sum _ fun j _ => hd1 j, div_sum _ fun j _ => hd2 j]
  funext y
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_θw_sub_one_smul D.P hμ _ (((hR j).contDiff_slice t).differentiable (by simp)) j]
  have hh0 : ∫ y, (θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1) ∂(vol (Fin (n + 1))) = 0 := by
    have hi : Integrable (fun y => θw D.P (m (par k)) j ((l (par k) : ℝ) • y))
        (vol (Fin (n + 1))) :=
      integrable_vol_of_continuous ((contDiff_θw D.P hμ j).continuous.comp (continuous_const_smul _))
    rw [integral_sub hi (integrable_const 1), integral_θw_nsmul D.P hμ (hl _) j, integral_const]
    simp [Measure.real, vol_univ]
  have h := Torus.div_bilinearAntidiv (((hR j).pd j).periodic t)
    ((((hR j).pd j).contDiff_slice t).of_le (WithTop.coe_le_coe.2 le_top)) ((hθ j).periodic t)
    (((hθ j).contDiff_slice t).of_le (by exact_mod_cast le_top)) hh0
    (integral_pd_mul_θw_sub_one D.P hμ _ ((hR j).periodic t)
      (((hR j).contDiff_slice t).of_le (by exact_mod_cast le_top)) j)
  exact (congrFun h y).symm

theorem div_Squadr (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0) (t : ℝ) :
    div (D.Squadr l m t) = div (D.Rquadr l m t) := by
  have hdQ : ∀ k, Differentiable ℝ ((D.Φ k t).pullback (D.Q l m k t)) := fun k =>
    ((D.Φ k t).contDiff_pullback_smooth (D.contDiff_Q hm k t)).differentiable (by simp)
  have hdR : ∀ k, Differentiable ℝ ((D.Φ k t).pullback (D.Rq l m k t)) := fun k =>
    ((D.Φ k t).contDiff_pullback_smooth ((D.Rq_smooth hm k).contDiff_slice t)).differentiable
      (by simp)
  have e1 : D.Squadr l m t = fun x => ∑ k ∈ Finset.range D.N,
      ((D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2) • (D.Φ k t).pullback (D.Q l m k t)) x := rfl
  have e2 : D.Rquadr l m t = fun x => ∑ k ∈ Finset.range D.N,
      ((D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2) • (D.Φ k t).pullback (D.Rq l m k t)) x := rfl
  rw [e1, e2, div_sum _ fun k _ => (hdQ k).const_smul _, div_sum _ fun k _ => (hdR k).const_smul _]
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_const_smul (hdQ k), div_const_smul (hdR k),
    (D.Φ k t).div_pullback (D.isPeriodic_Q hm k t) (D.contDiff_Q hm k t),
    (D.Φ k t).div_pullback ((D.Rq_smooth hm k).periodic t) ((D.Rq_smooth hm k).contDiff_slice t),
    D.div_Q hm hl k t]

/-! ### The algebraic decomposition of `ϑ w − R₀` -/

/-- The diagonal products: `ϑₖ wₖ = ψ² ζₖ² (Φₖ^* Qₖ + R₀)`. -/
theorem ϑk_smul_wk (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (k : ℕ) (t : ℝ)
    (x : Fin (n + 1) → ℝ) :
    D.ϑk l m k t x • D.wk l m k t x
      = (D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2) • ((D.Φ k t).pullback (D.Q l m k t) x + D.s₀.R t x) := by
  set z := D.Φ k t x with hz
  set L := fderiv ℝ (D.Φ k t).invFun z with hL
  have hv : D.ϑk l m k t x • Wvec D.P (m (par k)) (l (par k)) z
      = (D.η * D.ψ.ψ t * zeta D.N k t) • (D.Q l m k t z + D.Rt k t z) := by
    have e : D.ϑk l m k t x
        = ∑ j, D.coef k j t z * Θ D.P (m (par k)) j ((l (par k) : ℝ) • z) := rfl
    rw [e, show Wvec D.P (m (par k)) (l (par k)) z
        = fun i => pipe D.P (m (par k)) i ((l (par k) : ℝ) • z) from rfl,
      sum_Θ_smul_pipe D.P D.hn (hm _)]
    funext i
    simp only [Q, coef, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, unitVec_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hR : L (D.Rt k t z) = D.s₀.R t x := congrFun (D.pullback_Rt k t) x
  have hQ : L (D.Q l m k t z) = (D.Φ k t).pullback (D.Q l m k t) x := rfl
  have hw : D.wk l m k t x = (D.η⁻¹ * D.ψ.ψ t * zeta D.N k t) • L (Wvec D.P (m (par k)) (l (par k)) z) :=
    rfl
  have hη := D.η_pos.ne'
  rw [hw, smul_comm, ← map_smul, hv, map_smul, map_add, hR, hQ, smul_smul]
  congr 1
  field_simp

/-- **The decomposition** `ϑ w − R₀ = S + R_int + R_ψ`. -/
theorem ϑ_smul_w_sub (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    D.ϑ l m t x • D.w l m t x - D.s₀.R t x = D.Squadr l m t x + D.Rint l m t x + D.Rψ t x := by
  have h1 : D.ϑ l m t x • D.w l m t x
      = ∑ k ∈ Finset.range D.N, D.ϑk l m k t x • D.wk l m k t x + D.Rint l m t x := by
    simp only [ϑ, w, Rint, Finset.sum_smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact (Finset.add_sum_erase _ (fun k' => D.ϑk l m k t x • D.wk l m k' t x) hk).symm
  rw [h1]
  simp only [D.ϑk_smul_wk hm, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, Squadr, Rψ,
    ← Finset.mul_sum]
  module

end ConvexIntegration.NonRenormalized.StepData
