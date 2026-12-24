import PDEResLib.Galerkin.ODE
import PDEResLib.Galerkin.Compactness
import PDEResLib.Toolkit.ODE.AbsolutelyContinuous
import PDEResLib.Galerkin.Tools
import PDEResLib.Galerkin.Hyperbolic.FirstOrder.Form
/-!
# Auxiliary lemmas for `Galerkin.Abstract.Hyperbolic.FirstOrder`

* `Basis.inner_approx_w`: `⟪ι(Σ dⱼ wⱼ), ι wₖ⟫ = dₖ`;
* `Basis.aestronglyMeasurable_of_inner`: weak measurability against the Hilbert basis `(ι wₖ)`
  implies a.e. strong measurability (the projections `Pₘ r(t) → r(t)`, `tendsto_projH`);
* `HyperbolicForm.aestronglyMeasurable_apply`: `t ↦ b(t; z(t), v)` is a.e. strongly measurable for
  a.e. strongly measurable `z` (Riesz representative of `b(t; ·, v)`);
* `exists_clm_of_integral`: `v ↦ ∫ L(t) v` is a continuous linear functional when
  `|L(t) v| ≤ c(t) ‖v‖` with `c` integrable (adapted from pde_ai's `parabolicFormCLM`);
* `exists_galerkin_hyperbolic`, `galerkin_hyperbolic_energy`: the Galerkin approximations and their
  `L^∞(0,T; H)` bound (adapted from pde_ai's `galerkin_bound_L2_pointwise`, via
  `AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral`).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Basis

variable {G : GelfandTriple V H} (B : Basis G)

/-- Weak measurability against `(ι wₖ)` implies a.e. strong measurability. -/
theorem aestronglyMeasurable_of_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : α → H} (hr : ∀ j, AEStronglyMeasurable (fun t => ⟪r t, G.ι (B.w j)⟫) μ) :
    AEStronglyMeasurable r μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun m t => G.ι (B.approx (B.coeffH m (r t)))) (fun m => ?_)
    (ae_of_all _ fun t => B.tendsto_projH (r t))
  simp only [B.ι_approx, coeffH]
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hr k).smul aestronglyMeasurable_const

end Basis

/-- Measurability of `t ↦ b(t; z(t), v)`. -/
theorem HyperbolicForm.aestronglyMeasurable_apply {G : GelfandTriple V H} (B : Basis G)
    {b : ℝ → H →L[ℝ] V →L[ℝ] ℝ} {M γ : ℝ} (hb : HyperbolicForm G b M γ) {μ : Measure ℝ}
    {z : ℝ → H} (hz : AEStronglyMeasurable z μ) (v : V) :
    AEStronglyMeasurable (fun t => b t (z t) v) μ := by
  set R : ℝ → H := fun t => (InnerProductSpace.toDual ℝ H).symm ((b t).flip v)
  have hR : AEStronglyMeasurable R μ := by
    refine B.aestronglyMeasurable_of_inner fun j => ?_
    simp only [R, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply]
    exact (hb.meas _ v).aestronglyMeasurable
  refine (hR.inner hz).congr (ae_of_all _ fun t => ?_)
  simp only [R, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply]

section Galerkin

variable {G : GelfandTriple V H} (B : Basis G) {b : ℝ → H →L[ℝ] V →L[ℝ] ℝ} {M γ : ℝ}

/-- `Σₖ dₖ b(t; h, wₖ) = b(t; h, Σₖ dₖ wₖ)`. -/
theorem sum_mul_form (b : H →L[ℝ] V →L[ℝ] ℝ) (h : H) {m : ℕ} (d : Fin m → ℝ) :
    ∑ k, d k * b h (B.w k) = b h (B.approx d) := by
  simp [Basis.approx, map_sum, map_smul]

/-- The Galerkin approximations for `u' + B(t)u = f`: `y(t) ∈ ℝᵐ` with
`yₖ' = ⟪f, ι wₖ⟫ − b(t; ι(Σ yⱼ wⱼ), wₖ)`, `y(0) = coeffH m u₀` (from `exists_galerkin_solution`,
pde_ai's `affine_ode_exists_global_ac`). -/
theorem exists_galerkin_hyperbolic (hb : HyperbolicForm G b M γ) {T : ℝ} (hT : 0 < T) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : H) (m : ℕ) :
    ∃ y : ℝ → Fin m → ℝ, Continuous y ∧ y 0 = B.coeffH m u₀ ∧
      (∀ k, AbsolutelyContinuousOnInterval (fun t => y t k) 0 T) ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s => y s k)
          (⟪f t, G.ι (B.w k)⟫ - b t (G.ι (B.approx (y t))) (B.w k)) t := by
  have hIcc : volume.restrict (Icc (0:ℝ) T) = volume.restrict (Ioc 0 T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have hfI : MemLp f 2 (volume.restrict (Icc (0:ℝ) T)) := hIcc ▸ hf
  have hA : ∀ t (k j : Fin m), |b t (G.ι (B.w j)) (B.w k)| ≤ |M| * ∑ k : Fin m, ‖B.w k‖ := by
    intro t k j
    calc |b t (G.ι (B.w j)) (B.w k)| ≤ M * ‖G.ι (B.w j)‖ * ‖B.w k‖ := hb.bound _ _ _
      _ = M * ‖B.w k‖ := by rw [B.orthonormal.1]; ring
      _ ≤ |M| * ‖B.w k‖ := mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)
      _ ≤ |M| * ∑ k : Fin m, ‖B.w k‖ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun i : Fin m => ‖B.w i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ k))
          (abs_nonneg _)
  have hFm : ∀ k : Fin m, AEStronglyMeasurable (fun t => ⟪f t, G.ι (B.w k)⟫)
      (volume.restrict (Icc 0 T)) := fun k => hfI.aestronglyMeasurable.inner aestronglyMeasurable_const
  have hFint : IntegrableOn (fun t => ‖(fun k : Fin m => ⟪f t, G.ι (B.w k)⟫)‖) (Icc 0 T) := by
    have hint : Integrable (fun t => ‖f t‖) (volume.restrict (Icc 0 T)) :=
      (hfI.integrable (by norm_num)).norm
    refine hint.mono' ?_ (ae_of_all _ fun t => ?_)
    · exact ((aemeasurable_pi_iff.2 fun k => (hFm k).aemeasurable)).aestronglyMeasurable.norm
    · rw [norm_norm]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
      calc ‖⟪f t, G.ι (B.w k)⟫‖ ≤ ‖f t‖ * ‖G.ι (B.w k)‖ := norm_inner_le_norm _ _
        _ = ‖f t‖ := by rw [B.orthonormal.1, mul_one]
  obtain ⟨y, hyc, hy0, hyac, hyd⟩ := exists_galerkin_solution hT
    (fun t k j => b t (G.ι (B.w j)) (B.w k)) (fun t k => ⟪f t, G.ι (B.w k)⟫) (B.coeffH m u₀)
    (by positivity) hA (fun k j => hb.meas _ _) hFm hFint
  refine ⟨y, hyc, hy0, hyac, ?_⟩
  filter_upwards [hyd] with t ht k
  convert ht k using 2
  rw [B.ι_approx, map_sum]
  simp [mul_comm]

/-- **Energy bound** (adapted from pde_ai's `galerkin_bound_L2_pointwise`): Grönwall
(`AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral`) on `η = ‖ι uₘ‖² = Σ yₖ²`, with
`η' = 2⟪f, ι uₘ⟫ − 2 b(t; ι uₘ, uₘ) ≤ (2|γ| + 1) η + ‖f‖²`. -/
theorem galerkin_hyperbolic_energy (hb : HyperbolicForm G b M γ) {T : ℝ} (hT : 0 < T) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : H) {m : ℕ} {y : ℝ → Fin m → ℝ}
    (hy0 : y 0 = B.coeffH m u₀)
    (hyac : ∀ k, AbsolutelyContinuousOnInterval (fun t => y t k) 0 T)
    (hyd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s => y s k)
          (⟪f t, G.ι (B.w k)⟫ - b t (G.ι (B.approx (y t))) (B.w k)) t) :
    ∀ t ∈ Icc 0 T, ‖G.ι (B.approx (y t))‖ ^ 2 ≤
      Real.exp ((2 * |γ| + 1) * T) * (‖u₀‖ ^ 2 + ∫ s in (0:ℝ)..T, ‖f s‖ ^ 2) := by
  set η : ℝ → ℝ := fun t => ‖G.ι (B.approx (y t))‖ ^ 2 with hη
  have hηeq : η = fun t => ∑ k, y t k * y t k := by
    funext t; simp only [η, B.norm_approx_sq, sq]
  have hηac : AbsolutelyContinuousOnInterval η 0 T := by
    rw [hηeq]
    exact AbsolutelyContinuousOnInterval.sum _ fun k _ => (hyac k).fun_mul (hyac k)
  have hφint : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hf.norm.integrable_sq
  have hineq : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      deriv η t ≤ (2 * |γ| + 1) * η t + ‖f t‖ ^ 2 := by
    filter_upwards [hyd] with t ht
    have hder : HasDerivAt η (∑ k : Fin m, ((⟪f t, G.ι (B.w k)⟫ - b t (G.ι (B.approx (y t))) (B.w k))
        * y t k + y t k * (⟪f t, G.ι (B.w k)⟫ - b t (G.ι (B.approx (y t))) (B.w k)))) t := by
      rw [hηeq]; exact HasDerivAt.fun_sum fun k _ => (ht k).fun_mul (ht k)
    rw [hder.deriv]
    have h1 : ∑ k, y t k * ⟪f t, G.ι (B.w k)⟫ = ⟪f t, G.ι (B.approx (y t))⟫ := by
      rw [B.ι_approx, inner_sum]; simp [real_inner_smul_right]
    set d := y t
    set z := G.ι (B.approx d)
    have h2 := sum_mul_form B (b t) z d
    have hsum : ∑ k : Fin m, ((⟪f t, G.ι (B.w k)⟫ - b t z (B.w k)) * d k
        + d k * (⟪f t, G.ι (B.w k)⟫ - b t z (B.w k)))
        = 2 * ∑ k : Fin m, d k * ⟪f t, G.ι (B.w k)⟫ - 2 * ∑ k : Fin m, d k * b t z (B.w k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, h1, h2]
    have hlow := hb.lower t (B.approx d)
    have hcs : ⟪f t, z⟫ ≤ ‖f t‖ * ‖z‖ := real_inner_le_norm _ _
    have hγ : γ * ‖z‖ ^ 2 ≤ |γ| * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self γ) (sq_nonneg _)
    have hy2 := two_mul_le_add_sq ‖f t‖ ‖z‖
    simp only [η]
    nlinarith
  have hδ : η 0 ≤ ‖u₀‖ ^ 2 := by
    simp only [η, hy0]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.norm_projH_le m u₀) 2
  exact AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral hT.le (by positivity) hηac hφint
      hineq
    (fun t _ => sq_nonneg _) hδ (sq_nonneg _)

end Galerkin

section Weak

variable {G : GelfandTriple V H} (B : Basis G) {b : ℝ → H →L[ℝ] V →L[ℝ] ℝ} {M γ : ℝ}

/-- A continuous real function is uniformly bounded in absolute value on the closed time interval.
-/
theorem exists_bound_Icc {ψ : ℝ → ℝ} (hψ : Continuous ψ) (T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, |ψ t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hψ.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩

/-- A continuous path is square integrable on a bounded time interval. -/
theorem memLp_of_continuous_Ioc {E : Type*} [NormedAddCommGroup E] {z : ℝ → E}
    (hz : Continuous z) (T : ℝ) : MemLp z 2 (volume.restrict (Ioc 0 T)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hz.continuousOn
  refine MemLp.of_bound hz.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hC t (Ioc_subset_Icc_self ht)

/-- Multiplying a uniformly bounded strongly measurable path (up to null sets) by a continuous
scalar function gives a square-integrable path on the time interval. -/
theorem memLp_cont_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {A : ℝ → E}
    (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T))) {c : ℝ} (hc : ∀ t, ‖A t‖ ≤ c) :
    MemLp (fun t => ψ t • A t) 2 (volume.restrict (Ioc 0 T)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_Icc hψ T
  refine MemLp.of_bound (hψ.aestronglyMeasurable.smul hA) (C * c) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hC t (Ioc_subset_Icc_self ht)) (hc t) (norm_nonneg _) hC0

/-- Multiplication by a continuous scalar function preserves integrability on the bounded time
interval. -/
theorem integrable_cont_mul {ψ g : ℝ → ℝ} (hψ : Continuous ψ) {T : ℝ}
    (hg : Integrable g (volume.restrict (Ioc 0 T))) :
    Integrable (fun t => ψ t * g t) (volume.restrict (Ioc 0 T)) := by
  obtain ⟨C, -, hC⟩ := exists_bound_Icc hψ T
  refine (hg.norm.const_mul C).mono' (hψ.aestronglyMeasurable.mul hg.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC t (Ioc_subset_Icc_self ht)) (norm_nonneg _)

omit [CompleteSpace H] in
/-- Pairing a square-integrable path with a fixed vector gives an integrable scalar function on
the finite measure space. -/
theorem integrable_inner_of_memLp {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℝ → H}
    (hz : MemLp z 2 μ) (x : H) : Integrable (fun t => ⟪z t, x⟫) μ :=
  ((hz.integrable (by norm_num)).norm.mul_const ‖x‖).mono' (hz.aestronglyMeasurable.inner aestronglyMeasurable_const)
    (ae_of_all _ fun t => norm_inner_le_norm _ _)

/-- The hyperbolic form satisfies the pointwise bilinear bound with the nonnegative constant
`|M|`. -/
theorem HyperbolicForm.abs_apply_le (hb : HyperbolicForm G b M γ) (t : ℝ) (h : H) (v : V) :
    |b t h v| ≤ |M| * ‖h‖ * ‖v‖ :=
  (hb.bound t h v).trans (by gcongr; exact le_abs_self M)

include B in
/-- Evaluating the hyperbolic form on a square-integrable path and a fixed test vector gives an
integrable time function. -/
theorem HyperbolicForm.integrable_apply (hb : HyperbolicForm G b M γ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℝ → H} (hz : MemLp z 2 μ) (v : V) : Integrable (fun t => b t (z t) v) μ :=
  (((hz.integrable (by norm_num)).norm.const_mul |M|).mul_const ‖v‖).mono'
    (hb.aestronglyMeasurable_apply B hz.aestronglyMeasurable v)
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hb.abs_apply_le t _ v)

/-- Fixing the second argument bounds the operator norm of the resulting functional by `|M| *
‖v‖`. -/
theorem HyperbolicForm.norm_flip_le (hb : HyperbolicForm G b M γ) (t : ℝ) (v : V) :
    ‖(b t).flip v‖ ≤ |M| * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => by
    rw [ContinuousLinearMap.flip_apply, Real.norm_eq_abs]
    calc _ ≤ |M| * ‖h‖ * ‖v‖ := hb.abs_apply_le t h v
      _ = _ := by ring

include B in
/-- `t ↦ b(t; ·, v) ∈ H'` is a.e. strongly measurable (via its Riesz representative). -/
theorem HyperbolicForm.aestronglyMeasurable_flip (hb : HyperbolicForm G b M γ) {μ : Measure ℝ} (v : V) :
    AEStronglyMeasurable (fun t => (b t).flip v) μ := by
  set R : ℝ → H := fun t => (InnerProductSpace.toDual ℝ H).symm ((b t).flip v)
  have hR : AEStronglyMeasurable R μ := by
    refine B.aestronglyMeasurable_of_inner fun j => ?_
    simp only [R, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply]
    exact (hb.meas _ v).aestronglyMeasurable
  refine ((InnerProductSpace.toDual ℝ H).continuous.comp_aestronglyMeasurable hR).congr
    (ae_of_all _ fun t => ?_)
  simp [R]

/-- The left-hand side of the weak formulation as `∫ g₁(t)(z(t)) + ∫ g₂(t)(z(t))` with
`g₁, g₂ ∈ L²(0,T; H')`. -/
theorem lhs_eq_integral {T : ℝ} (hT : 0 ≤ T) (φ : ℝ → ℝ) (z : ℝ → H) (v : V) :
    -(∫ t in (0:ℝ)..T, deriv φ t * ⟪z t, G.ι v⟫) + ∫ t in (0:ℝ)..T, φ t * b t (z t) v
      = (∫ t in Ioc (0:ℝ) T, ((-deriv φ t) • InnerProductSpace.toDual ℝ H (G.ι v)) (z t))
        + ∫ t in Ioc (0:ℝ) T, (φ t • (b t).flip v) (z t) := by
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT, ← integral_neg]
  congr 1
  all_goals exact integral_congr_ae (ae_of_all _ fun t => by simp [real_inner_comm])

/-- The Galerkin equation tested against `φ(t) wₖ` (`k < m`), after integration by parts
(`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`). -/
theorem galerkin_hyperbolic_tested (hb : HyperbolicForm G b M γ) {T : ℝ} (hT : 0 < T) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : H) {m : ℕ} {y : ℝ → Fin m → ℝ}
    (hyc : Continuous y) (hy0 : y 0 = B.coeffH m u₀)
    (hyac : ∀ k, AbsolutelyContinuousOnInterval (fun t => y t k) 0 T)
    (hyd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s => y s k)
          (⟪f t, G.ι (B.w k)⟫ - b t (G.ι (B.approx (y t))) (B.w k)) t)
    {φ : ℝ → ℝ} (hφ : IsTimeTest T φ) {k : ℕ} (hk : k < m) :
    -(∫ t in (0:ℝ)..T, deriv φ t * ⟪G.ι (B.approx (y t)), G.ι (B.w k)⟫)
      + ∫ t in (0:ℝ)..T, φ t * b t (G.ι (B.approx (y t))) (B.w k)
      = (∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫) + φ 0 * ⟪u₀, G.ι (B.w k)⟫ := by
  set kk : Fin m := ⟨k, hk⟩
  have hz : ∀ t, ⟪G.ι (B.approx (y t)), G.ι (B.w k)⟫ = y t kk := fun t =>
    B.inner_approx_w (y t) kk
  simp_rw [hz]
  have hum : Continuous fun t => G.ι (B.approx (y t)) := by
    simp only [B.ι_approx]
    exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hyc).smul continuous_const
  have hibp := (hyac kk).integral_mul_deriv_eq_deriv_mul
    (ContDiff.absolutelyContinuousOnInterval hφ.1 0 T)
  have hderiv : ∫ t in (0:ℝ)..T, deriv (fun s => y s kk) t * φ t
      = ∫ t in (0:ℝ)..T,
          (⟪f t, G.ι (B.w k)⟫ - b t (G.ι (B.approx (y t))) (B.w k)) * φ t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hyd] with t ht htI
    rw [uIoc_of_le hT.le] at htI
    rw [(ht (Ioc_subset_Icc_self htI) kk).deriv]
  have hF := integrable_cont_mul hφ.1.continuous (integrable_inner_of_memLp hf (G.ι (B.w k)))
  have hB := integrable_cont_mul hφ.1.continuous
    (hb.integrable_apply B (memLp_of_continuous_Ioc hum T) (B.w k))
  have hsplit : ∫ t in (0:ℝ)..T,
        (⟪f t, G.ι (B.w k)⟫ - b t (G.ι (B.approx (y t))) (B.w k)) * φ t
      = (∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫)
        - ∫ t in (0:ℝ)..T, φ t * b t (G.ι (B.approx (y t))) (B.w k) := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hF)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hB)]
    congr 1; funext t; ring
  have hT0 : φ T = 0 := hφ.2 T le_rfl
  have h0 : y 0 kk = ⟪u₀, G.ι (B.w k)⟫ := by rw [hy0]; rfl
  have hcomm : ∫ t in (0:ℝ)..T, deriv φ t * y t kk = ∫ t in (0:ℝ)..T, y t kk * deriv φ t := by
    simp_rw [mul_comm]
  rw [hcomm, hibp, hderiv, hsplit, hT0, h0]
  ring

/-- `v ↦ ∫₀ᵀ ψ ⟪z, ι v⟫` is a continuous linear functional on `V`. -/
theorem exists_clm_inner {T : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ) {z : ℝ → H}
    (hz : MemLp z 2 (volume.restrict (Ioc 0 T))) :
    ∃ Λ : V →L[ℝ] ℝ, ∀ v, Λ v = ∫ t in Ioc (0:ℝ) T, ψ t * ⟪z t, G.ι v⟫ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_Icc hψ T
  obtain ⟨Λ, hΛ⟩ := exists_clm_of_integral (μ := volume.restrict (Ioc 0 T))
    (fun t => ψ t • (innerSL ℝ (z t)).comp G.ι) (fun t => C * ‖z t‖ * ‖G.ι‖)
    (((hz.integrable (by norm_num)).norm.const_mul C).mul_const _)
    (fun v => by
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        smul_eq_mul]
      exact hψ.aestronglyMeasurable.mul (hz.aestronglyMeasurable.inner aestronglyMeasurable_const))
    (fun v => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        smul_eq_mul, abs_mul]
      calc |ψ t| * |⟪z t, G.ι v⟫| ≤ C * (‖z t‖ * (‖G.ι‖ * ‖v‖)) :=
            mul_le_mul (hC t (Ioc_subset_Icc_self ht))
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (G.ι.le_opNorm v) (norm_nonneg _)))
              (abs_nonneg _) hC0
        _ = C * ‖z t‖ * ‖G.ι‖ * ‖v‖ := by ring)
  exact ⟨Λ, fun v => by rw [hΛ]; simp⟩

include B in
/-- `v ↦ ∫₀ᵀ ψ b(t; z, v)` is a continuous linear functional on `V`. -/
theorem exists_clm_form (hb : HyperbolicForm G b M γ) {T : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {z : ℝ → H} (hz : MemLp z 2 (volume.restrict (Ioc 0 T))) :
    ∃ Λ : V →L[ℝ] ℝ, ∀ v, Λ v = ∫ t in Ioc (0:ℝ) T, ψ t * b t (z t) v := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_Icc hψ T
  obtain ⟨Λ, hΛ⟩ := exists_clm_of_integral (μ := volume.restrict (Ioc 0 T))
    (fun t => ψ t • b t (z t)) (fun t => C * (|M| * ‖z t‖))
    (((hz.integrable (by norm_num)).norm.const_mul |M|).const_mul C)
    (fun v => by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact hψ.aestronglyMeasurable.mul (hb.aestronglyMeasurable_apply B hz.aestronglyMeasurable v))
    (fun v => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      calc |ψ t| * |b t (z t) v| ≤ C * (|M| * ‖z t‖ * ‖v‖) :=
            mul_le_mul (hC t (Ioc_subset_Icc_self ht)) (hb.abs_apply_le t _ v)
              (abs_nonneg _) hC0
        _ = C * (|M| * ‖z t‖) * ‖v‖ := by ring)
  exact ⟨Λ, fun v => by rw [hΛ]; simp⟩

end Weak

end AbstractGalerkin
