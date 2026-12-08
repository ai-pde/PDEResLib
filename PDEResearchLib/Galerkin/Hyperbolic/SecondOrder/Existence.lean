import PDEResearchLib.Galerkin.Hyperbolic.SecondOrder.Energy
import PDEResearchLib.Galerkin.Hyperbolic.FirstOrder.GalerkinSystem
import PDEResearchLib.Galerkin.Parabolic.GalerkinSystem
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.WeakDerivative

/-!
# Second-order hyperbolic (wave-type) problems: existence

**Theorem** (`exists_weakSolution_secondOrder`; Evans §7.2 in abstract form). Let `V ⊂ H` be a
Gelfand triple with a Galerkin basis and `a = a₀ + a₁` as in `SecondOrderForm` (`a₀` bounded,
symmetric, Lipschitz in `t`, Gårding; `a₁` bounded by `M ‖u‖_V ‖ιv‖_H`). Then for
`f ∈ L²(0,T; H)`, `u₀ ∈ V`, `u₁ ∈ H` the problem `u'' + A(t)u = f`, `u(0) = u₀`, `u'(0) = u₁` has
a weak solution `u ∈ L²(0,T; V)` with weak velocity `u' ∈ L²(0,T; H)`.

With `V = H¹₀`, `H = L²`, `a₀(u, v) = ∫ ∇u·∇v`, `a₁ = 0` this is the wave equation.

Proof: Galerkin approximations with `uₘ(0) = projV m u₀`, `uₘ'(0) = H-projection of u₁`
(`exists_galerkin_secondOrder`); the energy bound gives uniform bounds for `uₘ` in
`L^∞(0,T; V)` and `uₘ'` in `L^∞(0,T; H)` (`galerkin_secondOrder_energy`); weakly convergent
subsequences in `L²(0,T; V)` and `L²(0,T; H)` pass to the limit in the tested equations
(`galerkin_secondOrder_tested`, with `projV m u₀ → u₀` by `tendsto_projV`) and in the velocity
relation (`galerkin_secondOrder_velocity`); density of `span (wₖ)` extends to all `v ∈ V`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A uniform norm bound on the closed time interval gives an `L²` bound with the square root of
the measure of the interval. -/
private lemma norm_toLp_le {E : Type*} [NormedAddCommGroup E] {z : ℝ → E} (hz : Continuous z)
    {T R : ℝ} (hR : 0 ≤ R) (h : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ R) :
    ‖(memLp_of_continuous_Ioc hz T).toLp z‖ ≤
      measureUnivNNReal (volume.restrict (Ioc (0:ℝ) T)) ^ (2 : ENNReal).toReal⁻¹ * R :=
  Lp.norm_le_of_ae_bound hR (by
    filter_upwards [(memLp_of_continuous_Ioc hz T).coeFn_toLp, ae_restrict_mem measurableSet_Ioc]
      with t h1 h2
    rw [h1]; exact h t (Ioc_subset_Icc_self h2))

/-- **Existence of weak solutions for second-order hyperbolic (wave-type) problems.** -/
theorem exists_weakSolution_secondOrder (G : GelfandTriple V H) (B : Basis G)
    {a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K θ γ : ℝ} (ha : SecondOrderForm G a₀ a₁ M K θ γ)
    {T : ℝ} (hT : 0 < T) {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T)))
    (u₀ : V) (u₁ : H) :
    ∃ (u : ℝ → V) (w : ℝ → H), MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
      MemLp w 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
      PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.ι (u t)) 1 w ∧
      IsWeakSolutionSecondOrder G a₀ a₁ f u₀ u₁ T u := by
  classical
  haveI := B.separableSpace
  haveI : TopologicalSpace.SeparableSpace H := G.denseRange.separableSpace G.ι.continuous
  haveI : Nontrivial H := ⟨⟨G.ι (B.w 0), 0, fun h => by simpa [h] using B.orthonormal.1 0⟩⟩
  haveI : Nontrivial V := ⟨⟨B.w 0, 0, fun h => by simpa [h] using B.orthonormal.1 0⟩⟩
  set μ := volume.restrict (Ioc (0 : ℝ) T) with hμ
  -- The form `a₀ + a₁`: bounded, and `t ↦ (a₀ t + a₁ t).flip v` strongly measurable.
  obtain ⟨Mc, hMc, hA⟩ : ∃ Mc, 0 ≤ Mc ∧ ∀ t u v, |(a₀ t + a₁ t) u v| ≤ Mc * ‖u‖ * ‖v‖ :=
    ⟨|M| + |M| * ‖G.ι‖, by positivity, fun t u v => by
      rw [add_apply, add_apply]
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ |M| * ‖u‖ * ‖v‖ + |M| * ‖u‖ * (‖G.ι‖ * ‖v‖) := add_le_add
            ((ha.bound₀ t u v).trans (by gcongr; exact le_abs_self M))
            ((ha.bound₁ t u v).trans (by gcongr; exacts [le_abs_self M, G.ι.le_opNorm v]))
        _ = _ := by ring⟩
  have hflip : ∀ t v, ‖(a₀ t + a₁ t).flip v‖ ≤ Mc * ‖v‖ := fun t v =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
      rw [ContinuousLinearMap.flip_apply, Real.norm_eq_abs]
      exact (hA t u v).trans_eq (by ring)
  have ha₀m : ∀ x v, Measurable fun t => a₀ t x v := fun x v =>
    (LipschitzWith.of_dist_le' (K := |K| * ‖x‖ * ‖v‖) fun t s => by
      rw [Real.dist_eq, Real.dist_eq]
      exact (ha.lipschitz₀ s t x v).trans ((by gcongr; exact le_abs_self K :
        K * |t - s| * ‖x‖ * ‖v‖ ≤ |K| * |t - s| * ‖x‖ * ‖v‖).trans_eq (by ring))).continuous.measurable
  have hAm : ∀ v, StronglyMeasurable fun t => (a₀ t + a₁ t).flip v := fun v => by
    have hh := B.stronglyMeasurable_of_inner
      (h := fun t => (InnerProductSpace.toDual ℝ V).symm ((a₀ t + a₁ t).flip v)) fun x => by
        convert (ha₀m x v).add (ha.meas₁ x v) using 1
        funext t; simp [InnerProductSpace.toDual_symm_apply, inner_add_left]
    simpa using (InnerProductSpace.toDual ℝ V).continuous.comp_stronglyMeasurable hh
  -- Step 1: Galerkin approximations `uₘ = Σ yₖ wₖ ∈ V`, `uₘ' = ι (Σ zₖ wₖ) ∈ H`.
  choose y z hyc hzc hy0 hz0 hyac hzac hyd hzd using
    fun m => exists_galerkin_secondOrder B ha hT hf u₀ u₁ m
  have huc : ∀ m, Continuous fun t => B.approx (y m t) := fun m => B.continuous_approx (hyc m)
  have hwc : ∀ m, Continuous fun t => G.ι (B.approx (z m t)) := fun m =>
    G.ι.continuous.comp (B.continuous_approx (hzc m))
  -- Step 2: the uniform energy bound.
  obtain ⟨C, hC⟩ := galerkin_secondOrder_energy B ha hT hf u₀ u₁
  have hE := fun m => hC m (y m) (z m) (hyc m) (hzc m) (hy0 m) (hz0 m) (hyac m) (hzac m) (hyd m)
    (hzd m)
  set U : ℕ → Lp V 2 μ := fun m => (memLp_of_continuous_Ioc (huc m) T).toLp _
  set W : ℕ → Lp H 2 μ := fun m => (memLp_of_continuous_Ioc (hwc m) T).toLp _
  have hU : ∀ m, (U m : ℝ → V) =ᵐ[μ] fun t => B.approx (y m t) := fun m => MemLp.coeFn_toLp _
  have hW : ∀ m, (W m : ℝ → H) =ᵐ[μ] fun t => G.ι (B.approx (z m t)) := fun m =>
    MemLp.coeFn_toLp _
  have hU_bd := fun m => norm_toLp_le (huc m) (Real.sqrt_nonneg C) fun t ht =>
    Real.le_sqrt_of_sq_le (by linarith [hE m t ht, sq_nonneg ‖G.ι (B.approx (z m t))‖])
  have hW_bd := fun m => norm_toLp_le (hwc m) (Real.sqrt_nonneg C) fun t ht =>
    Real.le_sqrt_of_sq_le (by linarith [hE m t ht, sq_nonneg ‖B.approx (y m t)‖])
  -- Step 3: weakly convergent subsequences in `L²(0,T; V)` and `L²(0,T; H)`.
  obtain ⟨s₁, a, hs₁, hconv₁⟩ := exists_weak_subseq_L2 hT hU_bd
  obtain ⟨s₂, b, hs₂, hconv₂⟩ := exists_weak_subseq_L2 hT fun m => hW_bd (s₁ m)
  have hs : StrictMono (s₁ ∘ s₂) := hs₁.comp hs₂
  have hconvU : ∀ ℓ : Lp V 2 μ →L[ℝ] ℝ, Tendsto (fun j => ℓ (U (s₁ (s₂ j)))) atTop (𝓝 (ℓ a)) :=
    fun ℓ => (tendsto_clm_of_weak hconv₁ ℓ).comp hs₂.tendsto_atTop
  refine ⟨a, b, Lp.memLp a, Lp.memLp b, ?_, ?_⟩
  -- Step 4a: the velocity relation passes to the limit.
  · refine (PDEResLib.hasWeakLineDeriv_ι_iff_C1 G ((Lp.memLp a).integrable one_le_two)
      ((Lp.memLp b).integrable one_le_two)).2 fun v φ hφ hφc hφs => ?_
    obtain ⟨ℓ₁, hℓ₁⟩ := exists_clm_integral (X := V) _ (memLp_cont_smul (E := StrongDual ℝ V)
      (hφ.continuous_deriv le_rfl) aestronglyMeasurable_const
      (c := ‖(innerSL ℝ (G.ι v)).comp G.ι‖) fun _ => le_rfl)
    obtain ⟨ℓ₂, hℓ₂⟩ := exists_clm_integral (X := H) _ (memLp_cont_smul (E := StrongDual ℝ H)
      hφ.continuous aestronglyMeasurable_const
      (c := ‖InnerProductSpace.toDual ℝ H (G.ι v)‖) fun _ => le_rfl)
    have e₁ : ∀ (g : Lp V 2 μ) (u : ℝ → V), (g : ℝ → V) =ᵐ[μ] u →
        ℓ₁ g = ∫ t in (0:ℝ)..T, deriv φ t * ⟪G.ι (u t), G.ι v⟫ := fun g u hg => by
      rw [hℓ₁, intervalIntegral.integral_of_le hT.le]
      refine integral_congr_ae ?_
      filter_upwards [hg] with t ht
      simp [ht, real_inner_comm]
    have e₂ : ∀ (g : Lp H 2 μ) (w : ℝ → H), (g : ℝ → H) =ᵐ[μ] w →
        ℓ₂ g = ∫ t in (0:ℝ)..T, φ t * ⟪w t, G.ι v⟫ := fun g w hg => by
      rw [hℓ₂, intervalIntegral.integral_of_le hT.le]
      refine integral_congr_ae ?_
      filter_upwards [hg] with t ht
      simp [ht, real_inner_comm]
    rw [← e₁ a a EventuallyEq.rfl, ← e₂ b b EventuallyEq.rfl]
    refine tendsto_nhds_unique (hconvU ℓ₁) (((tendsto_clm_of_weak hconv₂ ℓ₂).neg).congr fun j => ?_)
    rw [e₁ _ _ (hU _), e₂ _ _ (hW _)]
    exact (galerkin_secondOrder_velocity B hT (hyac _) (hyd _) v φ hφ hφc hφs).symm
  -- Step 4b: the limit equation tested against the basis vectors `wₖ`.
  intro v φ hφ
  have hφ0 : Continuous φ := hφ.1.continuous
  have hφ1 : Continuous (deriv φ) := hφ.1.continuous_deriv one_le_two
  have hφ2 : Continuous (deriv (deriv φ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hφ.1).2.2.continuous_deriv le_rfl
  have hbasis : ∀ k : ℕ, (∫ t in (0:ℝ)..T, deriv (deriv φ) t * ⟪G.ι (a t), G.ι (B.w k)⟫)
      + ∫ t in (0:ℝ)..T, φ t * (a₀ t (a t) (B.w k) + a₁ t (a t) (B.w k))
      = (∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫) + φ 0 * ⟪u₁, G.ι (B.w k)⟫
        - deriv φ 0 * ⟪G.ι u₀, G.ι (B.w k)⟫ := by
    intro k
    obtain ⟨ℓ₁, hℓ₁⟩ := exists_clm_integral (X := V) _ (memLp_cont_smul (E := StrongDual ℝ V)
      hφ2 aestronglyMeasurable_const
      (c := ‖(innerSL ℝ (G.ι (B.w k))).comp G.ι‖) fun _ => le_rfl)
    obtain ⟨ℓ₂, hℓ₂⟩ := exists_clm_integral (X := V) _ (memLp_cont_smul (E := StrongDual ℝ V)
      hφ0 (hAm (B.w k)).aestronglyMeasurable fun t => hflip t (B.w k))
    have e : ∀ (g : Lp V 2 μ) (u : ℝ → V), (g : ℝ → V) =ᵐ[μ] u → ℓ₁ g + ℓ₂ g
        = (∫ t in (0:ℝ)..T, deriv (deriv φ) t * ⟪G.ι (u t), G.ι (B.w k)⟫)
          + ∫ t in (0:ℝ)..T, φ t * (a₀ t (u t) (B.w k) + a₁ t (u t) (B.w k)) := fun g u hg => by
      rw [hℓ₁, hℓ₂, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      congr 1 <;> refine integral_congr_ae ?_ <;> filter_upwards [hg] with t ht <;>
        simp [ht, real_inner_comm, mul_add]
    have hlim := (hconvU ℓ₁).add (hconvU ℓ₂)
    rw [e a a EventuallyEq.rfl] at hlim
    have hR : Tendsto (fun j => (∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫)
        + φ 0 * ⟪u₁, G.ι (B.w k)⟫ - deriv φ 0 * ⟪G.ι (B.projV (s₁ (s₂ j)) u₀), G.ι (B.w k)⟫)
        atTop (𝓝 ((∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫) + φ 0 * ⟪u₁, G.ι (B.w k)⟫
          - deriv φ 0 * ⟪G.ι u₀, G.ι (B.w k)⟫)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (((G.ι.continuous.tendsto u₀).comp ((B.tendsto_projV u₀).comp hs.tendsto_atTop)).inner
          tendsto_const_nhds))
    refine tendsto_nhds_unique hlim (hR.congr' ?_)
    filter_upwards [eventually_ge_atTop (k + 1)] with j hj
    rw [e _ _ (hU _)]
    exact (galerkin_secondOrder_tested B hT hf u₀ u₁ (hy0 _) (hz0 _) (hyac _)
      (hzac _) (hyd _) (hzd _) hφ (lt_of_lt_of_le (Nat.lt_of_succ_le hj) hs.le_apply)).symm
  -- Step 5: extension to all `v ∈ V` by density of `span (wₖ)`.
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_Icc hφ0 T
  obtain ⟨Λ₁, hΛ₁⟩ := exists_clm_inner (G := G) hφ2 (G.ι.comp_memLp' (Lp.memLp a))
  obtain ⟨Λ₂, hΛ₂⟩ := exists_clm_of_integral' (μ := μ) (fun t => φ t • (a₀ t + a₁ t) (a t))
    (fun x => by
      have hfl : AEStronglyMeasurable (fun t => (a₀ t + a₁ t).flip x (a t)) μ :=
        Continuous.comp_aestronglyMeasurable₂ (g := fun (L : StrongDual ℝ V) (w : V) => L w)
          isBoundedBilinearMap_apply.continuous (hAm x).aestronglyMeasurable
          (Lp.aestronglyMeasurable a)
      exact (hφ0.aestronglyMeasurable.mul hfl).congr (ae_of_all _ fun t => by simp [mul_add]))
    (fun t => Cφ * Mc * ‖a t‖) (((Lp.memLp a).integrable one_le_two).norm.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      calc _ ≤ Cφ * (Mc * ‖a t‖ * ‖x‖) :=
            mul_le_mul (hCφ t (Ioc_subset_Icc_self ht)) (hA t _ _) (abs_nonneg _) hCφ0
        _ = _ := by ring)
  obtain ⟨Λ₃, hΛ₃⟩ := exists_clm_inner (G := G) hφ0 hf
  set Λ : V →L[ℝ] ℝ := Λ₁ + Λ₂ - Λ₃ - φ 0 • (innerSL ℝ u₁).comp G.ι
    + deriv φ 0 • (innerSL ℝ (G.ι u₀)).comp G.ι with hΛdef
  have hΛ : ∀ w, Λ w = (∫ t in (0:ℝ)..T, deriv (deriv φ) t * ⟪G.ι (a t), G.ι w⟫)
      + (∫ t in (0:ℝ)..T, φ t * (a₀ t (a t) w + a₁ t (a t) w))
      - ((∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι w⟫) + φ 0 * ⟪u₁, G.ι w⟫
        - deriv φ 0 * ⟪G.ι u₀, G.ι w⟫) := by
    intro w
    simp only [Λ, sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, hΛ₁, hΛ₂, hΛ₃,
      intervalIntegral.integral_of_le hT.le, Function.comp_apply]
    ring
  have hker : Submodule.span ℝ (Set.range B.w) ≤ LinearMap.ker (Λ : V →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΛ]
    linarith [hbasis k]
  have htop := Submodule.topologicalClosure_minimal _ hker (ContinuousLinearMap.isClosed_ker Λ)
  rw [B.dense] at htop
  have hv : Λ v = 0 := htop Submodule.mem_top
  rw [hΛ] at hv
  linarith

end AbstractGalerkin
