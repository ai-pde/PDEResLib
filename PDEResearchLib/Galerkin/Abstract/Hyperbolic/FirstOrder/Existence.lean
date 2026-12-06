import PDEResearchLib.Galerkin.Abstract.Hyperbolic.FirstOrder.GalerkinSystem
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex
/-!
# Abstract Galerkin theory, VI: first-order hyperbolic (transport-type) problems (existence)

**Theorem** (`exists_weakSolution_hyperbolic`). Let `V ⊂ H` be a Gelfand triple with a Galerkin basis and
`b(t; h, v)` a measurable form on `H × V` with `|b(t; h, v)| ≤ M ‖h‖_H ‖v‖_V` and
`b(t; ιv, v) ≥ −γ ‖ιv‖²_H`. Then for `f ∈ L²(0,T; H)` and `u₀ ∈ H` the problem
`u' + B(t)u = f`, `u(0) = u₀` has a weak solution `u ∈ L²(0,T; H)`, and it satisfies the energy
bound `‖u(t)‖²_H ≤ e^{(2|γ|+1)T} (‖u₀‖² + ∫₀ᵀ ‖f‖²)` for a.e. `t ∈ (0,T]` (so `u ∈ L^∞(0,T; H)`).

This covers transport-type operators (e.g. `B(t) = U·∇ + (∇U)` with `div U = 0`, where
`b(t; ιv, v) = ⟨(∇U)v, v⟩`): there is no gain of `V`-regularity, the Galerkin approximations are
bounded only in `L^∞(0,T; H)` (Grönwall), and the limit is taken weakly in `L²(0,T; H)` (the
`L^∞` bound passes to the weak limit by pde_ai's `WeakConv.ae_norm_le_of_weakTendsto`); the
bound `|b(t; h, v)| ≤ M ‖h‖ ‖v‖` makes `u ↦ ∫ φ b(t; u, v)` continuous on `L²(0,T; H)`.
Uniqueness is not claimed (it needs extra structure).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence of weak solutions for hyperbolic (transport-type) problems.** -/
theorem exists_weakSolution_hyperbolic (G : GelfandTriple V H) (B : Basis G) {b : ℝ → H →L[ℝ] V →L[ℝ] ℝ}
    {M γ : ℝ} (hb : HyperbolicForm G b M γ) {T : ℝ} (hT : 0 < T) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : H) :
    ∃ u : ℝ → H, MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
        ‖u t‖ ^ 2 ≤ Real.exp ((2 * |γ| + 1) * T) * (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2)) ∧
      IsWeakSolutionHyperbolic G b f u₀ T u := by
  classical
  -- Step 1: Galerkin approximations `uₘ(t) = ι (Σₖ<m yₖ(t) wₖ)`.
  choose y hyc hy0 hyac hyd using fun m => exists_galerkin_hyperbolic B hb hT hf u₀ m
  set C₀ := Real.exp ((2 * |γ| + 1) * T) * (‖u₀‖ ^ 2 + ∫ s in (0:ℝ)..T, ‖f s‖ ^ 2) with hC₀
  set um : ℕ → ℝ → H := fun m t => G.ι (B.approx (y m t)) with hum
  have hum_cont : ∀ m, Continuous (um m) := fun m => by
    simp only [um, B.ι_approx]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (hyc m)).smul continuous_const
  have hum_memLp : ∀ m, MemLp (um m) 2 (volume.restrict (Ioc (0:ℝ) T)) := fun m =>
    memLp_of_continuous_Ioc (hum_cont m) T
  -- Step 2: the uniform `L^∞(0,T; H)` bound (Grönwall).
  have hum_bd : ∀ m, ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)), ‖um m t‖ ≤ Real.sqrt C₀ := by
    intro m
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (le_abs_self _).trans (Real.abs_le_sqrt (galerkin_hyperbolic_energy B hb hT hf u₀ (hy0 m)
      (hyac m) (hyd m) t (Ioc_subset_Icc_self ht)))
  set U : ℕ → Lp H 2 (volume.restrict (Ioc (0:ℝ) T)) := fun m => (hum_memLp m).toLp (um m)
  have hU : ∀ m, (U m : ℝ → H) =ᵐ[volume.restrict (Ioc (0:ℝ) T)] um m := fun m =>
    (hum_memLp m).coeFn_toLp
  have hU_bd : ∀ m, ‖U m‖ ≤ measureUnivNNReal (volume.restrict (Ioc (0:ℝ) T)) ^
      (2 : ENNReal).toReal⁻¹ * Real.sqrt C₀ := fun m =>
    Lp.norm_le_of_ae_bound (Real.sqrt_nonneg _) (by
      filter_upwards [hU m, hum_bd m] with t h1 h2; rw [h1]; exact h2)
  -- Step 3: a weakly convergent subsequence in `L²(0,T; H)`.
  haveI := B.separableSpace
  haveI : TopologicalSpace.SeparableSpace H := G.denseRange.separableSpace G.ι.continuous
  haveI : Nontrivial H := ⟨⟨G.ι (B.w 0), 0, fun h => by simpa [h] using B.orthonormal.1 0⟩⟩
  obtain ⟨s, a, hs, hconv⟩ := exists_weak_subseq_L2 hT hU_bd
  -- the `L^∞(0,T; H)` bound passes to the weak limit
  have hC₀nn : 0 ≤ C₀ := by
    rw [hC₀]
    refine mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) ?_)
    exact intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
  have hbd : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)), ‖a t‖ ≤ Real.sqrt C₀ :=
    WeakConv.ae_norm_le_of_weakTendsto (fun ℓ => tendsto_clm_of_weak hconv ℓ) fun k => by
      filter_upwards [hU (s k), hum_bd (s k)] with t h1 h2
      rw [h1]; exact h2
  refine ⟨a, Lp.memLp a, ?_, ?_⟩
  · filter_upwards [hbd] with t ht
    calc ‖a t‖ ^ 2 ≤ Real.sqrt C₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
      _ = C₀ := Real.sq_sqrt hC₀nn
  intro v φ hφ
  have hφc : Continuous φ := hφ.1.continuous
  have hφ'c : Continuous (deriv φ) := hφ.1.continuous_deriv le_rfl
  -- Step 4: the limit equation tested against the basis vectors `wₖ`.
  have hbasis : ∀ k : ℕ, -(∫ t in (0:ℝ)..T, deriv φ t * ⟪a t, G.ι (B.w k)⟫)
      + ∫ t in (0:ℝ)..T, φ t * b t (a t) (B.w k)
      = (∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫) + φ 0 * ⟪u₀, G.ι (B.w k)⟫ := by
    intro k
    have h1 : MemLp (fun t => (-deriv φ t) • InnerProductSpace.toDual ℝ H (G.ι (B.w k))) 2
        (volume.restrict (Ioc (0:ℝ) T)) :=
      memLp_cont_smul (E := StrongDual ℝ H) hφ'c.neg aestronglyMeasurable_const
        (c := ‖InnerProductSpace.toDual ℝ H (G.ι (B.w k))‖) (fun _ => le_rfl)
    have h2 : MemLp (fun t => φ t • (b t).flip (B.w k)) 2 (volume.restrict (Ioc (0:ℝ) T)) :=
      memLp_cont_smul (E := StrongDual ℝ H) hφc (hb.aestronglyMeasurable_flip B _)
        (fun t => hb.norm_flip_le t _)
    obtain ⟨ℓ₁, hℓ₁⟩ := exists_clm_integral (X := H) _ h1
    obtain ⟨ℓ₂, hℓ₂⟩ := exists_clm_integral (X := H) _ h2
    set ℓ := ℓ₁ + ℓ₂
    have hℓ : ∀ z, ℓ z = (∫ t in Ioc (0:ℝ) T,
          ((-deriv φ t) • InnerProductSpace.toDual ℝ H (G.ι (B.w k))) (z t))
        + ∫ t in Ioc (0:ℝ) T, (φ t • (b t).flip (B.w k)) (z t) := fun z => by
      simp only [ℓ, add_apply, hℓ₁, hℓ₂]
    have hℓU : ∀ m, ℓ (U m) = -(∫ t in (0:ℝ)..T, deriv φ t * ⟪um m t, G.ι (B.w k)⟫)
        + ∫ t in (0:ℝ)..T, φ t * b t (um m t) (B.w k) := fun m => by
      rw [hℓ, lhs_eq_integral hT.le]
      congr 1 <;> refine integral_congr_ae ?_ <;> filter_upwards [hU m] with t ht <;> rw [ht]
    have hℓa : ℓ a = -(∫ t in (0:ℝ)..T, deriv φ t * ⟪a t, G.ι (B.w k)⟫)
        + ∫ t in (0:ℝ)..T, φ t * b t (a t) (B.w k) := by
      rw [hℓ, lhs_eq_integral hT.le]
    have hlim := tendsto_clm_of_weak hconv ℓ
    have hev : ∀ᶠ j in atTop, ℓ (U (s j))
        = (∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι (B.w k)⟫) + φ 0 * ⟪u₀, G.ι (B.w k)⟫ := by
      filter_upwards [eventually_ge_atTop (k + 1)] with j hj
      rw [hℓU]
      exact galerkin_hyperbolic_tested B hb hT hf u₀ (hyc _) (hy0 _) (hyac _) (hyd _) hφ
        (lt_of_lt_of_le (Nat.lt_of_succ_le hj) hs.le_apply)
    rw [← hℓa]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun j hj => hj.symm))
  -- Step 5: extension to all `v ∈ V` by density of `span (wₖ)`.
  obtain ⟨Λ₁, hΛ₁⟩ := exists_clm_inner (G := G) hφ'c (Lp.memLp a)
  obtain ⟨Λ₂, hΛ₂⟩ := exists_clm_form B hb hφc (Lp.memLp a)
  obtain ⟨Λ₃, hΛ₃⟩ := exists_clm_inner (G := G) hφc hf
  set Λ : V →L[ℝ] ℝ := -Λ₁ + Λ₂ - Λ₃ - φ 0 • (innerSL ℝ u₀).comp G.ι with hΛdef
  have hΛ : ∀ w, Λ w = -(∫ t in (0:ℝ)..T, deriv φ t * ⟪a t, G.ι w⟫)
      + (∫ t in (0:ℝ)..T, φ t * b t (a t) w)
      - ((∫ t in (0:ℝ)..T, φ t * ⟪f t, G.ι w⟫) + φ 0 * ⟪u₀, G.ι w⟫) := by
    intro w
    simp only [Λ, sub_apply, add_apply,
      neg_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, hΛ₁, hΛ₂, hΛ₃,
      intervalIntegral.integral_of_le hT.le]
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
