import PDEResLib.Galerkin.Parabolic.GalerkinSystem

/-!
# Abstract Galerkin theory, IV: parabolic problems (existence)

**Theorem** (`exists_weakSolution`; Lions, Evans §7.1 in abstract form). Let `V ⊂ H` be a Gelfand
triple with a Galerkin basis, `a(t; ·, ·)` a bounded, measurable form on `V` satisfying the
Gårding inequality `a(t; v, v) ≥ θ‖v‖²_V − γ‖ιv‖²_H`, `f ∈ L²(0,T; V')` and `u₀ ∈ H`. Then
`u' + A(t)u = f`, `u(0) = u₀` has a weak solution `u ∈ L²(0,T; V)`.

Proof: Galerkin approximations `uₘ = Σₖ<m dₖ(t) wₖ` with `dₖ(0) = ⟪u₀, ιwₖ⟫` solve the projected
ODE (`exists_galerkin_solution`); testing with `uₘ` and the Gårding inequality give uniform bounds
in `L^∞(0,T; H) ∩ L²(0,T; V)` (absolutely continuous Grönwall); a weakly convergent subsequence in
`L²(0,T; V)` (`exists_weak_subseq_L2`) passes to the limit in the weak formulation for test vectors
`wₖ` (`exists_clm_integral`, `tendsto_clm_of_weak`), the initial term by `tendsto_projH`, and the
density of `span (wₖ)` in `V` extends it to all `v ∈ V`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence of weak solutions for parabolic problems.** -/
theorem exists_weakSolution (G : GelfandTriple V H) (B : Basis G) {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    {M θ γ : ℝ} (ha : ParabolicForm G a M θ γ) {T : ℝ} (hT : 0 < T) {f : ℝ → StrongDual ℝ V}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : H) :
    ∃ u : ℝ → V, MemLp u 2 (volume.restrict (Ioc (0 : ℝ) T)) ∧ IsWeakSolution G a f u₀ T u := by
  classical
  haveI : TopologicalSpace.SeparableSpace V := B.separableSpace
  have hθ : 0 < θ := ha.θ_pos
  set μ := volume.restrict (Ioc (0 : ℝ) T) with hμ
  /- Step 1: the Galerkin approximations `uₘ = approx (yₘ ·)`. -/
  choose y hyc hy0 hyac hyd using fun m => galerkin_solution B ha hT hf u₀ m
  set If := ∫ t in Ioc (0 : ℝ) T, ‖f t‖ ^ 2
  set C := (‖u₀‖ ^ 2 + If / θ + 2 * max γ 0 * T *
    (Real.exp (2 * max γ 0 * T) * (‖u₀‖ ^ 2 + If / θ))) / θ with hC
  have hmemLp : ∀ m, MemLp (fun t => B.approx (y m t)) 2 μ := by
    intro m
    obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (B.continuous_approx (hyc m)).continuousOn (s := Icc (0 : ℝ) T)
    exact MemLp.of_bound (B.continuous_approx (hyc m)).aestronglyMeasurable Cu
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
        hCu t (Ioc_subset_Icc_self ht)))
  /- Step 2-3: lifts to `L²(0,T;V)`, uniformly bounded by the energy estimate. -/
  let x : ℕ → Lp V 2 μ := fun m => (hmemLp m).toLp _
  have hx : ∀ m, x m =ᵐ[μ] fun t => B.approx (y m t) := fun m => (hmemLp m).coeFn_toLp
  have hxnorm : ∀ m, ‖x m‖ ≤ Real.sqrt C := by
    intro m
    have h1 : ‖x m‖ ^ 2 = ∫ t in Ioc (0 : ℝ) T, ‖B.approx (y m t)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      exact integral_congr_ae ((hx m).mono fun t ht => by
        simp only [ht, real_inner_self_eq_norm_sq])
    have h2 := galerkin_energy B ha hT hf (hyc m) (hy0 m) (hyac m) (hyd m)
    apply Real.le_sqrt_of_sq_le
    rw [h1, hC, le_div_iff₀ hθ]
    linarith
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  haveI : SecondCountableTopology (Lp V 2 μ) := Lp.SecondCountableTopology
  obtain ⟨s, U, hs, hconv⟩ := exists_weak_subseq_of_bounded hxnorm
  /- Step 4: the limit satisfies the weak formulation against every `wₖ`. -/
  have hbasis : ∀ (k : ℕ) (φ : ℝ → ℝ), IsTimeTest T φ →
      -(∫ t in Ioc (0 : ℝ) T, deriv φ t * ⟪G.ι (U t), G.ι (B.w k)⟫)
        + ∫ t in Ioc (0 : ℝ) T, φ t * a t (U t) (B.w k)
        = (∫ t in Ioc (0 : ℝ) T, φ t * f t (B.w k)) + φ 0 * ⟪u₀, G.ι (B.w k)⟫ := by
    intro k φ hφ
    obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      hφ.1.continuous.continuousOn (s := Icc (0 : ℝ) T)
    obtain ⟨Cφ', hCφ'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ.1.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) T)
    let g₁ : ℝ → StrongDual ℝ V := fun t => (-deriv φ t) • ((innerSL ℝ (G.ι (B.w k))).comp G.ι)
    have hg₁ : MemLp g₁ 2 μ := by
      refine MemLp.of_bound ?_ (Cφ' * ‖(innerSL ℝ (G.ι (B.w k))).comp G.ι‖) ?_
      · exact ((hφ.1.continuous_deriv le_rfl).neg.smul continuous_const).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
        simp only [g₁, norm_smul, norm_neg]
        gcongr
        exact hCφ' t (Ioc_subset_Icc_self ht)
    let g₂ : ℝ → StrongDual ℝ V := fun t => φ t • (a t).flip (B.w k)
    have hg₂ : MemLp g₂ 2 μ := by
      refine MemLp.of_bound ?_ (Cφ * (|M| * ‖B.w k‖)) ?_
      · exact hφ.1.continuous.aestronglyMeasurable.smul
          (ha.stronglyMeasurable_flip B (B.w k)).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
        simp only [g₂, norm_smul]
        have hfl : ‖(a t).flip (B.w k)‖ ≤ |M| * ‖B.w k‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
            rw [ContinuousLinearMap.flip_apply, Real.norm_eq_abs]
            calc |a t z (B.w k)| ≤ M * ‖z‖ * ‖B.w k‖ := ha.bound t _ _
              _ ≤ |M| * ‖z‖ * ‖B.w k‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M)
                    (norm_nonneg _)) (norm_nonneg _)
              _ = |M| * ‖B.w k‖ * ‖z‖ := by ring
        have h0 : 0 ≤ Cφ := le_trans (norm_nonneg _) (hCφ t (Ioc_subset_Icc_self ht))
        exact mul_le_mul (hCφ t (Ioc_subset_Icc_self ht)) hfl (norm_nonneg _) h0
    obtain ⟨ℓ₁, hℓ₁⟩ := exists_clm_integral g₁ hg₁
    obtain ⟨ℓ₂, hℓ₂⟩ := exists_clm_integral g₂ hg₂
    have hev : ∀ᶠ n in atTop, ℓ₁ (x (s n)) + ℓ₂ (x (s n))
        = (∫ t in Ioc (0 : ℝ) T, φ t * f t (B.w k)) + φ 0 * ⟪u₀, G.ι (B.w k)⟫ := by
      refine eventually_atTop.2 ⟨k + 1, fun n hn => ?_⟩
      have hk : k < s n := lt_of_lt_of_le (Nat.lt_of_succ_le hn) hs.le_apply
      have htest := galerkin_tested B hT ha.bound ha.meas hf (hyc (s n)) (hy0 (s n))
        (hyac (s n)) (hyd (s n)) ⟨k, hk⟩ hφ
      have e1 : ∫ t in Ioc (0 : ℝ) T, g₁ t (x (s n) t)
          = -(∫ t in Ioc (0 : ℝ) T, deriv φ t * ⟪G.ι (B.approx (y (s n) t)), G.ι (B.w k)⟫) := by
        rw [← integral_neg]
        refine integral_congr_ae ((hx (s n)).mono fun t ht => ?_)
        simp [g₁, ht, real_inner_comm]
      have e2 : ∫ t in Ioc (0 : ℝ) T, g₂ t (x (s n) t)
          = ∫ t in Ioc (0 : ℝ) T, φ t * a t (B.approx (y (s n) t)) (B.w k) :=
        integral_congr_ae ((hx (s n)).mono fun t ht => by simp [g₂, ht])
      rw [hℓ₁, hℓ₂, e1, e2]
      exact htest
    have hlim : Tendsto (fun n => ℓ₁ (x (s n)) + ℓ₂ (x (s n))) atTop (𝓝 (ℓ₁ U + ℓ₂ U)) :=
      (tendsto_clm_of_weak hconv ℓ₁).add (tendsto_clm_of_weak hconv ℓ₂)
    have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun n h => h.symm))
    rw [hℓ₁, hℓ₂] at heq
    rw [← heq, ← integral_neg]
    congr 2
    funext t; simp [g₁, real_inner_comm]
  /- Step 5: density of `span (wₖ)` extends the weak formulation to all `v ∈ V`. -/
  refine ⟨fun t => U t, Lp.memLp U, ?_⟩
  intro v φ hφ
  obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hφ.1.continuous.continuousOn (s := Icc (0 : ℝ) T)
  obtain ⟨Cφ', hCφ'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.1.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) T)
  have hbd : ∀ᵐ t ∂μ, ‖φ t‖ ≤ Cφ ∧ ‖deriv φ t‖ ≤ Cφ' :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
      ⟨hCφ t (Ioc_subset_Icc_self ht), hCφ' t (Ioc_subset_Icc_self ht)⟩)
  have hUm : AEStronglyMeasurable (fun t => U t) μ := Lp.aestronglyMeasurable U
  have hUint : Integrable (fun t => ‖U t‖) μ := ((Lp.memLp U).integrable one_le_two).norm
  have hfint : Integrable (fun t => ‖f t‖) μ := (hf.integrable one_le_two).norm
  obtain ⟨Λ₁, hΛ₁⟩ := exists_clm_of_integral' (μ := μ)
    (fun t => (-deriv φ t) • ((innerSL ℝ (G.ι (U t))).comp G.ι))
    (fun z => by
      have : AEStronglyMeasurable (fun t => -deriv φ t * ⟪G.ι (U t), G.ι z⟫) μ :=
        (hφ.1.continuous_deriv le_rfl).neg.aestronglyMeasurable.mul
          ((G.ι.continuous.comp_aestronglyMeasurable hUm).inner aestronglyMeasurable_const)
      refine this.congr (ae_of_all _ fun t => ?_)
      simp)
    (fun t => Cφ' * (‖G.ι‖ * ‖G.ι‖) * ‖U t‖) (hUint.const_mul _)
    (hbd.mono fun t ht z => by
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, innerSL_apply_apply, smul_eq_mul, abs_mul]
      have h0 : 0 ≤ Cφ' := le_trans (norm_nonneg _) ht.2
      calc |-deriv φ t| * |⟪G.ι (U t), G.ι z⟫| ≤ Cφ' * (‖G.ι (U t)‖ * ‖G.ι z‖) :=
            mul_le_mul (by rw [abs_neg, ← Real.norm_eq_abs]; exact ht.2)
              (abs_real_inner_le_norm _ _) (abs_nonneg _) h0
        _ ≤ Cφ' * ((‖G.ι‖ * ‖U t‖) * (‖G.ι‖ * ‖z‖)) := by
            gcongr <;> exact G.ι.le_opNorm _
        _ = Cφ' * (‖G.ι‖ * ‖G.ι‖) * ‖U t‖ * ‖z‖ := by ring)
  obtain ⟨Λ₂, hΛ₂⟩ := exists_clm_of_integral' (μ := μ) (fun t => φ t • a t (U t))
    (fun z => by
      have hfl : AEStronglyMeasurable (fun t => (a t).flip z (U t)) μ :=
        Continuous.comp_aestronglyMeasurable₂ (g := fun (L : StrongDual ℝ V) (w : V) => L w)
          isBoundedBilinearMap_apply.continuous
          (ha.stronglyMeasurable_flip B z).aestronglyMeasurable hUm
      exact (hφ.1.continuous.aestronglyMeasurable.mul hfl).congr (ae_of_all _ fun t => by simp))
    (fun t => Cφ * |M| * ‖U t‖) (hUint.const_mul _)
    (hbd.mono fun t ht z => by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      have h0 : 0 ≤ Cφ := le_trans (norm_nonneg _) ht.1
      calc |φ t| * |a t (U t) z| ≤ Cφ * (|M| * ‖U t‖ * ‖z‖) :=
            mul_le_mul (by rw [← Real.norm_eq_abs]; exact ht.1)
              (le_trans (ha.bound t _ _) (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)) (norm_nonneg _)))
              (abs_nonneg _) h0
        _ = Cφ * |M| * ‖U t‖ * ‖z‖ := by ring)
  obtain ⟨Λ₃, hΛ₃⟩ := exists_clm_of_integral' (μ := μ) (fun t => φ t • f t)
    (fun z => by
      have hfz : AEStronglyMeasurable (fun t => f t z) μ :=
        (ContinuousLinearMap.apply ℝ ℝ z).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
      exact (hφ.1.continuous.aestronglyMeasurable.mul hfz).congr (ae_of_all _ fun t => by simp))
    (fun t => Cφ * ‖f t‖) (hfint.const_mul _)
    (hbd.mono fun t ht z => by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      have h0 : 0 ≤ Cφ := le_trans (norm_nonneg _) ht.1
      calc |φ t| * |f t z| ≤ Cφ * (‖f t‖ * ‖z‖) :=
            mul_le_mul (by rw [← Real.norm_eq_abs]; exact ht.1)
              (by rw [← Real.norm_eq_abs]; exact (f t).le_opNorm z) (abs_nonneg _) h0
        _ = Cφ * ‖f t‖ * ‖z‖ := by ring)
  let Λ₀ : StrongDual ℝ V := φ 0 • ((innerSL ℝ u₀).comp G.ι)
  have e1 : ∀ z, Λ₁ z = -(∫ t in Ioc (0 : ℝ) T, deriv φ t * ⟪G.ι (U t), G.ι z⟫) := by
    intro z; rw [hΛ₁, ← integral_neg]; congr 1; funext t; simp
  have e2 : ∀ z, Λ₂ z = ∫ t in Ioc (0 : ℝ) T, φ t * a t (U t) z := by
    intro z; rw [hΛ₂]; congr 1
  have e3 : ∀ z, Λ₃ z = ∫ t in Ioc (0 : ℝ) T, φ t * f t z := by
    intro z; rw [hΛ₃]; congr 1
  have e0 : ∀ z, Λ₀ z = φ 0 * ⟪u₀, G.ι z⟫ := fun z => by simp [Λ₀]
  let D : StrongDual ℝ V := Λ₁ + Λ₂ - Λ₃ - Λ₀
  have hD : ∀ z, D z = Λ₁ z + Λ₂ z - Λ₃ z - Λ₀ z := fun z => rfl
  have hker : Submodule.span ℝ (Set.range B.w) ≤ LinearMap.ker (D : V →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [hD, e1, e2, e3, e0]
    linarith [hbasis k φ hφ]
  have htop : (Submodule.span ℝ (Set.range B.w)).topologicalClosure
      ≤ LinearMap.ker (D : V →ₗ[ℝ] ℝ) :=
    Submodule.topologicalClosure_minimal _ hker (ContinuousLinearMap.isClosed_ker D)
  rw [B.dense] at htop
  have hv : D v = 0 := by
    have hmem : v ∈ LinearMap.ker (D : V →ₗ[ℝ] ℝ) := htop Submodule.mem_top
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
  rw [hD, e1, e2, e3, e0] at hv
  simp only [intervalIntegral.integral_of_le hT.le]
  linarith

end AbstractGalerkin
