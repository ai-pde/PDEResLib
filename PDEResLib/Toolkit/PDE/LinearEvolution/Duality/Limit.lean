import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.Truncation
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.BoundedLift

/-!
# Existence of weak solutions: the limit

**Theorem 4** of the design note `LINEAR-EVOLUTION-FRAMEWORK.md`
(`LinearEvolutionData.exists_weak_solution`): for `u₀ ∈ H` and `F ∈ L²(0, T; W')` the problem
`∂ₜ u + S u + B(t) u = F`, `u(0) = u₀` has a weak solution `u ∈ L²(0, T; W) ∩ L^∞(0, T; H)` with

  `ess sup ‖u(t)‖²_H ≤ E`,   `c ∫₀ᵀ ‖u‖²_W ≤ E`,   `E = (‖u₀‖²_H + c⁻¹ ∫₀ᵀ ‖F‖²_{W'}) e^{2B₀}`,

`B₀ = ∫₀ᵀ a + C_σ T`.

Proof: for `n ∈ ℕ` let `κₙ = 1/(n+1)` and `bₙ` the Gårding form truncated at level `n`
(`LinearEvolutionData.truncate`). The regularized truncated problem, with the regularizing form
`r = ⟪·, ·⟫_V` (`C_r = 0`), has a solution `vₙ ∈ L²(0, T; V)` (Theorem 2), which satisfies the
energy estimate with the constant `E` (Theorem 3, the bound of `bₙ` does not enter). A subsequence
of `uₙ = vₙ` (in `L²(0, T; W)`) converges weakly; the a.e. bound in `H` and the `L²(W)` bound pass
to the limit (closed convex sets are weakly closed); in the weak form, the main part is a continuous
functional of `uₙ`, the error `∫ (bₙ − b)(uₙ, h)` is bounded by
`‖uₙ‖ ‖(bₙ − b)(·, h)‖_{L²(W')} → 0`, and `κₙ ∫ ⟪vₙ, h⟫_V` by
`κₙ^{1/2} (E/2)^{1/2} ‖h‖_{L²(V)} → 0`.

The theorem is proved in the stronger form `exists_weak_solution_ae_mem`: if every regularized
truncated solution takes its values in a closed convex set `K ⊆ H` (a.e. in time), so does the
weak solution, because `{w ∈ L²(0, T; W) : ι w(t) ∈ K a.e.}` is closed and convex, hence weakly
sequentially closed (`TimeDependent.ae_mem_of_weakTendsto`). Theorem 4 is the case `K = H`; the
nonnegative case is `NegPart.exists_nonneg_weak_solution` (`Positivity/Limit.lean`).
-/

open MeasureTheory Set Filter Topology WeakConv
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

open TimeDependent

/-! ### Weak limits preserve pointwise constraints -/

namespace TimeDependent

variable {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ}

/-- The set of `w ∈ L²(0, T; W)` with `L w(t) ∈ K` for a.e. `t`. -/
private def aeMemSet (L : W →L[ℝ] H) (T : ℝ) (K : Set H) :
    Set (Lp W 2 (volume.restrict (Ioo 0 T))) :=
  {w | ∀ᵐ t ∂volume.restrict (Ioo 0 T), L (w t) ∈ K}

/-- If `K` is convex over `ℝ`, then `aeMemSet L T K` is convex over `ℝ`. -/
private theorem convex_aeMemSet (L : W →L[ℝ] H) {K : Set H} (hKc : Convex ℝ K) :
    Convex ℝ (aeMemSet L T K) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  change ∀ᵐ t ∂volume.restrict (Ioo 0 T), _
  filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂,
    show ∀ᵐ t ∂volume.restrict (Ioo 0 T), L (w₁ t) ∈ K from hw₁,
    show ∀ᵐ t ∂volume.restrict (Ioo 0 T), L (w₂ t) ∈ K from hw₂] with t h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, map_add, map_smul, map_smul]
  exact hKc h4 h5 ha hb hab

/-- If `K` is closed, then `aeMemSet L T K` is closed. -/
private theorem isClosed_aeMemSet (L : W →L[ℝ] H) {K : Set H} (hK : IsClosed K) :
    IsClosed (aeMemSet L T K) := by
  rw [← isSeqClosed_iff_isClosed]
  intro w wlim hw hlim
  have hsn : Tendsto (fun n ↦ eLpNorm (⇑(w n) - ⇑wlim) 2 (volume.restrict (Ioo 0 T))) atTop
      (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' w wlim).mp hlim
  have hmeas : TendstoInMeasure (volume.restrict (Ioo 0 T)) (fun n ↦ ⇑(w n)) atTop ⇑wlim :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hsn
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i, L (w (ns i) t) ∈ K :=
    ae_all_iff.mpr fun i ↦ hw (ns i)
  change ∀ᵐ t ∂volume.restrict (Ioo 0 T), _
  filter_upwards [hae, hall] with t ht hmem
  exact hK.mem_of_tendsto ((L.continuous.tendsto _).comp ht) (Eventually.of_forall hmem)

/-- **Weak limits preserve pointwise closed convex constraints.** If `uₖ ⇀ u` weakly in
`L²(0, T; W)`, `L : W → H` is continuous linear, `K ⊆ H` is closed and convex, and
`L uₖ(t) ∈ K` for a.e. `t` and every `k`, then `L u(t) ∈ K` for a.e. `t`. -/
theorem ae_mem_of_weakTendsto [CompleteSpace W] (L : W →L[ℝ] H) {K : Set H} (hK : IsClosed K)
    (hKc : Convex ℝ K) {u : ℕ → Lp W 2 (volume.restrict (Ioo 0 T))}
    {ulim : Lp W 2 (volume.restrict (Ioo 0 T))} (hconv : WeakTendsto u ulim)
    (hu : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), L (u k t) ∈ K) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), L (ulim t) ∈ K :=
  mem_of_weakTendsto_of_isClosed_convex (isClosed_aeMemSet L hK) (convex_aeMemSet L hKc) hu
    hconv

/-- **Weak compactness with an energy bound**: if `c ∫₀ᵀ ‖Uₙ‖² ≤ E`, `c > 0`, and
`‖L Uₙ(t)‖² ≤ E` for a.e. `t`, a subsequence of `Uₙ` converges weakly in `L²(0, T; W)`, and the
limit satisfies the same two bounds. -/
theorem exists_weakTendsto_subseq_of_energy_bound [CompleteSpace W] (L : W →L[ℝ] H) {c E : ℝ}
    (hc : 0 < c) {U : ℕ → Lp W 2 (volume.restrict (Ioo 0 T))}
    (hU : ∀ n, c * ∫ t in Ioo 0 T, ‖U n t‖ ^ 2 ≤ E)
    (hL : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖L (U n t)‖ ^ 2 ≤ E) :
    ∃ (s : ℕ → ℕ) (u : Lp W 2 (volume.restrict (Ioo 0 T))), StrictMono s ∧
      WeakTendsto (fun k ↦ U (s k)) u ∧ (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖L (u t)‖ ^ 2 ≤ E) ∧
      c * ∫ t in Ioo 0 T, ‖u t‖ ^ 2 ≤ E := by
  have hE : 0 ≤ E := (mul_nonneg hc.le (integral_nonneg fun _ ↦ sq_nonneg _)).trans (hU 0)
  have hiff (w : Lp W 2 (volume.restrict (Ioo 0 T))) :
      ‖w‖ ≤ √(E / c) ↔ c * ∫ t in Ioo 0 T, ‖w t‖ ^ 2 ≤ E := by
    rw [Real.le_sqrt (norm_nonneg _) (div_nonneg hE hc.le), norm_sq_eq_integral_norm_sq,
      le_div_iff₀' hc]
  obtain ⟨s, u, hs, hconv⟩ := exists_weakTendsto_subseq_of_norm_le fun n ↦ (hiff (U n)).2 (hU n)
  refine ⟨s, u, hs, hconv, ?_, (hiff u).1
    (hconv.norm_le_of_frequently (Frequently.of_forall fun k ↦ (hiff _).2 (hU (s k))))⟩
  have hb (y : H) : y ∈ Metric.closedBall 0 √E ↔ ‖y‖ ^ 2 ≤ E := by
    rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hE]
  simpa only [hb] using ae_mem_of_weakTendsto L (K := Metric.closedBall 0 √E)
    Metric.isClosed_closedBall (convex_closedBall 0 √E) hconv
    fun k ↦ by simpa only [hb] using hL (s k)

/-- If `Uₙ ⇀ u` weakly in a Hilbert space and `⟪Uₙ, A⟫ + ⟪Uₙ, Dₙ⟫ + rₙ = ℓ` with `Dₙ → 0` in norm
and `rₙ → 0`, then `⟪u, A⟫ = ℓ`. -/
theorem inner_eq_of_weakTendsto_of_add_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {U D : ℕ → X} {u A : X} {r : ℕ → ℝ} {ℓ : ℝ}
    (hU : WeakTendsto U u) (hD : Tendsto (fun n ↦ ‖D n‖) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ n, ⟪U n, A⟫ + ⟪U n, D n⟫ + r n = ℓ) : ⟪u, A⟫ = ℓ := by
  obtain ⟨C, hC⟩ := hU.exists_norm_le
  have hlim := ((hU.tendsto_inner A).add (squeeze_zero_norm (fun n ↦ (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg (D n))))
    (by simpa using hD.const_mul C))).add hr
  simpa using tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (h n).symm)

/-- If `∫ ‖gₙ‖² → 0`, the Riesz representatives of `gₙ` tend to zero in `L²`. -/
theorem tendsto_norm_l2Rep [CompleteSpace W] {μ : Measure ℝ} {g : ℕ → ℝ → StrongDual ℝ W}
    (hg : ∀ n, MemLp (g n) 2 μ) (h : Tendsto (fun n ↦ ∫ t, ‖g n t‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖l2Rep μ (g n)‖) atTop (𝓝 0) := by
  have h' := h.sqrt
  rw [Real.sqrt_zero] at h'
  exact h'.congr fun n ↦ by rw [← norm_l2Rep_sq (hg n), Real.sqrt_sq (norm_nonneg _)]

end TimeDependent

namespace LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- The energy bound `E = (‖u₀‖²_H + c⁻¹ ∫₀ᵀ ‖F‖²_{W'}) e^{2B₀}`, `B₀ = ∫₀ᵀ a + C_σ T`. -/
def energyBound (u₀ : H) (F : ℝ → StrongDual ℝ W) : ℝ :=
  (‖u₀‖ ^ 2 + (∫ s in Ioo 0 P.T, ‖F s‖ ^ 2) / P.gardingConst) * Real.exp (2 * P.backwardRate 0 0)

/-- The bounds satisfied by the regularized truncated solutions. -/
private theorem viscous_bounds (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) (n : ℕ) :
    ∃ v : Lp V 2 P.μ, (P.truncate n).IsViscousWeakSolution (1 / (n + 1)) (innerSL ℝ) u₀ F v ∧
      P.gardingConst * (∫ t in Ioo 0 P.T, ‖P.incVW (v t)‖ ^ 2) ≤ P.energyBound u₀ F ∧
      2 * (1 / (n + 1)) * (∫ t in Ioo 0 P.T, ‖v t‖ ^ 2) ≤ P.energyBound u₀ F ∧
      ∀ᵐ t ∂P.μ, ‖P.ι (v t)‖ ^ 2 ≤ P.energyBound u₀ F := by
  have hκ : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hr (v : V) : ‖v‖ ^ 2 - 0 * ‖(P.truncate n).ι v‖ ^ 2 ≤
      (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) v v := by
    rw [zero_mul, sub_zero]; exact (real_inner_self_eq_norm_sq v).ge
  obtain ⟨v, hv, -⟩ := (P.truncate n).exists_viscous_weak_solution hκ le_rfl _ hr u₀ hF
  have hvm : MemLp v 2 (P.truncate n).μ := Lp.memLp v
  have hM : ∀ᵐ t ∂(P.truncate n).μ, ‖(P.truncate n).gardingForm t‖ ≤ n + ‖P.coerciveForm‖ :=
    ae_of_all _ (P.norm_truncatedForm_le n)
  have hrate : (P.truncate n).backwardRate (1 / (n + 1)) 0 = P.backwardRate 0 0 := by
    simp [backwardRate]
  have hT := P.T_pos
  -- the energy estimate, in which each term on the left is at most the energy bound
  have hE (t : ℝ) (ht : t ∈ Icc 0 P.T) :
      P.gardingConst * (∫ s in 0..t, ‖P.incVW (v s)‖ ^ 2) ≤ P.energyBound u₀ F ∧
      2 * (1 / (n + 1)) * (∫ s in 0..t, ‖v s‖ ^ 2) ≤ P.energyBound u₀ F ∧
      ‖P.gelfand.continuousRep 0 P.T v t‖ ^ 2 ≤ P.energyBound u₀ F := by
    have h := (P.truncate n).energy_le_of_isViscousWeakSolution hκ.le le_rfl hr hF hvm hM hv ht
    simp only [truncate_gardingConst, truncate_incVW, hrate, truncate_T, truncate_gelfand] at h
    have hX := mul_nonneg P.gardingConst_pos.le (intervalIntegral.integral_nonneg (μ := volume)
      ht.1 fun s _ ↦ sq_nonneg ‖P.incVW (v s)‖)
    have hN := mul_nonneg (mul_nonneg zero_le_two hκ.le) (intervalIntegral.integral_nonneg
      (μ := volume) ht.1 fun s _ ↦ sq_nonneg ‖v s‖)
    have hũ := sq_nonneg ‖P.gelfand.continuousRep 0 P.T v t‖
    unfold energyBound
    exact ⟨by linarith, by linarith, by linarith⟩
  have hT' := hE P.T ⟨hT.le, le_rfl⟩
  simp only [intervalIntegral_eq_setIntegral_Ioo hT.le] at hT'
  refine ⟨v, hv, hT'.1, hT'.2.1, ?_⟩
  filter_upwards [((P.truncate n).memW_of_isViscousWeakSolution hF hvm hM hv).continuousRep_ae_eq
    hT, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have h := (hE t (Ioo_subset_Icc_self htI)).2.2
  simp only [truncate_gelfand] at ht
  rwa [ht, gelfand_ι] at h

/-- The identity satisfied by the regularized truncated solutions, in `L²` pairings:
`⟪uₙ, 𝒬 h⟫ + ⟪uₙ, (bₙ − b)(·, h)⟫ + κₙ ⟪vₙ, h⟫_{L²(V)} = ⟪u₀, h(0)⟫ + ∫ ⟨F, h⟩`. -/
private theorem pairing_identity {κ : ℝ} {n : ℕ} {u₀ : H} {F : ℝ → StrongDual ℝ W}
    {v : Lp V 2 P.μ} (hv : (P.truncate n).IsViscousWeakSolution κ (innerSL ℝ) u₀ F v)
    {h : ℝ → V} (hh : h ∈ backwardTests V P.T) (hg : MemLp (fun t ↦
      (P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)) 2 P.μ)
    (hH : MemLp h 2 P.μ) :
    ⟪P.incVW.compLpL 2 P.μ v, l2Rep P.μ (P.adjointDual h)⟫ +
      ⟪P.incVW.compLpL 2 P.μ v, l2Rep P.μ (fun t ↦
        (P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t))⟫ +
      κ * ⟪v, hH.toLp h⟫ = P.dataFunctional u₀ F h := by
  have hA := P.memLp_adjointDual hh
  set U := P.incVW.compLpL 2 P.μ v
  have e := hv h hh
  simp only [truncate_T, truncate_ι, truncate_skewForm, truncate_gardingForm,
    truncate_incVW] at e
  change _ = P.dataFunctional u₀ F h at e
  have i1 := integrable_apply_of_memLp hA U
  have i2 := integrable_apply_of_memLp hg U
  have i12 : Integrable (fun t ↦ P.adjointDual h t (U t) +
      ((P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)) (U t)) P.μ := i1.add i2
  have i3 : Integrable (fun t ↦ κ * ⟪(v : ℝ → V) t, (hH.toLp h : ℝ → V) t⟫) P.μ :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) v (hH.toLp h)).const_mul κ
  rw [inner_l2Rep hA, inner_l2Rep hg, MeasureTheory.L2.inner_def, ← integral_const_mul,
    ← integral_add i1 i2, ← integral_add i12 i3, ← e]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := P.μ) P.incVW v,
    hH.coeFn_toLp] with t h1 h2
  have h1' : (U : ℝ → W) t = P.incVW ((v : ℝ → V) t) := h1
  simp only [h1', h2, adjointDual_apply, ι_apply, sub_apply,
    ContinuousLinearMap.flip_apply]
  change _ = _ + κ * ⟪(v : ℝ → V) t, h t⟫
  ring

/-- **Existence of weak solutions with values in a closed convex set.** Let `K ⊆ H` be closed and
convex, and assume that, for every `n`, every solution `v ∈ L²(0, T; V)` of the regularized
problem with `κ = 1/(n+1)`, `r = ⟪·, ·⟫_V` and the Gårding form truncated at level `n`
(`P.truncate n`) satisfies `ι v(t) ∈ K` for a.e. `t`. Then for `u₀ ∈ H`, `F ∈ L²(0, T; W')` there
is a weak solution `u ∈ L²(0, T; W)` of `∂ₜ u + S u + B(t) u = F`, `u(0) = u₀`, with the bounds of
`exists_weak_solution` and `u(t) ∈ K` (in `H`) for a.e. `t ∈ (0, T)`. -/
theorem exists_weak_solution_ae_mem (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ)
    {K : Set H} (hK : IsClosed K) (hKc : Convex ℝ K)
    (hmem : ∀ n : ℕ, ∀ v : ℝ → V, MemLp v 2 P.μ →
      (P.truncate n).IsViscousWeakSolution (1 / (n + 1)) (innerSL ℝ) u₀ F v →
        ∀ᵐ t ∂P.μ, P.ι (v t) ∈ K) :
    ∃ u : Lp W 2 P.μ, P.IsWeakSolution u₀ F u ∧
      (∀ᵐ t ∂P.μ, ‖P.incWH (u t)‖ ^ 2 ≤ P.energyBound u₀ F) ∧
      P.gardingConst * (∫ t in Ioo 0 P.T, ‖u t‖ ^ 2) ≤ P.energyBound u₀ F ∧
      ∀ᵐ t ∂P.μ, P.incWH (u t) ∈ K := by
  choose v hv hX hN hH using P.viscous_bounds u₀ hF
  set E := P.energyBound u₀ F
  have hc0 := P.gardingConst_pos
  set U : ℕ → Lp W 2 P.μ := fun n ↦ P.incVW.compLpL 2 P.μ (v n)
  have hUe (n : ℕ) : ∀ᵐ t ∂P.μ, (U n : ℝ → W) t = P.incVW (v n t) :=
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := P.μ) P.incVW (v n)
  obtain ⟨s, u, hs, hconv, hu⟩ := exists_weakTendsto_subseq_of_energy_bound P.incWH hc0 (U := U)
    (fun n ↦ by
      rw [integral_congr_ae ((hUe n).mono fun t ht ↦ congrArg (‖·‖ ^ 2) ht)]
      exact hX n)
    (fun n ↦ by filter_upwards [hUe n, hH n] with t h1 h2; rwa [h1, ← ι_apply])
  refine ⟨u, fun h hh ↦ ?_, hu.1, hu.2, ae_mem_of_weakTendsto P.incWH hK hKc hconv fun k ↦ ?_⟩
  · -- the weak form
    have hc := (differentiable_of_mem_backwardTests hh).continuous
    have hA := P.memLp_adjointDual hh
    have hg (n : ℕ) : MemLp (fun t ↦
        (P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)) 2 P.μ :=
      MemLp.sub (E := StrongDual ℝ W) ((P.truncate n).memLp_gardingForm_flip hc)
        (P.memLp_gardingForm_flip hc)
    have hHh : MemLp h 2 P.μ := memLp_of_continuousOn_Icc hc.continuousOn
    have hκv (n : ℕ) : ‖1 / ((n : ℝ) + 1) * ⟪v n, hHh.toLp h⟫‖ ≤
        √(1 / ((n : ℝ) + 1) * (E / 2)) * ‖hHh.toLp h‖ := by
      have hκ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 : 1 / ((n : ℝ) + 1) * ‖v n‖ ≤ √(1 / ((n : ℝ) + 1) * (E / 2)) := by
        have := hN n
        rw [← norm_sq_eq_integral_norm_sq] at this
        exact Real.le_sqrt_of_sq_le (by nlinarith)
      rw [norm_mul, Real.norm_of_nonneg hκ.le]
      refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hκ.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hκ0 : Tendsto (fun n : ℕ ↦ √(1 / ((n : ℝ) + 1) * (E / 2)) * ‖hHh.toLp h‖) atTop
        (𝓝 0) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (E / 2)).sqrt).mul_const
        ‖hHh.toLp h‖
    have heq := inner_eq_of_weakTendsto_of_add_eq hconv
      ((tendsto_norm_l2Rep hg (P.tendsto_integral_truncate_sub hc)).comp hs.tendsto_atTop)
      ((squeeze_zero_norm hκv hκ0).comp hs.tendsto_atTop)
      fun k ↦ P.pairing_identity (hv (s k)) hh (hg (s k)) hHh
    rw [inner_l2Rep hA] at heq
    simpa only [adjointDual_apply] using heq
  · -- the constraint
    filter_upwards [hUe (s k), hmem _ _ (Lp.memLp (v (s k))) (hv (s k))] with t h1 h2
    rwa [h1, ← ι_apply]


/-- **Existence of weak solutions** (Theorem 4). For `u₀ ∈ H` and `F ∈ L²(0, T; W')` there is a
weak solution `u ∈ L²(0, T; W)` of `∂ₜ u + S u + B(t) u = F`, `u(0) = u₀`, with
`‖u(t)‖²_H ≤ E` for a.e. `t ∈ (0, T)` and `c ∫₀ᵀ ‖u‖²_W ≤ E`,
`E = energyBound u₀ F = (‖u₀‖²_H + c⁻¹ ∫₀ᵀ ‖F‖²_{W'}) e^{2B₀}`, `B₀ = ∫₀ᵀ a + C_σ T`. This is
`exists_weak_solution_ae_mem` with `K = H`. -/
theorem exists_weak_solution (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) :
    ∃ u : Lp W 2 P.μ, P.IsWeakSolution u₀ F u ∧
      (∀ᵐ t ∂P.μ, ‖P.incWH (u t)‖ ^ 2 ≤ P.energyBound u₀ F) ∧
      P.gardingConst * (∫ t in Ioo 0 P.T, ‖u t‖ ^ 2) ≤ P.energyBound u₀ F := by
  obtain ⟨u, hu, hH, hW, -⟩ := P.exists_weak_solution_ae_mem u₀ hF isClosed_univ convex_univ
    fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ mem_univ _
  exact ⟨u, hu, hH, hW⟩

end LinearEvolutionData

end PDEResLib
