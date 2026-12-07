import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.Truncation
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.BoundedLift
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex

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
  show ∀ᵐ t ∂volume.restrict (Ioo 0 T), _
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
  have hsn : Tendsto (fun n => eLpNorm (⇑(w n) - ⇑wlim) 2 (volume.restrict (Ioo 0 T))) atTop
      (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' w wlim).mp hlim
  have hmeas : TendstoInMeasure (volume.restrict (Ioo 0 T)) (fun n => ⇑(w n)) atTop ⇑wlim :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => Lp.aestronglyMeasurable (w n))
      (Lp.aestronglyMeasurable wlim) hsn
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i, L (w (ns i) t) ∈ K :=
    ae_all_iff.mpr fun i => hw (ns i)
  show ∀ᵐ t ∂volume.restrict (Ioo 0 T), _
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
  have hr : ∀ v : V, ‖v‖ ^ 2 - 0 * ‖(P.truncate n).ι v‖ ^ 2 ≤ (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) v v :=
    fun v => by
      rw [zero_mul, sub_zero]; exact (real_inner_self_eq_norm_sq v).ge
  obtain ⟨v, hv⟩ : ∃ v : Lp V 2 P.μ,
      (P.truncate n).IsViscousWeakSolution (1 / (n + 1)) (innerSL ℝ) u₀ F v := by
    obtain ⟨v, hv, -⟩ := (P.truncate n).exists_viscous_weak_solution hκ le_rfl _ hr u₀ hF
    exact ⟨v, hv⟩
  have hvm : MemLp v 2 (P.truncate n).μ := Lp.memLp v
  have hM : ∀ᵐ t ∂(P.truncate n).μ, ‖(P.truncate n).gardingForm t‖ ≤ n + ‖P.coerciveForm‖ :=
    Eventually.of_forall (P.norm_truncatedForm_le n)
  have hE := fun t ht => (P.truncate n).energy_le_of_isViscousWeakSolution hκ.le le_rfl hr hF
    hvm hM hv (t := t) ht
  have hrate : (P.truncate n).backwardRate (1 / (n + 1)) 0 = P.backwardRate 0 0 := by
    simp [backwardRate]
  simp only [truncate_gardingConst, truncate_incVW, hrate, truncate_T, truncate_gelfand] at hE
  have hT := P.T_pos
  have hint : ∀ {f : ℝ → ℝ}, (∀ t, 0 ≤ f t) → ∀ t ∈ Icc 0 P.T, 0 ≤ ∫ s in 0..t, f s :=
    fun hf t ht => intervalIntegral.integral_nonneg ht.1 fun s _ => hf s
  have hT' := hE P.T ⟨hT.le, le_rfl⟩
  rw [intervalIntegral_eq_setIntegral_Ioo hT.le, intervalIntegral_eq_setIntegral_Ioo hT.le]
    at hT'
  have hX0 : 0 ≤ ∫ s in Ioo 0 P.T, ‖P.incVW (v s)‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity
  have hN0 : 0 ≤ ∫ s in Ioo 0 P.T, ‖v s‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity
  have hc0 := P.gardingConst_pos
  try simp only [truncate_T, truncate_gelfand] at hT'
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · unfold energyBound
    linarith [sq_nonneg ‖P.gelfand.continuousRep 0 P.T v P.T‖,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (1 / (n + 1))) hN0]
  · unfold energyBound
    linarith [sq_nonneg ‖P.gelfand.continuousRep 0 P.T v P.T‖, mul_nonneg hc0.le hX0]
  · unfold energyBound
    have hW := (P.truncate n).memW_of_isViscousWeakSolution hF hvm hM hv
    filter_upwards [hW.continuousRep_ae_eq hT, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have h1 := hE t (Ioo_subset_Icc_self htI)
    have h2 := hint (fun s => by positivity : ∀ s, 0 ≤ ‖P.incVW (v s)‖ ^ 2) t
      (Ioo_subset_Icc_self htI)
    have h3 := hint (fun s => by positivity : ∀ s, 0 ≤ ‖v s‖ ^ 2) t (Ioo_subset_Icc_self htI)
    simp only [truncate_gelfand] at ht
    rw [ht] at h1
    simp only [gelfand_ι] at h1
    nlinarith

/-- The identity satisfied by the regularized truncated solutions, in `L²` pairings:
`⟪uₙ, 𝒬 h⟫ + ⟪uₙ, (bₙ − b)(·, h)⟫ + κₙ ⟪vₙ, h⟫_{L²(V)} = ⟪u₀, h(0)⟫ + ∫ ⟨F, h⟩`. -/
private theorem pairing_identity {κ : ℝ} {n : ℕ} {u₀ : H} {F : ℝ → StrongDual ℝ W}
    {v : Lp V 2 P.μ} (hv : (P.truncate n).IsViscousWeakSolution κ (innerSL ℝ) u₀ F v)
    {h : ℝ → V} (hh : h ∈ backwardTests V P.T) (hg : MemLp (fun t =>
      (P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)) 2 P.μ)
    (hH : MemLp h 2 P.μ) :
    ⟪P.incVW.compLpL 2 P.μ v, l2Rep P.μ (P.adjointDual h)⟫ +
      ⟪P.incVW.compLpL 2 P.μ v, l2Rep P.μ (fun t =>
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
  have i12 : Integrable (fun t => P.adjointDual h t (U t) +
      ((P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)) (U t)) P.μ := i1.add i2
  have i3 : Integrable (fun t => κ * ⟪(v : ℝ → V) t, (hH.toLp h : ℝ → V) t⟫) P.μ :=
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
  have hK' : ∀ n, ∀ᵐ t ∂P.μ, P.ι (v n t) ∈ K := fun n =>
    hmem n _ (Lp.memLp (v n)) (hv n)
  set E := P.energyBound u₀ F
  have hc0 := P.gardingConst_pos
  have hE0 : 0 ≤ E := (mul_nonneg hc0.le (setIntegral_nonneg measurableSet_Ioo fun _ _ =>
    by positivity)).trans (hX 0)
  set U : ℕ → Lp W 2 P.μ := fun n => P.incVW.compLpL 2 P.μ (v n)
  have hU : ∀ n, ‖U n‖ ^ 2 = ∫ t in Ioo 0 P.T, ‖P.incVW (v n t)‖ ^ 2 := fun n => by
    rw [norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := P.μ) P.incVW (v n)]
      with t ht
    rw [ht]
  have hUn : ∀ n, ‖U n‖ ≤ √(E / P.gardingConst) := fun n => by
    rw [← Real.sqrt_sq (norm_nonneg (U n))]
    exact Real.sqrt_le_sqrt (by rw [hU n, le_div_iff₀ hc0]; linarith [hX n])
  obtain ⟨s, u, hs, hconv⟩ := exists_weakTendsto_subseq_of_norm_le hUn
  have hs' : Tendsto s atTop atTop := hs.tendsto_atTop
  have hUv : ∀ k, ∀ᵐ t ∂P.μ, P.incWH ((U (s k) : ℝ → W) t) = P.ι (v (s k) t) := fun k => by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := P.μ) P.incVW (v (s k))]
      with t h2
    rw [show (U (s k) : ℝ → W) t = P.incVW (v (s k) t) from h2, ← ι_apply]
  refine ⟨u, fun h hh => ?_, ?_, ?_, ?_⟩
  · -- the weak form
    have hc := (differentiable_of_mem_backwardTests hh).continuous
    have hA := P.memLp_adjointDual hh
    set A := l2Rep P.μ (P.adjointDual h)
    have hg : ∀ n : ℕ, MemLp (fun t =>
        (P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t)) 2 P.μ := fun n =>
      MemLp.sub (E := StrongDual ℝ W) ((P.truncate n).memLp_gardingForm_flip hc)
        (P.memLp_gardingForm_flip hc)
    set D : ℕ → Lp W 2 P.μ := fun n => l2Rep P.μ (fun t =>
      (P.truncatedForm n t).flip (h t) - (P.gardingForm t).flip (h t))
    have hHh : MemLp h 2 P.μ := memLp_of_continuousOn_Icc hc.continuousOn
    set Hh := hHh.toLp h
    have hid : ∀ n : ℕ, ⟪U n, A⟫ + ⟪U n, D n⟫ + 1 / (n + 1) * ⟪v n, Hh⟫ =
        P.dataFunctional u₀ F h := fun n => P.pairing_identity (hv n) hh (hg n) hHh
    have hD : Tendsto (fun n => ‖D n‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ‖D n‖ ^ 2) atTop (𝓝 0) :=
        (P.tendsto_integral_truncate_sub hc).congr fun n => (norm_l2Rep_sq (hg n)).symm
      have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1)
      simp only [Function.comp_def, Real.sqrt_zero] at h2
      exact h2.congr fun n => Real.sqrt_sq (norm_nonneg _)
    have hκv : ∀ n : ℕ, |1 / ((n : ℝ) + 1) * ⟪v n, Hh⟫| ≤
        √(1 / ((n : ℝ) + 1) * (E / 2)) * ‖Hh‖ := fun n => by
      have hκ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 : (1 / ((n : ℝ) + 1) * ‖v n‖) ^ 2 ≤ 1 / ((n : ℝ) + 1) * (E / 2) := by
        have := hN n
        rw [← norm_sq_eq_integral_norm_sq] at this
        nlinarith
      have h2 : 1 / ((n : ℝ) + 1) * ‖v n‖ ≤ √(1 / ((n : ℝ) + 1) * (E / 2)) :=
        Real.le_sqrt_of_sq_le h1
      rw [abs_mul, abs_of_pos hκ]
      calc 1 / ((n : ℝ) + 1) * |⟪v n, Hh⟫| ≤ 1 / ((n : ℝ) + 1) * (‖v n‖ * ‖Hh‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hκ.le
        _ = (1 / ((n : ℝ) + 1) * ‖v n‖) * ‖Hh‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have hκ0 : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1) * (E / 2)) * ‖Hh‖) atTop (𝓝 0) := by
      have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (E / 2))
      have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).mul_const ‖Hh‖
      simpa using h2
    have T1 : Tendsto (fun k => ⟪U (s k), A⟫) atTop (𝓝 ⟪u, A⟫) := hconv.tendsto_inner A
    have T2 : Tendsto (fun k => ⟪U (s k), D (s k)⟫) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_)
        (by simpa using (hD.comp hs').const_mul √(E / P.gardingConst))
      · rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hUn (s k)) (norm_nonneg _))
    have T3 : Tendsto (fun k => 1 / ((s k : ℕ) + 1 : ℝ) * ⟪v (s k), Hh⟫) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hκv (s k)) (hκ0.comp hs')
    have hlim := (T1.add T2).add T3
    rw [add_zero, add_zero] at hlim
    have heq : ⟪u, A⟫ = P.dataFunctional u₀ F h :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k => (hid (s k)).symm)
    rw [← heq, inner_l2Rep hA]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [adjointDual_apply]
  · -- the a.e. bound in `H`
    have hb := ae_mem_of_weakTendsto P.incWH (K := Metric.closedBall 0 √E)
      Metric.isClosed_closedBall (convex_closedBall 0 √E) hconv fun k => by
        filter_upwards [hUv k, hH (s k)] with t h1 h2
        rw [Metric.mem_closedBall, dist_zero_right, h1]
        exact Real.le_sqrt_of_sq_le h2
    filter_upwards [hb] with t h1
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    calc ‖P.incWH (u t)‖ ^ 2 ≤ √E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = E := Real.sq_sqrt hE0
  · -- the `L²(W)` bound
    have h1 := hconv.norm_le_of_frequently (Frequently.of_forall fun k => hUn (s k))
    rw [← norm_sq_eq_integral_norm_sq]
    have h2 : ‖u‖ ^ 2 ≤ E / P.gardingConst := by
      calc ‖u‖ ^ 2 ≤ √(E / P.gardingConst) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = E / P.gardingConst := Real.sq_sqrt (div_nonneg hE0 hc0.le)
    rw [le_div_iff₀ hc0] at h2
    linarith
  · -- the constraint
    exact ae_mem_of_weakTendsto P.incWH hK hKc hconv fun k => by
      filter_upwards [hUv k, hK' (s k)] with t h1 h2
      rw [h1]
      exact h2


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
    fun _ _ _ _ => Eventually.of_forall fun _ => mem_univ _
  exact ⟨u, hu, hH, hW⟩

end LinearEvolutionData

end PDEResLib
