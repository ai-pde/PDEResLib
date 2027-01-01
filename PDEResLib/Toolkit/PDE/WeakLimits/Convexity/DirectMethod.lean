import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Sobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.IntegrationByParts
import PDEResLib.Toolkit.PDE.WeakLimits.Convexity.LowerSemicontinuity

/-!
# The direct method in the calculus of variations

A functional which is weakly lower semicontinuous and coercive has a minimiser on every nonempty
weakly closed set. We apply this to `∫_Ω G(Du)` with `G` convex and `G(A) ≥ c |A|ᵖ - C`, on the
functions `u ∈ W^{1,p}(Ω; F)` with prescribed boundary values.

## Main results

* `PDEResLib.eLpNorm_le_of_mul_rpow_le_add`: the `Lᵖ` bound from coercivity of the integrand.
* `PDEResLib.exists_forall_le_of_weakLsc`: the abstract **direct method**.
* `PDEResLib.WkpSpace.lintegral_convex_fderiv_le_liminf`: `∫_Ω G(Du)` is weakly lower
  semicontinuous on `W^{1,p}`.
* `PDEResLib.WkpSpace.exists_minimizer`: **existence of minimisers** with prescribed boundary
  values.
-/

open MeasureTheory TopologicalSpace Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

open WeakConv

/-- **Coercivity**: if `c |f|ᵖ ≤ g + C` almost everywhere with `c > 0` and `0 < p < ∞`, then
`‖f‖_p ≤ (c⁻¹ (∫ g⁺ + C⁺ ν(α)))^{1/p}`. -/
theorem eLpNorm_le_of_mul_rpow_le_add {α V : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup V] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {f : α → V}
    (hf : AEStronglyMeasurable f ν) {g : α → ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᵐ x ∂ν, c * ‖f x‖ ^ p.toReal ≤ g x + C) :
    eLpNorm f p ν ≤ ((ENNReal.ofReal c)⁻¹ * (∫⁻ x, ENNReal.ofReal (g x) ∂ν +
      ENNReal.ofReal C * ν univ)) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' hf]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp [hc]) (by simp), mul_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const,
    ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hc.le]
  exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_add_le

/-- The **direct method**: let `J ≥ 0` be sequentially weakly lower semicontinuous on `K`, let `K`
be nonempty and sequentially weakly closed, and suppose that bounded sequences have weakly
convergent subsequences. If the sets `{J ≤ M} ∩ K` are bounded for finite `M`, then `J` has a
minimiser on `K`. -/
theorem exists_forall_le_of_weakLsc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ (x : ℕ → X) (M : ℝ), (∀ n, ‖x n‖ ≤ M) →
      ∃ (φ : ℕ → ℕ) (a : X), StrictMono φ ∧ WeakTendsto (fun n ↦ x (φ n)) a)
    {K : Set X} (hne : K.Nonempty)
    (hK : ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ K) → WeakTendsto x a → a ∈ K)
    {J : X → ℝ≥0∞} (hJ : ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ K) → WeakTendsto x a →
      J a ≤ liminf (fun n ↦ J (x n)) atTop)
    (hc : ∀ M : ℝ≥0∞, M ≠ ⊤ → ∃ R : ℝ, ∀ x ∈ K, J x ≤ M → ‖x‖ ≤ R) :
    ∃ a ∈ K, ∀ x ∈ K, J a ≤ J x := by
  rcases eq_or_ne (⨅ x ∈ K, J x) ⊤ with ht | ht
  · obtain ⟨a, ha⟩ := hne
    refine ⟨a, ha, fun x hx ↦ ?_⟩
    rw [show J x = ⊤ from top_le_iff.1 (ht ▸ iInf₂_le x hx)]
    exact le_top
  set m := ⨅ x ∈ K, J x with hm
  have hex (n : ℕ) : ∃ x ∈ K, J x < m + ((n : ℝ≥0∞) + 1)⁻¹ := by
    have : m < m + ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.lt_add_right ht (ENNReal.inv_ne_zero.2 (by finiteness))
    simpa only [hm, iInf_lt_iff, exists_prop] using this
  choose x hxK hx using hex
  have hb (n : ℕ) : J (x n) ≤ m + 1 :=
    (hx n).le.trans (by gcongr; exact ENNReal.inv_le_one.2 le_add_self)
  obtain ⟨R, hR⟩ := hc (m + 1) (by finiteness)
  obtain ⟨φ, a, hφ, ha⟩ := hX x R fun n ↦ hR _ (hxK n) (hb n)
  refine ⟨a, hK _ a (fun n ↦ hxK _) ha, fun y hy ↦ ?_⟩
  refine ((hJ _ a (fun n ↦ hxK _) ha).trans ?_).trans (show m ≤ J y from iInf₂_le y hy)
  have hlim : Tendsto (fun n : ℕ ↦ m + ((φ n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 m) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa using this
    simpa using (h1.comp hφ.tendsto_atTop).const_add m
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (.of_forall fun n ↦ (hx (φ n)).le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]

omit [μ.IsAddHaarMeasure] in
/-- For convex lower semicontinuous `G`, the functional `∫_Ω G⁺(Du)` is weakly lower
semicontinuous on `W^{1,p}(Ω; F)`, `1 ≤ p ≤ ∞`. -/
theorem WkpSpace.lintegral_convex_fderiv_le_liminf [SigmaFinite μ] {G : (E →L[ℝ] F) → ℝ}
    (hG : ConvexOn ℝ univ G) (hc : LowerSemicontinuous G) {u : ℕ → WkpSpace μ Ω p 1 F}
    {u₀ : WkpSpace μ Ω p 1 F} (h : WeakTendsto u u₀) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (weakFDeriv μ Ω u₀ x)) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x in Ω, ENNReal.ofReal (G (weakFDeriv μ Ω (u n) x)) ∂μ) atTop := by
  have h1 := tendstoSetIntegral_of_weakTendsto_Lp (h.map (WkpSpace.fderivLpCLM μ Ω p F le_rfl))
  have h2 := h1.lintegral_convex_le_liminf (Lp.aestronglyMeasurable _) hG hc
  have e (v : WkpSpace μ Ω p 1 F) :
      ∫⁻ x in Ω, ENNReal.ofReal (G (WkpSpace.fderivLpCLM μ Ω p F le_rfl v x)) ∂μ =
        ∫⁻ x in Ω, ENNReal.ofReal (G (weakFDeriv μ Ω v x)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [WkpSpace.coeFn_fderivLpCLM le_rfl v] with x hx
    rw [hx]
  simpa only [e] using h2

omit [FiniteDimensional ℝ F] in
/-- The norm of `W₀^{1,p}` of a bounded open set is controlled by the gradient. -/
private theorem exists_norm_le_of_mem_WkpZero [Nontrivial E]
    (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ WkpZero μ Ω p 1 F,
      ‖w‖ ≤ C * ‖WkpSpace.fderivLpCLM μ Ω p F le_rfl w‖ := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_le_of_isBounded (μ := μ) (F := F) hΩ
  refine ⟨C + √(Module.finrank ℝ E : ℝ), by positivity, fun w hw ↦ ?_⟩
  have h1 := h p w Fact.out (mem_WkpZero_iff.1 hw)
  have e1 : eLpNorm (weakIteratedFDeriv μ Ω 1 w) p (μ.restrict Ω) =
      eLpNorm (weakFDeriv μ Ω w) p (μ.restrict Ω) :=
    eLpNorm_congr_norm_ae (w.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
      ((Lp.aestronglyMeasurable _).congr (WkpSpace.coeFn_fderivLpCLM le_rfl w))
      (.of_forall fun x ↦ (LinearIsometryEquiv.norm_map _ _).symm)
  have e2 : (eLpNorm (weakFDeriv μ Ω w) p (μ.restrict Ω)).toReal =
      ‖WkpSpace.fderivLpCLM μ Ω p F le_rfl w‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (WkpSpace.coeFn_fderivLpCLM le_rfl w)]
  have hfin : eLpNorm (weakFDeriv μ Ω w) p (μ.restrict Ω) ≠ ⊤ := by
    rw [← eLpNorm_congr_ae (WkpSpace.coeFn_fderivLpCLM le_rfl w)]
    exact Lp.eLpNorm_ne_top _
  have e0 : eLpNorm (weakIteratedFDeriv μ Ω 0 w) p (μ.restrict Ω) =
      eLpNorm w p (μ.restrict Ω) :=
    eLpNorm_congr_norm_ae (w.memWkp.memLp_weakIteratedFDeriv (Nat.zero_le _)).aestronglyMeasurable
      (Lp.aestronglyMeasurable _) (.of_forall fun x ↦ by
        rw [weakIteratedFDeriv_zero_apply]; simp)
  refine (WkpSpace.norm_le_sum_eLpNorm w).trans ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Real.sqrt_one, one_mul]
  rw [e0, e1, e2, add_mul]
  gcongr
  rw [e1] at h1
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, e2] at this

/-- **Existence of minimisers**: let `Ω` be bounded, `1 < p < ∞`, and let `G` be convex, lower
semicontinuous, nonnegative, with `c |A|ᵖ ≤ G(A) + C` for some `c > 0`. Then for every
`g ∈ W^{1,p}(Ω; F)` the functional `u ↦ ∫_Ω G(Du)` has a minimiser among the functions with
`u - g ∈ W₀^{1,p}(Ω; F)`. -/
theorem WkpSpace.exists_minimizer [Nontrivial E] (hΩ : Bornology.IsBounded (Ω : Set E))
    (hp : 1 < p) (hp' : p ≠ ⊤) {G : (E →L[ℝ] F) → ℝ} (hG : ConvexOn ℝ univ G)
    (hc : LowerSemicontinuous G) {c C : ℝ} (hc0 : 0 < c)
    (hgr : ∀ A, c * ‖A‖ ^ p.toReal ≤ G A + C) (g : WkpSpace μ Ω p 1 F) :
    ∃ u : WkpSpace μ Ω p 1 F, u - g ∈ WkpZero μ Ω p 1 F ∧
      ∀ v : WkpSpace μ Ω p 1 F, v - g ∈ WkpZero μ Ω p 1 F →
        ∫⁻ x in Ω, ENNReal.ofReal (G (weakFDeriv μ Ω u x)) ∂μ ≤
          ∫⁻ x in Ω, ENNReal.ofReal (G (weakFDeriv μ Ω v x)) ∂μ := by
  have hμΩ : μ Ω ≠ ⊤ := hΩ.measure_lt_top.ne
  set D := WkpSpace.fderivLpCLM μ Ω p F (k := 1) le_rfl
  refine exists_forall_le_of_weakLsc (K := {u | u - g ∈ WkpZero μ Ω p 1 F})
    (fun x M hM ↦ exists_subseq_weakTendsto hp hp' x hM)
    ⟨g, by simp⟩ (fun x a hx ha ↦ ?_)
    (fun x a _ ha ↦ WkpSpace.lintegral_convex_fderiv_le_liminf hG hc ha) fun M hM ↦ ?_
  · refine mem_of_weakTendsto_of_isClosed_of_convex (K := {u | u - g ∈ WkpZero μ Ω p 1 F})
      (isClosed_WkpZero.preimage (continuous_id.sub continuous_const)) ?_ hx ha
    intro u hu v hv a b _ _ hab
    have : a • u + b • v - g = a • (u - g) + b • (v - g) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [mem_ofPred_eq, this]
    exact add_mem (Submodule.smul_mem _ a hu) (Submodule.smul_mem _ b hv)
  · obtain ⟨C₁, hC₁, h1⟩ := exists_norm_le_of_mem_WkpZero (μ := μ) (F := F) (p := p) hΩ
    have hB : ((ENNReal.ofReal c)⁻¹ * (M + ENNReal.ofReal C * μ Ω)) ^ (1 / p.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (by simpa using hc0)
        (ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμΩ⟩))
    refine ⟨C₁ * ((((ENNReal.ofReal c)⁻¹ * (M + ENNReal.ofReal C * μ Ω)) ^ (1 / p.toReal)).toReal +
      ‖D g‖) + ‖g‖, fun u hu hJ ↦ ?_⟩
    have h2 := eLpNorm_le_of_mul_rpow_le_add (zero_lt_one.trans hp).ne' hp'
      (Lp.aestronglyMeasurable (D u)) (g := fun x ↦ G (weakFDeriv μ Ω u x)) (C := C) hc0 (by
        filter_upwards [WkpSpace.coeFn_fderivLpCLM le_rfl u] with x hx
        rw [show D u x = _ from hx]
        exact hgr _)
    rw [Measure.restrict_apply_univ] at h2
    have h3 := ENNReal.toReal_mono hB (h2.trans (by gcongr))
    rw [← Lp.norm_def] at h3
    calc ‖u‖ ≤ ‖u - g‖ + ‖g‖ := norm_le_norm_sub_add u g
      _ ≤ C₁ * ‖D (u - g)‖ + ‖g‖ := by gcongr; exact h1 _ hu
      _ ≤ _ := by
          rw [map_sub]
          gcongr
          exact (norm_sub_le _ _).trans (by gcongr)

end PDEResLib
