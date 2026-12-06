import PDEResearchLib.KineticTheory.Implosion.Calculus.MomentsBridge

/-!
# Regular families: bounds locally uniform in time, and moments differentiable in time

For a regular family `g` (`IsRegularFamily η g`) the weighted `L²` bounds of
`∂_τ^j ∂^α_X ∂^β_V g` (`j ≤ 1`) hold with a supremum over `τ ∈ [−T, T]` inside the integral.
The weighted Sobolev embedding of `PhaseEmbedding.lean` is linear in the cube integrals, so it
gives pointwise bounds uniform in `τ`:

* `IsRegularFamily.locUnif_time` — `sup_{τ ∈ [−T,T], |X − X₀| < r, V} ⟨V⟩ᵐ
  |∂_τ^j ∂^α_X ∂^β_V g(τ, X, V)| < ∞` (the `τ`-uniform version of `IsPhaseRegular.locUnif`);
* `hasDerivAt_moment_time` — `τ ↦ ∫ g(τ, X, V) G(τ, X, V) dV` is differentiable for smooth `G`
  of polynomial growth in `V`, with the derivative computed under the integral sign.

The helpers `iteratedFDeriv_bound_unif` (the uniform version of
`PhaseEmbedding.iteratedFDeriv_bound`) and `iteratedFDeriv_ed_eq_pdXV` are in
`Calculus/MomentsBridge.lean`.
-/

open MeasureTheory Set Finset Function
open PDEResLib (bracket bracket_pos)
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Implosion


/-! ### Time slices of a regular family -/

/-- The time slice `∂_τ^j g(τ)` of a family, as a phase-space function. -/
def tsliceRT (g : ℝ → PhaseFn) (j : ℕ) (τ : ℝ) : PhaseFn :=
  fun X V => iteratedDeriv j (fun σ => g σ X V) τ

/-- Time slices (`j ≤ 1`) of a jointly smooth family are smooth. -/
theorem sm_tsliceRT {g : ℝ → PhaseFn} (hg : PhaseCalc.SmT g) {j : ℕ} (hj : j ≤ 1) (τ : ℝ) :
    PhaseCalc.Sm (tsliceRT g j τ) := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have e : tsliceRT g 0 τ = g τ := by funext X V; simp [tsliceRT]
    rw [e]; exact hg.slice τ
  · have e : tsliceRT g 1 τ = PhaseCalc.dt g τ := by
      funext X V; simp [tsliceRT, PhaseCalc.dt]
    rw [e]; exact (hg.dts τ).slice τ

/-- `∂^α_X ∂^β_V` of a time slice is the time slice of `∂^α_X ∂^β_V`. -/
theorem pdXV_tsliceRT {g : ℝ → PhaseFn} (hg : PhaseCalc.SmT g) {j : ℕ} (hj : j ≤ 1) (τ : ℝ)
    (α β : MI) (X V : Vel 3) :
    pdXV α β (tsliceRT g j τ) X V = iteratedDeriv j (fun σ => pdXV α β (g σ) X V) τ := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have e : tsliceRT g 0 τ = g τ := by funext X V; simp [tsliceRT]
    rw [e]; simp
  · have e : tsliceRT g 1 τ = PhaseCalc.dt g τ := by
      funext X V; simp [tsliceRT, PhaseCalc.dt]
    rw [e, PhaseCalc.pdXV_dt hg τ α β]
    simp [PhaseCalc.dt]

/-- **`τ`-uniform version of `IsPhaseRegular.locUnif`** for regular families: the weighted
derivatives `⟨V⟩ᵐ ∂_τ^j ∂^α_X ∂^β_V g` (`j ≤ 1`) are bounded uniformly for `τ ∈ [−T, T]`,
`|X − X₀| < r`, `V ∈ ℝ³`. -/
theorem IsRegularFamily.locUnif_time {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g)
    (T : ℝ) (X₀ : Vel 3) (r : ℝ) (m : ℕ) (α β : MI) (j : ℕ) (hj : j ≤ 1) :
    ∃ C, ∀ τ ∈ Set.Icc (-T) T, ∀ X ∈ Metric.ball X₀ r, ∀ V,
      bracket V ^ m * |iteratedDeriv j (fun σ => pdXV α β (g σ) X V) τ| ≤ C := by
  have hS : PhaseCalc.SmT g := hg.1
  set G : ℝ → Vel 3 × Vel 3 → ℝ := fun τ p => tsliceRT g j τ p.1 p.2 with hG_def
  have hGs : ∀ τ ∈ Set.Icc (-T) T, ContDiff ℝ ∞ (G τ) := fun τ _ => sm_tsliceRT hS hj τ
  have hall : ∀ (k : ℕ) (s : Fin k → PhaseEmbedding.Idx) (m : ℕ), ∃ p : ℝ, ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ τ ∈ Set.Icc (-T) T, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ p * bracket V ^ m *
        iteratedFDeriv ℝ k (G τ) (X, V) (fun i => PhaseEmbedding.ed (s i)) ^ 2) ≤ B := by
    intro k s m
    letI : BEq PhaseEmbedding.Idx := instBEqOfDecidableEq
    set a : MI := fun i => (List.ofFn s).count (.inl i)
    set b : MI := fun i => (List.ofFn s).count (.inr i)
    refine ⟨η + 2 * a.abs, _, hg.2 T a b m j, fun τ hτ => ?_⟩
    refine lintegral_mono fun X => lintegral_mono fun V => ?_
    have e : iteratedFDeriv ℝ k (G τ) (X, V) (fun i => PhaseEmbedding.ed (s i)) =
        iteratedDeriv j (fun σ => pdXV a b (g σ) X V) τ := by
      rw [iteratedFDeriv_ed_eq_pdXV (sm_tsliceRT hS hj τ)]
      exact pdXV_tsliceRT hS hj τ a b X V
    rw [e]
    exact le_iSup₂ (f := fun σ (_ : σ ∈ Set.Icc (-T) T) => ENNReal.ofReal
      (bracket X ^ (η + 2 * a.abs) * bracket V ^ m *
        iteratedDeriv j (fun τ => pdXV a b (g τ) X V) σ ^ 2)) τ hτ
  set l : List PhaseEmbedding.Idx :=
    List.replicate (α 0) (.inl 0) ++ List.replicate (α 1) (.inl 1) ++
      List.replicate (α 2) (.inl 2) ++ List.replicate (β 0) (.inr 0) ++
      List.replicate (β 1) (.inr 1) ++ List.replicate (β 2) (.inr 2) with hl
  obtain ⟨C, hC⟩ := iteratedFDeriv_bound_unif hGs hall (fun i => l.get i) X₀ r m
  refine ⟨C, fun τ hτ X hX V => ?_⟩
  have h := hC τ hτ X hX V
  letI : BEq PhaseEmbedding.Idx := instBEqOfDecidableEq
  have hcnt : (fun i => l.count (.inl i)) = α ∧ (fun i => l.count (.inr i)) = β := by
    constructor <;> funext i <;> fin_cases i <;> simp [hl, List.count_replicate]
  rw [iteratedFDeriv_ed_eq_pdXV (sm_tsliceRT hS hj τ), List.ofFn_get, hcnt.1, hcnt.2,
    pdXV_tsliceRT hS hj τ α β X V] at h
  exact h

/-- `|a| |b| ≤ C K ⟨V⟩⁻⁴` from `⟨V⟩^{N+4}|a| ≤ C`, `|b| ≤ K⟨V⟩^N`. -/
theorem abs_mul_le_bracket4_RT {a b C K J : ℝ} {N : ℕ} (hJ : 0 < J) (ha : J ^ (N + 4) * |a| ≤ C)
    (hb : |b| ≤ K * J ^ N) : |a| * |b| ≤ C * K * (J ^ 4)⁻¹ := by
  have hJN : 0 < J ^ (N + 4) := pow_pos hJ _
  have ha' : |a| ≤ C * (J ^ (N + 4))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hJN, mul_comm]; exact ha
  have hC : 0 ≤ C := le_trans (by positivity) ha
  calc |a| * |b| ≤ C * (J ^ (N + 4))⁻¹ * (K * J ^ N) :=
        mul_le_mul ha' hb (abs_nonneg _) (by positivity)
    _ = C * K * (J ^ 4)⁻¹ := by
        rw [pow_add]; field_simp

/-- **Differentiation in time of a velocity moment** of a regular family at fixed `X`: for `G`
jointly smooth with `|G|, |∂_τ G| ≤ K⟨V⟩^N` near `s`, `τ ↦ ∫ g(τ, X, V) G(τ, X, V) dV` has
derivative `∫ ∂_τ(g G)(s, X, V) dV` at `s` (dominated by `τ`-uniform decay,
`IsRegularFamily.locUnif_time`). -/
theorem hasDerivAt_moment_time {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g)
    {G : ℝ → PhaseFn} (hG : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => G p.1 p.2.1 p.2.2))
    {s : ℝ} {X : Vel 3} {K : ℝ} {N : ℕ}
    (hGb : ∀ τ ∈ Metric.ball s 1, ∀ V, |G τ X V| ≤ K * bracket V ^ N ∧
      |deriv (fun σ => G σ X V) τ| ≤ K * bracket V ^ N) :
    HasDerivAt (fun τ => ∫ V, g τ X V * G τ X V)
      (∫ V, (deriv (fun σ => g σ X V) s * G s X V + g s X V * deriv (fun σ => G σ X V) s))
      s := by
  have hS : PhaseCalc.SmT g := hg.1
  have hGS : PhaseCalc.SmT G := hG
  obtain ⟨C0, hC0⟩ := hg.locUnif_time (|s| + 1) X 1 (N + 4) 0 0 0 (Nat.zero_le 1)
  obtain ⟨C1, hC1⟩ := hg.locUnif_time (|s| + 1) X 1 (N + 4) 0 0 1 le_rfl
  have hp0 : ∀ (f : PhaseFn) Y W, pdXV 0 0 f Y W = f Y W := fun f Y W => by simp [pdXV]
  have hX : X ∈ Metric.ball X 1 := Metric.mem_ball_self one_pos
  have hIcc : ∀ τ ∈ Metric.ball s 1, τ ∈ Set.Icc (-(|s| + 1)) (|s| + 1) := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have h := abs_sub_lt_iff.1 hτ
    constructor <;> linarith [le_abs_self s, neg_abs_le s]
  have b0 : ∀ τ ∈ Metric.ball s 1, ∀ V, bracket V ^ (N + 4) * |g τ X V| ≤ C0 := by
    intro τ hτ V
    have := hC0 τ (hIcc τ hτ) X hX V
    simpa [hp0] using this
  have b1 : ∀ τ ∈ Metric.ball s 1, ∀ V,
      bracket V ^ (N + 4) * |deriv (fun σ => g σ X V) τ| ≤ C1 := by
    intro τ hτ V
    have := hC1 τ (hIcc τ hτ) X hX V
    simpa [hp0] using this
  have hdg : ∀ τ V, HasDerivAt (fun σ => g σ X V) (deriv (fun σ => g σ X V) τ) τ :=
    fun τ V => (PhaseCalc.hasDerivAt_T hS τ X V).differentiableAt.hasDerivAt
  have hdG : ∀ τ V, HasDerivAt (fun σ => G σ X V) (deriv (fun σ => G σ X V) τ) τ :=
    fun τ V => (PhaseCalc.hasDerivAt_T hGS τ X V).differentiableAt.hasDerivAt
  have cg : ∀ τ, Continuous fun V => g τ X V := fun τ =>
    (hS.slice τ).continuous.comp (continuous_const.prodMk continuous_id)
  have cG : ∀ τ, Continuous fun V => G τ X V := fun τ =>
    (hGS.slice τ).continuous.comp (continuous_const.prodMk continuous_id)
  have cdg : Continuous fun V => deriv (fun σ => g σ X V) s :=
    ((hS.dts s).slice s).continuous.comp (continuous_const.prodMk continuous_id)
  have cdG : Continuous fun V => deriv (fun σ => G σ X V) s :=
    ((hGS.dts s).slice s).continuous.comp (continuous_const.prodMk continuous_id)
  set bound : Vel 3 → ℝ := fun V => (C1 * K + C0 * K) * (bracket V ^ 4)⁻¹
  have hs1 : s ∈ Metric.ball s 1 := Metric.mem_ball_self one_pos
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
    (F := fun τ V => g τ X V * G τ X V) (F' := fun τ V => deriv (fun σ => g σ X V) τ *
      G τ X V + g τ X V * deriv (fun σ => G σ X V) τ) (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun τ => ((cg τ).mul (cG τ)).aestronglyMeasurable)
    ?_ ((cdg.mul (cG s)).add ((cg s).mul cdG)).aestronglyMeasurable ?_
    (MomentsBridge.integrable_inv_bracket_pow_four.const_mul _) ?_).2
  · refine Integrable.mono' (MomentsBridge.integrable_inv_bracket_pow_four.const_mul (C0 * K))
      ((cg s).mul (cG s)).aestronglyMeasurable (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact abs_mul_le_bracket4_RT (bracket_pos V) (b0 s hs1 V) (hGb s hs1 V).1
  · refine Filter.Eventually.of_forall fun V τ hτ => ?_
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 := abs_mul_le_bracket4_RT (bracket_pos V) (b1 τ hτ V) (hGb τ hτ V).1
    have e2 := abs_mul_le_bracket4_RT (bracket_pos V) (b0 τ hτ V) (hGb τ hτ V).2
    simp only [bound]
    linarith
  · exact Filter.Eventually.of_forall fun V τ _ => (hdg τ V).mul (hdG τ V)

end KineticTheory.Implosion
