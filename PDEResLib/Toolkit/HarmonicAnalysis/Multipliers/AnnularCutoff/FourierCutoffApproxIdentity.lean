import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.SymbolZeroKernelBounds
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.FourierL1KernelBound
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# The annular cutoffs as an approximate identity in `L^p`, `1 < p < ∞`

For a Schwartz function `g` on a `d`-dimensional real inner product space `V` (`d ≥ 1`) and the
annular cutoffs `Ψ_ε = η(|ω|/ε) η(1/(ε|ω|))` of `AnnularCutoff` we prove

  `‖𝓕⁻(Ψ_ε 𝓕 g) − g‖_{L^p} → 0`  as `ε → 0⁺`,  `1 < p < ∞`

(`tendsto_eLpNorm_fourierInv_cutoff_sub`). The restriction `p > 1` is necessary: `𝓕⁻(Ψ_ε 𝓕 g)`
has integral `Ψ_ε(0) ĝ(0) = 0`, so its `L¹` distance to `g` is at least `|∫ g|`; likewise `d ≥ 1`
is necessary (for `d = 0`, `Ψ_ε ≡ 0`).

**Proof.** Put `u_ε = Ψ_ε ĝ`, so that `𝓕⁻(Ψ_ε ĝ) − g = 𝓕⁻(u_ε − ĝ)`.
* `u_ε` is smooth with compact support and a symbol of order `0` with constants independent of `ε`
  (`SymbolClassZero`), so `‖x‖^d ‖𝓕⁻ u_ε(x)‖ ≤ C` uniformly
  (`SymbolZeroKernel.exists_norm_fourierInv_le`); `‖x‖^d ‖g(x)‖` is bounded as `g` is Schwartz.
* `‖𝓕⁻(u_ε − ĝ)‖_∞ ≤ ‖u_ε − ĝ‖₁ → 0` by dominated convergence, as `Ψ_ε → 1` off the origin.
The pointwise convergence to `0` with the uniform domination `min(C, C‖x‖^{−d}) ∈ L^p` (`p > 1`)
gives the `L^p` convergence by dominated convergence (`tendsto_eLpNorm_zero_of_decay`).
-/

open MeasureTheory Real Set Filter Topology SymbolClassZero AnnularCutoff SymbolZeroKernel Metric
  SchwartzMap
open scoped FourierTransform ContDiff ENNReal SchwartzMap

noncomputable section

namespace FourierCutoffApproxIdentity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### `L^p` convergence from uniform decay and pointwise convergence -/

/-- **Dominated convergence in `L^p`, `1 < p < ∞`**: if `‖F_i x‖ ≤ M` and `‖x‖^d ‖F_i x‖ ≤ M`
eventually (uniformly in `x`) and `F_i x → 0` pointwise, then `‖F_i‖_{L^p} → 0` (`d = dim V ≥ 1`).
-/
theorem tendsto_eLpNorm_zero_of_decay [Nontrivial V] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → V → ℂ} {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) volume) {M : ℝ}
    (hbound : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ M ∧ ‖x‖ ^ Module.finrank ℝ V * ‖F i x‖ ≤ M)
    (hlim : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (F i) p volume) l (𝓝 0) := by
  have hd1 : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  set q : ℝ := p.toReal with hq
  have hq1 : 1 < q := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').mpr hp
    simpa using this
  have hq0 : 0 < q := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  -- the real dominating function
  set M' : ℝ := 2 ^ (Module.finrank ℝ V - 1) * (|M| + |M|) with hM'
  have hM'nn : 0 ≤ M' := by positivity
  have hdom : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ M' / (1 + ‖x‖) ^ Module.finrank ℝ V := by
    filter_upwards [hbound] with i hi x
    rw [le_div_iff₀ (by positivity)]
    calc ‖F i x‖ * (1 + ‖x‖) ^ Module.finrank ℝ V
        ≤ ‖F i x‖ * (2 ^ (Module.finrank ℝ V - 1) *
            (1 ^ Module.finrank ℝ V + ‖x‖ ^ Module.finrank ℝ V)) := by
          gcongr
          exact add_pow_le zero_le_one (norm_nonneg x) _
      _ = 2 ^ (Module.finrank ℝ V - 1) * (‖F i x‖ + ‖x‖ ^ Module.finrank ℝ V * ‖F i x‖) := by
          ring
      _ ≤ M' := by
          rw [hM']
          gcongr
          exacts [(hi x).1.trans (le_abs_self M), (hi x).2.trans (le_abs_self M)]
  have hg : MemLp (fun x : V ↦ M' / (1 + ‖x‖) ^ Module.finrank ℝ V) p := by
    have hr : (Module.finrank ℝ V : ℝ) < Module.finrank ℝ V * q :=
      lt_mul_of_one_lt_right (by exact_mod_cast hd1) hq1
    refine (integrable_norm_rpow_iff (by fun_prop : Measurable _).aestronglyMeasurable hp0 hp').1
      (((integrable_one_add_norm (μ := volume) hr).const_mul (M' ^ q)).congr
        (.of_forall fun x ↦ ?_))
    dsimp only
    rw [Real.norm_of_nonneg (by positivity), Real.div_rpow hM'nn (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_neg (by positivity),
      div_eq_mul_inv]
  classical
  have h := PDEResLib.tendsto_eLpNorm_zero_of_dominated (l := l) (ν := volume) hp'
    (f := fun i ↦ if AEStronglyMeasurable (F i) volume ∧ ∀ x, ‖F i x‖ ≤ M' / (1 + ‖x‖) ^
      Module.finrank ℝ V then F i else 0) (fun i ↦ ?_) hg (fun i ↦ ?_) (.of_forall fun x ↦ ?_)
  · exact h.congr' ((hmeas.and hdom).mono fun i hi ↦ by simp only [ite_eq_left hi])
  · split_ifs with hi
    exacts [hi.1, aestronglyMeasurable_zero]
  · split_ifs with hi
    exacts [.of_forall hi.2, .of_forall fun x ↦ by simpa using by positivity]
  · exact (hlim x).congr' ((hmeas.and hdom).mono fun i hi ↦ by simp only [ite_eq_left hi])

/-! ### Continuity of `𝓕⁻` of an integrable function -/

/-! ### Leibniz majorants for products with Schwartz functions -/

/-- If `‖D^i ψ‖ ≤ C i` everywhere (`i ≤ N`) and `G` is Schwartz, then `D^N(ψ G)` is integrable with
`∫ ‖D^N(ψ G)‖ ≤ Σ_i C(N,i) C_i ∫ ‖D^{N−i} G‖`. -/
theorem integrable_and_integral_norm_iteratedFDeriv_mul_le {ψ : V → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {C : ℕ → ℝ} {N : ℕ} (hC : ∀ i, i ≤ N → ∀ w, ‖iteratedFDeriv ℝ i ψ w‖ ≤ C i) (G : 𝓢(V, ℂ)) :
    Integrable (iteratedFDeriv ℝ N fun w ↦ ψ w * G w) ∧
    ∫ w, ‖iteratedFDeriv ℝ N (fun w ↦ ψ w * G w) w‖ ≤
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * C i *
        ∫ w, ‖iteratedFDeriv ℝ (N - i) (G : V → ℂ) w‖ := by
  set m : V → ℝ := fun w ↦ ∑ i ∈ Finset.range (N + 1),
    (N.choose i : ℝ) * C i * ‖iteratedFDeriv ℝ (N - i) (G : V → ℂ) w‖ with hm
  have hpt : ∀ w, ‖iteratedFDeriv ℝ N (fun w ↦ ψ w * G w) w‖ ≤ m w := by
    intro w
    refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hψ (G.smooth ⊤) w
      (natCast_le_infty N)).trans ?_
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' : i ≤ N := Finset.mem_range_succ_iff.mp hi
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (hC i hi' w) (norm_nonneg _)
  have hmint : Integrable m := by
    rw [hm]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    exact (FourierL1Kernel.integrable_norm_iteratedFDeriv G (N - i)).const_mul _
  have hcont : Continuous (iteratedFDeriv ℝ N fun w ↦ ψ w * G w) :=
    (hψ.mul (G.smooth ⊤)).continuous_iteratedFDeriv (natCast_le_infty N)
  have hint : Integrable (iteratedFDeriv ℝ N fun w ↦ ψ w * G w) :=
    Integrable.mono' hmint hcont.aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨hint, ?_⟩
  calc ∫ w, ‖iteratedFDeriv ℝ N (fun w ↦ ψ w * G w) w‖ ≤ ∫ w, m w :=
        integral_mono hint.norm hmint hpt
    _ = _ := by
        rw [hm, integral_finsetSum _ fun i _ ↦
          (FourierL1Kernel.integrable_norm_iteratedFDeriv G (N - i)).const_mul _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul]

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- A symbol of order `0` vanishing on the unit ball has all its derivatives bounded by its
symbol constants, everywhere. -/
theorem norm_iteratedFDeriv_le_of_isSymbolZero_of_ball [NormedSpace ℝ V]
    {ψ : V → ℂ} {N : ℕ} {A : ℕ → ℝ}
    (hψ : IsSymbolZero N A ψ) (hzero : ∀ w : V, ‖w‖ < 1 → ψ w = 0) {i : ℕ} (hi : i ≤ N) (w : V) :
    ‖iteratedFDeriv ℝ i ψ w‖ ≤ max (A i) 0 := by
  rcases lt_or_ge ‖w‖ 1 with hw | hw
  · have : iteratedFDeriv ℝ i ψ w = 0 := by
      refine iteratedFDeriv_eq_zero_of_ball (r := 1 - ‖w‖) (by linarith) (fun v hv ↦ ?_) i
      rw [mem_ball, dist_eq_norm] at hv
      refine hzero v ?_
      calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
        _ < 1 := by linarith
    rw [this, norm_zero]
    exact le_max_right _ _
  · have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; linarith
    calc ‖iteratedFDeriv ℝ i ψ w‖ ≤ ‖w‖ ^ i * ‖iteratedFDeriv ℝ i ψ w‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hw)
      _ ≤ A i := hψ.norm_iteratedFDeriv_le hi hw0
      _ ≤ max (A i) 0 := le_max_left _ _

/-! ### The two pieces of `Ψ_ε − 1` -/

section Pieces

variable {η : ℝ → ℝ} (hη : IsProfile η)
include hη

omit [MeasurableSpace V] [BorelSpace V] in
/-- `w ↦ η(‖w‖/ε)` is a symbol of order `0` uniformly in `ε > 0`. -/
theorem exists_isSymbolZero_profileDiv (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → IsSymbolZero N A (fun w : V ↦ η (‖w‖ / ε)) := by
  obtain ⟨A, hA⟩ := exists_isSymbolZero_profileLow (V := V) hη N
  exact ⟨A, fun ε hε ↦ (hA ε⁻¹ (inv_pos.mpr hε)).congr fun w ↦ by rw [div_eq_inv_mul]⟩

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- If `0 < ε`, then `(fun w : V ↦ η (‖w‖ / ε))` is smooth. -/
theorem contDiff_profileDiv {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun w : V ↦ η (‖w‖ / ε)) := by
  have hfun : (fun w : V ↦ η (‖w‖ / ε)) = fun w ↦ η (ε⁻¹ * ‖w‖) := by
    funext w; rw [div_eq_inv_mul]
  rw [hfun]
  exact contDiff_profile_mul_norm hη (inv_pos.mpr hε)

omit [InnerProductSpace ℝ V] [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `Ψ_ε − η(‖·‖/ε)` vanishes on the unit ball when `ε ≤ 1`. -/
theorem cutoff_sub_profileDiv_eq_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {w : V} (hw : ‖w‖ < 1) :
    cutoff η ε w - η (‖w‖ / ε) = 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [cutoff_eq_zero_of_le hη hε (by rw [norm_zero]; positivity), norm_zero, zero_div,
      hη.eq_zero 0 (by norm_num), sub_zero]
  · have hw0' : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h2 : η (1 / (ε * ‖w‖)) = 1 := by
      refine hη.eq_one _ ?_
      rw [le_div_iff₀ (by positivity), one_mul]
      calc ε * ‖w‖ ≤ 1 * 1 := mul_le_mul hε1 hw.le (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    unfold cutoff
    rw [h2, mul_one, sub_self]

omit [InnerProductSpace ℝ V] [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `Ψ_ε − η(‖·‖/ε)` vanishes at `w ≠ 0` once `ε ≤ ‖w‖⁻¹`. -/
theorem cutoff_sub_profileDiv_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {w : V} (hw0 : w ≠ 0)
    (hw : ε ≤ ‖w‖⁻¹) : cutoff η ε w - η (‖w‖ / ε) = 0 := by
  have hw0' : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h2 : η (1 / (ε * ‖w‖)) = 1 := by
    refine hη.eq_one _ ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    calc ε * ‖w‖ ≤ ‖w‖⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = 1 := inv_mul_cancel₀ hw0'.ne'
  unfold cutoff
  rw [h2, mul_one, sub_self]

omit [InnerProductSpace ℝ V] [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `η(‖w‖/ε) − 1 = 0` once `ε ≤ ‖w‖`. -/
theorem profileDiv_sub_one_eq_zero {ε : ℝ} (hε : 0 < ε) {w : V} (hw : ε ≤ ‖w‖) :
    η (‖w‖ / ε) - 1 = 0 := by
  rw [hη.eq_one _ (by rw [le_div_iff₀ hε, one_mul]; exact hw), sub_self]

end Pieces

/-! ### Pointwise convergence of the `L¹` norms of the pieces -/

/-- If `‖u_ε w‖ ≤ K ‖G w‖` with `G` integrable and `u_ε w → 0` for a.e. `w` along `𝓝[>] 0`,
then `∫ ‖u_ε‖ → 0`. -/
theorem tendsto_integral_norm_zero {u : ℝ → V → ℂ} {G : V → ℂ} (hG : Integrable G) {K : ℝ}
    (hmeas : ∀ ε, 0 < ε → AEStronglyMeasurable (u ε) volume)
    (hbound : ∀ ε, 0 < ε → ∀ w, ‖u ε w‖ ≤ K * ‖G w‖)
    (hlim : ∀ᵐ w, Tendsto (fun ε ↦ u ε w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ w, ‖u ε w‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun ε w ↦ ‖u ε w‖) (f := fun _ ↦ (0 : ℝ)) (fun w ↦ K * ‖G w‖)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ (hmeas ε hε).norm)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hbound ε hε w)
    (hG.norm.const_mul K)
    (hlim.mono fun w hw ↦ by simpa using hw.norm)
  simpa using h

/-! ### The main theorem -/

/-- **`Ψ_ε` is an approximate identity in `L^p`, `1 < p < ∞`**: for a Schwartz function `g`,
`‖𝓕⁻(Ψ_ε 𝓕 g) − g‖_{L^p} → 0` as `ε → 0⁺` (on a space of dimension `≥ 1`). -/
theorem tendsto_eLpNorm_fourierInv_cutoff_sub [Nontrivial V] {η : ℝ → ℝ} (hη : IsProfile η)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤) (g : 𝓢(V, ℂ)) :
    Tendsto (fun ε : ℝ ↦
      eLpNorm (𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : V → ℂ) w) - (g : V → ℂ)) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB1, hB⟩ := abs_cutoff_le (V := V) hη
  obtain ⟨A, hA⟩ := exists_isSymbolZero_cutoff (V := V) hη (Module.finrank ℝ V + 1)
  set G : 𝓢(V, ℂ) := fourierTransformCLM ℂ g with hG
  have hGF : 𝓕 (g : V → ℂ) = G := by rw [hG, fourierTransformCLM_apply]; rfl
  have hinv : 𝓕⁻ (G : V → ℂ) = g := by
    rw [← hGF]
    exact g.continuous.fourierInv_fourier_eq g.integrable (hGF ▸ G.integrable)
  obtain ⟨C, hC⟩ := exists_norm_fourierInv_le (V := V) hη
    (mulConst A fun j ↦ SchwartzMap.seminorm ℝ j j G)
  rw [hGF]
  set u : ℝ → V → ℂ := fun ε w ↦ ((cutoff η ε w : ℝ) : ℂ) * G w
  have hsm (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ ∞ (u ε) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_cutoff hη hε)).mul (G.smooth ⊤)
  have hsupp (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (u ε) :=
    ((hasCompactSupport_cutoff hη hε).comp_left Complex.ofReal_zero).mul_right
  have hint (ε : ℝ) (hε : 0 < ε) : Integrable (u ε) :=
    (hsm ε hε).continuous.integrable_of_hasCompactSupport (hsupp ε hε)
  have hdiff (ε : ℝ) (hε : 0 < ε) : 𝓕⁻ (u ε) - (g : V → ℂ) = 𝓕⁻ (u ε - G) := by
    rw [fourierInv_sub (hint ε hε) G.integrable, hinv]
  have hbound (ε : ℝ) (w : V) : ‖(u ε - G) w‖ ≤ (B + 1) * ‖G w‖ := by
    have h : ‖u ε w‖ ≤ B * ‖G w‖ := by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hB ε w) (norm_nonneg _)
    rw [Pi.sub_apply]
    linarith [norm_sub_le (u ε w) (G w)]
  refine tendsto_eLpNorm_zero_of_decay hp hp'
    (M := max ((B + 1) * ∫ w, ‖G w‖) (max C 0 + SchwartzMap.seminorm ℝ (Module.finrank ℝ V) 0 g))
    (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    (eventually_nhdsWithin_of_forall fun ε hε x ↦ ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩)
    fun x ↦ ?_
  · exact ((FourierL2.continuous_fourierInv_of_integrable (hint ε hε)).sub
      g.continuous).aestronglyMeasurable
  · rw [hdiff ε hε, ← integral_const_mul]
    exact (FourierL2.norm_fourierInv_le _ x).trans (integral_mono
      ((hint ε hε).sub G.integrable).norm (G.integrable.norm.const_mul _) (hbound ε))
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (by simpa using g.le_seminorm ℝ (Module.finrank ℝ V) 0 x)
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Module.finrank_pos.ne']
    · exact le_max_of_le_left (hC (u ε) (hsm ε hε) (hsupp ε hε)
        ((hA ε hε).ofReal.mul (isSymbolZero_schwartz G _)) x hx)
  · refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      (tendsto_integral_norm_zero G.integrable
        (fun ε hε ↦ ((hint ε hε).sub G.integrable).aestronglyMeasurable) (fun ε _ ↦ hbound ε) ?_)
    · rw [hdiff ε hε]
      exact FourierL2.norm_fourierInv_le _ x
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : V))] with w hw
      have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hw0 (inv_pos.mpr hw0))] with ε hε
      have h1 : cutoff η ε w = 1 := cutoff_eq_one hη hε.1 (hε.2.trans_le (min_le_left _ _))
        ((le_inv_comm₀ hw0 hε.1).mpr (hε.2.le.trans (min_le_right _ _)))
      simp [u, h1]

end FourierCutoffApproxIdentity

end
