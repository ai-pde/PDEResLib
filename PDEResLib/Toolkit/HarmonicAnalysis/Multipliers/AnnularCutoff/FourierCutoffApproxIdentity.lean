import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.SymbolZeroKernelBounds
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.FourierL1KernelBound

/-!
# The annular cutoffs as an approximate identity in `L^p`, `1 < p < ∞`

For a Schwartz function `g` on a `d`-dimensional real inner product space `V` (`d ≥ 1`) and the
annular cutoffs `Ψ_ε = η(|ω|/ε) η(1/(ε|ω|))` of `AnnularCutoff` we prove

  `‖𝓕⁻(Ψ_ε 𝓕 g) − g‖_{L^p} → 0`  as `ε → 0⁺`,  `1 < p < ∞`

(`tendsto_eLpNorm_fourierInv_cutoff_sub`). The restriction `p > 1` is necessary: `𝓕⁻(Ψ_ε 𝓕 g)`
has integral `Ψ_ε(0) ĝ(0) = 0`, so its `L¹` distance to `g` is at least `|∫ g|`; likewise `d ≥ 1`
is necessary (for `d = 0`, `Ψ_ε ≡ 0`).

**Proof.** Write `Ψ_ε − 1 = (Ψ_ε − η(|ω|/ε)) + (η(|ω|/ε) − 1)` and `𝓕⁻(Ψ_ε ĝ) − g = 𝓕⁻ h_ε + 𝓕⁻ ℓ_ε`
with the high-frequency piece `h_ε = (Ψ_ε − η(|·|/ε)) ĝ` (vanishing on the unit ball for `ε ≤ 1`)
and the compactly supported low-frequency piece `ℓ_ε = (η(|·|/ε) − 1) ĝ`. Both pieces are symbols
of order `0` with constants independent of `ε` (`SymbolClassZero`), so
* `‖x‖^d ‖𝓕⁻ ℓ_ε(x)‖ ≤ C` uniformly (`SymbolZeroKernel.exists_norm_fourierInv_le`),
* `‖x‖^{d+1} ‖𝓕⁻ h_ε(x)‖ ≤ ∫ ‖D^{d+1} h_ε‖ ≤ C` uniformly (top-order decay and a Leibniz majorant),
* `‖𝓕⁻ ℓ_ε‖_∞, ‖𝓕⁻ h_ε‖_∞ ≤ ‖ℓ_ε‖₁, ‖h_ε‖₁ → 0` (dominated convergence: the symbols tend to `0`
  pointwise off the origin).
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
  set M' : ℝ := 2 ^ Module.finrank ℝ V * max M 0 with hM'
  have hM'nn : 0 ≤ M' := by positivity
  have hdom : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ M' / (1 + ‖x‖) ^ Module.finrank ℝ V := by
    filter_upwards [hbound] with i hi x
    obtain ⟨h1, h2⟩ := hi x
    have hMnn : M ≤ max M 0 := le_max_left _ _
    have hpos : 0 < (1 + ‖x‖) ^ Module.finrank ℝ V := by positivity
    rw [le_div_iff₀ hpos]
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have : (1 + ‖x‖) ^ Module.finrank ℝ V ≤ 2 ^ Module.finrank ℝ V :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      calc ‖F i x‖ * (1 + ‖x‖) ^ Module.finrank ℝ V ≤ max M 0 * 2 ^ Module.finrank ℝ V :=
            mul_le_mul (h1.trans hMnn) this (by positivity) (le_max_right _ _)
        _ = M' := by rw [hM']; ring
    · have : (1 + ‖x‖) ^ Module.finrank ℝ V ≤
          2 ^ Module.finrank ℝ V * ‖x‖ ^ Module.finrank ℝ V := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      calc ‖F i x‖ * (1 + ‖x‖) ^ Module.finrank ℝ V
          ≤ ‖F i x‖ * (2 ^ Module.finrank ℝ V * ‖x‖ ^ Module.finrank ℝ V) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = 2 ^ Module.finrank ℝ V * (‖x‖ ^ Module.finrank ℝ V * ‖F i x‖) := by ring
        _ ≤ 2 ^ Module.finrank ℝ V * max M 0 :=
            mul_le_mul_of_nonneg_left (h2.trans hMnn) (by positivity)
  -- the `ℝ≥0∞`-valued dominating function `bound x = M'^q (1 + ‖x‖)^{-dq}`
  set bound : V → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (M' ^ q * (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) * q))) with hbound_def
  have hbound_eq : ∀ x, ENNReal.ofReal (M' / (1 + ‖x‖) ^ Module.finrank ℝ V) ^ q = bound x := by
    intro x
    have h1 : (0 : ℝ) ≤ (1 + ‖x‖) ^ Module.finrank ℝ V := by positivity
    rw [hbound_def]
    change ENNReal.ofReal (M' / (1 + ‖x‖) ^ Module.finrank ℝ V) ^ q =
      ENNReal.ofReal (M' ^ q * (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) * q)))
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hM'nn h1) hq0.le,
      Real.div_rpow hM'nn h1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.rpow_neg (by positivity), div_eq_mul_inv]
  have hfin : ∫⁻ x, bound x ≠ ⊤ := by
    have hr : (Module.finrank ℝ V : ℝ) < (Module.finrank ℝ V : ℝ) * q := by
      have : (1 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hd1
      nlinarith
    have hfin' := finite_integral_one_add_norm (E := V) (μ := volume) hr
    have hfun : bound = fun x ↦ ENNReal.ofReal (M' ^ q) *
        ENNReal.ofReal ((1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) * q))) :=
      funext fun x ↦ ENNReal.ofReal_mul (by positivity)
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin'.ne
  -- dominated convergence for `∫⁻ ‖F i‖ₑ^q`
  have hL : Tendsto (fun i ↦ ∫⁻ x, ‖F i x‖ₑ ^ q) l (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume)
      (F := fun i x ↦ ‖F i x‖ₑ ^ q) (f := fun _ ↦ 0) bound
      (hmeas.mono fun i hi ↦ hi.eNorm.pow_const q)
      (hdom.mono fun i hi ↦ ae_of_all _ fun x ↦ by
        rw [← hbound_eq x, ← ofReal_norm]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hi x)) hq0.le)
      hfin
      (ae_of_all _ fun x ↦ by
        have h := ((ENNReal.continuous_rpow_const (y := q)).comp
          (continuous_eNorm (E := ℂ))).tendsto (0 : ℂ)
        have h' := h.comp (hlim x)
        simp only [Function.comp_apply, eNorm_zero, ENNReal.zero_rpow_of_pos hq0] at h'
        exact h')
    simpa using this
  -- conclude: `eLpNorm = (∫⁻ ‖F‖ₑ^q)^(1/q)`
  have hcont := (ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0
  have := hcont.comp hL
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at this
  refine this.congr' (hmeas.mono fun i hi ↦ ?_)
  exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hi).symm

/-! ### Continuity of `𝓕⁻` of an integrable function -/

/-- If `f` is integrable, then the inverse Fourier transform of `f` is continuous. -/
theorem continuous_fourierInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}
    (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner (𝕜 := ℝ) (E := V)) hf.comp_neg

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

/-- The inverse Fourier transforms of `h ε` tend to zero in `L^p` as `ε → 0⁺` (step in the proof of
`tendsto_eLpNorm_fourierInv_cutoff_sub`). -/
private theorem tendsto_eLpNorm_fourierInv_cutoff_sub_hhLp {V : Type u_1} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] {η : ℝ → ℝ} (hη : IsProfile η) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤)
    {g : 𝓢(V, ℂ)} {B B' : ℝ} {gh : 𝓢(V, ℂ)} (hgh : (gh : V → ℂ) = 𝓕 (g : V → ℂ))
    (hghint : Integrable (𝓕 (g : V → ℂ))) (hae : ∀ᵐ w : V, w ≠ 0) {h : ℝ → V → ℂ}
    (hhdef : h = fun ε w ↦ (↑(cutoff η ε w - η (‖w‖ / ε)) : ℂ) * 𝓕 (⇑g : V → ℂ) w)
    (hhbound : ∀ ε, 0 < ε → ∀ w, ‖h ε w‖ ≤ (B' + B) * ‖𝓕 (g : V → ℂ) w‖)
    (hhcont : ∀ ε, 0 < ε → Continuous (h ε)) (hhint : ∀ ε, 0 < ε → Integrable (h ε)) :
    Tendsto (fun ε ↦ eLpNorm (𝓕⁻ (h ε)) p volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A₁, hA₁⟩ := exists_isSymbolZero_profileDiv (V := V) hη (Module.finrank ℝ V + 1)
  obtain ⟨A₂, hA₂⟩ := exists_isSymbolZero_cutoff (V := V) hη (Module.finrank ℝ V + 1)
  have hAψ : ∀ ε, 0 < ε → IsSymbolZero (Module.finrank ℝ V + 1) (fun j ↦ A₂ j + A₁ j)
      (fun w : V ↦ ((cutoff η ε w - η (‖w‖ / ε) : ℝ) : ℂ)) :=
    fun ε hε ↦ ((hA₂ ε hε).sub (hA₁ ε hε)).ofReal
  set C : ℕ → ℝ := fun i ↦ max (A₂ i + A₁ i) 0 with hC
  have hψbound : ∀ ε, 0 < ε → ε ≤ 1 → ∀ i, i ≤ Module.finrank ℝ V + 1 → ∀ w,
      ‖iteratedFDeriv ℝ i (fun w : V ↦ ((cutoff η ε w - η (‖w‖ / ε) : ℝ) : ℂ)) w‖ ≤ C i :=
    fun ε hε hε1 i hi w ↦ norm_iteratedFDeriv_le_of_isSymbolZero_of_ball (hAψ ε hε)
      (fun w hw ↦ by rw [cutoff_sub_profileDiv_eq_zero hη hε hε1 hw, Complex.ofReal_zero]) hi w
  have hψsmooth : ∀ ε, 0 < ε →
      ContDiff ℝ ∞ (fun w : V ↦ ((cutoff η ε w - η (‖w‖ / ε) : ℝ) : ℂ)) := fun ε hε ↦
    Complex.ofRealCLM.contDiff.comp ((contDiff_cutoff hη hε).sub (contDiff_profileDiv hη hε))
  have hheq : ∀ ε, h ε =
      fun w ↦ (fun w : V ↦ ((cutoff η ε w - η (‖w‖ / ε) : ℝ) : ℂ)) w * gh w := fun ε ↦ by
    rw [hhdef, hgh]
  set M₁ : ℝ := ∑ i ∈ Finset.range (Module.finrank ℝ V + 1 + 1),
    ((Module.finrank ℝ V + 1).choose i : ℝ) * C i *
      ∫ w, ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 1 - i) (gh : V → ℂ) w‖ with hM₁
  have hdecay : ∀ ε, 0 < ε → ε ≤ 1 → ∀ x,
      ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕⁻ (h ε) x‖ ≤ M₁ := by
    intro ε hε hε1 x
    have hint' : ∀ j, j ≤ Module.finrank ℝ V + 1 → Integrable (iteratedFDeriv ℝ j (h ε)) := by
      intro j hj
      rw [hheq]
      exact (integrable_and_integral_norm_iteratedFDeriv_mul_le (hψsmooth ε hε) (N := j)
        (fun i hi w ↦ hψbound ε hε hε1 i (hi.trans hj) w) gh).1
    have hsm : ContDiff ℝ (Module.finrank ℝ V + 1) (h ε) := by
      rw [hheq]
      exact ((hψsmooth ε hε).mul (gh.smooth ⊤)).of_le (natCast_le_infty _)
    refine (FourierDecayTopOrder.pow_mul_norm_fourierInv_le' hsm hint' x).trans ?_
    rw [hheq]
    exact (integrable_and_integral_norm_iteratedFDeriv_mul_le (hψsmooth ε hε)
      (N := Module.finrank ℝ V + 1) (fun i hi w ↦ hψbound ε hε hε1 i hi w) gh).2
  have hsup : ∀ ε, 0 < ε → ∀ x, ‖𝓕⁻ (h ε) x‖ ≤ (B' + B) * ∫ w, ‖𝓕 (g : V → ℂ) w‖ := by
    intro ε hε x
    refine (FourierL2.norm_fourierInv_le _ x).trans ?_
    rw [← integral_const_mul]
    exact integral_mono (hhint ε hε).norm (hghint.norm.const_mul _) (hhbound ε hε)
  refine tendsto_eLpNorm_zero_of_decay hp hp' ?_
    (M := max ((B' + B) * ∫ w, ‖𝓕 (g : V → ℂ) w‖) M₁) ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun ε hε ↦
      (continuous_fourierInv (hhint ε hε)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε x
    refine ⟨(hsup ε hε.1 x).trans (le_max_left _ _), ?_⟩
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · calc ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ (h ε) x‖ ≤ 1 * ‖𝓕⁻ (h ε) x‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _)
        _ ≤ max ((B' + B) * ∫ w, ‖𝓕 (g : V → ℂ) w‖) M₁ := by
            rw [one_mul]; exact (hsup ε hε.1 x).trans (le_max_left _ _)
    · calc ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ (h ε) x‖
          ≤ ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕⁻ (h ε) x‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx.le (Nat.le_succ _)) (norm_nonneg _)
        _ ≤ M₁ := hdecay ε hε.1 hε.2.le x
        _ ≤ _ := le_max_right _ _
  · intro x
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun ε _ ↦
      FourierL2.norm_fourierInv_le (h ε) x) ?_
    refine tendsto_integral_norm_zero hghint (fun ε hε ↦ (hhcont ε hε).aestronglyMeasurable)
      hhbound ?_
    filter_upwards [hae] with w hw
    have hw0 : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hw0] with ε hε
    rw [hhdef]
    simp only []
    rw [cutoff_sub_profileDiv_eq_zero_of_le hη hε.1 hw hε.2.le, Complex.ofReal_zero, zero_mul]

/-- **`Ψ_ε` is an approximate identity in `L^p`, `1 < p < ∞`**: for a Schwartz function `g`,
`‖𝓕⁻(Ψ_ε 𝓕 g) − g‖_{L^p} → 0` as `ε → 0⁺` (on a space of dimension `≥ 1`). -/
theorem tendsto_eLpNorm_fourierInv_cutoff_sub [Nontrivial V] {η : ℝ → ℝ} (hη : IsProfile η)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤) (g : 𝓢(V, ℂ)) :
    Tendsto (fun ε : ℝ ↦
      eLpNorm (𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : V → ℂ) w) - (g : V → ℂ)) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  obtain ⟨B, hB1, hB⟩ := exists_bound hη
  obtain ⟨B', hB'1, hB'⟩ := abs_cutoff_le (V := V) hη
  -- `ĝ` as a Schwartz function
  set gh : 𝓢(V, ℂ) := fourierTransformCLM ℂ g with hgh_def
  have hgh : (gh : V → ℂ) = 𝓕 (g : V → ℂ) := by rw [hgh_def, fourierTransformCLM_apply]; rfl
  have hghint : Integrable (𝓕 (g : V → ℂ)) := by rw [← hgh]; exact gh.integrable
  have hghc : Continuous (𝓕 (g : V → ℂ)) := by rw [← hgh]; exact gh.continuous
  have hghsmooth : ContDiff ℝ ∞ (𝓕 (g : V → ℂ)) := by rw [← hgh]; exact gh.smooth ⊤
  have hinv : 𝓕⁻ (𝓕 (g : V → ℂ)) = (g : V → ℂ) :=
    g.continuous.fourierInv_fourier_eq g.integrable hghint
  have hae : ∀ᵐ w : V, w ≠ 0 := by
    have : ({0}ᶜ : Set V) ∈ ae (volume : Measure V) :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [this] with w hw
    exact hw
  have hd1 : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  have hIg0 : 0 ≤ ∫ w, ‖𝓕 (g : V → ℂ) w‖ := integral_nonneg fun _ ↦ norm_nonneg _
  -- the pieces
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ → V → ℂ,
      ℓ = fun ε w ↦ ((η (‖w‖ / ε) - 1 : ℝ) : ℂ) * 𝓕 (g : V → ℂ) w := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ → V → ℂ,
      h = fun ε w ↦ ((cutoff η ε w - η (‖w‖ / ε) : ℝ) : ℂ) * 𝓕 (g : V → ℂ) w := ⟨_, rfl⟩
  -- bounds on the symbols
  have hℓbound : ∀ ε, 0 < ε → ∀ w, ‖ℓ ε w‖ ≤ (B + 1) * ‖𝓕 (g : V → ℂ) w‖ := by
    intro ε hε w
    rw [hℓdef]
    simp only []
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc |η (‖w‖ / ε) - 1| ≤ |η (‖w‖ / ε)| + |1| := abs_sub _ _
      _ ≤ B + 1 := by rw [abs_one]; exact add_le_add (hB _) le_rfl
  have hhbound : ∀ ε, 0 < ε → ∀ w, ‖h ε w‖ ≤ (B' + B) * ‖𝓕 (g : V → ℂ) w‖ := by
    intro ε hε w
    rw [hhdef]
    simp only []
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc |cutoff η ε w - η (‖w‖ / ε)| ≤ |cutoff η ε w| + |η (‖w‖ / ε)| := abs_sub _ _
      _ ≤ B' + B := add_le_add (hB' ε w) (hB _)
  -- regularity of the pieces
  have hℓcont : ∀ ε, 0 < ε → Continuous (ℓ ε) := fun ε hε ↦ by
    rw [hℓdef]
    exact (Complex.continuous_ofReal.comp
      ((contDiff_profileDiv hη hε).continuous.sub continuous_const)).mul hghc
  have hhcont : ∀ ε, 0 < ε → Continuous (h ε) := fun ε hε ↦ by
    rw [hhdef]
    exact (Complex.continuous_ofReal.comp
      ((contDiff_cutoff hη hε).continuous.sub (contDiff_profileDiv hη hε).continuous)).mul hghc
  have hℓint : ∀ ε, 0 < ε → Integrable (ℓ ε) := fun ε hε ↦
    Integrable.mono' (hghint.norm.const_mul (B + 1)) (hℓcont ε hε).aestronglyMeasurable
      (ae_of_all _ (hℓbound ε hε))
  have hhint : ∀ ε, 0 < ε → Integrable (h ε) := fun ε hε ↦
    Integrable.mono' (hghint.norm.const_mul (B' + B)) (hhcont ε hε).aestronglyMeasurable
      (ae_of_all _ (hhbound ε hε))
  -- the decomposition `𝓕⁻(Ψ_ε ĝ) − g = 𝓕⁻ h_ε + 𝓕⁻ ℓ_ε`
  have hdecomp : ∀ ε, 0 < ε →
      𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : V → ℂ) w) - (g : V → ℂ) =
        𝓕⁻ (h ε) + 𝓕⁻ (ℓ ε) := by
    intro ε hε
    have hΨint : Integrable (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : V → ℂ) w) :=
      Integrable.mono' (hghint.norm.const_mul B')
        ((Complex.continuous_ofReal.comp (contDiff_cutoff hη hε).continuous).mul
          hghc).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hB' ε w) (norm_nonneg _))
    calc 𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : V → ℂ) w) - (g : V → ℂ)
        = 𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : V → ℂ) w) - 𝓕⁻ (𝓕 (g : V → ℂ)) := by
          rw [hinv]
      _ = 𝓕⁻ ((fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : V → ℂ) w) - 𝓕 (g : V → ℂ)) :=
          (fourierInv_sub hΨint hghint).symm
      _ = 𝓕⁻ (h ε + ℓ ε) := by
          congr 1
          funext w
          rw [hhdef, hℓdef]
          simp only [Pi.sub_apply, Pi.add_apply]
          push_cast
          ring
      _ = 𝓕⁻ (h ε) + 𝓕⁻ (ℓ ε) := fourierInv_add (hhint ε hε) (hℓint ε hε)
  -- `L^p` convergence of the low-frequency piece (kernel bound)
  have hℓLp : Tendsto (fun ε ↦ eLpNorm (𝓕⁻ (ℓ ε)) p volume) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨A₁, hA₁⟩ := exists_isSymbolZero_profileDiv (V := V) hη (Module.finrank ℝ V + 1)
    have hAℓ : ∀ ε, 0 < ε → IsSymbolZero (Module.finrank ℝ V + 1)
        (mulConst (fun j ↦ A₁ j + ‖(1 : ℝ)‖) fun j ↦ SchwartzMap.seminorm ℝ j j gh) (ℓ ε) := by
      intro ε hε
      have := ((hA₁ ε hε).sub_const 1).ofReal.mul
        (isSymbolZero_schwartz gh (Module.finrank ℝ V + 1))
      rw [hℓdef]
      refine this.congr fun w ↦ ?_
      rw [← hgh]
    obtain ⟨Cℓ, hCℓ⟩ := exists_norm_fourierInv_le (V := V) hη
      (mulConst (fun j ↦ A₁ j + ‖(1 : ℝ)‖) fun j ↦ SchwartzMap.seminorm ℝ j j gh)
    have hℓsmooth : ∀ ε, 0 < ε → ContDiff ℝ ∞ (ℓ ε) := fun ε hε ↦ by
      rw [hℓdef]
      exact (Complex.ofRealCLM.contDiff.comp
        ((contDiff_profileDiv hη hε).sub contDiff_const)).mul hghsmooth
    have hℓsupp : ∀ ε, 0 < ε → HasCompactSupport (ℓ ε) := fun ε hε ↦ by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) ε)
        fun w hw ↦ ?_
      rw [Function.mem_support] at hw
      rw [mem_closedBall, dist_zero_right]
      by_contra hcon
      apply hw
      rw [hℓdef]
      simp only []
      rw [profileDiv_sub_one_eq_zero hη hε (le_of_lt (not_le.mp hcon)), Complex.ofReal_zero,
        zero_mul]
    have hsup : ∀ ε, 0 < ε → ∀ x, ‖𝓕⁻ (ℓ ε) x‖ ≤ (B + 1) * ∫ w, ‖𝓕 (g : V → ℂ) w‖ := by
      intro ε hε x
      refine (FourierL2.norm_fourierInv_le _ x).trans ?_
      rw [← integral_const_mul]
      exact integral_mono (hℓint ε hε).norm (hghint.norm.const_mul _) (hℓbound ε hε)
    refine tendsto_eLpNorm_zero_of_decay hp hp' ?_
      (M := max ((B + 1) * ∫ w, ‖𝓕 (g : V → ℂ) w‖) Cℓ) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun ε hε ↦
        (continuous_fourierInv (hℓint ε hε)).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun ε hε x ↦
        ⟨(hsup ε hε x).trans (le_max_left _ _), ?_⟩
      rcases eq_or_ne x 0 with rfl | hx
      · rw [norm_zero, zero_pow (by omega), zero_mul]
        exact le_max_of_le_left (mul_nonneg (by linarith) hIg0)
      · exact (hCℓ (ℓ ε) (hℓsmooth ε hε) (hℓsupp ε hε) (hAℓ ε hε) x hx).trans (le_max_right _ _)
    · intro x
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun ε _ ↦
        FourierL2.norm_fourierInv_le (ℓ ε) x) ?_
      refine tendsto_integral_norm_zero hghint (fun ε hε ↦ (hℓcont ε hε).aestronglyMeasurable)
        hℓbound ?_
      filter_upwards [hae] with w hw
      have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hw0] with ε hε
      rw [hℓdef]
      simp only []
      rw [profileDiv_sub_one_eq_zero hη hε.1 hε.2.le, Complex.ofReal_zero, zero_mul]
  -- `L^p` convergence of the high-frequency piece (top-order decay)
  have hhLp : Tendsto (fun ε ↦ eLpNorm (𝓕⁻ (h ε)) p volume) (𝓝[>] 0) (𝓝 0) :=
      tendsto_eLpNorm_fourierInv_cutoff_sub_hhLp hη hp hp' hgh hghint hae hhdef hhbound hhcont hhint
  -- combine
  have hsum := hhLp.add hℓLp
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hdecomp ε hε]
  exact eLpNorm_add_le hp.le

end FourierCutoffApproxIdentity

end
