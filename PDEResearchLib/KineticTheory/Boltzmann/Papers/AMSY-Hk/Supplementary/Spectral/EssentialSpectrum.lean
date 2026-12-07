import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SpatialRegularity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.CutoffIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Dissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.GrazingDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SourceRepresentation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

/-!
# AMSY Lemma 4.1, Proposition 4.5 and Theorem 4.2 (the correct part)

AMSY §4.1.2 localizes the spectrum of `L(µ) - v·∇ₓ = K + L(µ)_D` on `L²_{x,v}`:

* **Lemma 4.1**: `K` is relatively compact with respect to `L(µ)_D`. The paper bounds
  `‖⟨v⟩^{γ/2} hₙ‖_{H^s_v}` by Theorem 4.1 and then `‖(-Δₓ)^{s/(2(1+s))} hₙ‖` by Bouchut's
  averaging lemma [12, Prop. 1.1] with the transport source `L(µ)_D hₙ`. That step is not valid as
  written: the transport equation is `v·∇ₓ hₙ = -L(µ)_D hₙ - Λ hₙ`, and `Λ hₙ` is not bounded in
  `L²` (only in the dual of the form domain), while Proposition 1.1 needs an `L²` source.
  **Repair** (user-approved): Bouchut's Theorem 1.3 (sources `g₀ + ∑ⱼ ∂_{vⱼ} gⱼ`) applied to the
  velocity cutoffs `χ_R hₙ` (`SourceRepresentation`), and the weighted spectral gap for the tails
  `(1 - χ_R) hₙ`; together they make the high Fourier modes uniformly small
  (`exists_norm_sq_le_of_le_norm_waveVector`, `SpatialRegularity`), which is all the compactness
  argument needs. With the velocity compactness of each mode (uniformly in the mode) and Parseval
  this proves Lemma 4.1 with no extra premise (`isRelativelyCompact_gaussianPhaseBoundedPart`).
* **Proposition 4.5** (Kato IV.5.35) and the localization part of **Theorem 4.2**:
  `σ_ess(L(µ) - v·∇ₓ) ⊂ {Re z ≤ -c₀}`, and above it only countably many isolated eigenvalues with
  finite-rank Riesz projections (`spectrum_phaseSemigroup_generator_inter_subset`). The eigenpair
  claim of Theorem 4.2 is false (audit issue I4) and is not stated; the null space is computed
  directly in `NullSpace`.

## Implementation note

Elaboration on the domains of the phase generator (an `Lp` of `Lp`) is expensive when a lemma
application is destructured directly (`obtain ⟨…⟩ := f args`) or rewritten into: the proofs here
first name the result (`have h := f args`, then `obtain ⟨…⟩ := h`), pass the implicit kernel data
explicitly, and route the per-mode bounds through small generic lemmas
(`tsum_indicator_le_of_forall_notMem`, `enorm_sq_le_of_norm_sq_le`). No declaration raises
`maxHeartbeats`.
-/

open Filter Topology MeasureTheory Set PDEResLib Metric C0Semigroup
open scoped InnerProductSpace ENNReal NNReal FourierTransform PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

section ModeConvergence

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The space of square-integrable functions `Lp H 2 (volume : Measure (UnitAddTorus ι))`. -/
local notation "L²H" => Lp H 2 (volume : Measure (UnitAddTorus ι))

/-- `‖a - b‖ₑ ^ 2` is bounded above by `2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2)`. -/
private theorem enorm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have hsq : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b), norm_nonneg a, norm_nonneg b]
  simpa only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add
    (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    using ENNReal.ofReal_le_ofReal hsq

/-- **Convergence from the Fourier modes**: on `L²(𝕋^ι; H)`, if every Fourier coefficient
converges and the tails `∑_{n ∉ F} ‖x̂ⱼ(n)‖²` are uniformly small, the sequence converges. -/
theorem tendsto_of_forall_torusModeCoeff {x : ℕ → L²H} {x₀ : L²H}
    (hmode : ∀ n, Tendsto (fun j => torusModeCoeff H n (x j)) atTop (𝓝 (torusModeCoeff H n x₀)))
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Finset (ι → ℤ), ∀ j,
      ∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator (fun n => ‖torusModeCoeff H n (x j)‖ₑ ^ 2) n ≤ ε) :
    Tendsto x atTop (𝓝 x₀) := by
  have hpars (y : L²H) : ∑' n, ‖torusModeCoeff H n y‖ₑ ^ 2 = ‖y‖ₑ ^ 2 := by
    simp only [torusModeCoeff_apply]
    exact UnitAddTorus.tsum_enorm_sq_mFourierCoeff y
  rw [tendsto_iff_norm_sub_tendsto_zero]
  suffices h : Tendsto (fun j => ‖x j - x₀‖ₑ ^ 2) atTop (𝓝 0) by
    have h1 := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp h
    simp only [Function.comp_def, ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_zero] at h1
    simpa using h1.sqrt
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε4 : 0 < ε / 2 / 2 / 2 :=
    ENNReal.half_pos (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne').ne'
  -- the tail of `x₀`
  have h0fin : ∑' n, ‖torusModeCoeff H n x₀‖ₑ ^ 2 ≠ ⊤ := by
    rw [hpars]; exact ENNReal.pow_ne_top enorm_ne_top
  obtain ⟨F₀, hF₀⟩ := (eventually_atTop.1 ((tendsto_order.1
    (ENNReal.tendsto_tsum_compl_atTop_zero h0fin)).2 _ hε4))
  obtain ⟨F₁, hF₁⟩ := htail _ hε4
  set F := F₀ ∪ F₁
  have htail₀ : ∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator
      (fun n => ‖torusModeCoeff H n x₀‖ₑ ^ 2) n ≤ ε / 2 / 2 / 2 := by
    have := (hF₀ F Finset.subset_union_left).le
    calc _ = ∑' n : ↑((↑F : Set (ι → ℤ))ᶜ), ‖torusModeCoeff H n x₀‖ₑ ^ 2 :=
          (tsum_subtype ((↑F : Set (ι → ℤ))ᶜ) (fun n => ‖torusModeCoeff H n x₀‖ₑ ^ 2)).symm
      _ ≤ ε / 2 / 2 / 2 := this
  have htailj (j : ℕ) : ∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator
      (fun n => ‖torusModeCoeff H n (x j)‖ₑ ^ 2) n ≤ ε / 2 / 2 / 2 :=
    le_trans (ENNReal.tsum_le_tsum fun n => indicator_le_indicator_of_subset
      (compl_subset_compl.2 (by simp [F])) (fun _ => bot_le) n) (hF₁ j)
  -- the finitely many modes in `F`
  have hfin : Tendsto (fun j => ∑ n ∈ F, ‖torusModeCoeff H n (x j) - torusModeCoeff H n x₀‖ₑ ^ 2)
      atTop (𝓝 0) := by
    have := tendsto_finsetSum F fun n _ => (ENNReal.Tendsto.pow (n := 2)
      ((continuous_enorm.tendsto _).comp ((hmode n).sub_const (torusModeCoeff H n x₀))))
    simpa using this
  filter_upwards [(tendsto_order.1 hfin).2 _
    (ENNReal.div_pos hε.ne' (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))]
    with j hj
  set g : (ι → ℤ) → ℝ≥0∞ := fun n => ‖torusModeCoeff H n (x j) - torusModeCoeff H n x₀‖ₑ ^ 2
  have hg : ‖x j - x₀‖ₑ ^ 2 = ∑' n, g n := by
    rw [← hpars]
    exact tsum_congr fun n => by simp only [g, map_sub]
  have hsplit : ∑' n, g n = ∑' n, (↑F : Set (ι → ℤ)).indicator g n +
      ∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator g n := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun n => (Set.indicator_self_add_compl_apply _ _ _).symm
  have hF : ∑' n, (↑F : Set (ι → ℤ)).indicator g n = ∑ n ∈ F, g n := by
    rw [tsum_eq_sum (s := F) fun n hn => Set.indicator_of_notMem hn _]
    exact Finset.sum_congr rfl fun n hn => Set.indicator_of_mem hn _
  have hc : ∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator g n ≤ ε / 2 := by
    calc ∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator g n ≤ ∑' n, 2 * ((↑F : Set (ι → ℤ))ᶜ.indicator
          (fun n => ‖torusModeCoeff H n (x j)‖ₑ ^ 2) n + (↑F : Set (ι → ℤ))ᶜ.indicator
            (fun n => ‖torusModeCoeff H n x₀‖ₑ ^ 2) n) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          by_cases hn : n ∈ (↑F : Set (ι → ℤ))ᶜ
          · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, Set.indicator_of_mem hn]
            exact enorm_sub_sq_le _ _
          · simp [Set.indicator_of_notMem hn]
      _ = 2 * (∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator
            (fun n => ‖torusModeCoeff H n (x j)‖ₑ ^ 2) n + ∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator
              (fun n => ‖torusModeCoeff H n x₀‖ₑ ^ 2) n) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ 2 * (ε / 2 / 2 / 2 + ε / 2 / 2 / 2) := by
          gcongr
          exact htailj j
      _ = ε / 2 := by rw [ENNReal.add_halves, two_mul, ENNReal.add_halves]
  rw [hg, hsplit, hF]
  calc _ ≤ ε / 2 + ε / 2 := add_le_add hj.le hc
    _ = ε := ENNReal.add_halves ε

/-- **High modes from a mode-wise bound**: if `‖x̂(n)‖² ≤ δ (‖x̂(n)‖² + ‖ŷ(n)‖²)` for `n ∉ F`, then
`∑_{n ∉ F} ‖x̂(n)‖² ≤ δ (‖x‖² + ‖y‖²)` (Parseval). -/
theorem tsum_indicator_le_of_forall_notMem (x y : L²H) (F : Finset (ι → ℤ)) (δ : ℝ≥0∞)
    (hmode : ∀ n, n ∉ F → ‖torusModeCoeff H n x‖ₑ ^ 2 ≤
      δ * (‖torusModeCoeff H n x‖ₑ ^ 2 + ‖torusModeCoeff H n y‖ₑ ^ 2)) :
    ∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator (fun n => ‖torusModeCoeff H n x‖ₑ ^ 2) n ≤
      δ * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
  have hpars (z : L²H) : ∑' n, ‖torusModeCoeff H n z‖ₑ ^ 2 = ‖z‖ₑ ^ 2 := by
    simp only [torusModeCoeff_apply]
    exact UnitAddTorus.tsum_enorm_sq_mFourierCoeff z
  calc ∑' n, (↑F : Set (ι → ℤ))ᶜ.indicator (fun n => ‖torusModeCoeff H n x‖ₑ ^ 2) n
      ≤ ∑' n, δ * (‖torusModeCoeff H n x‖ₑ ^ 2 + ‖torusModeCoeff H n y‖ₑ ^ 2) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        by_cases hn : n ∈ F
        · rw [indicator_of_notMem (show n ∉ (↑F : Set (ι → ℤ))ᶜ from fun h => h hn)]
          exact bot_le
        · rw [indicator_of_mem (show n ∈ (↑F : Set (ι → ℤ))ᶜ from hn)]
          exact hmode n hn
    _ = δ * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, hpars, hpars]

end ModeConvergence

end KineticTheory.Boltzmann.AMSY

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

section Lemma41

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {γ s a c : ℝ} {C : ℝ≥0}
  (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
  (hSgen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)

/-- If `n` lies outside `Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N`, then `(N : ℝ)
+ 1` is bounded above by the norm of `waveVector n`. -/
private theorem le_norm_waveVector {n : Fin 3 → ℤ} {N : ℕ}
    (hn : n ∉ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N) :
    ((N : ℝ) + 1) ≤ ‖waveVector n‖ := by
  rw [Fintype.mem_piFinset] at hn
  simp only [not_forall] at hn
  obtain ⟨j, hj⟩ := hn
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  have h1 : ((N : ℝ) + 1) ≤ |(n j : ℝ)| := by
    rcases hj with hj | hj
    · rw [abs_of_neg (by exact_mod_cast (show n j < 0 by omega))]
      have : (n j : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (show n j ≤ -(N : ℤ) - 1 by omega)
      linarith
    · rw [abs_of_pos (by exact_mod_cast (show 0 < n j by omega))]
      exact_mod_cast (show (N : ℤ) + 1 ≤ n j by omega)
  refine h1.trans ?_
  have := PiLp.norm_apply_le (waveVector n) j
  simpa [waveVector, Real.norm_eq_abs] using this

/-- The `ℝ≥0∞` form of a mode-wise bound. -/
private theorem enorm_sq_le_of_norm_sq_le {E : Type*} [NormedAddCommGroup E] {a b c : E} {δ : ℝ}
    (hδ : 0 ≤ δ) (hr : ‖a‖ ^ 2 ≤ δ * (‖a‖ ^ 2 + ‖b‖ ^ 2)) (hcb : c = b) :
    ‖a‖ₑ ^ 2 ≤ ENNReal.ofReal δ * (‖a‖ₑ ^ 2 + ‖c‖ₑ ^ 2) := by
  subst hcb
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul hδ]
  exact ENNReal.ofReal_le_ofReal hr

include hSgen in
/-- **The high modes are uniformly small** on bounded sets of the graph of `L(µ)_D`: for `e > 0`
there is a finite set `F` of modes with `∑_{n ∉ F} ‖ĥ(n)‖² ≤ e` whenever `‖h‖, ‖L(µ)_D h‖ ≤ M`
(`exists_norm_sq_le_of_le_norm_waveVector` on each mode, then Parseval). -/
private theorem exists_finset_tsum_indicator_le (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ0 : 0 < γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hΛ : DissipativeEstimate K χ ε s c₀) (M : ℝ) {e : ℝ≥0∞}
    (he : 0 < e) :
    ∃ F : Finset (Fin 3 → ℤ), ∀ x : (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ
      ε).domain, ‖(x : GaussianPhaseSpace 3)‖ ≤ M →
        ‖dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε x‖ ≤ M →
        ∑' n, (↑F : Set (Fin 3 → ℤ))ᶜ.indicator
          (fun n => ‖torusModeCoeff (GaussianVelocitySpace 3) n (x : GaussianPhaseSpace 3)‖ₑ ^ 2)
            n ≤ e := by
  have hAex : ∃ A : ℝ≥0∞, A = ENNReal.ofReal M ^ 2 + ENNReal.ofReal M ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ := hAex
  have hA : A ≠ ⊤ := by rw [hAd]; finiteness
  have hkex : ∃ k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1)) * A < e := by
    have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hA)
    rw [zero_mul] at h2
    exact ((tendsto_order.1 h2).2 _ he).exists
  obtain ⟨k, hkA⟩ := hkex
  have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hNex := exists_norm_sq_le_of_le_norm_waveVector (K := K) (χ := χ) (ε := ε) h hs hs' hγ0
    ha haπ hc hk hlow hc₀ hΛ hδ
  obtain ⟨N, hN⟩ := hNex
  have hFex : ∃ F : Finset (Fin 3 → ℤ), ∀ n, n ∉ F → N ≤ ‖waveVector n‖ := by
    refine ⟨Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(⌈N⌉₊ : ℤ)) ⌈N⌉₊, fun n hn => ?_⟩
    exact (Nat.le_ceil N).trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_norm_waveVector hn))
  obtain ⟨F, hF⟩ := hFex
  refine ⟨F, fun x hx hLx => ?_⟩
  have hmode (n : Fin 3 → ℤ) (hn : n ∉ F) :
      ‖torusModeCoeff (GaussianVelocitySpace 3) n (x : GaussianPhaseSpace 3)‖ₑ ^ 2 ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) *
          (‖torusModeCoeff (GaussianVelocitySpace 3) n (x : GaussianPhaseSpace 3)‖ₑ ^ 2 +
            ‖torusModeCoeff (GaussianVelocitySpace 3) n
              (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε x)‖ₑ ^ 2) := by
    have hd := torusModeCoeff_dissipativePhaseOperator S hSgen hS x n
    obtain ⟨hdom, hLn⟩ := hd
    have hr := hN n (hF n hn) ⟨_, hdom⟩
    exact enorm_sq_le_of_norm_sq_le hδ.le hr hLn
  refine (tsum_indicator_le_of_forall_notMem _ _ F _ hmode).trans ?_
  calc ENNReal.ofReal (1 / ((k : ℝ) + 1)) * (‖(x : GaussianPhaseSpace 3)‖ₑ ^ 2 +
          ‖dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε x‖ₑ ^ 2)
    _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) * A := by
        rw [hAd]
        gcongr
        · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx
        · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hLx
    _ ≤ e := hkA.le

/-- `(2 : ℝ≥0∞)` is finite. -/
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- Mode bounds: for `g ∈ D(Lₙ - K)` with `‖g‖, ‖(Lₙ - K) g‖ ≤ M`, the `H^s` energy and the
weighted moment of `g` are bounded in terms of `M` only (uniformly in `n`). -/
private theorem mode_bounds (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1)
    (hγ0 : 0 < γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hΛ : DissipativeEstimate K χ ε s c₀) :
    ∃ W : ℝ → ℝ≥0∞, (∀ M, W M ≠ ⊤) ∧ ∀ (n : Fin 3 → ℤ)
      (g : (dissipativeModeOperator K χ ε n).domain)
      (M : ℝ), ‖(g : GaussianVelocitySpace 3)‖ ≤ M → ‖dissipativeModeOperator K χ ε n g‖ ≤ M →
        velocityFrequencyEnergy s ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)
          ≤ W M ∧ ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) *
            ‖(g : GaussianVelocitySpace 3) v‖ₑ ^ 2 ≤ W M := by
  obtain ⟨CW, hCW, hW⟩ := exists_lintegral_bracket_rpow_le hs hs' hγ0.le ha haπ hc hk hlow
  set kv := ‖gaussianBoundedPart K χ ε‖
  refine ⟨fun M => ENNReal.ofReal (M ^ 2 / c₀) + CW * (ENNReal.ofReal ((1 + kv) * M ^ 2) +
    ENNReal.ofReal M ^ 2), fun M => ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top hCW (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩)⟩, fun n g M hg hy => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans hg
  set g' := modeOperatorFormElem (K := K) (n := n) g
  have hre := re_inner_dissipativeModeOperator_self (χ := χ) (ε := ε) h hs hs' hγ0.le ha haπ hc hk
    hlow n g
  have hQ : ‖coreCollisionDifferenceOp K g'‖ ^ 2 +
      RCLike.re ⟪gaussianBoundedPart K χ ε g', (g' : GaussianVelocitySpace 3)⟫_ℂ ≤ M ^ 2 := by
    have h1 : -RCLike.re ⟪dissipativeModeOperator K χ ε n g, (g : GaussianVelocitySpace 3)⟫_ℂ ≤
        M ^ 2 := (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans
          ((norm_inner_le_norm _ _).trans
          (by rw [sq]; exact mul_le_mul hy hg (norm_nonneg _) hM)))
    change _ + RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ ≤ _
    linarith
  have hform := formCoercive_of_dissipative (χ := χ) (ε := ε) h hs hs' hγ0.le hk hc₀ hΛ g'
  have hK : -(kv * M ^ 2) ≤
      RCLike.re ⟪gaussianBoundedPart K χ ε g', (g' : GaussianVelocitySpace 3)⟫_ℂ := by
    have h1 : |RCLike.re ⟪gaussianBoundedPart K χ ε g', (g' : GaussianVelocitySpace 3)⟫_ℂ| ≤
        kv * M ^ 2 := (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right ((gaussianBoundedPart K χ ε).le_opNorm _)
            (norm_nonneg _)).trans (by
              rw [sq, ← mul_assoc]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hg (norm_nonneg _)) hg (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) hM))))
    linarith [neg_abs_le
      (RCLike.re ⟪gaussianBoundedPart K χ ε g', (g' : GaussianVelocitySpace 3)⟫_ℂ)]
  refine ⟨le_add_right (hform.2.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hQ
    hc₀.le))), le_add_left ((hW g').trans ?_)⟩
  gcongr
  · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hg

include hSgen in
/-- **AMSY Lemma 4.1**: `K_{δ,ε}` (acting pointwise in `x`) is relatively compact with respect to
`L(µ)_D` on `L²_{x,v}`. If `hₙ` and `L(µ)_D hₙ` are bounded, a weakly convergent subsequence
converges in norm: each Fourier mode converges by compactness in velocity (the `H^s` bound of `HΛ`
and the weight of the spectral gap, uniformly in the mode), and the high modes are uniformly small
(`exists_finset_tsum_indicator_le`: Bouchut's Theorem 1.3 after a velocity cutoff, the repair of
the paper's use of Proposition 1.1). Hypotheses: `HΛ` and (H↓) with `γ + 2s > 0` (AMSY: `γ > 0`). -/
theorem isRelativelyCompact_gaussianPhaseBoundedPart (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ0 : 0 < γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hΛ : DissipativeEstimate K χ ε s c₀) :
    Spectral.IsRelativelyCompact (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε)
      (gaussianPhaseBoundedPart K χ ε) := by
  have hWex := mode_bounds (χ := χ) (ε := ε) h hs hs' hγ0 ha haπ hc hk hlow hc₀ hΛ
  obtain ⟨W, hWt, hWb⟩ := hWex
  refine Spectral.isRelativelyCompact_of_forall fun x M hx hLx => ?_
  haveI : SecondCountableTopology (GaussianVelocitySpace 3) := inferInstance
  haveI : TopologicalSpace.SeparableSpace (GaussianPhaseSpace 3) := by
    haveI : SecondCountableTopology (GaussianPhaseSpace 3) := Lp.SecondCountableTopology
    infer_instance
  have hyex : ∃ y : ℕ → GaussianPhaseSpace 3, y = fun k => (x k : GaussianPhaseSpace 3) :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := hyex
  have hy' : ∀ k, ‖y k‖ ≤ M := by rw [hy]; exact hx
  have hsub := exists_subseq_tendsto_inner hy'
  obtain ⟨ns, h₀, hns, hw⟩ := hsub
  subst hy
  suffices hconv : Tendsto (fun j => ((x (ns j) : _) : GaussianPhaseSpace 3)) atTop (𝓝 h₀) from
    ⟨ns, _, hns, ((gaussianPhaseBoundedPart K χ ε).continuous.tendsto h₀).comp hconv⟩
  refine tendsto_of_forall_torusModeCoeff (fun n => ?_) (fun e he => ?_)
  · -- each mode converges
    have hm (j : ℕ) := torusModeCoeff_dissipativePhaseOperator S hSgen hS (x (ns j)) n
    have hc1 (j : ℕ) : ‖torusModeCoeff (GaussianVelocitySpace 3) n
        ((x (ns j) : _) : GaussianPhaseSpace 3)‖ ≤ M :=
      (norm_torusModeCoeff_apply_le n _).trans (hx _)
    have hc2 (j : ℕ) : ‖dissipativeModeOperator K χ ε n ⟨_, (hm j).1⟩‖ ≤ M :=
      (congrArg norm (hm j).2).symm.trans_le ((norm_torusModeCoeff_apply_le n _).trans (hLx _))
    have hb (j : ℕ) := hWb n ⟨_, (hm j).1⟩ M (hc1 j) (hc2 j)
    refine tendsto_of_tendsto_inner_of_lintegral_le (fun w => ?_) hs hγ0 (hWt M)
      (fun j => (hb j).1) (fun j => (hb j).2)
    have e (y : GaussianPhaseSpace 3) : ⟪w, torusModeCoeff (GaussianVelocitySpace 3) n y⟫_ℂ =
        ⟪ContinuousLinearMap.adjoint (torusModeCoeff (GaussianVelocitySpace 3) n) w, y⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    simp only [e]
    exact hw _
  · -- the high modes are uniformly small
    have hFex := exists_finset_tsum_indicator_le S hSgen hS h hs hs' hγ0 ha haπ hc hk hlow
      hc₀ hΛ M he
    obtain ⟨F, hF⟩ := hFex
    exact ⟨F, fun j => hF _ (hx _) (hLx _)⟩

end Lemma41

end KineticTheory.Boltzmann.AMSY

namespace KineticTheory.Boltzmann.AMSY

section Proposition45

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {γ s a c : ℝ} {C : ℝ≥0}
  (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
  (hSgen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)

include hSgen in
/-- **AMSY Proposition 4.5 and Theorem 4.2** (the correct part): the essential spectrum of
`L(µ) - v·∇ₓ` on `L²_{x,v}` lies in `{Re z ≤ -c₀}`, and `{Re z > -c₀}` meets the spectrum only in
a countable set of isolated eigenvalues with finite-rank Riesz projections. Kato IV.5.35 (Weyl's
theorem for relatively compact perturbations) with Proposition 4.3 and Lemma 4.1. -/
theorem spectrum_phaseSemigroup_generator_inter_subset (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ0 : 0 < γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hΛ : DissipativeEstimate K χ ε s c₀) :
    Spectral.essentialSpectrum (phaseSemigroup S hS).generator ⊆ {z : ℂ | z.re ≤ -c₀} ∧
      (Spectral.spectrum (phaseSemigroup S hS).generator ∩ {z : ℂ | -c₀ < z.re}).Countable ∧
      Spectral.spectrum (phaseSemigroup S hS).generator ∩ {z : ℂ | -c₀ < z.re} ⊆
        Spectral.discreteSpectrum (phaseSemigroup S hS).generator := by
  have hκ := fun g => (formCoercive_of_dissipative (χ := χ) (ε := ε) h hs hs' hγ0.le hk hc₀ hΛ g).1
  have hK := isRelativelyCompact_gaussianPhaseBoundedPart S hSgen hS h hs hs' hγ0 ha haπ hc hk
    hlow hc₀ hΛ
  have hΩo : IsOpen {z : ℂ | -c₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hΩc : IsPreconnected {z : ℂ | -c₀ < z.re} := (convex_halfSpace_re_gt (-c₀)).isPreconnected
  have hΩ : {z : ℂ | -c₀ < z.re} ⊆ Spectral.resolventSet
      (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε) := fun z hz =>
    (mem_resolventSet_dissipativePhaseOperator S hSgen hS h hs hs' hγ0.le ha haπ hc hk hlow hc₀
      hκ hz).1
  have hL : addBounded (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε)
      (gaussianPhaseBoundedPart K χ ε) = (phaseSemigroup S hS).generator :=
    addBounded_addBounded_neg _ _
  have h1 := mem_resolventSet_phaseSemigroup_generator S hS (z := 1) (by norm_num)
  have hreg' : ∃ z ∈ {z : ℂ | -c₀ < z.re}, ¬ Spectral.HasEigenvalue
      (addBounded (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε)
        (gaussianPhaseBoundedPart K χ ε)) z :=
    ⟨1, by simp only [Set.mem_setOf_eq, Complex.one_re]; linarith,
      by rw [hL]; exact Spectral.not_hasEigenvalue_of_mem_resolventSet h1⟩
  have hW := Spectral.spectrum_addBounded_inter_subset_discreteSpectrum hK hΩo hΩc hΩ hreg'
  have hE := Spectral.essentialSpectrum_addBounded_inter_eq_empty hK hΩo hΩc hΩ hreg'
  rw [hL] at hW hE
  refine ⟨fun z hz => ?_, hW.1, hW.2⟩
  by_contra hre
  have hre' : -c₀ < z.re := not_le.1 hre
  have : z ∈ Spectral.essentialSpectrum (phaseSemigroup S hS).generator ∩ {z : ℂ | -c₀ < z.re} :=
    ⟨hz, hre'⟩
  rw [hE] at this
  exact this

end Proposition45

end KineticTheory.Boltzmann.AMSY
