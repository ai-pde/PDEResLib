import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDefs
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.SingularIntegralHolderWholeSpace

/-!
# Appendix B: Riesz transforms on Hölder spaces

`exists_holder_riesz`: for `0 < β < 1` there is `C₀ = C₀(N, β, j)` such that, if `g ∈ L²(ℝᴺ)`
agrees a.e. with a bounded function `f` with `‖f x − f y‖ ≤ M ‖x − y‖^β`, then `R_j g` has a
representative `v` with `‖v x − v y‖ ≤ C₀ M ‖x − y‖^β`.

Proof: the truncated Riesz symbols `Ψ_ε (−i ξ_j/|ξ|)` (`BMO.truncRiesz`) are Schwartz functions, so
their kernels `K_ε` are integrable, satisfy the Calderón–Zygmund bounds uniformly in `ε`
(`BMO.kernelBounds_truncRiesz`) and are odd (the symbol is odd, the cutoff radial), hence have zero
integral on centred balls. `SingularIntegralHolder.norm_conv_sub_conv_le` gives the uniform Hölder
bound for `K_ε ∗ f = K_ε ∗ g`, which equals `T_{Ψ_ε} g` a.e. (`L²` convolution formula); these tend
to `R_j g` in `L²`, so a subsequence converges a.e., and a uniformly Hölder sequence converging a.e.
converges everywhere to a Hölder function (`exists_holder_limit`).
-/

open MeasureTheory FourierTransform FourierMultiplierL2 ConvolutionL2 Filter Topology AnnularCutoff
  Set Metric
open scoped ENNReal ContDiff SchwartzMap

noncomputable section

namespace CaffarelliVasseur2010

/-! ### Generic facts -/

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For a Schwartz symbol and `g ∈ L²`, `(𝓕⁻ m) ∗ g = T_m g` a.e. -/
theorem conv_ae_eq_multiplier_of_schwartz (s : BoundedSymbol V) (φ : 𝓢(V, ℂ))
    (hφ : (φ : V → ℂ) = s.m) (g : Lp ℂ 2 (volume : Measure V)) :
    conv (𝓕⁻ s.m) (g : V → ℂ) =ᵐ[volume] (multiplier s g : V → ℂ) := by
  set κ : 𝓢(V, ℂ) := 𝓕⁻ φ with hκdef
  have hκ : (κ : V → ℂ) = 𝓕⁻ s.m := by rw [hκdef, SchwartzMap.fourierInv_coe, hφ]
  have hFκ : ftL2 (κ.toLp 2 volume) =ᵐ[volume] s.m := by
    filter_upwards [coeFn_fourier_toLp κ] with ξ hξ
    rw [hξ, ← SchwartzMap.fourier_coe, hκdef, FourierTransform.fourier_fourierInv_eq, hφ]
  have hint : Integrable (fun ξ => s.m ξ * ftL2 g ξ) := by
    have h := (φ.memLp 2 volume).integrable_mul (Lp.memLp (𝓕 g : Lp ℂ 2 (volume : Measure V)))
    rwa [hφ] at h
  have hF : (mulL2 s (𝓕 g) : V → ℂ) =ᵐ[volume] fun ξ => s.m ξ * ftL2 g ξ := coeFn_mulL2 s (𝓕 g)
  have hFi : Integrable (mulL2 s (𝓕 g) : V → ℂ) := hint.congr hF.symm
  filter_upwards [FourierL2.coeFn_fourierInv_ae_eq _ hFi] with x hx
  rw [multiplier, hx, FourierPositiveBounded.fourierInv_congr_ae hF x, ← hκ,
    conv_congr_left (κ.coeFn_toLp 2 volume).symm, conv_eq_fourierInv_mul]
  exact FourierPositiveBounded.fourierInv_congr_ae (hFκ.mono fun ξ h => by rw [h]) x

/-- The inverse Fourier transform of an odd function is odd. -/
theorem fourierInv_neg_of_odd {m : V → ℂ} (hm : ∀ ξ, m (-ξ) = -m ξ) (x : V) :
    𝓕⁻ m (-x) = -𝓕⁻ m x := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_neg_eq_self, ← integral_neg]
  congr 1
  funext ξ
  simp [hm, inner_neg_left, inner_neg_right]

/-- An odd function has zero integral on every closed ball centred at `0`. -/
theorem setIntegral_closedBall_eq_zero_of_odd {K : V → ℂ} (hK : ∀ x, K (-x) = -K x) (R : ℝ) :
    ∫ z in closedBall (0 : V) R, K z = 0 := by
  set B := closedBall (0 : V) R
  have hodd : ∀ z, B.indicator K (-z) = -B.indicator K z := fun z => by
    by_cases hz : z ∈ B
    · have hz' : -z ∈ B := by simpa [B] using hz
      simp [indicator_of_mem hz, indicator_of_mem hz', hK]
    · have hz' : -z ∉ B := by simpa [B] using hz
      simp [indicator_of_notMem hz, indicator_of_notMem hz']
  have h : ∫ z in B, K z = -∫ z in B, K z := by
    rw [← integral_indicator measurableSet_closedBall, ← integral_neg]
    calc ∫ z, B.indicator K z = ∫ z, B.indicator K (-z) := (integral_neg_eq_self _ _).symm
      _ = ∫ z, -B.indicator K z := by simp_rw [hodd]
  linear_combination h / 2

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A function with a Hölder bound `‖f x − f y‖ ≤ L ‖x − y‖^β` (`β > 0`) is continuous. -/
theorem continuous_of_holder {F : Type*} [NormedAddCommGroup F] {f : V → F} {L β : ℝ}
    (hβ : 0 < β) (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ ^ β) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((continuous_id.sub continuous_const).norm.tendsto x : Tendsto
      (fun y : V => ‖y - x‖) (𝓝 x) (𝓝 ‖x - x‖))
  have h0 : Tendsto (fun y => L * ‖y - x‖ ^ β) (𝓝 x) (𝓝 0) := by
    simpa [Real.zero_rpow hβ.ne'] using (h1.rpow_const (Or.inr hβ.le)).const_mul L
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => hf y x) h0

/-- **Hölder limits**: a uniformly `β`-Hölder sequence converging a.e. to `G` converges everywhere
to a `β`-Hölder representative of `G` with the same constant. -/
theorem exists_holder_limit {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {w : ℕ → V → F} {G : V → F} {L β : ℝ} (hL : 0 ≤ L) (hβ : 0 < β)
    (hw : ∀ k x y, ‖w k x - w k y‖ ≤ L * ‖x - y‖ ^ β)
    (hG : ∀ᵐ x ∂(volume : Measure V), Tendsto (fun k => w k x) atTop (𝓝 (G x))) :
    ∃ v : V → F, v =ᵐ[volume] G ∧ ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖ ^ β := by
  -- the convergence set meets every ball
  have hS : ∀ x (ρ : ℝ), 0 < ρ →
      ∃ y, Tendsto (fun k => w k y) atTop (𝓝 (G y)) ∧ ‖x - y‖ < ρ := by
    intro x ρ hρ
    by_contra h
    push Not at h
    have hsub : ball x ρ ⊆ {y | ¬Tendsto (fun k => w k y) atTop (𝓝 (G y))} := fun y hy hyS =>
      (h y hyS).not_gt (by rwa [mem_ball, dist_comm, dist_eq_norm] at hy)
    exact (measure_ball_pos volume x hρ).ne' (measure_mono_null hsub (ae_iff.1 hG))
  -- small radii
  have hsmall : ∀ δ > 0, ∃ ρ > 0, L * ρ ^ β < δ := by
    intro δ hδ
    have hc : Tendsto (fun ρ : ℝ => L * ρ ^ β) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.const_mul L).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Real.zero_rpow hβ.ne'] using this
    obtain ⟨ρ, hρ1, hρ2⟩ := ((hc.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ2, hρ1⟩
  -- the sequence is Cauchy at every point
  have hcauchy : ∀ x, CauchySeq fun k => w k x := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨ρ, hρ, hρL⟩ := hsmall (δ / 3) (by positivity)
    obtain ⟨y, hyS, hxy⟩ := hS x ρ hρ
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff'.1 hyS.cauchySeq (δ / 3) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    have hxyβ : L * ‖x - y‖ ^ β ≤ L * ρ ^ β := by gcongr
    have h1 := hw n x y
    have h2 := hw K y x
    rw [norm_sub_rev y x] at h2
    have h3 := hK n hn
    rw [dist_eq_norm] at h3 ⊢
    calc ‖w n x - w K x‖ = ‖(w n x - w n y) + (w n y - w K y) + (w K y - w K x)‖ := by
          congr 1; abel
      _ ≤ ‖w n x - w n y‖ + ‖w n y - w K y‖ + ‖w K y - w K x‖ := norm_add₃_le
      _ < δ := by linarith
  refine ⟨fun x => limUnder atTop fun k => w k x, ?_, fun x y => ?_⟩
  · filter_upwards [hG] with x hx
    exact tendsto_nhds_unique (hcauchy x).tendsto_limUnder hx
  · exact le_of_tendsto' (((hcauchy x).tendsto_limUnder.sub (hcauchy y).tendsto_limUnder).norm)
      fun k => hw k x y

/-- **Hölder + `L²` ⇒ bounded**: averaging over `B(x, r)`,
`‖v x‖ ≤ L r^β + ‖v‖₂ / √|B(x, r)|`. -/
theorem norm_le_of_holder_of_memLp {v : V → ℂ} {L β : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖ ^ β) (hv2 : MemLp v 2 volume) (x : V) {r : ℝ}
    (hr : 0 < r) :
    ‖v x‖ ≤ L * r ^ β + (eLpNorm v 2 volume).toReal / Real.sqrt (volume.real (ball x r)) := by
  set B := ball x r with hBdef
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hLr : 0 ≤ L * r ^ β := mul_nonneg hL (Real.rpow_nonneg hr.le _)
  -- `∫_B |v| ≤ ‖v‖₂ |B|^{1/2}`
  have hL1 : ∫⁻ y in B, ‖v y‖ₑ ≤ eLpNorm v 2 volume * volume B ^ (1 / 2 : ℝ) :=
    calc ∫⁻ y in B, ‖v y‖ₑ = eLpNorm v 1 (volume.restrict B) := eLpNorm_one_eq_lintegral_enorm.symm
      _ ≤ eLpNorm v 2 (volume.restrict B) *
            volume.restrict B univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hv2.1.restrict
      _ ≤ eLpNorm v 2 volume * volume B ^ (1 / 2 : ℝ) := by
          rw [Measure.restrict_apply_univ]
          norm_num
          gcongr
          exact Measure.restrict_le_self
  have h1 : ‖v x‖ₑ * volume B ≤
      ENNReal.ofReal (L * r ^ β) * volume B + eLpNorm v 2 volume * volume B ^ (1 / 2 : ℝ) :=
    calc ‖v x‖ₑ * volume B = ∫⁻ _ in B, ‖v x‖ₑ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in B, (ENNReal.ofReal (L * r ^ β) + ‖v y‖ₑ) :=
          setLIntegral_mono' measurableSet_ball fun y hy => by
            have hxy : ‖x - y‖ ≤ r := by
              rw [hBdef, mem_ball, dist_comm, dist_eq_norm] at hy; exact hy.le
            have h2 : ‖v x - v y‖ₑ ≤ ENNReal.ofReal (L * r ^ β) := by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal ((hv x y).trans (by gcongr))
            calc ‖v x‖ₑ = ‖(v x - v y) + v y‖ₑ := by rw [sub_add_cancel]
              _ ≤ ‖v x - v y‖ₑ + ‖v y‖ₑ := enorm_add_le _ _
              _ ≤ _ := by gcongr
      _ = ENNReal.ofReal (L * r ^ β) * volume B + ∫⁻ y in B, ‖v y‖ₑ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
      _ ≤ _ := by gcongr
  -- pass to real numbers
  set m := volume.real B with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hB0 hBt
  set q := Real.sqrt m with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hm0
  have hqq : q * q = m := Real.mul_self_sqrt hm0.le
  have hmq : m ^ (1 / 2 : ℝ) = q := by rw [hq, Real.sqrt_eq_rpow]
  have hvt : eLpNorm v 2 volume ≠ ⊤ := hv2.2.ne
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt,
    ENNReal.mul_ne_top hvt (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBt)⟩) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt)
    (ENNReal.mul_ne_top hvt (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBt)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hLr, toReal_enorm,
    ← ENNReal.toReal_rpow] at h2
  change ‖v x‖ * m ≤ L * r ^ β * m + (eLpNorm v 2 volume).toReal * m ^ (1 / 2 : ℝ) at h2
  rw [hmq, ← hqq] at h2
  have h3 : (‖v x‖ - L * r ^ β) * q ≤ (eLpNorm v 2 volume).toReal :=
    le_of_mul_le_mul_right (by linarith) hq0
  rw [← sub_le_iff_le_add', le_div_iff₀ hq0]
  exact h3

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **Interpolation**: `Q ≤ K δ^α` and `Q ≤ K ρ^α` give `Q ≤ K δ^{α−β} ρ^β` for `0 < β ≤ α`. -/
theorem le_interp {Q K δ ρ α β : ℝ} (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hβ : 0 < β) (hβα : β ≤ α) (h1 : Q ≤ K * δ ^ α) (h2 : Q ≤ K * ρ ^ α) :
    Q ≤ K * δ ^ (α - β) * ρ ^ β := by
  have hα : 0 < α := hβ.trans_le hβα
  set θ := β / α with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hβ.le hα.le
  have hθ1 : 0 ≤ 1 - θ := by rw [sub_nonneg, hθ, div_le_one hα]; exact hβα
  have hsum : (1 - θ) + θ ≠ 0 := by rw [sub_add_cancel]; exact one_ne_zero
  calc Q = Q ^ (1 - θ) * Q ^ θ := by rw [← Real.rpow_add' hQ hsum, sub_add_cancel, Real.rpow_one]
    _ ≤ (K * δ ^ α) ^ (1 - θ) * (K * ρ ^ α) ^ θ := by
        exact mul_le_mul (Real.rpow_le_rpow hQ h1 hθ1) (Real.rpow_le_rpow hQ h2 hθ0)
          (Real.rpow_nonneg hQ _) (Real.rpow_nonneg (mul_nonneg hK (Real.rpow_nonneg hδ _)) _)
    _ = (K ^ (1 - θ) * K ^ θ) * δ ^ (α * (1 - θ)) * ρ ^ (α * θ) := by
        rw [Real.mul_rpow hK (Real.rpow_nonneg hδ _), Real.mul_rpow hK (Real.rpow_nonneg hρ _),
          ← Real.rpow_mul hδ, ← Real.rpow_mul hρ]
        ring
    _ = K * δ ^ (α - β) * ρ ^ β := by
        rw [← Real.rpow_add' hK hsum, sub_add_cancel, Real.rpow_one]
        congr 3 <;> (rw [hθ]; field_simp)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Small/large scales: a bound `Q ≤ c d^γ` for `d ≤ 1` and `Q ≤ 2S` give `Q ≤ (c + 2S) d^γ`. -/
theorem le_of_small_large {Q d c S γ : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hS : 0 ≤ S) (hγ : 0 ≤ γ)
    (hsmall : d ≤ 1 → Q ≤ c * d ^ γ) (hlarge : Q ≤ 2 * S) : Q ≤ (c + 2 * S) * d ^ γ := by
  have hdγ : 0 ≤ d ^ γ := Real.rpow_nonneg hd γ
  rcases le_or_gt d 1 with h | h
  · nlinarith [hsmall h]
  · have : 1 ≤ d ^ γ := Real.one_le_rpow h.le hγ
    nlinarith

end General

end CaffarelliVasseur2010

namespace CaffarelliVasseur2010

/-! ### The truncated Riesz kernels -/

variable {N : ℕ} {η : ℝ → ℝ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The truncated Riesz symbol `Ψ_ε (−i ξ_j/|ξ|)` as a Schwartz function. -/
def truncRieszSchwartz (hη : IsProfile η) (j : Fin N) {ε : ℝ} (hε : 0 < ε) : 𝓢(E, ℂ) :=
  (BMO.hasCompactSupport_truncRiesz hη j hε).toSchwartzMap (BMO.contDiff_truncRiesz hη j hε)

/-- The truncated Riesz symbol is odd. -/
theorem truncRiesz_neg (j : Fin N) (ε : ℝ) (ξ : E) :
    BMO.truncRiesz η j ε (-ξ) = -BMO.truncRiesz η j ε ξ := by
  simp only [BMO.truncRiesz_eq, cutoff, BMO.rieszReal, norm_neg, PiLp.neg_apply]
  push_cast
  ring

/-- The truncated Riesz kernel `𝓕⁻(Ψ_ε (−i ξ_j/|ξ|))` is integrable (it is a Schwartz function). -/
theorem integrable_kernel_truncRiesz (hη : IsProfile η) (j : Fin N) {ε : ℝ} (hε : 0 < ε) :
    Integrable (𝓕⁻ (BMO.truncRiesz η j ε)) := by
  have h := (𝓕⁻ (truncRieszSchwartz hη j hε) : 𝓢(E, ℂ)).integrable (μ := volume)
  rwa [SchwartzMap.fourierInv_coe] at h

/-- The truncated Riesz kernel has zero integral on centred closed balls (it is odd). -/
theorem setIntegral_kernel_truncRiesz (j : Fin N) (ε R : ℝ) :
    ∫ z in closedBall (0 : E) R, 𝓕⁻ (BMO.truncRiesz η j ε) z = 0 :=
  setIntegral_closedBall_eq_zero_of_odd (fourierInv_neg_of_odd (truncRiesz_neg j ε)) R

/-! ### Riesz transforms on Hölder spaces -/

/-- **Calderón–Zygmund on Hölder spaces**: if `g ∈ L²` agrees a.e. with a bounded `β`-Hölder
function `f` (constant `M`), then `R_j g` has a `β`-Hölder representative with constant `C₀ M`. -/
theorem exists_holder_riesz (hN : 1 ≤ N) (j : Fin N) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (g : Lp ℂ 2 (volume : Measure E)) (f : E → ℂ) (B M : ℝ), 0 ≤ M →
      (∀ x, ‖f x‖ ≤ B) → (∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ β) → (g : E → ℂ) =ᵐ[volume] f →
      ∃ v : E → ℂ, (BMO.riesz j g : E → ℂ) =ᵐ[volume] v ∧
        ∀ x y, ‖v x - v y‖ ≤ C₀ * M * ‖x - y‖ ^ β := by
  obtain ⟨η, hη⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨A, hA⟩ := BMO.kernelBounds_truncRiesz hη j
  obtain ⟨Bs, -, hB⟩ := BMO.norm_truncRiesz_le hη j
  have hC0 : 0 ≤ SingularIntegralHolder.holderConst N β * max A 0 :=
    mul_nonneg (SingularIntegralHolder.holderConst_nonneg hβ hβ1) (le_max_right _ _)
  refine ⟨_, hC0, fun g f B M hM hfB hfM hgf => ?_⟩
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hεdef
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεlim : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  let s : ℕ → BoundedSymbol E := fun k =>
    ⟨BMO.truncRiesz η j (ε k), (BMO.contDiff_truncRiesz hη j (hε k)).continuous.measurable, Bs,
      hB (ε k)⟩
  set w : ℕ → E → ℂ := fun k => conv (𝓕⁻ (s k).m) (g : E → ℂ) with hwdef
  -- uniform Hölder bound for the approximants
  have hw : ∀ k x y, ‖w k x - w k y‖ ≤
      SingularIntegralHolder.holderConst N β * max A 0 * M * ‖x - y‖ ^ β := fun k x y => by
    obtain ⟨hd, hK⟩ := hA _ (hε k)
    simp only [hwdef, conv_congr_right hgf]
    refine SingularIntegralHolder.norm_conv_sub_conv_le hN hd
      (integrable_kernel_truncRiesz hη j (hε k)) (le_max_right A 0)
      (fun x hx => (hK x hx).1.trans (by gcongr; exact le_max_left _ _))
      (fun x hx => (hK x hx).2.trans (by gcongr; exact le_max_left _ _))
      (fun R _ => setIntegral_kernel_truncRiesz j _ R) hβ hβ1
      (continuous_of_holder hβ hfM).aestronglyMeasurable hfB hfM x y
  -- the approximants are the truncated multipliers, which tend to `R_j g` in `L²`
  have hwae : ∀ k, w k =ᵐ[volume] (multiplier (s k) g : E → ℂ) := fun k =>
    conv_ae_eq_multiplier_of_schwartz (s k) (truncRieszSchwartz hη j (hε k)) rfl g
  have hlim : Tendsto (fun k => multiplier (s k) g) atTop (𝓝 (BMO.riesz j g)) :=
    tendsto_multiplier s (BMO.rieszSymbol j) (fun k ξ => hB _ ξ)
      (fun ξ => (BMO.tendsto_truncRiesz hη j ξ).comp hεlim) g
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hG : ∀ᵐ x, Tendsto (fun i => w (ns i) x) atTop (𝓝 (BMO.riesz j g x)) := by
    filter_upwards [hns, ae_all_iff.2 fun i => hwae (ns i)] with x hx hx'
    simpa only [hx'] using hx
  obtain ⟨v, hv, hvH⟩ := exists_holder_limit (mul_nonneg hC0 hM) hβ (fun i => hw (ns i)) hG
  exact ⟨v, hv.symm, hvH⟩

end CaffarelliVasseur2010
