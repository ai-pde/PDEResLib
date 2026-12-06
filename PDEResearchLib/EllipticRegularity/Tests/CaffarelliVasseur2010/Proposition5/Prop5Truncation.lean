import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Extension
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Proposition5.Prop5Trace

/-!
# Proposition 5, step (b): the trace inequality for the truncations `η (θ* − k)₊`

For `θ₀ ∈ L²(ℝᴺ)`, `N ≥ 2`, `Θ = θ₀*` its harmonic extension, a `C¹_c` cutoff `η` and a level `k`
(`eLpNorm_trunc_sq_le`):

  `‖η(·, 0) (θ₀ − k)₊‖²_{L^{2N/(N−1)}} ≤ C (∫_{z>0} |∇(η (Θ − k)₊)|² + ∫_{z>0} |∇η|² (Θ − k)₊²)`.

The `C¹_c` trace inequality (`Prop5Trace`) does not apply to `η (Θ − k)₊` directly: the truncation
is only Lipschitz and `Θ` is smooth only for `z > 0`. We apply it to

  `V(x, z) = ψ(z) η(x, z + δ) φ_c(Θ(x, z + δ) − k)`,   `φ_c(s) = φ(c s)/c`, `φ = ∫₀ˢ smoothTransition`,

a `C¹` regularization of `s₊` (`|φ_c(s) − s₊| ≤ 1/c`, `0 ≤ φ_c' ≤ 1_{s>0}`), shifted up by `δ` and
cut off below `z = −δ/2` by `ψ`. On `z > 0`, `|∇V|² ≤ 2 |∇(η(Θ−k)₊)|² + 8 |∇η|²(Θ−k)₊²` at the shifted
point, and the shift only shrinks the half-space integral. Letting `δ → 0` along a sequence on which
`Θ(·, δ) → θ₀` a.e. and `c → ∞`, Fatou's lemma for `L^q` norms gives the claim. The constant `C`
does not depend on `θ₀`, `η`, `k`.
-/

open MeasureTheory PDEResLib Filter Topology Set
open scoped ENNReal

open PDEResLib.Laplace (harmonicOnNhd_poissonExtension isOpen_lt_snd poissonExtension
  tendsto_poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

/-! ### A `C¹` regularization of `s ↦ s₊` -/

/-- `softPos s = ∫₀ˢ smoothTransition`: `C¹`, `0` for `s ≤ 0`, between `s − 1` and `s₊`. -/
def softPos (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, Real.smoothTransition r

/-- `softPos' = smoothTransition`. -/
theorem hasDerivAt_softPos (s : ℝ) : HasDerivAt softPos (Real.smoothTransition s) s :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt

/-- `softPos` is `C¹`. -/
theorem contDiff_softPos : ContDiff ℝ 1 softPos := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_softPos s).differentiableAt, ?_⟩
  rw [show deriv softPos = Real.smoothTransition from funext fun s => (hasDerivAt_softPos s).deriv]
  exact Real.smoothTransition.continuous

/-- `softPos s = 0` for `s ≤ 0`. -/
theorem softPos_of_nonpos {s : ℝ} (hs : s ≤ 0) : softPos s = 0 := by
  rw [softPos, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
    intervalIntegral.integral_zero]
  intro r hr
  rw [uIcc_of_ge hs] at hr
  exact Real.smoothTransition.zero_of_nonpos hr.2

/-- `softPos ≥ 0`. -/
theorem softPos_nonneg (s : ℝ) : 0 ≤ softPos s := by
  rcases le_total s 0 with hs | hs
  · rw [softPos_of_nonpos hs]
  · exact intervalIntegral.integral_nonneg hs fun r _ => Real.smoothTransition.nonneg r

/-- `softPos s ≤ s₊`. -/
theorem softPos_le (s : ℝ) : softPos s ≤ max s 0 := by
  rcases le_total s 0 with hs | hs
  · rw [softPos_of_nonpos hs]; exact le_max_right _ _
  · calc softPos s ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hs
            (Real.smoothTransition.continuous.intervalIntegrable _ _) intervalIntegrable_const
            fun r _ => Real.smoothTransition.le_one r
      _ = s := by simp
      _ ≤ _ := le_max_left _ _

/-- `s − 1 ≤ softPos s`. -/
theorem sub_one_le_softPos (s : ℝ) : s - 1 ≤ softPos s := by
  rcases le_total s 1 with hs | hs
  · linarith [softPos_nonneg s]
  · have h := intervalIntegral.integral_add_adjacent_intervals
      (Real.smoothTransition.continuous.intervalIntegrable (μ := volume) 0 1)
      (Real.smoothTransition.continuous.intervalIntegrable 1 s)
    have h1 : ∫ r in (1 : ℝ)..s, Real.smoothTransition r = s - 1 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)), intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      intro r hr
      rw [uIcc_of_le hs] at hr
      exact Real.smoothTransition.one_of_one_le hr.1
    have h0 := softPos_nonneg 1
    rw [softPos] at h0 ⊢
    linarith

/-- `|φ(c s)/c − s₊| ≤ 1/c`. -/
theorem abs_softPos_div_sub_le {c : ℝ} (hc : 0 < c) (s : ℝ) :
    |softPos (c * s) / c - max s 0| ≤ 1 / c := by
  have h1 := softPos_le (c * s)
  have h2 := sub_one_le_softPos (c * s)
  have h3 := softPos_nonneg (c * s)
  replace h1 : softPos (c * s) ≤ c * max s 0 := by rwa [mul_max_of_nonneg _ _ hc.le, mul_zero]
  have k1 : softPos (c * s) / c ≤ max s 0 := by rw [div_le_iff₀ hc]; linarith
  have k2 : max s 0 - 1 / c ≤ softPos (c * s) / c := by
    rw [le_div_iff₀ hc, sub_mul, one_div_mul_cancel hc.ne']
    rcases le_total s 0 with hs | hs
    · rw [max_eq_right hs]; linarith
    · rw [max_eq_left hs]; linarith
  exact abs_le.2 ⟨by linarith, by linarith [one_div_pos.2 hc]⟩

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### The approximants -/

/-- The vertical vector `(0, δ)`. -/
def vert (δ : ℝ) : P := WithLp.toLp 2 (0, δ)

/-- `W = η φ_c(Θ − k)`, the regularized truncation. -/
def softTrunc (η Θ : P → ℝ) (k c : ℝ) (p : P) : ℝ := η p * (softPos (c * (Θ p - k)) / c)

/-- `V(p) = ψ_δ(z) W(p + (0, δ))`, with `ψ_δ(z) = smoothTransition(2z/δ + 1)`. -/
def truncApprox (η Θ : P → ℝ) (k c δ : ℝ) (p : P) : ℝ :=
  Real.smoothTransition (2 * (WithLp.ofLp p).2 / δ + 1) * softTrunc η Θ k c (p + vert δ)

/-- `pt x z + (0, δ) = pt x (z + δ)`. -/
theorem pt_add_vert (x : E) (z δ : ℝ) : pt x z + vert δ = pt x (z + δ) := by
  simp [pt, vert, ← WithLp.toLp_add]

/-- The trace of the approximant: `V(x, 0) = W(x, δ)`. -/
theorem truncApprox_pt_zero (η Θ : P → ℝ) (k c δ : ℝ) (x : E) :
    truncApprox η Θ k c δ (pt x 0) = softTrunc η Θ k c (pt x δ) := by
  rw [truncApprox, pt_add_vert, zero_add]
  simp [pt, Real.smoothTransition.one]

/-- The derivative of `W = η φ_c(Θ − k)` where `Θ` is differentiable. -/
theorem hasFDerivAt_softTrunc {η Θ : P → ℝ} {k c : ℝ} (hη : ContDiff ℝ 1 η) (hc : 0 < c) {p : P}
    (hΘ : DifferentiableAt ℝ Θ p) :
    HasFDerivAt (softTrunc η Θ k c) ((softPos (c * (Θ p - k)) / c) • fderiv ℝ η p +
      (η p * Real.smoothTransition (c * (Θ p - k))) • fderiv ℝ Θ p) p := by
  have hin : HasFDerivAt (fun q => softPos (c * (Θ q - k)) / c)
      (c⁻¹ • (Real.smoothTransition (c * (Θ p - k)) • (c • fderiv ℝ Θ p))) p := by
    have := (hasDerivAt_softPos (c * (Θ p - k))).comp_hasFDerivAt p
      ((hΘ.hasFDerivAt.sub_const k).const_mul c)
    simpa only [div_eq_inv_mul, Function.comp_def] using this.const_mul c⁻¹
  refine ((hη.differentiable one_ne_zero p).hasFDerivAt.mul hin).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Pointwise: `|∇W|² ≤ 2 |∇(η (Θ − k)₊)|² + 8 |∇η|² (Θ − k)₊²`. -/
theorem norm_sq_le_trunc {k c : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : F)
    (e θ : ℝ) (hc : 0 < c) :
    ‖(softPos (c * (θ - k)) / c) • a + (e * Real.smoothTransition (c * (θ - k))) • b‖ ^ 2 ≤
      2 * ‖max (θ - k) 0 • a + (if k < θ then e else 0) • b‖ ^ 2 + 8 * (‖a‖ ^ 2 * max (θ - k) 0 ^ 2) := by
  by_cases hk : k < θ
  · rw [if_pos hk]
    set m := max (θ - k) 0
    have hm : 0 ≤ m := le_max_right _ _
    have h1 : ‖(softPos (c * (θ - k)) / c) • a‖ ≤ ‖m • a‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg (softPos_nonneg _) hc.le),
        Real.norm_of_nonneg hm]
      gcongr
      have := abs_le.1 (abs_softPos_div_sub_le hc (θ - k))
      have h' : softPos (c * (θ - k)) ≤ c * m := by
        rw [mul_max_of_nonneg _ _ hc.le, mul_zero]; exact softPos_le _
      rw [div_le_iff₀ hc]; linarith
    have h2 : ‖(e * Real.smoothTransition (c * (θ - k))) • b‖ ≤ ‖e • b‖ := by
      rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)
    have h3 : ‖e • b‖ ≤ ‖m • a + e • b‖ + ‖m • a‖ := by
      simpa using norm_sub_le (m • a + e • b) (m • a)
    have h4 : ‖m • a‖ ^ 2 = ‖a‖ ^ 2 * m ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hm]; ring
    have h5 := norm_add_le ((softPos (c * (θ - k)) / c) • a)
      ((e * Real.smoothTransition (c * (θ - k))) • b)
    rw [← h4]
    have hX : ‖(softPos (c * (θ - k)) / c) • a + (e * Real.smoothTransition (c * (θ - k))) • b‖ ≤
        2 * ‖m • a‖ + ‖m • a + e • b‖ := by linarith
    calc _ ≤ (2 * ‖m • a‖ + ‖m • a + e • b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
      _ ≤ _ := by nlinarith [sq_nonneg (2 * ‖m • a‖ - ‖m • a + e • b‖)]
  · have hs : c * (θ - k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
    rw [softPos_of_nonpos hs, Real.smoothTransition.zero_of_nonpos hs]
    simp only [zero_div, zero_smul, mul_zero, add_zero, norm_zero]
    rw [sq (0 : ℝ), mul_zero]
    positivity

/-- `V` is `C¹` when `Θ` is `C¹` on the open half-space. -/
theorem contDiff_truncApprox {η Θ : P → ℝ} {k c δ : ℝ} (hη : ContDiff ℝ 1 η)
    (hΘ : ∀ p ∈ upperHalfSpace E, ContDiffAt ℝ 1 Θ p) (hδ : 0 < δ) :
    ContDiff ℝ 1 (truncApprox η Θ k c δ) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hz : ContDiff ℝ 1 (fun q : P => (WithLp.ofLp q).2) := contDiff_snd.comp WithLp.contDiff_ofLp
  by_cases hp : -δ < (WithLp.ofLp p).2
  · have hsh : ContDiffAt ℝ 1 (fun q : P => Θ (q + vert δ)) p := by
      refine (hΘ _ ?_).comp p (contDiffAt_id.add contDiffAt_const)
      change 0 < (WithLp.ofLp (p + vert δ)).2
      simp only [vert, WithLp.ofLp_add, Prod.snd_add]
      linarith
    have hsp := contDiff_softPos
    unfold truncApprox softTrunc
    have hηs : ContDiffAt ℝ 1 (fun q : P => η (q + vert δ)) p :=
      (hη.comp (contDiff_id.add contDiff_const)).contDiffAt
    have hψ : ContDiffAt ℝ 1 (fun q : P => Real.smoothTransition (2 * (WithLp.ofLp q).2 / δ + 1)) p :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hz).div_const δ |>.add
        contDiff_const)).contDiffAt
    exact hψ.mul (hηs.mul ((hsp.contDiffAt.comp p (contDiffAt_const.mul
      (hsh.sub contDiffAt_const))).div_const c))
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : P | (WithLp.ofLp q).2 < -δ / 2} :=
      isOpen_lt hz.continuous continuous_const
    filter_upwards [hopen.mem_nhds (show (WithLp.ofLp p).2 < -δ / 2 by linarith)] with q hq
    have : 2 * (WithLp.ofLp q).2 / δ + 1 ≤ 0 := by
      rw [show 2 * (WithLp.ofLp q).2 / δ + 1 = (2 * (WithLp.ofLp q).2 + δ) / δ by field_simp]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [show _ from hq]) hδ.le
    rw [truncApprox, Real.smoothTransition.zero_of_nonpos this, zero_mul]

/-- `V` has compact support. -/
theorem hasCompactSupport_truncApprox {η Θ : P → ℝ} {k c δ : ℝ} (hηc : HasCompactSupport η) :
    HasCompactSupport (truncApprox η Θ k c δ) := by
  refine (hηc.comp_homeomorph (Homeomorph.addRight (vert δ))).mono' fun p hp => subset_tsupport _ ?_
  intro h
  apply hp
  simp only [Homeomorph.coe_addRight, Function.comp_apply] at h
  simp [truncApprox, softTrunc, h]

/-- On `z > 0`, `∇V(p) = ∇W(p + (0, δ))`. -/
theorem fderiv_truncApprox {η Θ : P → ℝ} {k c δ : ℝ} (hδ : 0 < δ) {p : P} (hp : p ∈ upperHalfSpace
    E) :
    fderiv ℝ (truncApprox η Θ k c δ) p = fderiv ℝ (softTrunc η Θ k c) (p + vert δ) := by
  rw [← fderiv_comp_add_right]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_lt_snd («E» := E) 0).mem_nhds hp] with q hq
  have : 1 ≤ 2 * (WithLp.ofLp q).2 / δ + 1 := by
    have : 0 ≤ 2 * (WithLp.ofLp q).2 / δ := div_nonneg (by linarith [show _ from hq]) hδ.le
    linarith
  rw [truncApprox, Real.smoothTransition.one_of_one_le this, one_mul]

/-- Shifting up does not increase a half-space integral: `∫_{z>0} f(p + (0,δ)) ≤ ∫_{z>0} f`. -/
theorem setLIntegral_shift_le {δ : ℝ} (hδ : 0 < δ) (f : P → ℝ≥0∞) :
    ∫⁻ p in upperHalfSpace E, f (p + vert δ) ≤ ∫⁻ p in upperHalfSpace E, f p := by
  have hH : MeasurableSet (upperHalfSpace E) := (isOpen_lt_snd 0).measurableSet
  set G := (upperHalfSpace E).indicator f
  calc ∫⁻ p in upperHalfSpace E, f (p + vert δ) = ∫⁻ p in upperHalfSpace E, G (p + vert δ) := by
        refine setLIntegral_congr_fun hH fun p hp => (indicator_of_mem ?_ f).symm
        change 0 < (WithLp.ofLp (p + vert δ)).2
        have : 0 < (WithLp.ofLp p).2 := hp
        simp only [vert, WithLp.ofLp_add, Prod.snd_add]
        linarith
    _ ≤ ∫⁻ p, G (p + vert δ) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, G p := lintegral_add_right_eq_self G (vert δ)
    _ = _ := lintegral_indicator hH f

/-! ### The harmonic extension on the half-space -/

/-- `Θ = θ₀*` is `C¹` on the open half-space (it is harmonic there). -/
theorem contDiffAt_poissonExt {θ₀ : E → ℝ} (hθ : MemLp θ₀ 2 volume) {p : P}
    (hp : p ∈ upperHalfSpace E) : ContDiffAt ℝ 1 (poissonExtension θ₀) p :=
  (harmonicOnNhd_poissonExtension hθ p hp).1.of_le (by norm_num)

/-- The horizontal slices `x ↦ Θ(x, z)` are continuous (`Θ = 0` for `z ≤ 0`). -/
theorem continuous_poissonExt_slice {θ₀ : E → ℝ} (hθ : MemLp θ₀ 2 volume) (z : ℝ) :
    Continuous fun x : E => poissonExtension θ₀ (pt x z) := by
  have hpt : Continuous fun x : E => pt x z := by unfold pt; fun_prop
  by_cases hz : 0 < z
  · refine continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := poissonExtension θ₀)
      (contDiffAt_poissonExt hθ (show 0 < (WithLp.ofLp (pt x z)).2 from hz)).continuousAt
      hpt.continuousAt
  · have : (fun x : E => poissonExtension θ₀ (pt x z)) = fun _ => 0 :=
      funext fun x => by simp [poissonExtension, pt, hz]
    rw [this]; exact continuous_const

/-- `|∇η|² (Θ − k)₊²` is a.e.-measurable on the half-space. -/
theorem aemeasurable_cutoffGradSq {θ₀ : E → ℝ} (hθ : MemLp θ₀ 2 volume) (η : P → ℝ) (k : ℝ) :
    AEMeasurable (fun p => ENNReal.ofReal (cutoffGradSq η (poissonExtension θ₀) k p))
      (volume.restrict (upperHalfSpace E)) := by
  have hΘ : AEMeasurable (poissonExtension θ₀) (volume.restrict (upperHalfSpace E)) :=
    ContinuousOn.aemeasurable (fun p hp => (contDiffAt_poissonExt hθ hp).continuousAt.continuousWithinAt)
      (isOpen_lt_snd 0).measurableSet
  have hD := (measurable_fderiv ℝ η).norm.pow_const 2
  unfold cutoffGradSq
  exact (hD.aemeasurable.mul (((hΘ.sub_const k).max aemeasurable_const).pow_const 2)).ennreal_ofReal

/-! ### The trace inequality for truncations -/

/-- **Trace + Sobolev for truncations**: for `θ₀ ∈ L²`, a `C¹_c` cutoff `η` and a level `k`,
`‖η(·,0)(θ₀ − k)₊‖²_{L^{2N/(N−1)}} ≤ C (∫_{z>0} |∇(η(θ₀* − k)₊)|² + ∫_{z>0} |∇η|²(θ₀* − k)₊²)`. -/
theorem eLpNorm_trunc_sq_le (hN : 2 ≤ N) : ∃ C : ℝ, 0 < C ∧ ∀ θ₀ : E → ℝ, MemLp θ₀ 2 volume →
    ∀ η : P → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → ∀ k : ℝ,
      eLpNorm (fun x => η (pt x 0) * max (θ₀ x - k) 0) (traceExp N) volume ^ 2 ≤
        ENNReal.ofReal C *
          ((∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (poissonExtension θ₀) k p)) +
            ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension θ₀) k p))
                := by
  obtain ⟨C₁, hC₁, hT⟩ := eLpNorm_trace_sq_le hN
  refine ⟨8 * C₁, by positivity, fun θ₀ hθ η hη hηc k => ?_⟩
  set Θ := poissonExtension θ₀
  have hH : MeasurableSet (upperHalfSpace E) := (isOpen_lt_snd 0).measurableSet
  set A := ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η Θ k p)
  set B := ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η Θ k p)
  set R := ENNReal.ofReal (8 * C₁) * (A + B)
  have hΘ : ∀ p ∈ upperHalfSpace E, ContDiffAt ℝ 1 Θ p := fun p hp => contDiffAt_poissonExt hθ hp
  -- the energy of `W = η φ_c(Θ − k)`
  have hW : ∀ c, 0 < c →
      ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ (softTrunc η Θ k c) p‖ₑ ^ 2 ≤ 2 * A + 8 * B := by
    intro c hc
    calc _ ≤ ∫⁻ p in upperHalfSpace E, (2 * ENNReal.ofReal (truncGradSq η Θ k p) +
          8 * ENNReal.ofReal (cutoffGradSq η Θ k p)) := by
          refine setLIntegral_mono' hH fun p hp => ?_
          have h1 : 0 ≤ truncGradSq η Θ k p := by unfold truncGradSq; positivity
          have h2 : 0 ≤ cutoffGradSq η Θ k p := by unfold cutoffGradSq; positivity
          rw [(hasFDerivAt_softTrunc hη hc ((hΘ p hp).differentiableAt one_ne_zero)).fderiv,
            ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          calc _ ≤ ENNReal.ofReal (2 * truncGradSq η Θ k p + 8 * cutoffGradSq η Θ k p) :=
                ENNReal.ofReal_le_ofReal (norm_sq_le_trunc _ _ _ _ hc)
            _ = _ := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
                norm_num
      _ = 2 * A + 8 * B := by
          rw [lintegral_add_right' _ ((aemeasurable_cutoffGradSq hθ η k).const_mul 8),
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  -- each approximant `V` satisfies the bound `R`
  have hV : ∀ c δ, 0 < c → 0 < δ →
      eLpNorm (fun x => truncApprox η Θ k c δ (pt x 0)) (traceExp N) volume ^ 2 ≤ R := by
    intro c δ hc hδ
    calc _ ≤ ENNReal.ofReal C₁ *
          ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ (truncApprox η Θ k c δ) p‖ₑ ^ 2 :=
          hT _ (contDiff_truncApprox hη hΘ hδ) (hasCompactSupport_truncApprox hηc)
      _ = ENNReal.ofReal C₁ *
          ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ (softTrunc η Θ k c) (p + vert δ)‖ₑ ^ 2 := by
          congr 1
          exact setLIntegral_congr_fun hH fun p hp => by rw [fderiv_truncApprox hδ hp]
      _ ≤ ENNReal.ofReal C₁ * (2 * A + 8 * B) := by
          gcongr; exact (setLIntegral_shift_le hδ _).trans (hW c hc)
      _ ≤ ENNReal.ofReal C₁ * (8 * (A + B)) := by
          gcongr; rw [mul_add]; gcongr; norm_num
      _ = ENNReal.ofReal (8 * C₁) * (A + B) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
  -- a sequence `δᵢ → 0⁺` along which `Θ(·, δᵢ) → θ₀` a.e.
  have hmeas : ∀ z, AEStronglyMeasurable (fun x => Θ (pt x z)) volume :=
    fun z => (continuous_poissonExt_slice hθ z).aestronglyMeasurable
  obtain ⟨δs, hδs, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (f := fun z x => Θ (pt x z)) hmeas hθ.1
    (tendsto_poissonExtension hθ ENNReal.ofNat_ne_top)).exists_seq_tendsto_ae'
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hδs.eventually self_mem_nhdsWithin)
  set δ' : ℕ → ℝ := fun i => δs (i + i₀)
  have hδ'pos : ∀ i, 0 < δ' i := fun i => hi₀ _ (by omega)
  have hδ'0 : Tendsto δ' atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat i₀).2 hδs).mono_right nhdsWithin_le_nhds
  -- `V_i(·, 0) → η(·, 0)(θ₀ − k)₊` a.e.
  have hlim : ∀ᵐ x, Tendsto (fun i : ℕ => truncApprox η Θ k ((i : ℝ) + 1) (δ' i) (pt x 0)) atTop
      (𝓝 (η (pt x 0) * max (θ₀ x - k) 0)) := by
    filter_upwards [hae] with x hx
    have hx' : Tendsto (fun i => Θ (pt x (δ' i))) atTop (𝓝 (θ₀ x)) :=
      (tendsto_add_atTop_iff_nat (f := fun i => Θ (pt x (δs i))) i₀).2 hx
    simp only [truncApprox_pt_zero, softTrunc]
    refine Tendsto.mul ((hη.continuous.tendsto _).comp ?_) ?_
    · have : Continuous fun z : ℝ => pt x z := by unfold pt; fun_prop
      exact (this.tendsto 0).comp hδ'0
    · refine ((hx'.sub_const k).max tendsto_const_nhds).congr_dist (squeeze_zero
        (fun _ => dist_nonneg) (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [dist_comm, Real.dist_eq]
      exact abs_softPos_div_sub_le (by positivity) _
  -- Fatou
  have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := traceExp N)
    (fun i => ((contDiff_truncApprox (c := (i : ℝ) + 1) (k := k) hη hΘ (hδ'pos i)).continuous.comp
      (by unfold pt; fun_prop : Continuous fun x : E => pt x 0)).aestronglyMeasurable) _ hlim
  have hb : ∀ i : ℕ, eLpNorm (fun x => truncApprox η Θ k ((i : ℝ) + 1) (δ' i) (pt x 0))
      (traceExp N) volume ≤ R ^ (1 / 2 : ℝ) := fun i => by
    rw [← ENNReal.pow_rpow_inv_natCast two_ne_zero (eLpNorm _ _ _), Nat.cast_ofNat, ← one_div]
    exact ENNReal.rpow_le_rpow (hV _ _ (by positivity) (hδ'pos i)) (by norm_num)
  have hg := hfat.trans (liminf_le_of_frequently_le' (Frequently.of_forall hb))
  calc _ ≤ (R ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = R := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

end CaffarelliVasseur2010
