import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Extension.Slices

/-!
# A local trace inequality for truncations of the extension

For `θ₀ ∈ L²(ℝᴺ)` and `U = a θ₀* + c` (so that `U(·, z) → u = a θ₀ + c` as `z → 0⁺`), a level
`k`, a cube `B_ρ` and `h, λ > 0` (`trace_le_bulk`):

  `∫_{B_ρ} (u − k)₊² ≤ (1/h + 1/λ) ∫_{B_ρ × (0,h)} (U − k)₊² + λ ∫_{B_ρ × (0,h)} 1_{U>k} |∇U|²`.

Proof, for a.e. `x` (those with `U(x, zₙ) → u(x)` along a fixed sequence `zₙ → 0⁺`): `f = U(x, ·) − k`
is `C¹` on `(0, ∞)` and `d/dz (f₊²) = 2 f₊ f'` (`hasDerivAt_max_sq`), so by the FTC on `[zₙ, s]`
`(u − k)₊² ≤ f₊(s)² + ∫_0^h 2 f₊ |f'|`; then `2 f₊ |f'| ≤ f₊²/λ + λ 1_{f>0} |f'|²`, average in
`s ∈ (0, h)`, and integrate in `x` (Tonelli on the box, `lintegral_openBox`).

This is the "bulk to boundary" direction used twice in Lemma 8.
-/

open MeasureTheory Filter Topology PDEResLib
open scoped ENNReal

open PDEResLib.Laplace (isOpen_lt_snd poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

/-- `d/ds (s₊²) = 2 s₊`. -/
theorem hasDerivAt_max_sq (s : ℝ) : HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have he : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with y hy
      rw [max_eq_right (le_of_lt hy)]; ring
    rw [max_eq_right hs.le, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
    have h1 : |max y 0 ^ 2| ≤ |y| * |y| := by
      rw [abs_of_nonneg (sq_nonneg _), abs_mul_abs_self]
      rcases le_total y 0 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    calc |max y 0 ^ 2| ≤ |y| * |y| := h1
      _ ≤ ε * |y| := mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)
  · have he : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 s] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [max_eq_left (le_of_lt hy)]
    rw [max_eq_left hs.le]
    have := (hasDerivAt_pow 2 s).congr_of_eventuallyEq he
    simpa [mul_comm] using this

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- **Tonelli on the open box**: `∫⁻_{(−ρ,ρ)ᴺ×(0,h)} f = ∫⁻_{x ∈ B_ρ} ∫⁻_{z ∈ (0,h)} f(x, z)`. -/
theorem lintegral_openBox {f : P → ℝ≥0∞} (hf : Measurable f) (ρ h : ℝ) :
    ∫⁻ p in openBox N ρ h, f p = ∫⁻ x in BMO.cube (0 : E) ρ, ∫⁻ z in Set.Ioo (0 : ℝ) h, f (pt x z) := by
  have hT := WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin N)) ℝ
  have hE := (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)).measurableEmbedding
  rw [← hT.setLIntegral_comp_preimage_emb hE]
  have hS : (fun q : E × ℝ => (WithLp.toLp 2 q : P)) ⁻¹' openBox N ρ h =
      BMO.cube (0 : E) ρ ×ˢ Set.Ioo 0 h := by
    ext q; simp [openBox]
  rw [hS, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun q : E × ℝ => f (WithLp.toLp 2 q)) (hf.comp hE.measurable).aemeasurable]
  rfl

/-- The vertical unit vector `(0, 1)` has norm `1`. -/
theorem norm_toLp_zero_one : ‖(WithLp.toLp 2 ((0 : E), (1 : ℝ)) : P)‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp

/-- The integrand `1_{U>k} |∇U|²` of the trace inequality. -/
def gradPart (U : P → ℝ) (k : ℝ) (p : P) : ℝ := if k < U p then ‖fderiv ℝ U p‖ ^ 2 else 0

/-- **The pointwise trace inequality on a vertical line**: for `f` with derivative `f'` on
`(0, ∞)`, continuous there, and `f(zₙ) → f₀` along `zₙ → 0⁺`:
`(f₀)₊² ≤ h⁻¹ ∫_0^h f₊² + λ⁻¹ ∫_0^h f₊² + λ ∫_0^h G` whenever `1_{f>0} f'² ≤ G` on `(0, h)`. -/
theorem line_trace {f f' G : ℝ → ℝ} (hf : ∀ z, 0 < z → HasDerivAt f (f' z) z)
    (hf'c : ContinuousOn f' (Set.Ioi 0)) (hfm : Measurable f) {zs : ℕ → ℝ} (hzs : ∀ n, 0 < zs n)
    (hz0 : Tendsto zs atTop (𝓝 0)) {f₀ : ℝ} (hlim : Tendsto (fun n => f (zs n)) atTop (𝓝 f₀))
    {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam)
    (hG : ∀ z ∈ Set.Ioo (0 : ℝ) h, 0 < f z → f' z ^ 2 ≤ G z) (hG0 : ∀ z, 0 ≤ G z) :
    ENNReal.ofReal (max f₀ 0 ^ 2) ≤
      ENNReal.ofReal (1 / h + 1 / lam) * (∫⁻ z in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (max (f z) 0 ^ 2)) +
        ENNReal.ofReal lam * ∫⁻ z in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (G z) := by
  set L := ENNReal.ofReal (max f₀ 0 ^ 2)
  set F : ℝ → ℝ := fun z => max (f z) 0 ^ 2
  set F' : ℝ → ℝ := fun z => 2 * max (f z) 0 * f' z
  have hF : ∀ z, 0 < z → HasDerivAt F (F' z) z := fun z hz => by
    have := (hasDerivAt_max_sq (f z)).comp z (hf z hz)
    exact this.congr_deriv (by simp only [F']; try ring)
  have hfc : ContinuousOn f (Set.Ioi 0) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hF'c : ContinuousOn F' (Set.Ioi 0) :=
    (continuousOn_const.mul ((continuous_id.max continuous_const).comp_continuousOn hfc)).mul hf'c
  set I := ∫⁻ z in Set.Ioo (0 : ℝ) h, ‖F' z‖ₑ
  -- the FTC bound for every `s ∈ (0, h)`
  have hs : ∀ s ∈ Set.Ioo (0 : ℝ) h, L ≤ ENNReal.ofReal (F s) + I := by
    intro s hs
    have hlimF : Tendsto (fun n => ENNReal.ofReal (F (zs n))) atTop (𝓝 L) := by
      refine ENNReal.tendsto_ofReal ?_
      exact ((hlim.max tendsto_const_nhds).pow 2)
    refine le_of_tendsto hlimF ?_
    filter_upwards [hz0.eventually (gt_mem_nhds hs.1)] with n hn
    have hle : zs n ≤ s := hn.le
    have hsub : Set.uIcc (zs n) s ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hle]; exact fun z hz => (hzs n).trans_le hz.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hF z (hsub hz)) ((hF'c.mono hsub).intervalIntegrable)
    have h1 : F (zs n) ≤ F s + ‖∫ z in zs n..s, F' z‖ := by
      rw [hftc, Real.norm_eq_abs]; linarith [neg_abs_le (F s - F (zs n))]
    calc ENNReal.ofReal (F (zs n)) ≤ ENNReal.ofReal (F s + ‖∫ z in zs n..s, F' z‖) :=
          ENNReal.ofReal_le_ofReal h1
      _ ≤ ENNReal.ofReal (F s) + ‖∫ z in zs n..s, F' z‖ₑ := by
          rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal (F s) + I := by
          gcongr
          rw [intervalIntegral.integral_of_le hle]
          refine (enorm_integral_le_lintegral_enorm _).trans ?_
          exact lintegral_mono_set fun z hz => ⟨(hzs n).trans hz.1, hz.2.trans_lt hs.2⟩
  -- AM–GM inside `I`
  have hI : I ≤ ENNReal.ofReal (1 / lam) * (∫⁻ z in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (F z)) +
      ENNReal.ofReal lam * ∫⁻ z in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (G z) := by
    have hFm : Measurable fun z => ENNReal.ofReal (F z) :=
      ((hfm.max measurable_const).pow_const 2).ennreal_ofReal
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (hFm.const_mul _)]
    refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
    have hl' : 0 ≤ 1 / lam := (one_div_pos.2 hlam).le
    rw [← ENNReal.ofReal_mul hl', ← ENNReal.ofReal_mul hlam.le,
      ← ENNReal.ofReal_add (mul_nonneg hl' (sq_nonneg _)) (mul_nonneg hlam.le (hG0 z)), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [F, F', Real.norm_eq_abs]
    rcases le_or_gt (f z) 0 with hf0 | hf0
    · rw [max_eq_right hf0]; simp only [mul_zero, zero_mul, abs_zero]
      exact add_nonneg (mul_nonneg hl' (by positivity)) (mul_nonneg hlam.le (hG0 z))
    · rw [max_eq_left hf0.le]
      have hG' := hG z hz hf0
      have key : 2 * (f z * |f' z|) ≤ f z ^ 2 / lam + lam * f' z ^ 2 := by
        rw [div_add' _ _ _ hlam.ne', le_div_iff₀ hlam]
        have h1 := sq_nonneg (f z - lam * |f' z|)
        have h3 : lam ^ 2 * |f' z| ^ 2 = lam ^ 2 * f' z ^ 2 := by rw [sq_abs]
        nlinarith [h1, h3]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hf0]
      calc 2 * f z * |f' z| = 2 * (f z * |f' z|) := by ring
        _ ≤ f z ^ 2 / lam + lam * f' z ^ 2 := key
        _ ≤ 1 / lam * f z ^ 2 + lam * G z := by
            rw [one_div_mul_eq_div]; gcongr
  -- average over `s ∈ (0, h)`
  have hav : L * ENNReal.ofReal h ≤ (∫⁻ z in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (F z)) +
      I * ENNReal.ofReal h := by
    calc L * ENNReal.ofReal h = ∫⁻ _ in Set.Ioo (0 : ℝ) h, L := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      _ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) h, (ENNReal.ofReal (F s) + I) :=
          setLIntegral_mono' measurableSet_Ioo hs
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo, sub_zero]
  have hh' : ENNReal.ofReal h * ENNReal.ofReal (1 / h) = 1 := by
    rw [← ENNReal.ofReal_mul hh.le, mul_one_div_cancel hh.ne', ENNReal.ofReal_one]
  have hL : L ≤ ENNReal.ofReal (1 / h) * (∫⁻ z in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (F z)) + I := by
    calc L = L * ENNReal.ofReal h * ENNReal.ofReal (1 / h) := by rw [mul_assoc, hh', mul_one]
      _ ≤ ((∫⁻ z in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (F z)) + I * ENNReal.ofReal h) *
          ENNReal.ofReal (1 / h) := by gcongr
      _ = _ := by rw [add_mul, mul_assoc, hh', mul_one, mul_comm]
  refine hL.trans ((add_le_add le_rfl hI).trans (le_of_eq ?_))
  rw [← add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- `U = aθ₀* + c` is `C¹` on the half-space. -/
theorem contDiffOn_affine_poissonExt {θ₀ : E → ℝ} (hθ : MemLp θ₀ 2) (a c : ℝ) :
    ContDiffOn ℝ 1 (fun q : P => a * poissonExtension θ₀ q + c) (upperHalfSpace E) := fun p hp =>
  ((contDiffAt_const.mul (contDiffAt_poissonExt hθ hp)).add contDiffAt_const).contDiffWithinAt

/-- **Local trace inequality** for `U = aθ₀* + c`:
`∫_{B_ρ} (u − k)₊² ≤ (1/h + 1/λ) ∫_{B_ρ×(0,h)} (U − k)₊² + λ ∫_{B_ρ×(0,h)} 1_{U>k} |∇U|²`. -/
theorem trace_le_bulk {θ₀ : E → ℝ} (hθ : MemLp θ₀ 2) (hθm : Measurable θ₀) (a c k : ℝ)
    {ρ h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) :
    ∫⁻ x in BMO.cube (0 : E) ρ, ENNReal.ofReal (max (a * θ₀ x + c - k) 0 ^ 2) ≤
      ENNReal.ofReal (1 / h + 1 / lam) * (∫⁻ p in openBox N ρ h,
          ENNReal.ofReal (max (a * poissonExtension θ₀ p + c - k) 0 ^ 2)) +
        ENNReal.ofReal lam * ∫⁻ p in openBox N ρ h,
          ENNReal.ofReal (gradPart (fun q => a * poissonExtension θ₀ q + c) k p) := by
  set U : P → ℝ := fun q => a * poissonExtension θ₀ q + c
  have hH : IsOpen (upperHalfSpace E) := isOpen_lt_snd 0
  have hUc := contDiffOn_affine_poissonExt hθ a c
  have hUm : Measurable U := ((measurable_poissonExt_of_measurable hθm).const_mul a).add_const c
  have hDc : ContinuousOn (fderiv ℝ U) (upperHalfSpace E) := hUc.continuousOn_fderiv_of_isOpen hH
      le_rfl
  have hptc : ∀ x : E, Continuous fun z : ℝ => pt x z := fun x => by unfold pt; fun_prop
  have hmaps : ∀ x : E, Set.MapsTo (fun z : ℝ => pt x z) (Set.Ioi 0) (upperHalfSpace E) :=
    fun x z hz => hz
  -- the a.e. boundary values
  obtain ⟨zs, hzs, hz0, hae⟩ := exists_seq_poissonExt_tendsto_ae hθ
  have hF1 : Measurable fun p => ENNReal.ofReal (max (a * poissonExtension θ₀ p + c - k) 0 ^ 2) :=
    (((hUm.sub_const k).max measurable_const).pow_const 2).ennreal_ofReal
  have hF2 : Measurable fun p => ENNReal.ofReal (gradPart U k p) := by
    unfold gradPart
    exact (Measurable.ite (measurableSet_lt measurable_const hUm)
      ((measurable_fderiv ℝ U).norm.pow_const 2) measurable_const).ennreal_ofReal
  have hpt2 : Measurable fun q : E × ℝ => pt q.1 q.2 := by unfold pt; fun_prop
  rw [lintegral_openBox hF1, lintegral_openBox hF2]
  have hm1 : Measurable fun x : E => ∫⁻ z in Set.Ioo (0 : ℝ) h,
      ENNReal.ofReal (max (a * poissonExtension θ₀ (pt x z) + c - k) 0 ^ 2) :=
    (hF1.comp hpt2).lintegral_prod_right'
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (hm1.const_mul _)]
  refine lintegral_mono_ae ((ae_restrict_of_ae hae).mono fun x hx => ?_)
  -- the vertical line through `x`
  set f : ℝ → ℝ := fun z => U (pt x z) - k
  set f' : ℝ → ℝ := fun z => fderiv ℝ U (pt x z) (WithLp.toLp 2 (0, 1))
  have hf : ∀ z, 0 < z → HasDerivAt f (f' z) z := fun z hz => by
    have hd : DifferentiableAt ℝ U (pt x z) :=
      (hUc.differentiableOn one_ne_zero _ (hmaps x hz)).differentiableAt (hH.mem_nhds (hmaps x hz))
    exact (hd.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_toLp_snd x z)).sub_const k
  have hf'c : ContinuousOn f' (Set.Ioi 0) :=
    ((hDc.comp (hptc x).continuousOn (hmaps x)).clm_apply continuousOn_const)
  have hfm : Measurable f := (hUm.comp (hptc x).measurable).sub_const k
  have hlim : Tendsto (fun n => f (zs n)) atTop (𝓝 (a * θ₀ x + c - k)) :=
    ((hx.const_mul a).add_const c).sub_const k
  have hG : ∀ z ∈ Set.Ioo (0 : ℝ) h, 0 < f z → f' z ^ 2 ≤ gradPart U k (pt x z) := by
    intro z hz hfz
    have hkU : k < U (pt x z) := by simp only [f] at hfz; linarith
    simp only [gradPart, if_pos hkU, f']
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ U (pt x z) (WithLp.toLp 2 (0, 1))‖
        ≤ ‖fderiv ℝ U (pt x z)‖ * ‖(WithLp.toLp 2 ((0 : E), (1 : ℝ)) : P)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ U (pt x z)‖ := by rw [norm_toLp_zero_one, mul_one]
  have hG0 : ∀ z, 0 ≤ gradPart U k (pt x z) := fun z => by
    unfold gradPart; split_ifs <;> positivity
  exact line_trace hf hf'c hfm hzs hz0 hlim hh hlam hG hG0

end CaffarelliVasseur2010
