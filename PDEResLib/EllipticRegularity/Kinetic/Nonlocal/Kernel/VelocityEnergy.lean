import PDEResLib.EllipticRegularity.Kinetic.Equation.Mollification
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.MeasureTheory.Lp.LpTensorProduct

/-!
# The fractional energy in the velocity variable

For a function `F(t, x, v)` the difference quotients `|w|^{-(d/2+s)} (F(t, x, v + w) - F(t, x, v))`
form a function on `Phase d × ℝᵈ`. Its `L²` norm is the Gagliardo seminorm of order `s` in `v`,
integrated in `(t, x)`. Left translations of the Galilean group act on it by measure preserving
maps, so mollification converges in this norm.

## Main definitions

* `velocityQuotient s F`, `velocityNorm s F`: the difference quotients, and the norm of
  `L²_{t,x} Hˢ_v`. The norm is infinite if `F` is not measurable.

## Main results

* `exists_velocityNorm_mul_le`: multiplication by test functions is bounded.
* `velocityNorm_integral_le`: Minkowski's integral inequality.
* `tendsto_velocityNorm_comp`: composition with Lipschitz functions is continuous.
* `tendsto_velocityNorm_mollify_sub`, `tendsto_velocityNorm_convolution_sub`: mollification
  converges, for the group and for the additive structure.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff NNReal Convolution

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s : ℝ} {F G : Phase d → ℝ}

/-- The increment `(0, 0, w)` in the velocity variable. -/
def jump (w : EuclideanSpace ℝ (Fin d)) : Phase d := (0, 0, w)

/-- The difference quotient of order `s` in the velocity variable, as a function of the point and
the increment. -/
def velocityQuotient (s : ℝ) (F : Phase d → ℝ) (q : Phase d × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖q.2‖ ^ (-(d / 2 + s)) * (F (q.1 + jump q.2) - F q.1)

/-- The norm of `L²_{t,x} Hˢ_v`. -/
def velocityNorm (s : ℝ) (F : Phase d → ℝ) : ℝ≥0∞ :=
  eLpNorm F 2 volume + eLpNorm (velocityQuotient s F) 2 volume

/-- Difference quotients of sums. -/
theorem velocityQuotient_add : velocityQuotient s (F + G) =
    velocityQuotient s F + velocityQuotient s G := by
  funext q; simp only [velocityQuotient, Pi.add_apply]; ring

/-- Difference quotients of differences. -/
theorem velocityQuotient_sub : velocityQuotient s (F - G) =
    velocityQuotient s F - velocityQuotient s G := by
  funext q; simp only [velocityQuotient, Pi.sub_apply]; ring

/-- Difference quotients of multiples. -/
theorem velocityQuotient_const_smul (c : ℝ) (F : Phase d → ℝ) :
    velocityQuotient s (c • F) = c • velocityQuotient s F := by
  funext q; simp only [velocityQuotient, Pi.smul_apply, smul_eq_mul]; ring

/-- The product rule for difference quotients. -/
theorem velocityQuotient_mul (F G : Phase d → ℝ) : velocityQuotient s (fun z ↦ F z * G z) =
    (fun q ↦ F (q.1 + jump q.2) * velocityQuotient s G q) +
      fun q ↦ velocityQuotient s F q * G q.1 := by
  funext q; simp only [velocityQuotient, Pi.add_apply]; ring

/-- The increment depends continuously on the velocity. -/
@[fun_prop]
theorem continuous_jump : Continuous (jump : EuclideanSpace ℝ (Fin d) → Phase d) := by
  unfold jump; fun_prop

/-- The shear `(z, w) ↦ (z + (0, 0, w), w)` preserves the Lebesgue measure. -/
theorem measurePreserving_add_jump : MeasurePreserving
    (fun q : Phase d × EuclideanSpace ℝ (Fin d) ↦ (q.1 + jump q.2, q.2)) volume volume :=
  (Measure.measurePreserving_swap.comp ((MeasurePreserving.id volume).skew_product
    (g := fun w z ↦ z + jump w) (Continuous.measurable (by fun_prop)) (.of_forall fun w ↦
      (measurePreserving_add_right volume (jump w)).map_eq))).comp Measure.measurePreserving_swap

/-- Null sets of phase space are null sets for `(z, w) ↦ z + (0, 0, w)`. -/
theorem quasiMeasurePreserving_add_jump : QuasiMeasurePreserving
    (fun q : Phase d × EuclideanSpace ℝ (Fin d) ↦ q.1 + jump q.2) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp measurePreserving_add_jump.quasiMeasurePreserving

/-- The weight of the difference quotients is measurable. -/
private theorem measurable_weight : Measurable
    fun q : Phase d × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖ ^ (-(d / 2 + s)) := by
  fun_prop

/-- The difference quotients of a measurable function are measurable. -/
theorem aestronglyMeasurable_velocityQuotient (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (velocityQuotient s F) volume :=
  measurable_weight.aestronglyMeasurable.mul
    ((hF.comp_quasiMeasurePreserving quasiMeasurePreserving_add_jump).sub hF.comp_fst)

/-- Functions of finite norm are square integrable. -/
theorem memLp_of_velocityNorm_ne_top (h : velocityNorm s F ≠ ⊤) : MemLp F 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (ENNReal.add_ne_top.1 h).1.lt_top

/-- The difference quotients of functions of finite norm are square integrable. -/
theorem memLp_velocityQuotient (h : velocityNorm s F ≠ ⊤) :
    MemLp (velocityQuotient s F) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (ENNReal.add_ne_top.1 h).2.lt_top

/-- The norm depends only on the class of the function. -/
theorem velocityNorm_congr_ae (h : F =ᵐ[volume] G) : velocityNorm s F = velocityNorm s G := by
  refine congrArg₂ (· + ·) (eLpNorm_congr_ae h) (eLpNorm_congr_ae ?_)
  filter_upwards [quasiMeasurePreserving_add_jump.ae_eq_comp h,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp h] with q h1 h2
  simp only [Function.comp_apply] at h1 h2
  rw [velocityQuotient, h1, h2, velocityQuotient]

/-- The norm of a sequence converges to zero if and only if both of its terms do. -/
theorem tendsto_velocityNorm_zero_iff {ι : Type*} {l : Filter ι} {H : ι → Phase d → ℝ} :
    Tendsto (fun i ↦ velocityNorm s (H i)) l (𝓝 0) ↔
      Tendsto (fun i ↦ eLpNorm (H i) 2 volume) l (𝓝 0) ∧
        Tendsto (fun i ↦ eLpNorm (velocityQuotient s (H i)) 2 volume) l (𝓝 0) :=
  ⟨fun h ↦ ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun _ ↦ le_self_add, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) fun _ ↦ le_add_self⟩, fun h ↦ by simpa [velocityNorm] using h.1.add h.2⟩

/-- The triangle inequality. -/
theorem velocityNorm_add_le :
    velocityNorm s (F + G) ≤ velocityNorm s F + velocityNorm s G := by
  rw [velocityNorm, velocityQuotient_add]
  exact (add_le_add (eLpNorm_add_le one_le_two) (eLpNorm_add_le one_le_two)).trans_eq
    (add_add_add_comm _ _ _ _)

/-- The triangle inequality for differences. -/
theorem velocityNorm_sub_le :
    velocityNorm s (F - G) ≤ velocityNorm s F + velocityNorm s G := by
  rw [velocityNorm, velocityQuotient_sub]
  exact (add_le_add (eLpNorm_sub_le one_le_two) (eLpNorm_sub_le one_le_two)).trans_eq
    (add_add_add_comm _ _ _ _)

/-- The `Lᵖ` norm of a tensor product. -/
theorem eLpNorm_mul_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite ν] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {f : α → ℝ} {g : β → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun q : α × β ↦ f q.1 * g q.2) p (μ.prod ν) = eLpNorm f p μ * eLpNorm g p ν := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine ENNReal.rpow_left_injective hq.ne' ?_
  have h := PDEResLib.eLpNorm_rpow_toReal_eq_lintegral hp0 hp (hf.comp_fst.mul hg.comp_snd)
  simp only [Pi.mul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le] at h
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    PDEResLib.eLpNorm_rpow_toReal_eq_lintegral hp0 hp hf,
    PDEResLib.eLpNorm_rpow_toReal_eq_lintegral hp0 hp hg]
  exact h.trans (lintegral_prod_mul (hf.eNorm.pow_const _) (hg.eNorm.pow_const _))

/-- The norm is homogeneous. -/
theorem velocityNorm_const_smul (c : ℝ) (F : Phase d → ℝ) :
    velocityNorm s (c • F) = ‖c‖ₑ * velocityNorm s F := by
  simp_rw [velocityNorm, velocityQuotient_const_smul, eLpNorm_const_smul, mul_add]

/-- The difference quotients of a compactly supported `C¹` function are bounded by a square
integrable function of the increment. -/
theorem exists_abs_velocityQuotient_le (hs : 0 < s) (hs1 : s < 1) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) : ∃ k : EuclideanSpace ℝ (Fin d) → ℝ, MemLp k 2 volume ∧
      ∀ z w, |velocityQuotient s F (z, w)| ≤ k w := by
  obtain ⟨L, hL⟩ := hF.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨B, hB⟩ := hF.continuous.bounded_above_of_compact_support hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨PDEResLib.fracLipKernel 2 s L (2 * B), (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (PDEResLib.eLpNorm_fracLipKernel_lt_top _ two_ne_zero (by simp) hs hs1 L.coe_nonneg
      (by positivity)),
    fun z w ↦ ?_⟩
  have h1 : |F (z + jump w) - F z| ≤ L * ‖w‖ := by
    simpa [Real.dist_eq, dist_eq_norm, jump, Prod.norm_def] using hL.dist_le_mul (z + jump w) z
  have h2 : |F (z + jump w) - F z| ≤ 2 * B :=
    (abs_sub _ _).trans ((add_le_add (hB _) (hB _)).trans_eq (two_mul B).symm)
  convert PDEResLib.rpow_mul_le_fracLipKernel (p := 2) (s := s) h1 h2 using 1
  rw [velocityQuotient, abs_mul, abs_of_nonneg (by positivity)]
  congr 2
  simp [div_eq_mul_inv, add_comm]

/-- Compactly supported `C¹` functions have finite norm. -/
theorem velocityNorm_ne_top_of_contDiff (hs : 0 < s) (hs1 : s < 1) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) : velocityNorm s F ≠ ⊤ := by
  obtain ⟨k, hk, h⟩ := exists_abs_velocityQuotient_le hs hs1 hF hc
  let g : Phase d → ℝ := (tsupport F).indicator 1
  have hS := hc.isCompact
  have hg : MemLp g 2 volume := memLp_indicator_const 2 hS.measurableSet.nullMeasurableSet 1
    (.inr hS.measure_lt_top.ne)
  have h1 := hg.mul_prod (by simp) hk
  have h0 {z} (hz : z ∉ tsupport F) : F z = 0 := image_eq_zero_of_notMem_tsupport hz
  refine ENNReal.add_ne_top.2 ⟨(hF.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top,
    ((h1.add (h1.comp_measurePreserving measurePreserving_add_jump)).mono'
      (aestronglyMeasurable_velocityQuotient hF.continuous.aestronglyMeasurable)
      (.of_forall fun q ↦ ?_)).eLpNorm_ne_top⟩
  have hq := h q.1 q.2
  have hk0 := (abs_nonneg _).trans hq
  by_cases h2 : q.1 ∈ tsupport F <;> by_cases h3 : q.1 + jump q.2 ∈ tsupport F
  · simpa [g, h2, h3] using hq.trans (le_add_of_nonneg_left hk0)
  · simpa [g, h2, h3] using hq
  · simpa [g, h2, h3] using hq
  · simp [g, h2, h3, velocityQuotient, h0 h2, h0 h3]

/-- Multiplication by a bounded function in `Lᵖ`. -/
theorem eLpNorm_mul_le_of_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    {B : ℝ≥0} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hB : ∀ x, ‖f x‖ ≤ B) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ f x * g x) p μ ≤ B * eLpNorm g p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (hf.mul hg) (.of_forall fun x ↦ by
    rw [Pi.mul_apply, eNorm_mul]; gcongr; exact eNorm_le_coe.2 (hB x)) p

/-- Multiplication by a compactly supported `C¹` function is bounded. -/
theorem exists_velocityNorm_mul_le (hs : 0 < s) (hs1 : s < 1) {χ : Phase d → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ≥0, ∀ F : Phase d → ℝ, velocityNorm s (fun z ↦ χ z * F z) ≤ C * velocityNorm s F := by
  obtain ⟨k, hk, h⟩ := exists_abs_velocityQuotient_le hs hs1 hχ hc
  obtain ⟨B, hB⟩ := hχ.continuous.bounded_above_of_compact_support hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  lift B to ℝ≥0 using hB0
  refine ⟨1 + B + (eLpNorm k 2 volume).toNNReal, fun F ↦ ?_⟩
  by_cases hF : AEStronglyMeasurable F volume
  swap
  · simp [velocityNorm, eLpNorm_of_not_aestronglyMeasurable hF]
  have h1 := eLpNorm_mul_le_of_norm_le hχ.continuous.aestronglyMeasurable hF hB 2
  have h2 := eLpNorm_mul_le_of_norm_le (f := fun q ↦ χ (q.1 + jump q.2)) (hχ.continuous.comp
    (by fun_prop)).aestronglyMeasurable (aestronglyMeasurable_velocityQuotient (s := s) hF)
      (fun q ↦ hB _) 2
  have h3 : eLpNorm (fun q ↦ velocityQuotient s χ q * F q.1) 2 volume ≤
      eLpNorm F 2 volume * eLpNorm k 2 volume := by
    rw [← eLpNorm_mul_prod two_ne_zero (by simp) hF hk.aestronglyMeasurable]
    refine eLpNorm_mono ((aestronglyMeasurable_velocityQuotient
      hχ.continuous.aestronglyMeasurable).mul hF.comp_fst) fun q ↦ ?_
    rw [norm_mul, norm_mul, mul_comm]
    gcongr
    exact (h q.1 q.2).trans (le_abs_self _)
  rw [velocityNorm, velocityQuotient_mul, ENNReal.coe_add, ENNReal.coe_add,
    ENNReal.coe_toNNReal hk.eLpNorm_ne_top]
  refine (add_le_add h1 ((eLpNorm_add_le one_le_two).trans (add_le_add h2 h3))).trans ?_
  rw [velocityNorm, mul_comm (eLpNorm F 2 volume), ← add_assoc, ← mul_add, add_mul]
  gcongr
  exacts [le_add_self, le_self_add]

/-- The difference quotients of a composition with a Lipschitz function. -/
theorem abs_velocityQuotient_comp_le {L : ℝ≥0} {β : ℝ → ℝ} (hβ : LipschitzWith L β)
    (F : Phase d → ℝ) (q : Phase d × EuclideanSpace ℝ (Fin d)) :
    |velocityQuotient s (fun z ↦ β (F z)) q| ≤ L * |velocityQuotient s F q| := by
  simp only [velocityQuotient, abs_mul, mul_left_comm (L : ℝ)]
  gcongr
  exact hβ.dist_le_mul _ _

/-- Composition with an `L`-Lipschitz function that vanishes at zero multiplies the norm by at most
`L`. -/
theorem velocityNorm_comp_le {L : ℝ≥0} {β : ℝ → ℝ} (hβ : LipschitzWith L β) (h0 : β 0 = 0)
    (hF : AEStronglyMeasurable F volume) :
    velocityNorm s (fun z ↦ β (F z)) ≤ L * velocityNorm s F := by
  rw [velocityNorm, velocityNorm, mul_add]
  refine add_le_add (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
    (hβ.continuous.comp_aestronglyMeasurable hF) (.of_forall fun z ↦ ?_) 2)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (aestronglyMeasurable_velocityQuotient
      (hβ.continuous.comp_aestronglyMeasurable hF)) (.of_forall fun q ↦ ?_) 2)
  · simpa [h0] using hβ.edist_le_mul (F z) 0
  · simpa [← ofReal_norm, ENNReal.ofReal_mul] using
      ENNReal.ofReal_le_ofReal (abs_velocityQuotient_comp_le (s := s) hβ F q)

/-- **Dominated convergence with a convergent majorant**: if `Hₙ → 0` almost everywhere and
`‖Hₙ‖ ≤ C ‖aₙ‖ + |g|` with `aₙ → 0` in `Lᵖ` and `g ∈ Lᵖ`, then `Hₙ → 0` in `Lᵖ`. -/
theorem tendsto_eLpNorm_zero_of_le_add {α ι E E' : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup E'] {l : Filter ι} [l.IsCountablyGenerated]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {H : ι → α → E} {a : ι → α → E'} {g : α → ℝ} {C : ℝ≥0}
    (hH : ∀ i, AEStronglyMeasurable (H i) μ) (hg : MemLp g p μ)
    (ha : Tendsto (fun i ↦ eLpNorm (a i) p μ) l (𝓝 0))
    (hle : ∀ i, ∀ᵐ x ∂μ, ‖H i x‖ ≤ C * ‖a i x‖ + |g x|)
    (h0 : ∀ᵐ x ∂μ, Tendsto (fun i ↦ H i x) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (H i) p μ) l (𝓝 0) := by
  have hm (i) := (hH i).norm.inf hg.aestronglyMeasurable.norm
  have h1 : Tendsto (fun i ↦ eLpNorm (fun x ↦ min ‖H i x‖ |g x|) p μ) l (𝓝 0) :=
    PDEResLib.tendsto_eLpNorm_zero_of_dominated hp' hm hg.norm
      (fun i ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (abs_nonneg _))]; exact min_le_right _ _)
      (h0.mono fun x hx ↦ by simpa using hx.norm.min (tendsto_const_nhds (x := |g x|)))
  have h2 : Tendsto (fun i ↦ eLpNorm (fun x ↦ ‖H i x‖ - min ‖H i x‖ |g x|) p μ) l (𝓝 0) :=
    PDEResLib.tendsto_eLpNorm_zero_of_ae_le_mul C (fun i ↦ (hH i).norm.sub (hm i))
      (fun i ↦ (hle i).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.2 (min_le_left _ _)), sub_le_iff_le_add, add_min]
        exact le_min (le_add_of_nonneg_left (by positivity)) hx) ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h2.add h1) (fun _ ↦ zero_le) fun i ↦ ?_
  rw [← eLpNorm_norm _ (hH i)]
  exact (congrArg (eLpNorm · p μ) (by funext x; simp)).trans_le (eLpNorm_add_le hp)

/-- The difference of two numbers that are controlled by `u` and `v`. -/
private theorem abs_sub_le_of_abs_le {L : ℝ≥0} {x y u v : ℝ} (hx : |x| ≤ L * |u|)
    (hy : |y| ≤ L * |v|) : ‖x - y‖ ≤ L * ‖u - v‖ + |2 * L * v| := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (L : ℝ)), Real.norm_eq_abs, Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub u v) L.coe_nonneg
  linarith [abs_sub x y]

/-- Uniformly Lipschitz functions that converge pointwise can be evaluated along convergent
sequences. -/
private theorem tendsto_apply_of_lipschitzWith {ι : Type*} {l : Filter ι} {L : ℝ≥0}
    {β : ℕ → ℝ → ℝ} {b : ℝ → ℝ} (hβ : ∀ n, LipschitzWith L (β n))
    (hb : ∀ r, Tendsto (fun n ↦ β n r) atTop (𝓝 (b r))) {n : ι → ℕ} (hn : Tendsto n l atTop)
    {x : ι → ℝ} {y : ℝ} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i ↦ β (n i) (x i)) l (𝓝 (b y)) := by
  refine ((hb y).comp hn).congr_dist ?_
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ (hβ _).dist_le_mul y (x i)) ?_
  simpa using ((tendsto_const_nhds (x := y)).dist hx).const_mul (L : ℝ)

/-- Uniform Lipschitz bounds pass to pointwise limits. -/
private theorem lipschitzWith_of_tendsto {L : ℝ≥0} {β : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    (hβ : ∀ n, LipschitzWith L (β n)) (hb : ∀ r, Tendsto (fun n ↦ β n r) atTop (𝓝 (b r))) :
    LipschitzWith L b := .of_dist_le_mul fun x y ↦
  le_of_tendsto ((hb x).dist (hb y)) (.of_forall fun n ↦ (hβ n).dist_le_mul x y)

/-- **Dominated convergence for compositions**: if `Fₙ → F` in the norm, `βₙ` and `b` are uniformly
Lipschitz and `βₙ(Fₙ) → b(F)` almost everywhere, then `βₙ(Fₙ) → b(F)` in the norm. -/
theorem tendsto_velocityNorm_comp_of_tendsto_ae {L : ℝ≥0} {β : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    {Fₙ : ℕ → Phase d → ℝ} (hβ : ∀ n, LipschitzWith L (β n)) (h0 : ∀ n, β n 0 = 0)
    (hb : LipschitzWith L b) (hb0 : b 0 = 0) (hF : velocityNorm s F ≠ ⊤)
    (hFₙ : ∀ n, velocityNorm s (Fₙ n) ≠ ⊤)
    (h : Tendsto (fun n ↦ velocityNorm s (Fₙ n - F)) atTop (𝓝 0))
    (hlim : ∀ᵐ z, Tendsto (fun n ↦ β n (Fₙ n z) - b (F z)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ velocityNorm s (fun z ↦ β n (Fₙ n z) - b (F z))) atTop (𝓝 0) := by
  have hF2 := memLp_of_velocityNorm_ne_top hF
  have mH (n) : AEStronglyMeasurable (fun z ↦ β n (Fₙ n z) - b (F z)) volume :=
    ((hβ n).continuous.comp_aestronglyMeasurable (memLp_of_velocityNorm_ne_top
      (hFₙ n)).aestronglyMeasurable).sub
        (hb.continuous.comp_aestronglyMeasurable hF2.aestronglyMeasurable)
  rw [tendsto_velocityNorm_zero_iff] at h ⊢
  refine ⟨tendsto_eLpNorm_zero_of_le_add one_le_two (by simp) mH (hF2.const_mul (2 * L)) h.1
    (fun n ↦ .of_forall fun z ↦ abs_sub_le_of_abs_le (by simpa [h0] using (hβ n).dist_le_mul _ 0)
      (by simpa [hb0] using hb.dist_le_mul (F z) 0)) hlim,
    tendsto_eLpNorm_zero_of_le_add (C := L) one_le_two (by simp)
      (fun n ↦ aestronglyMeasurable_velocityQuotient (mH n))
      ((memLp_velocityQuotient hF).const_mul (2 * L)) h.2 (fun n ↦ .of_forall fun q ↦ ?_) ?_⟩
  · have e (G H : Phase d → ℝ) : velocityQuotient s (fun z ↦ G z - H z) q =
      velocityQuotient s G q - velocityQuotient s H q := congrFun velocityQuotient_sub q
    rw [velocityQuotient_sub, e]
    exact abs_sub_le_of_abs_le (abs_velocityQuotient_comp_le (hβ _) _ q)
      (abs_velocityQuotient_comp_le hb _ q)
  · filter_upwards [quasiMeasurePreserving_add_jump.ae hlim,
      Measure.quasiMeasurePreserving_fst.ae hlim] with q h3 h4
    simpa [velocityQuotient] using (h3.sub h4).const_mul (‖q.2‖ ^ (-(d / 2 + s)))

/-- **Composition is continuous**: if `Fₙ → F` and the uniformly Lipschitz functions `βₙ` converge
pointwise to `β`, then `βₙ(Fₙ) → β(F)`. -/
theorem tendsto_velocityNorm_comp {L : ℝ≥0} {β : ℕ → ℝ → ℝ} {b : ℝ → ℝ} {Fₙ : ℕ → Phase d → ℝ}
    (hβ : ∀ n, LipschitzWith L (β n)) (h0 : ∀ n, β n 0 = 0)
    (hb : ∀ r, Tendsto (fun n ↦ β n r) atTop (𝓝 (b r))) (hF : velocityNorm s F ≠ ⊤)
    (hFₙ : ∀ n, velocityNorm s (Fₙ n) ≠ ⊤)
    (h : Tendsto (fun n ↦ velocityNorm s (Fₙ n - F)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ velocityNorm s (fun z ↦ β n (Fₙ n z) - b (F z))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((tendsto_velocityNorm_zero_iff.1 h).1.comp hns)).exists_seq_tendsto_ae
  have hm := hns.comp hms.tendsto_atTop
  exact ⟨ms, tendsto_velocityNorm_comp_of_tendsto_ae (fun n ↦ hβ _) (fun n ↦ h0 _)
    (lipschitzWith_of_tendsto hβ hb) (tendsto_nhds_unique (hb 0) (by simp [h0])) hF
    (fun n ↦ hFₙ _) (h.comp hm) (hae.mono fun z hz ↦ tendsto_sub_nhds_zero_iff.2
      (tendsto_apply_of_lipschitzWith hβ hb hm hz))⟩

/-! ### Averages of translations -/

/-- **Minkowski's integral inequality** for the norm of `L²_{t,x} Hˢ_v`. -/
theorem velocityNorm_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {G : Phase d × α → ℝ} (hG : AEStronglyMeasurable G (volume.prod ν))
    (hi : ∀ z, Integrable (fun a ↦ G (z, a)) ν) : velocityNorm s (fun z ↦ ∫ a, G (z, a) ∂ν) ≤
      ∫⁻ a, velocityNorm s (fun z ↦ G (z, a)) ∂ν := by
  have e : velocityQuotient s (fun z ↦ ∫ a, G (z, a) ∂ν) =
      fun q ↦ ∫ a, velocityQuotient s (fun z ↦ G (z, a)) q ∂ν := by
    funext q
    simp only [velocityQuotient]
    rw [integral_const_mul, integral_sub (hi _) (hi _)]
  have hm : AEStronglyMeasurable (fun q : (Phase d × EuclideanSpace ℝ (Fin d)) × α ↦
      velocityQuotient s (fun z ↦ G (z, q.2)) q.1) (volume.prod ν) :=
    measurable_weight.aestronglyMeasurable.comp_fst.mul
      ((hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_jump.prodMap (.id ν))).sub
        (hG.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst.prodMap (.id ν))))
  rw [velocityNorm, e]
  exact (add_le_add (MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hG one_le_two)
    (MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hm one_le_two)).trans
      (le_lintegral_add _ _)

/-- A nonnegative density of total mass one. -/
private theorem lintegral_enorm_eq_one {ρ : Phase d → ℝ} (hρ : Integrable ρ volume)
    (h0 : ∀ ζ, 0 ≤ ρ ζ) (h1 : ∫ ζ, ρ ζ = 1) : ∫⁻ ζ, ‖ρ ζ‖ₑ = 1 := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hρ]
  simp [Real.norm_of_nonneg (h0 _), h1]

/-- Increments in the velocity commute with left translations. -/
theorem kmul_add_jump (ζ z : Phase d) (w : EuclideanSpace ℝ (Fin d)) :
    kmul ζ (z + jump w) = kmul ζ z + jump w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [kmul, jump, add_assoc]

/-- Difference quotients of a composition with a map that commutes with the increments. -/
theorem velocityQuotient_comp {S : Phase d → Phase d} (hj : ∀ z w, S (z + jump w) = S z + jump w)
    (F : Phase d → ℝ) : velocityQuotient s (F ∘ S) = velocityQuotient s F ∘ Prod.map S id := by
  funext q; simp [velocityQuotient, hj]

/-- Measure preserving maps that commute with the increments preserve the norm. -/
theorem velocityNorm_comp_measurePreserving {S : Phase d → Phase d}
    (hS : MeasurePreserving S volume volume) (hj : ∀ z w, S (z + jump w) = S z + jump w)
    (hF : AEStronglyMeasurable F volume) : velocityNorm s (F ∘ S) = velocityNorm s F := by
  rw [velocityNorm, velocityQuotient_comp hj, eLpNorm_comp_measurePreserving hF hS]
  exact congrArg _ (eLpNorm_comp_measurePreserving (aestronglyMeasurable_velocityQuotient hF)
    (hS.prod (.id volume)))

/-- **Composition with measure preserving maps is continuous in `Lᵖ`**, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_comp_sub_of_measurePreserving {X Z : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [R1Space X] [TopologicalSpace Z] {μ : Measure X}
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] {T : Z → X → X}
    (hT : Continuous (uncurry T)) (hm : ∀ ζ, MeasurePreserving (T ζ) μ μ) {ζ₀ : Z}
    (h0 : T ζ₀ = id) {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : X → E} (hf : MemLp f p μ) :
    Tendsto (fun ζ ↦ eLpNorm (f ∘ T ζ - f) p μ) (𝓝 ζ₀) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let S (ζ : Z) : C(X, X) := ⟨T ζ, hT.comp (.prodMk_right ζ)⟩
  have h := (tendsto_const_nhds (x := hf.toLp f)).compMeasurePreservingLp
    ((ContinuousMap.continuous_of_continuous_uncurry S hT).tendsto ζ₀) hm (hm ζ₀) hp'
  simp_rw [Lp.toLp_compMeasurePreserving hf, Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at h
  simp only [S, ContinuousMap.coe_mk, h0, comp_id] at h
  exact h

/-- A continuous family of measure preserving maps, as a function of both variables. -/
private theorem quasiMeasurePreserving_uncurry {T : Phase d → Phase d → Phase d}
    (hT : Continuous (uncurry T)) (hm : ∀ ζ, MeasurePreserving (T ζ) volume volume) :
    QuasiMeasurePreserving (fun q : Phase d × Phase d ↦ T q.2 q.1) (volume.prod volume) volume :=
  .prod_of_left (hT.comp continuous_swap).aemeasurable
    (.of_forall fun ζ ↦ (hm ζ).quasiMeasurePreserving)

/-- **Continuity of translations** in the norm, for every continuous family `T` of measure
preserving maps that commute with the increments in the velocity, `T 0 = id`. -/
theorem tendsto_velocityNorm_comp_sub {T : Phase d → Phase d → Phase d}
    (hT : Continuous (uncurry T)) (hm : ∀ ζ, MeasurePreserving (T ζ) volume volume)
    (hj : ∀ ζ z w, T ζ (z + jump w) = T ζ z + jump w) (hT0 : T 0 = id)
    (hF : velocityNorm s F ≠ ⊤) :
    Tendsto (fun ζ ↦ velocityNorm s (F ∘ T ζ - F)) (𝓝 0) (𝓝 0) := by
  have : (volume : Measure (Phase d × EuclideanSpace ℝ (Fin d))).Regular :=
    .of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  simp_rw [tendsto_velocityNorm_zero_iff, velocityQuotient_sub, velocityQuotient_comp (hj _)]
  exact ⟨tendsto_eLpNorm_comp_sub_of_measurePreserving hT hm hT0 one_le_two (by simp)
    (memLp_of_velocityNorm_ne_top hF), tendsto_eLpNorm_comp_sub_of_measurePreserving
      (T := fun ζ ↦ Prod.map (T ζ) id)
      ((hT.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
      (fun ζ ↦ (hm ζ).prod (.id volume)) (by simp [hT0]) one_le_two (by simp)
      (memLp_velocityQuotient hF)⟩

/-- **Averages over small translations converge** in the norm, for every continuous family `T` of
measure preserving maps that commute with the increments in the velocity, `T 0 = id`. -/
theorem tendsto_velocityNorm_average_sub {T : Phase d → Phase d → Phase d}
    (hT : Continuous (uncurry T)) (hm : ∀ ζ, MeasurePreserving (T ζ) volume volume)
    (hj : ∀ ζ z w, T ζ (z + jump w) = T ζ z + jump w) (hT0 : T 0 = id)
    {ρ : ℕ → Phase d → ℝ} (hρ : ∀ n, Integrable (ρ n) volume) (h0 : ∀ n ζ, 0 ≤ ρ n ζ)
    (h1 : ∀ n, ∫ ζ, ρ n ζ = 1) (hN : Tendsto (fun n ↦ support (ρ n)) atTop (𝓝 0).smallSets)
    (hF : velocityNorm s F ≠ ⊤) (hi : ∀ n z, Integrable fun ζ ↦ ρ n ζ * F (T ζ z)) :
    Tendsto (fun n ↦ velocityNorm s ((fun z ↦ ∫ ζ, ρ n ζ * F (T ζ z)) - F)) atTop (𝓝 0) := by
  have mF := (memLp_of_velocityNorm_ne_top hF).aestronglyMeasurable
  have hc := tendsto_velocityNorm_comp_sub hT hm hj hT0 hF
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  filter_upwards [hN.eventually (ENNReal.tendsto_nhds_zero.1 hc ε hε).smallSets] with n hn
  have e : (fun z ↦ ∫ ζ, ρ n ζ * F (T ζ z)) - F = fun z ↦ ∫ ζ, ρ n ζ * (F (T ζ z) - F z) := by
    funext z
    simp_rw [mul_sub]
    rw [integral_sub (hi n z) ((hρ n).mul_const _), integral_mul_const, h1, one_mul, Pi.sub_apply]
  rw [e]
  refine (velocityNorm_integral_le (G := fun q ↦ ρ n q.2 * (F (T q.2 q.1) - F q.1))
    ((hρ n).1.comp_snd.mul ((mF.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_uncurry hT hm)).sub mF.comp_fst)) fun z ↦
      ((hi n z).sub ((hρ n).mul_const (F z))).congr (.of_forall fun _ ↦
        (mul_sub _ _ _).symm)).trans ?_
  calc _ ≤ ∫⁻ ζ, ‖ρ n ζ‖ₑ * ε := lintegral_mono fun ζ ↦ by
        refine (velocityNorm_const_smul (ρ n ζ) (F ∘ T ζ - F)).trans_le ?_
        by_cases hζ : ζ ∈ support (ρ n)
        · gcongr; exact hn ζ hζ
        · simp [notMem_support.1 hζ]
    _ = ε := by rw [lintegral_mul_const'' _ (hρ n).1.eNorm, lintegral_enorm_eq_one (hρ n) (h0 n)
        (h1 n), one_mul]

/-- Mollification on the group does not increase the norm. -/
theorem velocityNorm_mollify_le {N : Set (Phase d)} {ρ : Phase d → ℝ} (hρ : IsTest N ρ)
    (h0 : ∀ ζ, 0 ≤ ρ ζ) (h1 : ∫ ζ, ρ ζ = 1) (hF : Integrable F volume) :
    velocityNorm s (mollify ρ F) ≤ velocityNorm s F := by
  have hc := hρ.contDiff.continuous
  have hi := hc.integrable_of_hasCompactSupport hρ.hasCompactSupport (μ := volume)
  rw [funext (mollify_eq_integral ρ F)]
  refine (velocityNorm_integral_le (G := fun q ↦ ρ q.2 * F (kmul q.2 q.1))
    (hc.aestronglyMeasurable.comp_snd.mul (hF.1.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_uncurry contDiff_kmul.continuous measurePreserving_kmul_left)))
    (integrable_smul_comp_kmul hc hρ.hasCompactSupport hF)).trans_eq ?_
  have e (ζ : Phase d) : velocityNorm s (fun z ↦ ρ ζ * F (kmul ζ z)) =
      ‖ρ ζ‖ₑ * velocityNorm s F := by
    rw [← velocityNorm_comp_measurePreserving (measurePreserving_kmul_left ζ) (kmul_add_jump ζ)
      hF.1, ← velocityNorm_const_smul]
    rfl
  simp_rw [e]
  rw [lintegral_mul_const _ hc.measurable.eNorm, lintegral_enorm_eq_one hi h0 h1, one_mul]

/-- Mollification on the group converges in the norm. -/
theorem tendsto_velocityNorm_mollify_sub {N : ℕ → Set (Phase d)} {ρ : ℕ → Phase d → ℝ}
    (hρ : ∀ n, IsTest (N n) (ρ n)) (h0 : ∀ n ζ, 0 ≤ ρ n ζ) (h1 : ∀ n, ∫ ζ, ρ n ζ = 1)
    (hN : Tendsto N atTop (𝓝 0).smallSets) (hF : Integrable F volume)
    (hFs : velocityNorm s F ≠ ⊤) :
    Tendsto (fun n ↦ velocityNorm s (mollify (ρ n) F - F)) atTop (𝓝 0) := by
  have hc (n) := (hρ n).contDiff.continuous
  simpa only [← smul_eq_mul, ← mollify_eq_integral] using tendsto_velocityNorm_average_sub
    contDiff_kmul.continuous measurePreserving_kmul_left kmul_add_jump (funext zero_kmul)
    (fun n ↦ (hc n).integrable_of_hasCompactSupport (hρ n).hasCompactSupport) h0 h1
    (hN.smallSets_mono (.of_forall fun n ↦ (subset_tsupport _).trans (hρ n).tsupport_subset)) hFs
    fun n ↦ integrable_smul_comp_kmul (hc n) (hρ n).hasCompactSupport hF

/-- A sequence of bump functions on phase space that shrinks to the origin. -/
def smoothingBump (d n : ℕ) : ContDiffBump (0 : Phase d) where
  rIn := 1 / (2 * (n + 1))
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The additive mollification of `F` at scale `1/(n+1)`. -/
def smoothing (n : ℕ) (F : Phase d → ℝ) : Phase d → ℝ :=
  (smoothingBump d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F

/-- Additive mollification converges in the norm. -/
theorem tendsto_velocityNorm_smoothing_sub (hF : velocityNorm s F ≠ ⊤) :
    Tendsto (fun n ↦ velocityNorm s (smoothing n F - F)) atTop (𝓝 0) := by
  have hm (ζ : Phase d) := measurePreserving_sub_right volume ζ
  have hL := (memLp_of_velocityNorm_ne_top hF).locallyIntegrable one_le_two
  have hr : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_velocityNorm_average_sub (T := fun ζ z ↦ z - ζ)
    (ρ := fun n ↦ (smoothingBump d n).normed volume) (by unfold uncurry; fun_prop) hm
    (fun ζ z w ↦ add_sub_right_comm z _ ζ) (by funext z; simp)
    (fun n ↦ (smoothingBump d n).integrable_normed) (fun n ↦ (smoothingBump d n).nonneg_normed)
    (fun n ↦ (smoothingBump d n).integral_normed) ?_ hF fun n z ↦
      (smoothingBump d n).hasCompactSupport_normed.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (smoothingBump d n).continuous_normed hL z
  simp_rw [ContDiffBump.support_normed_eq]
  exact ((tendsto_closedBall_smallSets 0).comp hr).smallSets_mono
    (.of_forall fun n ↦ ball_subset_closedBall)

end EllipticRegularity.Kinetic.Nonlocal
