import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2Frame

/-!
# Theorem 2, helpers: the energy inequalities in a Lipschitz moving frame (the limit)

The frame `X(s) = X₀ + ∫_{a'}^s m` is only Lipschitz, so the pulled-back cutoffs of `Thm2Frame` use
smooth frames `Yₙ → X` with `Yₙ' → m` a.e. The inequalities `ShiftedIneq` obtained for the shifts
`dₙ = (Yₙ − X)/r → 0` pass to the limit (`driftIneqAt_of_shiftedIneq`): Fatou for the gradient term,
dominated convergence for the other terms. The measurability needed for Fatou is that of
`(s, q) ↦ ∇_q Θ*(s, q)` on `ℝ × {z > 0}` (`measurable_fderiv_param`, difference quotients).
-/

open MeasureTheory PDEResLib Set Filter Topology
open scoped ENNReal Classical

open PDEResLib.Laplace (harmonicOnNhd_poissonExtension isOpen_lt_snd
  measurable_poissonExtension_uncurry poissonExtension poissonExtension_const_mul
  poissonExtension_le_of_ae_le upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- The inequality of `LocalEnergyDrift` for one level, one cutoff family and two times. -/
def DriftIneqAt (θ : ℝ → E → ℝ) (v : ℝ → E → E) (k : ℝ) (η : ℝ → P → ℝ) (t₁ t₂ : ℝ) : Prop :=
  let grad := ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
    ENNReal.ofReal (truncGradSq (η t) (poissonExtension (θ t)) k p)
  let bottom := fun t => ∫⁻ x, ENNReal.ofReal (η t (pt x 0) ^ 2 * max (θ t x - k) 0 ^ 2)
  let cut := ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
    ENNReal.ofReal (cutoffGradSq (η t) (poissonExtension (θ t)) k p)
  grad < ⊤ ∧ bottom t₂ < ⊤ ∧
    grad.toReal + (bottom t₂).toReal / 2 ≤ (bottom t₁).toReal / 2 + cut.toReal +
      (∫ t in Set.Ioc t₁ t₂, ∫ x, η t (pt x 0) * deriv (fun s => η s (pt x 0)) t *
        max (θ t x - k) 0 ^ 2) +
      ∫ t in Set.Ioc t₁ t₂, ∫ x, η t (pt x 0) * fderiv ℝ (η t) (pt x 0) (pt (v t x) 0) *
        max (θ t x - k) 0 ^ 2

theorem localEnergyDrift_iff {θ : ℝ → E → ℝ} {v : ℝ → E → E} {a b R : ℝ} :
    LocalEnergyDrift θ v a b R ↔ ∀ k : ℝ, ∀ η : ℝ → P → ℝ, ContDiff ℝ 2 (Function.uncurry η) →
      (∀ t, IsBoxCutoff R (η t)) → ∀ᵐ t₁ ∂(volume.restrict (Set.Ioo a b)), ∀ t₂ : ℝ, t₁ < t₂ →
        t₂ ≤ b → DriftIneqAt θ v k η t₁ t₂ :=
  Iff.rfl

/-! ### Boxes -/

theorem measurableSet_box (R : ℝ) : MeasurableSet (box (N := N) R) := (isOpen_box R).measurableSet

theorem measurableSet_H : MeasurableSet (upperHalfSpace E) := (isOpen_lt_snd 0).measurableSet

theorem norm_le_of_mem_box {R : ℝ} {q : P} (hq : q ∈ box (N := N) R) :
    ‖q‖ ≤ (N + 1) * (|R| + 1) := by
  obtain ⟨hx, hz⟩ := hq
  rw [mem_cube_zero_iff] at hx
  have h1 : ‖(WithLp.ofLp q).1‖ ^ 2 ≤ N * (|R| + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖(WithLp.ofLp q).1 i‖ ^ 2 ≤ ∑ _i : Fin N, (|R| + 1) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [(hx i), le_abs_self R]) 2
      _ = N * (|R| + 1) ^ 2 := by simp
  have h2 : ‖(WithLp.ofLp q).2‖ ^ 2 ≤ (|R| + 1) ^ 2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [le_abs_self R]) 2
  have h3 : ‖q‖ ^ 2 ≤ ((N + 1) * (|R| + 1)) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp q).1‖ ^ 2 + ‖(WithLp.ofLp q).2‖ ^ 2 ≤ _
    have hN : (1 : ℝ) ≤ N + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith [abs_nonneg R]
  exact (pow_le_pow_iff_left₀ (norm_nonneg q) (by positivity) two_ne_zero).1 h3

theorem isBounded_box (R : ℝ) : Bornology.IsBounded (box (N := N) R) :=
  (Metric.isBounded_iff_subset_closedBall 0).2 ⟨_, fun q hq => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_of_mem_box hq⟩

theorem volume_box_lt_top (R : ℝ) : volume (box (N := N) R) < ⊤ :=
  (isBounded_box R).measure_lt_top

/-- A point of `box R'` shifted by `(d, 0)`, `‖d‖ ≤ 1`, lies in `box (R' + 1)`. -/
theorem mem_box_add_of_mem_box {R' : ℝ} {q : P} {d : E} (hd : ‖d‖ ≤ 1)
    (hq : q - pt d 0 ∈ box (N := N) R') : q ∈ box (R' + 1) := by
  obtain ⟨hx, hz⟩ := hq
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, ofLp_pt, sub_zero] at hx hz
  refine ⟨?_, by linarith⟩
  rw [mem_cube_zero_iff] at hx ⊢
  intro i
  have h1 := hx i
  have h2 : |d i| ≤ 1 := (PiLp.norm_apply_le d i).trans hd
  rw [PiLp.sub_apply] at h1
  calc |(WithLp.ofLp q).1 i| = |((WithLp.ofLp q).1 i - d i) + d i| := by ring_nf
    _ ≤ |(WithLp.ofLp q).1 i - d i| + |d i| := abs_add_le _ _
    _ < R' + 1 := by linarith

/-! ### Supports and bounds of the shifted cutoffs -/

/-- Outside `tsupport (η s)`, `∇(η s) = 0`. -/
theorem fderiv_eq_zero_of_notMem_tsupport {f : P → ℝ} {q : P} (hq : q ∉ tsupport f) :
    fderiv ℝ f q = 0 := by
  have h : f =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hq] with p hp
    exact image_eq_zero_of_notMem_tsupport hp
  rw [h.fderiv_eq]; simp

/-- The shifted cutoff and its gradient vanish outside `box (R' + 1)` (`‖d‖ ≤ 1`). -/
theorem shiftCutoff_eq_zero {R' : ℝ} {η : ℝ → P → ℝ} (hη : ∀ s, IsBoxCutoff R' (η s)) {d : ℝ → E}
    {s : ℝ} (hd : ‖d s‖ ≤ 1) {q : P} (hq : q ∉ box (N := N) (R' + 1)) :
    shiftCutoff d η s q = 0 ∧ fderiv ℝ (shiftCutoff d η s) q = 0 := by
  have hq' : q - pt (d s) 0 ∉ tsupport (η s) := fun h =>
    hq (mem_box_add_of_mem_box hd ((hη s).2.2 h))
  exact ⟨(image_eq_zero_of_notMem_tsupport hq' : η s (q - pt (d s) 0) = 0), by
    rw [fderiv_shiftCutoff]; exact fderiv_eq_zero_of_notMem_tsupport hq'⟩

/-- Bounds for a `C²` cutoff family and its derivatives on a compact time interval. -/
theorem cutoff_bounds {η : ℝ → P → ℝ} (hη : ContDiff ℝ 2 (Function.uncurry η)) {R' : ℝ}
    (hηbox : ∀ s, IsBoxCutoff R' (η s)) (s₁ s₂ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc s₁ s₂, ∀ q, |η s q| ≤ B ∧ ‖fderiv ℝ (η s) q‖ ≤ B ∧
      |η s q| * ‖fderiv ℝ (Function.uncurry η) (s, q)‖ ≤ B := by
  set ρ : ℝ := (N + 1) * (|R'| + 1)
  set K : Set (ℝ × P) := Icc s₁ s₂ ×ˢ Metric.closedBall 0 ρ
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 ρ)
  have hc1 : Continuous (Function.uncurry η) := hη.continuous
  have hD : Continuous (fderiv ℝ (Function.uncurry η)) := hη.continuous_fderiv (by norm_num)
  have hc2 : Continuous fun sq : ℝ × P => fderiv ℝ (η sq.1) sq.2 := by
    have : (fun sq : ℝ × P => fderiv ℝ (η sq.1) sq.2) = fun sq =>
        (fderiv ℝ (Function.uncurry η) sq).comp (ContinuousLinearMap.inr ℝ ℝ P) := by
      funext sq
      have h1 : HasFDerivAt (fun q : P => (sq.1, q)) (ContinuousLinearMap.inr ℝ ℝ P) sq.2 :=
        hasFDerivAt_prodMk_right sq.1 sq.2
      exact ((hη.differentiable (by norm_num) _).hasFDerivAt.comp sq.2 h1).fderiv
    rw [this]; exact hD.clm_comp continuous_const
  have hc3 : Continuous fun sq : ℝ × P => |η sq.1 sq.2| * ‖fderiv ℝ (Function.uncurry η) sq‖ :=
    hc1.abs.mul hD.norm
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  obtain ⟨B₃, hB₃⟩ := hK.exists_bound_of_continuousOn hc3.continuousOn
  refine ⟨max (max B₁ B₂) (max B₃ 0), by positivity, fun s hs q => ?_⟩
  by_cases hq : q ∈ box (N := N) R'
  · have hqK : (s, q) ∈ K := ⟨hs, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_of_mem_box hq⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (hB₁ _ hqK).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hB₂ _ hqK).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have := hB₃ _ hqK
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
      exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hq' : q ∉ tsupport (η s) := fun h => hq ((hηbox s).2.2 h)
    have h0 : η s q = 0 := image_eq_zero_of_notMem_tsupport hq'
    rw [h0, fderiv_eq_zero_of_notMem_tsupport hq']
    simp

/-! ### The harmonic extension of a bounded function -/

/-- `|Θ| ≤ M` a.e. gives `|Θ*| ≤ M` on the half-space. -/
theorem abs_poissonExt_le_of_ae {Θ : E → ℝ} (hm : Measurable Θ) {M : ℝ} (hM : ∀ᵐ y, |Θ y| ≤ M)
    {q : P} (hq : q ∈ upperHalfSpace E) : |poissonExtension Θ q| ≤ M := by
  have hL : MemLp Θ ⊤ := memLp_top_of_bound hm.aestronglyMeasurable M (hM.mono fun y hy => hy)
  have h1 := poissonExtension_le_of_ae_le hL (M := M) (hM.mono fun y hy => (abs_le.1 hy).2) hq
  have h2 := poissonExtension_le_of_ae_le hL.neg (M := M) (hM.mono fun y hy => by
    simp only [Pi.neg_apply]; linarith [(abs_le.1 hy).1]) hq
  have e : (-Θ) = fun x => -1 * Θ x := by funext x; simp
  rw [e, poissonExtension_const_mul] at h2
  rw [abs_le]; constructor <;> linarith

/-- `Θ*` is differentiable on the half-space for bounded measurable `Θ`. -/
theorem differentiableAt_poissonExt_of_ae {Θ : E → ℝ} (hm : Measurable Θ) {M : ℝ}
    (hM : ∀ᵐ y, |Θ y| ≤ M) {q : P} (hq : q ∈ upperHalfSpace E) :
    DifferentiableAt ℝ (poissonExtension Θ) q := by
  have hL : MemLp Θ ⊤ := memLp_top_of_bound hm.aestronglyMeasurable M (hM.mono fun y hy => hy)
  exact (harmonicOnNhd_poissonExtension hL q hq).1.differentiableAt (by norm_num)

/-! ### Measurability of the gradient of a measurable family -/

/-- A functional on `ℝᴺ × ℝ` is the sum of its coordinates against the basis. -/
theorem clm_eq_sum_innerSL (L : P →L[ℝ] ℝ) :
    L = ∑ i, L (pBasis i) • innerSL ℝ (pBasis (N := N) i) := by
  ext w
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  conv_lhs => rw [← (pBasis (N := N)).sum_repr' w]
  rw [map_sum]
  simp [map_smul, mul_comm]

/-- The directional derivative `(s, q) ↦ ∇_q F(s, q) w` is measurable on `ℝ × {z > 0}` when `F` is
jointly measurable and differentiable in `q` on `{z > 0}`: it is a limit of difference quotients. -/
theorem measurable_fderiv_apply_param {F : ℝ → P → ℝ} (hF : Measurable (Function.uncurry F))
    (hd : ∀ s, ∀ q ∈ upperHalfSpace E, DifferentiableAt ℝ (F s) q) (w : P) :
    Measurable fun sq : ℝ × P =>
      if sq.2 ∈ upperHalfSpace E then fderiv ℝ (F sq.1) sq.2 w else 0 := by
  have hHm : MeasurableSet {sq : ℝ × P | sq.2 ∈ upperHalfSpace E} := measurable_snd measurableSet_H
  set g : ℕ → ℝ × P → ℝ := fun n sq => if sq.2 ∈ upperHalfSpace E then
    (n : ℝ) * (F sq.1 (sq.2 + (n : ℝ)⁻¹ • w) - F sq.1 sq.2) else 0
  have hg : ∀ n, Measurable (g n) := fun n => by
    refine Measurable.ite hHm ?_ measurable_const
    exact ((hF.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hF).const_mul _
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun sq => ?_)
  by_cases hq : sq.2 ∈ upperHalfSpace E
  · simp only [g, if_pos hq]
    have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).congr fun n => by simp
    have := (hd sq.1 sq.2 hq).hasFDerivAt.lim w hc
    simpa only [smul_eq_mul] using this
  · simp only [g, if_neg hq]; exact tendsto_const_nhds

/-- The gradient `(s, q) ↦ ∇_q F(s, q)` is measurable on `ℝ × {z > 0}`. -/
theorem measurable_fderiv_param {F : ℝ → P → ℝ} (hF : Measurable (Function.uncurry F))
    (hd : ∀ s, ∀ q ∈ upperHalfSpace E, DifferentiableAt ℝ (F s) q) :
    Measurable fun sq : ℝ × P =>
      if sq.2 ∈ upperHalfSpace E then fderiv ℝ (F sq.1) sq.2 else 0 := by
  have key : ∀ sq : ℝ × P, (if sq.2 ∈ upperHalfSpace E then fderiv ℝ (F sq.1) sq.2 else 0) =
      ∑ i, (if sq.2 ∈ upperHalfSpace E then fderiv ℝ (F sq.1) sq.2 (pBasis i) else 0) •
        innerSL ℝ (pBasis (N := N) i) := by
    intro sq
    split_ifs with h
    · exact clm_eq_sum_innerSL _
    · simp
  simp_rw [key]
  exact Finset.measurable_sum _ fun i _ => (measurable_fderiv_apply_param hF hd _).smul_const _

/-- Measurability of the gradient integrand `|∇(ζ (F − k)₊)|²` on `ℝ × {z > 0}`. -/
theorem measurable_truncGradSq_param {ζ : ℝ → P → ℝ} (hζ : Measurable (Function.uncurry ζ))
    (hζ' : Measurable fun sq : ℝ × P => fderiv ℝ (ζ sq.1) sq.2) {F : ℝ → P → ℝ}
    (hF : Measurable (Function.uncurry F)) (hd : ∀ s, ∀ q ∈ upperHalfSpace E,
        DifferentiableAt ℝ (F s) q)
    (k : ℝ) :
    Measurable fun sq : ℝ × P => if sq.2 ∈ upperHalfSpace E then
      ENNReal.ofReal (truncGradSq (ζ sq.1) (F sq.1) k sq.2) else 0 := by
  have hHm : MeasurableSet {sq : ℝ × P | sq.2 ∈ upperHalfSpace E} := measurable_snd measurableSet_H
  have key : ∀ sq : ℝ × P, (if sq.2 ∈ upperHalfSpace E then
      ENNReal.ofReal (truncGradSq (ζ sq.1) (F sq.1) k sq.2) else 0) =
      if sq.2 ∈ upperHalfSpace E then ENNReal.ofReal (‖max (F sq.1 sq.2 - k) 0 • fderiv ℝ (ζ sq.1)
          sq.2 +
        (if k < F sq.1 sq.2 then ζ sq.1 sq.2 else 0) •
          (if sq.2 ∈ upperHalfSpace E then fderiv ℝ (F sq.1) sq.2 else 0)‖ ^ 2) else 0 := by
    intro sq
    by_cases h : sq.2 ∈ upperHalfSpace E
    · simp only [if_pos h, truncGradSq]
    · simp only [if_neg h]
  simp_rw [key]
  refine Measurable.ite hHm ?_ measurable_const
  refine (Measurable.pow_const ?_ 2).ennreal_ofReal
  refine Measurable.norm (Measurable.add ?_ ?_)
  · exact ((hF.sub_const k).max measurable_const).smul hζ'
  · refine Measurable.smul (f := fun sq : ℝ × P => if k < F sq.1 sq.2 then ζ sq.1 sq.2 else 0)
      ?_ (measurable_fderiv_param hF hd)
    exact Measurable.ite (measurableSet_lt measurable_const hF) hζ measurable_const

/-! ### Iterated and product integrals on `(s₁, s₂] × {z > 0}` -/

theorem lintegral_Ioc_H_eq {f : ℝ → P → ℝ≥0∞}
    (hf : Measurable fun sq : ℝ × P => if sq.2 ∈ upperHalfSpace E then f sq.1 sq.2 else 0)
    (s₁ s₂ : ℝ) :
    ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E, f s q =
      ∫⁻ sq in Ioc s₁ s₂ ×ˢ upperHalfSpace E,
        (if sq.2 ∈ upperHalfSpace E then f sq.1 sq.2 else 0) ∂(volume.prod volume) := by
  rw [← Measure.prod_restrict, lintegral_prod _ hf.aemeasurable]
  congr 1; funext s
  exact (setLIntegral_congr_fun measurableSet_H fun q hq => (if_pos hq).symm)

/-! ### Convergence of the shifted cutoffs -/

theorem tendsto_shiftCutoff {η : ℝ → P → ℝ} (hη : ContDiff ℝ 2 (Function.uncurry η))
    {d : ℕ → ℝ → E} {s : ℝ} (hd : Tendsto (fun n => d n s) atTop (𝓝 0)) (q : P) :
    Tendsto (fun n => shiftCutoff (d n) η s q) atTop (𝓝 (η s q)) ∧
    Tendsto (fun n => fderiv ℝ (shiftCutoff (d n) η s) q) atTop (𝓝 (fderiv ℝ (η s) q)) ∧
    Tendsto (fun n => fderiv ℝ (Function.uncurry η) (s, q - pt (d n s) 0)) atTop
      (𝓝 (fderiv ℝ (Function.uncurry η) (s, q))) := by
  have hpt : Tendsto (fun n => q - pt (d n s) 0) atTop (𝓝 q) := by
    have : Tendsto (fun n => pt (d n s) 0) atTop (𝓝 (pt 0 0)) :=
      (pt0.continuous.tendsto 0).comp hd
    have h0 : pt (0 : E) 0 = 0 := rfl
    rw [h0] at this
    simpa using tendsto_const_nhds.sub this
  have hpair : Tendsto (fun n => (s, q - pt (d n s) 0)) atTop (𝓝 (s, q)) :=
    tendsto_const_nhds.prodMk_nhds hpt
  refine ⟨?_, ?_, ?_⟩
  · exact (hη.continuous.tendsto (s, q)).comp hpair
  · simp_rw [fderiv_shiftCutoff]
    have hc : Continuous fun q' => fderiv ℝ (η s) q' :=
      ((hη.comp (contDiff_const.prodMk contDiff_id)).continuous_fderiv (by norm_num) :)
    exact (hc.tendsto q).comp hpt
  · exact ((hη.continuous_fderiv (by norm_num)).tendsto (s, q)).comp hpair

/-! ### Measurability and continuity of the integrands -/

theorem measurable_clm_eval {α : Type*} [MeasurableSpace α] {L : α → ((ℝ × P) →L[ℝ] ℝ)}
    (hL : Measurable L) {w : α → ℝ × P} (hw : Measurable w) : Measurable fun a => L a (w a) :=
  (isBoundedBilinearMap_apply :
    IsBoundedBilinearMap ℝ fun p : ((ℝ × P) →L[ℝ] ℝ) × (ℝ × P) => p.1 p.2).continuous.measurable.comp
    (hL.prodMk hw)

/-- `(s, q) ↦ ∇(η s)(q)` is continuous for a jointly `C²` family. -/
theorem continuous_fderiv_slice {η : ℝ → P → ℝ} (hη : ContDiff ℝ 2 (Function.uncurry η)) :
    Continuous fun sq : ℝ × P => fderiv ℝ (η sq.1) sq.2 := by
  have : (fun sq : ℝ × P => fderiv ℝ (η sq.1) sq.2) = fun sq =>
      (fderiv ℝ (Function.uncurry η) sq).comp (ContinuousLinearMap.inr ℝ ℝ P) := by
    funext sq
    have h1 : HasFDerivAt (fun q : P => (sq.1, q)) (ContinuousLinearMap.inr ℝ ℝ P) sq.2 :=
      hasFDerivAt_prodMk_right sq.1 sq.2
    exact ((hη.differentiable (by norm_num) _).hasFDerivAt.comp sq.2 h1).fderiv
  rw [this]; exact (hη.continuous_fderiv (by norm_num)).clm_comp continuous_const

theorem continuous_fderiv_shiftCutoff {η : ℝ → P → ℝ} (hη : ContDiff ℝ 2 (Function.uncurry η))
    {d : ℝ → E} (hd : Continuous d) :
    Continuous fun sq : ℝ × P => fderiv ℝ (shiftCutoff d η sq.1) sq.2 := by
  simp_rw [fderiv_shiftCutoff]
  exact (continuous_fderiv_slice hη).comp (continuous_fst.prodMk
    (continuous_snd.sub (pt0.continuous.comp (hd.comp continuous_fst))))

theorem continuous_shiftCutoff {η : ℝ → P → ℝ} (hη : ContDiff ℝ 2 (Function.uncurry η))
    {d : ℝ → E} (hd : Continuous d) : Continuous (Function.uncurry (shiftCutoff d η)) :=
  hη.continuous.comp (continuous_fst.prodMk
    (continuous_snd.sub (pt0.continuous.comp (hd.comp continuous_fst))))

/-- `max (x − k) 0 ^ 2 ≤ (|M| + |k|) ^ 2` when `|x| ≤ M`. -/
theorem max_sub_sq_le {x M k : ℝ} (hx : |x| ≤ M) : max (x - k) 0 ^ 2 ≤ (|M| + |k|) ^ 2 := by
  have h1 : 0 ≤ max (x - k) 0 := le_max_right _ _
  have h2 : max (x - k) 0 ≤ |M| + |k| := by
    rw [max_le_iff]; constructor
    · linarith [(abs_le.1 hx).2, le_abs_self M, neg_abs_le k]
    · positivity
  exact pow_le_pow_left₀ h1 h2 2

theorem norm_one_pt_le {w : E} : ‖((1 : ℝ), -(pt w 0))‖ ≤ 1 + ‖w‖ := by
  rw [Prod.norm_def, norm_neg, norm_pt_zero]
  exact max_le (by simp) (by linarith [norm_nonneg w])

theorem norm_zero_pt {w : E} : ‖((0 : ℝ), pt w 0)‖ = ‖w‖ := by
  rw [Prod.norm_def, norm_zero, norm_pt_zero, max_eq_right (norm_nonneg _)]

/-! ### The limit `Yₙ → X` -/

set_option maxHeartbeats 2000000 in
/-- **Passage to the limit in the frame.** If the inequalities `ShiftedIneq` hold for shifts
`dₙ → 0` (`‖dₙ‖ ≤ 1`) and frame velocities `gₙ → m` a.e. (`‖gₙ‖ ≤ K`), then the energy inequality
`DriftIneqAt` holds for `Θ`, the drift `V₀ − m/r` and the cutoff `η` itself. -/
theorem driftIneqAt_of_shiftedIneq {Θ : ℝ → E → ℝ} (hΘm : Measurable (Function.uncurry Θ)) {M : ℝ}
    (hΘb : ∀ s, ∀ᵐ y, |Θ s y| ≤ M) {V₀ : ℝ → E → E} (hV₀m : Measurable (Function.uncurry V₀))
    {R' C₂ : ℝ} (hV₀ : ∀ s, ∫⁻ y in BMO.cube 0 (R' + 1), ‖V₀ s y‖ₑ ≤ ENNReal.ofReal C₂)
    {m : ℝ → E} (hm : Measurable m) {K : ℝ} (hmK : ∀ s, ‖m s‖ ≤ K)
    {g : ℕ → ℝ → E} (hg : ∀ n, Measurable (g n)) (hgK : ∀ n s, ‖g n s‖ ≤ K)
    (hgm : ∀ᵐ s, Tendsto (fun n => g n s) atTop (𝓝 (m s)))
    {d : ℕ → ℝ → E} (hd : ∀ n, Continuous (d n)) (hd1 : ∀ n s, ‖d n s‖ ≤ 1)
    (hd0 : ∀ s, Tendsto (fun n => d n s) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) {a' b' k : ℝ} {η : ℝ → P → ℝ} (hη : ContDiff ℝ 2 (Function.uncurry η))
    (hηbox : ∀ s, IsBoxCutoff R' (η s))
    (hineq : ∀ n, ∀ᵐ s₁ ∂(volume.restrict (Ioo a' b')), ∀ s₂, s₁ < s₂ → s₂ ≤ b' →
      ShiftedIneq Θ V₀ η (d n) (g n) r k s₁ s₂) :
    ∀ᵐ s₁ ∂(volume.restrict (Ioo a' b')), ∀ s₂, s₁ < s₂ → s₂ ≤ b' →
      DriftIneqAt Θ (fun s y => V₀ s y - r⁻¹ • m s) k η s₁ s₂ := by
  obtain ⟨B, hB0, hB⟩ := cutoff_bounds hη hηbox a' b'
  set Mk : ℝ := (|M| + |k|) ^ 2 with hMk
  have hMk0 : 0 ≤ Mk := by positivity
  have hΘs : ∀ s, Measurable (Θ s) := fun s => hΘm.comp (measurable_const.prodMk measurable_id)
  have hΘH : ∀ s, ∀ q ∈ upperHalfSpace E, |poissonExtension (Θ s) q| ≤ M := fun s q hq =>
    abs_poissonExt_le_of_ae (hΘs s) (hΘb s) hq
  have hdiff : ∀ s, ∀ q ∈ upperHalfSpace E, DifferentiableAt ℝ (poissonExtension (Θ s)) q
      := fun s q hq =>
    differentiableAt_poissonExt_of_ae (hΘs s) (hΘb s) hq
  have hPm : Measurable (Function.uncurry fun s q => poissonExtension (Θ s) q) :=
    measurable_poissonExtension_uncurry hΘm
  have hη1 : Differentiable ℝ (Function.uncurry η) := hη.differentiable (by norm_num)
  have hDc : Continuous (fderiv ℝ (Function.uncurry η)) := hη.continuous_fderiv (by norm_num)
  have hζc : ∀ n, Continuous (Function.uncurry (shiftCutoff (d n) η)) := fun n =>
    continuous_shiftCutoff hη (hd n)
  have hζd : ∀ n, Continuous fun sq : ℝ × P => fderiv ℝ (shiftCutoff (d n) η sq.1) sq.2 := fun n =>
    continuous_fderiv_shiftCutoff hη (hd n)
  have hηd : Continuous fun sq : ℝ × P => fderiv ℝ (η sq.1) sq.2 := continuous_fderiv_slice hη
  -- bounds on the shifted cutoffs
  have hζB : ∀ n, ∀ s ∈ Icc a' b', ∀ q, |shiftCutoff (d n) η s q| ≤ B ∧
      ‖fderiv ℝ (shiftCutoff (d n) η s) q‖ ≤ B ∧
      |shiftCutoff (d n) η s q| * ‖fderiv ℝ (Function.uncurry η) (s, q - pt (d n s) 0)‖ ≤ B :=
    fun n s hs q => by
      simp only [shiftCutoff, fderiv_shiftCutoff]
      exact hB s hs _
  have hζ0 : ∀ n s, ∀ q ∉ box (N := N) (R' + 1), shiftCutoff (d n) η s q = 0 ∧
      fderiv ℝ (shiftCutoff (d n) η s) q = 0 :=
    fun n s q hq => shiftCutoff_eq_zero hηbox (hd1 n s) hq
  have hηB : ∀ s ∈ Icc a' b', ∀ q, |η s q| ≤ B ∧ ‖fderiv ℝ (η s) q‖ ≤ B ∧
      |η s q| * ‖fderiv ℝ (Function.uncurry η) (s, q)‖ ≤ B := hB
  have hη0 : ∀ s, ∀ q ∉ box (N := N) (R' + 1), η s q = 0 ∧ fderiv ℝ (η s) q = 0 := fun s q hq => by
    have hq' : q ∉ tsupport (η s) := fun h => hq ((hηbox s).2.2 h |> fun h' =>
      ⟨BMO.cube_mono 0 (by linarith) h'.1, by linarith [h'.2]⟩)
    exact ⟨image_eq_zero_of_notMem_tsupport hq', fderiv_eq_zero_of_notMem_tsupport hq'⟩
  have hpt_box : ∀ y : E, pt y 0 ∈ box (N := N) (R' + 1) → y ∈ BMO.cube 0 (R' + 1) := fun y hy => hy.1
  filter_upwards [ae_all_iff.2 hineq, ae_restrict_mem measurableSet_Ioo] with s₁ hs₁ hs₁m
  intro s₂ h12 h2
  have hs₁I : s₁ ∈ Icc a' b' := ⟨hs₁m.1.le, hs₁m.2.le⟩
  have hs₂I : s₂ ∈ Icc a' b' := ⟨by linarith [hs₁m.1], h2⟩
  have hIoc : ∀ s ∈ Ioc s₁ s₂, s ∈ Icc a' b' := fun s hs => ⟨by linarith [hs₁m.1, hs.1], hs.2.trans h2⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hmK 0)
  -- ### (C1) the boundary terms
  set bndE : E → ℝ≥0∞ := (BMO.cube (0 : E) (R' + 1)).indicator fun _ => ENNReal.ofReal (B ^ 2 * Mk)
    with hbndE_def
  have hbndE : ∫⁻ y, bndE y ≠ ⊤ := by
    rw [hbndE_def, lintegral_indicator_const (BMO.measurableSet_cube _ _)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (BMO.volume_cube_ne_top _ _)
  have hBt : ∀ s ∈ Icc a' b',
      Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (shiftCutoff (d n) η s (pt y 0) ^ 2 * max (Θ s y - k) 0 ^ 2))
        atTop (𝓝 (∫⁻ y, ENNReal.ofReal (η s (pt y 0) ^ 2 * max (Θ s y - k) 0 ^ 2))) ∧
      (∫⁻ y, ENNReal.ofReal (η s (pt y 0) ^ 2 * max (Θ s y - k) 0 ^ 2)) ≤ ∫⁻ y, bndE y := by
    intro s hs
    have hmeas : ∀ n, Measurable fun y =>
        ENNReal.ofReal (shiftCutoff (d n) η s (pt y 0) ^ 2 * max (Θ s y - k) 0 ^ 2) := fun n =>
      ((((hζc n).comp (continuous_const.prodMk pt0.continuous)).measurable.pow_const 2).mul
        ((((hΘs s).sub_const k).max measurable_const).pow_const 2)).ennreal_ofReal
    have hbd : ∀ n, (fun y => ENNReal.ofReal (shiftCutoff (d n) η s (pt y 0) ^ 2 *
        max (Θ s y - k) 0 ^ 2)) ≤ᵐ[volume] bndE := fun n => by
      filter_upwards [hΘb s] with y hy
      by_cases hyc : y ∈ BMO.cube 0 (R' + 1)
      · simp only [hbndE_def, indicator_of_mem hyc]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : shiftCutoff (d n) η s (pt y 0) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hζB n s hs (pt y 0)).1 2
        exact mul_le_mul h1 (max_sub_sq_le hy) (by positivity) (by positivity)
      · have : shiftCutoff (d n) η s (pt y 0) = 0 :=
          (hζ0 n s (pt y 0) fun h => hyc (hpt_box y h)).1
        simp [this]
    have hconv : Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (shiftCutoff (d n) η s (pt y 0) ^ 2 *
        max (Θ s y - k) 0 ^ 2)) atTop (𝓝 (∫⁻ y, ENNReal.ofReal (η s (pt y 0) ^ 2 *
          max (Θ s y - k) 0 ^ 2))) := by
      refine tendsto_lintegral_of_dominated_convergence bndE hmeas hbd hbndE (ae_of_all _ fun y => ?_)
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (((tendsto_shiftCutoff hη (hd0 s) (pt y 0)).1.pow 2).mul_const _)
    exact ⟨hconv, le_of_tendsto' hconv fun n => lintegral_mono_ae (hbd n)⟩
  -- ### the product measure on `(s₁, s₂] × {z > 0}`
  set μP := (volume : Measure ℝ).prod (volume : Measure P) with hμP
  set SH := Ioc s₁ s₂ ×ˢ upperHalfSpace E with hSH
  have hSHm : MeasurableSet SH := measurableSet_Ioc.prod measurableSet_H
  set bndH : ℝ × P → ℝ≥0∞ :=
    (Ioc s₁ s₂ ×ˢ box (N := N) (R' + 1)).indicator fun _ => ENNReal.ofReal (B ^ 2 * Mk) with hbndH_def
  have hbndH : ∫⁻ sq in SH, bndH sq ∂μP ≠ ⊤ := by
    rw [hbndH_def, lintegral_indicator_const (measurableSet_Ioc.prod (measurableSet_box _))]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_
      (Measure.restrict_le_self _))
    rw [hμP, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_box_lt_top _).ne
  have hHm : MeasurableSet {sq : ℝ × P | sq.2 ∈ upperHalfSpace E} := measurable_snd measurableSet_H
  -- ### (C2) the cutoff-gradient terms
  have hCt : Tendsto (fun n => ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
      ENNReal.ofReal (cutoffGradSq (shiftCutoff (d n) η s) (poissonExtension (Θ s)) k q)) atTop
      (𝓝 (∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (η s) (poissonExtension (Θ s)) k q))) ∧
      (∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (η s) (poissonExtension (Θ s)) k q)) ≤ ∫⁻ sq in SH,
            bndH sq ∂μP := by
    have hmeas : ∀ (ζ : ℝ → P → ℝ), (Continuous fun sq : ℝ × P => fderiv ℝ (ζ sq.1) sq.2) →
        Measurable fun sq : ℝ × P => if sq.2 ∈ upperHalfSpace E then
          ENNReal.ofReal (cutoffGradSq (ζ sq.1) (poissonExtension (Θ sq.1)) k sq.2) else 0
              := fun ζ hζ => by
      refine Measurable.ite hHm ?_ measurable_const
      simp only [cutoffGradSq]
      exact ((hζ.measurable.norm.pow_const 2).mul
        (((hPm.sub_const k).max measurable_const).pow_const 2)).ennreal_ofReal
    have hbd : ∀ n, (fun sq : ℝ × P => if sq.2 ∈ upperHalfSpace E then
        ENNReal.ofReal (cutoffGradSq (shiftCutoff (d n) η sq.1) (poissonExtension (Θ sq.1)) k sq.2)
            else 0)
        ≤ᵐ[μP.restrict SH] bndH := fun n => by
      filter_upwards [ae_restrict_mem hSHm] with sq hsq
      obtain ⟨hs, hq⟩ := hsq
      rw [if_pos hq]
      by_cases hqb : sq.2 ∈ box (N := N) (R' + 1)
      · simp only [hbndH_def, indicator_of_mem (Set.mk_mem_prod hs hqb)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [cutoffGradSq]
        have h1 : ‖fderiv ℝ (shiftCutoff (d n) η sq.1) sq.2‖ ^ 2 ≤ B ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hζB n sq.1 (hIoc _ hs) sq.2).2.1 2
        exact mul_le_mul h1 (max_sub_sq_le (hΘH sq.1 sq.2 hq)) (by positivity) (by positivity)
      · have := (hζ0 n sq.1 sq.2 hqb).2
        simp [cutoffGradSq, this]
    have hconv : Tendsto (fun n => ∫⁻ sq in SH, (if sq.2 ∈ upperHalfSpace E then
        ENNReal.ofReal (cutoffGradSq (shiftCutoff (d n) η sq.1) (poissonExtension (Θ sq.1)) k sq.2)
            else 0) ∂μP)
        atTop (𝓝 (∫⁻ sq in SH, (if sq.2 ∈ upperHalfSpace E then
          ENNReal.ofReal (cutoffGradSq (η sq.1) (poissonExtension (Θ sq.1)) k sq.2) else 0) ∂μP))
              := by
      refine tendsto_lintegral_of_dominated_convergence bndH (fun n => hmeas _ (hζd n)) hbd hbndH
        (ae_of_all _ fun sq => ?_)
      by_cases hq : sq.2 ∈ upperHalfSpace E
      · simp only [if_pos hq, cutoffGradSq]
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          ((((tendsto_shiftCutoff hη (hd0 sq.1) sq.2).2.1.norm).pow 2).mul_const _)
      · simp only [if_neg hq]; exact tendsto_const_nhds
    have e : ∀ n, (∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (shiftCutoff (d n) η s) (poissonExtension (Θ s)) k q)) =
        ∫⁻ sq in SH, (if sq.2 ∈ upperHalfSpace E then
          ENNReal.ofReal (cutoffGradSq (shiftCutoff (d n) η sq.1) (poissonExtension (Θ sq.1)) k
              sq.2)
          else 0) ∂μP := fun n =>
      lintegral_Ioc_H_eq (f := fun s q =>
        ENNReal.ofReal (cutoffGradSq (shiftCutoff (d n) η s) (poissonExtension (Θ s)) k q)) (hmeas _
            (hζd n)) s₁ s₂
    have e' : (∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (η s) (poissonExtension (Θ s)) k q)) =
        ∫⁻ sq in SH, (if sq.2 ∈ upperHalfSpace E then
          ENNReal.ofReal (cutoffGradSq (η sq.1) (poissonExtension (Θ sq.1)) k sq.2) else 0) ∂μP :=
      lintegral_Ioc_H_eq (f := fun s q =>
        ENNReal.ofReal (cutoffGradSq (η s) (poissonExtension (Θ s)) k q)) (hmeas _ hηd) s₁ s₂
    rw [e']
    simp_rw [e]
    exact ⟨hconv, le_of_tendsto' hconv fun n => lintegral_mono_ae (hbd n)⟩
  -- ### (C3) Fatou for the gradient terms
  have hGt : (∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
      ENNReal.ofReal (truncGradSq (η s) (poissonExtension (Θ s)) k q)) ≤
      liminf (fun n => ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq (shiftCutoff (d n) η s) (poissonExtension (Θ s)) k q)) atTop
            := by
    have hmeas : ∀ (ζ : ℝ → P → ℝ), Continuous (Function.uncurry ζ) →
        (Continuous fun sq : ℝ × P => fderiv ℝ (ζ sq.1) sq.2) →
        Measurable fun sq : ℝ × P => if sq.2 ∈ upperHalfSpace E then
          ENNReal.ofReal (truncGradSq (ζ sq.1) (poissonExtension (Θ sq.1)) k sq.2) else 0 :=
      fun ζ h1 h2 => measurable_truncGradSq_param h1.measurable h2.measurable hPm hdiff k
    have e : ∀ n, (∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq (shiftCutoff (d n) η s) (poissonExtension (Θ s)) k q)) =
        ∫⁻ sq in SH, (if sq.2 ∈ upperHalfSpace E then
          ENNReal.ofReal (truncGradSq (shiftCutoff (d n) η sq.1) (poissonExtension (Θ sq.1)) k sq.2)
          else 0) ∂μP := fun n =>
      lintegral_Ioc_H_eq (f := fun s q =>
        ENNReal.ofReal (truncGradSq (shiftCutoff (d n) η s) (poissonExtension (Θ s)) k q))
        (hmeas _ (hζc n) (hζd n)) s₁ s₂
    have e' : (∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq (η s) (poissonExtension (Θ s)) k q)) =
        ∫⁻ sq in SH, (if sq.2 ∈ upperHalfSpace E then
          ENNReal.ofReal (truncGradSq (η sq.1) (poissonExtension (Θ sq.1)) k sq.2) else 0) ∂μP :=
      lintegral_Ioc_H_eq (f := fun s q =>
        ENNReal.ofReal (truncGradSq (η s) (poissonExtension (Θ s)) k q)) (hmeas _ hη.continuous hηd)
            s₁ s₂
    rw [e']
    simp_rw [e]
    refine le_trans (lintegral_mono fun sq => le_of_eq ?_)
      (lintegral_liminf_le fun n => hmeas _ (hζc n) (hζd n))
    by_cases hq : sq.2 ∈ upperHalfSpace E
    · simp only [if_pos hq, truncGradSq]
      refine (Tendsto.liminf_eq ?_).symm
      refine (ENNReal.continuous_ofReal.tendsto _).comp (((Tendsto.add ?_ ?_).norm).pow 2)
      · exact tendsto_const_nhds.smul (tendsto_shiftCutoff hη (hd0 sq.1) sq.2).2.1
      · refine Tendsto.smul_const ?_ _
        split_ifs
        · exact (tendsto_shiftCutoff hη (hd0 sq.1) sq.2).1
        · exact tendsto_const_nhds
    · simp only [if_neg hq, liminf_const]
  -- ### (C4) the `∂ₜη` and drift terms
  set μR := (volume.restrict (Ioc s₁ s₂)).prod (volume : Measure E) with hμR
  set cb := BMO.cube (0 : E) (R' + 1) with hcb
  have hcbm : MeasurableSet cb := BMO.measurableSet_cube _ _
  have hΘae : ∀ᵐ sq ∂μR, |Θ sq.1 sq.2| ≤ M := by
    have hset : MeasurableSet {sq : ℝ × E | ‖Function.uncurry Θ sq‖ ≤ M} :=
      measurableSet_le hΘm.norm measurable_const
    have : ∀ᵐ sq ∂μR, sq ∈ {sq : ℝ × E | ‖Function.uncurry Θ sq‖ ≤ M} :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (μ := volume.restrict (Ioc s₁ s₂)) hset).2
        (ae_of_all _ fun s => (hΘb s).mono fun y hy => by
          simpa [Real.norm_eq_abs] using hy)
    exact this.mono fun sq h => by
      have h' : ‖Function.uncurry Θ sq‖ ≤ M := h
      rw [Real.norm_eq_abs] at h'; exact h'
  have hgae : ∀ᵐ sq ∂μR, Tendsto (fun n => g n sq.1) atTop (𝓝 (m sq.1)) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hgm)
  have hsae : ∀ᵐ sq ∂μR, sq.1 ∈ Icc a' b' :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hIoc s hs)
  -- dominating functions
  set Λ₁ : ℝ × E → ℝ := fun sq => B * (1 + r⁻¹ * K) * Mk * cb.indicator (fun _ => (1 : ℝ)) sq.2
    with hΛ₁
  set Λ₂ : ℝ × E → ℝ := fun sq => B * Mk * cb.indicator (fun y => ‖V₀ sq.1 y‖) sq.2 with hΛ₂
  have hμRcb : μR (Prod.snd ⁻¹' cb) ≠ ⊤ := by
    rw [show Prod.snd ⁻¹' cb = (univ : Set ℝ) ×ˢ cb by ext sq; simp, hμR, Measure.prod_prod,
      Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (BMO.volume_cube_ne_top _ _)
  have hΛ₁i : Integrable Λ₁ μR := by
    have : Λ₁ = fun sq => B * (1 + r⁻¹ * K) * Mk * (Prod.snd ⁻¹' cb).indicator (fun _ => (1 : ℝ)) sq := by
      funext sq; simp only [hΛ₁, Set.indicator, Set.mem_preimage]
    rw [this]
    exact ((integrableOn_const hμRcb).integrable_indicator (hcbm.preimage measurable_snd)).const_mul _
  have hΛ₂i : Integrable Λ₂ μR := by
    have hmeasΛ : Measurable fun sq : ℝ × E => cb.indicator (fun y => ‖V₀ sq.1 y‖) sq.2 := by
      have : (fun sq : ℝ × E => cb.indicator (fun y => ‖V₀ sq.1 y‖) sq.2) =
          (Prod.snd ⁻¹' cb).indicator fun sq => ‖V₀ sq.1 sq.2‖ := by
        funext sq; simp only [Set.indicator, Set.mem_preimage]
      rw [this]
      exact hV₀m.norm.indicator (hcbm.preimage measurable_snd)
    refine (Integrable.const_mul ?_ _)
    refine ⟨hmeasΛ.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, hμR, lintegral_prod _ hmeasΛ.enorm.aemeasurable]
    calc ∫⁻ s in Ioc s₁ s₂, ∫⁻ y, ‖cb.indicator (fun y => ‖V₀ s y‖) y‖ₑ
        ≤ ∫⁻ _ in Ioc s₁ s₂, ENNReal.ofReal C₂ := by
          refine lintegral_mono fun s => ?_
          calc ∫⁻ y, ‖cb.indicator (fun y => ‖V₀ s y‖) y‖ₑ = ∫⁻ y in cb, ‖V₀ s y‖ₑ := by
                rw [← lintegral_indicator hcbm]
                congr 1; funext y
                by_cases hy : y ∈ cb <;> simp [Set.indicator, hy]
            _ ≤ ENNReal.ofReal C₂ := hV₀ s
      _ < ⊤ := by
          rw [lintegral_const]
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hΛ₁₂i : Integrable (fun sq => Λ₁ sq + Λ₂ sq) μR := hΛ₁i.add hΛ₂i
  -- measurability of the integrands
  have hmeasF : ∀ (c : ℝ × E → ℝ) (L : ℝ × E → ((ℝ × P) →L[ℝ] ℝ)) (W : ℝ × E → ℝ × P),
      Measurable c → Measurable L → Measurable W →
      Measurable fun sq => c sq * L sq (W sq) * max (Θ sq.1 sq.2 - k) 0 ^ 2 :=
    fun c L W hc hL hW => (hc.mul (measurable_clm_eval hL hW)).mul
      (((hΘm.sub_const k).max measurable_const).pow_const 2)
  have hpt0m : Measurable fun sq : ℝ × E => pt sq.2 0 := pt0.continuous.measurable.comp measurable_snd
  have hcn : ∀ n, Measurable fun sq : ℝ × E => shiftCutoff (d n) η sq.1 (pt sq.2 0) := fun n =>
    ((hζc n).comp (continuous_fst.prodMk (pt0.continuous.comp continuous_snd))).measurable
  have hLn : ∀ n, Measurable fun sq : ℝ × E =>
      fderiv ℝ (Function.uncurry η) (sq.1, pt sq.2 0 - pt (d n sq.1) 0) := fun n =>
    (hDc.comp (continuous_fst.prodMk ((pt0.continuous.comp continuous_snd).sub
      (pt0.continuous.comp ((hd n).comp continuous_fst))))).measurable
  have hcl : Measurable fun sq : ℝ × E => η sq.1 (pt sq.2 0) :=
    (hη.continuous.comp (continuous_fst.prodMk (pt0.continuous.comp continuous_snd))).measurable
  have hLl : Measurable fun sq : ℝ × E => fderiv ℝ (Function.uncurry η) (sq.1, pt sq.2 0) :=
    (hDc.comp (continuous_fst.prodMk (pt0.continuous.comp continuous_snd))).measurable
  have hW1 : ∀ n, Measurable fun sq : ℝ × E => ((1 : ℝ), -(r⁻¹ • pt (g n sq.1) 0)) := fun n =>
    measurable_const.prodMk ((pt0.continuous.measurable.comp ((hg n).comp measurable_fst)).const_smul
      r⁻¹).neg
  have hW1l : Measurable fun sq : ℝ × E => ((1 : ℝ), -(r⁻¹ • pt (m sq.1) 0)) :=
    measurable_const.prodMk ((pt0.continuous.measurable.comp (hm.comp measurable_fst)).const_smul
      r⁻¹).neg
  have hW2 : Measurable fun sq : ℝ × E => ((0 : ℝ), pt (V₀ sq.1 sq.2) 0) :=
    measurable_const.prodMk (pt0.continuous.measurable.comp hV₀m)
  have hW4 : Measurable fun sq : ℝ × E => ((0 : ℝ), pt (V₀ sq.1 sq.2) 0 - r⁻¹ • pt (m sq.1) 0) :=
    measurable_const.prodMk ((pt0.continuous.measurable.comp hV₀m).sub
      ((pt0.continuous.measurable.comp (hm.comp measurable_fst)).const_smul r⁻¹))
  -- the pointwise bound
  have hbound : ∀ (a : ℝ) (L : (ℝ × P) →L[ℝ] ℝ) (w : ℝ × P) (X A Wn : ℝ), |a| * ‖L‖ ≤ A →
      ‖w‖ ≤ Wn → 0 ≤ X → X ≤ Mk → 0 ≤ Wn → ‖a * L w * X‖ ≤ A * Wn * Mk := by
    intro a L w X A Wn hA hw hX hXM hWn
    have hA0 : 0 ≤ |a| * ‖L‖ := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hX, ← Real.norm_eq_abs (L w)]
    calc |a| * ‖L w‖ * X ≤ |a| * (‖L‖ * ‖w‖) * X := by gcongr; exact L.le_opNorm w
      _ = (|a| * ‖L‖) * ‖w‖ * X := by ring
      _ ≤ A * Wn * Mk :=
          mul_le_mul (mul_le_mul hA hw (norm_nonneg _) (hA0.trans hA)) hXM hX
            (mul_nonneg (hA0.trans hA) hWn)
  have hw1 : ∀ n s, ‖((1 : ℝ), -(r⁻¹ • pt (g n s) 0))‖ ≤ 1 + r⁻¹ * K := fun n s => by
    rw [smul_pt, mul_zero]
    refine norm_one_pt_le.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    gcongr; exact hgK n s
  have hw1l : ∀ s, ‖((1 : ℝ), -(r⁻¹ • pt (m s) 0))‖ ≤ 1 + r⁻¹ * K := fun s => by
    rw [smul_pt, mul_zero]
    refine norm_one_pt_le.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    gcongr; exact hmK s
  have hw4 : ∀ s y, ‖((0 : ℝ), pt (V₀ s y) 0 - r⁻¹ • pt (m s) 0)‖ ≤ ‖V₀ s y‖ + r⁻¹ * K := fun s y => by
    rw [smul_pt, mul_zero, pt_sub, sub_zero, norm_zero_pt]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    gcongr; exact hmK s
  have h1rK : 0 ≤ 1 + r⁻¹ * K := by positivity
  -- the integrands and their bounds
  set F1 : ℕ → ℝ × E → ℝ := fun n sq =>
    drf η (d n) Θ k (fun s _ => (1, -(r⁻¹ • pt (g n s) 0))) sq.1 sq.2 with hF1
  set F2 : ℕ → ℝ × E → ℝ := fun n sq =>
    drf η (d n) Θ k (fun s y => (0, pt (V₀ s y) 0)) sq.1 sq.2 with hF2
  set F1l : ℝ × E → ℝ := fun sq => η sq.1 (pt sq.2 0) *
    fderiv ℝ (Function.uncurry η) (sq.1, pt sq.2 0) (1, -(r⁻¹ • pt (m sq.1) 0)) *
    max (Θ sq.1 sq.2 - k) 0 ^ 2 with hF1l
  set F2l : ℝ × E → ℝ := fun sq => η sq.1 (pt sq.2 0) *
    fderiv ℝ (Function.uncurry η) (sq.1, pt sq.2 0) (0, pt (V₀ sq.1 sq.2) 0) *
    max (Θ sq.1 sq.2 - k) 0 ^ 2 with hF2l
  set F3 : ℝ × E → ℝ := fun sq => η sq.1 (pt sq.2 0) *
    fderiv ℝ (Function.uncurry η) (sq.1, pt sq.2 0) (1, 0) * max (Θ sq.1 sq.2 - k) 0 ^ 2 with hF3
  set F4 : ℝ × E → ℝ := fun sq => η sq.1 (pt sq.2 0) *
    fderiv ℝ (Function.uncurry η) (sq.1, pt sq.2 0) (0, pt (V₀ sq.1 sq.2) 0 - r⁻¹ • pt (m sq.1) 0) *
    max (Θ sq.1 sq.2 - k) 0 ^ 2 with hF4
  have hF1m : ∀ n, Measurable (F1 n) := fun n => hmeasF _ _ _ (hcn n) (hLn n) (hW1 n)
  have hF2m : ∀ n, Measurable (F2 n) := fun n => hmeasF _ _ _ (hcn n) (hLn n) hW2
  have hF1lm : Measurable F1l := hmeasF _ _ _ hcl hLl hW1l
  have hF2lm : Measurable F2l := hmeasF _ _ _ hcl hLl hW2
  have hF3m : Measurable F3 := hmeasF _ _ _ hcl hLl measurable_const
  have hF4m : Measurable F4 := hmeasF _ _ _ hcl hLl hW4
  have hF1b : ∀ n, ∀ᵐ sq ∂μR, ‖F1 n sq‖ ≤ Λ₁ sq := fun n => by
    filter_upwards [hΘae, hsae] with sq hΘ hs
    by_cases hy : sq.2 ∈ cb
    · simp only [hΛ₁, indicator_of_mem hy, mul_one]
      exact hbound _ _ _ _ _ _ (hζB n sq.1 hs (pt sq.2 0)).2.2 (hw1 n sq.1) (by positivity)
        (max_sub_sq_le hΘ) h1rK
    · have h0 := (hζ0 n sq.1 (pt sq.2 0) fun h => hy (hpt_box _ h)).1
      simp [hF1, drf, h0, hΛ₁, indicator_of_notMem hy]
  have hF2b : ∀ n, ∀ᵐ sq ∂μR, ‖F2 n sq‖ ≤ Λ₂ sq := fun n => by
    filter_upwards [hΘae, hsae] with sq hΘ hs
    by_cases hy : sq.2 ∈ cb
    · simp only [hΛ₂, indicator_of_mem hy]
      rw [show B * Mk * ‖V₀ sq.1 sq.2‖ = B * ‖V₀ sq.1 sq.2‖ * Mk by ring]
      exact hbound _ _ _ _ _ _ (hζB n sq.1 hs (pt sq.2 0)).2.2 norm_zero_pt.le (by positivity)
        (max_sub_sq_le hΘ) (norm_nonneg _)
    · have h0 := (hζ0 n sq.1 (pt sq.2 0) fun h => hy (hpt_box _ h)).1
      simp [hF2, drf, h0, hΛ₂, indicator_of_notMem hy]
  have hηpt0 : ∀ s y, y ∉ cb → η s (pt y 0) = 0 := fun s y hy =>
    (hη0 s (pt y 0) fun h => hy (hpt_box _ h)).1
  have hF1lb : ∀ᵐ sq ∂μR, ‖F1l sq‖ ≤ Λ₁ sq := by
    filter_upwards [hΘae, hsae] with sq hΘ hs
    by_cases hy : sq.2 ∈ cb
    · simp only [hΛ₁, indicator_of_mem hy, mul_one]
      exact hbound _ _ _ _ _ _ (hηB sq.1 hs (pt sq.2 0)).2.2 (hw1l sq.1) (by positivity)
        (max_sub_sq_le hΘ) h1rK
    · simp [hF1l, hηpt0 _ _ hy, hΛ₁, indicator_of_notMem hy]
  have hF2lb : ∀ᵐ sq ∂μR, ‖F2l sq‖ ≤ Λ₂ sq := by
    filter_upwards [hΘae, hsae] with sq hΘ hs
    by_cases hy : sq.2 ∈ cb
    · simp only [hΛ₂, indicator_of_mem hy]
      rw [show B * Mk * ‖V₀ sq.1 sq.2‖ = B * ‖V₀ sq.1 sq.2‖ * Mk by ring]
      exact hbound _ _ _ _ _ _ (hηB sq.1 hs (pt sq.2 0)).2.2 norm_zero_pt.le (by positivity)
        (max_sub_sq_le hΘ) (norm_nonneg _)
    · simp [hF2l, hηpt0 _ _ hy, hΛ₂, indicator_of_notMem hy]
  have hF3b : ∀ᵐ sq ∂μR, ‖F3 sq‖ ≤ Λ₁ sq := by
    filter_upwards [hΘae, hsae] with sq hΘ hs
    by_cases hy : sq.2 ∈ cb
    · simp only [hΛ₁, indicator_of_mem hy, mul_one]
      refine (hbound _ _ _ _ B 1 (hηB sq.1 hs (pt sq.2 0)).2.2 ?_ (by positivity)
        (max_sub_sq_le hΘ) zero_le_one).trans ?_
      · rw [Prod.norm_def, norm_zero]; simp
      · nlinarith [mul_nonneg (mul_nonneg hB0 hMk0) (mul_nonneg (inv_pos.2 hr).le hK0)]
    · simp [hF3, hηpt0 _ _ hy, hΛ₁, indicator_of_notMem hy]
  have hF4b : ∀ᵐ sq ∂μR, ‖F4 sq‖ ≤ Λ₁ sq + Λ₂ sq := by
    filter_upwards [hΘae, hsae] with sq hΘ hs
    by_cases hy : sq.2 ∈ cb
    · simp only [hΛ₁, hΛ₂, indicator_of_mem hy, mul_one]
      refine (hbound _ _ _ _ B _ (hηB sq.1 hs (pt sq.2 0)).2.2 (hw4 sq.1 sq.2) (by positivity)
        (max_sub_sq_le hΘ) (by positivity)).trans ?_
      have : 0 ≤ B * Mk := by positivity
      nlinarith [norm_nonneg (V₀ sq.1 sq.2), mul_nonneg this (mul_nonneg (inv_pos.2 hr).le hK0)]
    · simp [hF4, hηpt0 _ _ hy, hΛ₁, hΛ₂, indicator_of_notMem hy]
  have hF1i : ∀ n, Integrable (F1 n) μR := fun n =>
    hΛ₁i.mono' (hF1m n).aestronglyMeasurable (hF1b n)
  have hF2i : ∀ n, Integrable (F2 n) μR := fun n =>
    hΛ₂i.mono' (hF2m n).aestronglyMeasurable (hF2b n)
  have hF1li : Integrable F1l μR := hΛ₁i.mono' hF1lm.aestronglyMeasurable hF1lb
  have hF2li : Integrable F2l μR := hΛ₂i.mono' hF2lm.aestronglyMeasurable hF2lb
  have hF3i : Integrable F3 μR := hΛ₁i.mono' hF3m.aestronglyMeasurable hF3b
  have hF4i : Integrable F4 μR := hΛ₁₂i.mono' hF4m.aestronglyMeasurable hF4b
  -- convergence of the integrands
  have heval : Continuous fun p : ((ℝ × P) →L[ℝ] ℝ) × (ℝ × P) => p.1 p.2 :=
    (isBoundedBilinearMap_apply : IsBoundedBilinearMap ℝ fun p : ((ℝ × P) →L[ℝ] ℝ) × (ℝ × P) =>
      p.1 p.2).continuous
  have hF1c : ∀ᵐ sq ∂μR, Tendsto (fun n => F1 n sq) atTop (𝓝 (F1l sq)) := by
    filter_upwards [hgae] with sq hg'
    obtain ⟨h1, -, h3⟩ := tendsto_shiftCutoff hη (hd0 sq.1) (pt sq.2 0)
    have hw : Tendsto (fun n => ((1 : ℝ), -(r⁻¹ • pt (g n sq.1) 0))) atTop
        (𝓝 ((1 : ℝ), -(r⁻¹ • pt (m sq.1) 0))) :=
      tendsto_const_nhds.prodMk_nhds ((((pt0.continuous.tendsto _).comp hg').const_smul r⁻¹).neg)
    exact (h1.mul ((heval.tendsto _).comp (h3.prodMk_nhds hw))).mul tendsto_const_nhds
  have hF2c : ∀ sq, Tendsto (fun n => F2 n sq) atTop (𝓝 (F2l sq)) := fun sq => by
    obtain ⟨h1, -, h3⟩ := tendsto_shiftCutoff hη (hd0 sq.1) (pt sq.2 0)
    exact (h1.mul ((heval.tendsto _).comp (h3.prodMk_nhds tendsto_const_nhds))).mul
      tendsto_const_nhds
  have hT1 : Tendsto (fun n => ∫ sq, F1 n sq ∂μR) atTop (𝓝 (∫ sq, F1l sq ∂μR)) :=
    tendsto_integral_of_dominated_convergence Λ₁ (fun n => (hF1m n).aestronglyMeasurable) hΛ₁i hF1b
      hF1c
  have hT2 : Tendsto (fun n => ∫ sq, F2 n sq ∂μR) atTop (𝓝 (∫ sq, F2l sq ∂μR)) :=
    tendsto_integral_of_dominated_convergence Λ₂ (fun n => (hF2m n).aestronglyMeasurable) hΛ₂i hF2b
      (ae_of_all _ hF2c)
  -- ### (C5) the limit terms are the `∂ₜη` and drift terms
  have hDT : (∫ s in Ioc s₁ s₂, ∫ y, η s (pt y 0) * deriv (fun s => η s (pt y 0)) s *
      max (Θ s y - k) 0 ^ 2) = ∫ sq, F3 sq ∂μR := by
    rw [integral_prod _ hF3i]
    simp only [hF3]
    simp_rw [deriv_eq_fderiv_uncurry (hη1 _)]
  have hDR : (∫ s in Ioc s₁ s₂, ∫ y, η s (pt y 0) * fderiv ℝ (η s) (pt y 0)
      (pt (V₀ s y - r⁻¹ • m s) 0) * max (Θ s y - k) 0 ^ 2) = ∫ sq, F4 sq ∂μR := by
    rw [integral_prod _ hF4i]
    simp only [hF4]
    congr 1; funext s; congr 1; funext y
    rw [fderiv_eq_fderiv_uncurry (hη1 _), show pt (V₀ s y - r⁻¹ • m s) 0 =
      pt (V₀ s y) 0 - r⁻¹ • pt (m s) 0 by rw [smul_pt, mul_zero, pt_sub, sub_zero]]
  have hsum : (∫ sq, F1l sq ∂μR) + ∫ sq, F2l sq ∂μR = (∫ sq, F3 sq ∂μR) + ∫ sq, F4 sq ∂μR := by
    rw [← integral_add hF1li hF2li, ← integral_add hF3i hF4i]
    congr 1; funext sq
    have key : ∀ (L : (ℝ × P) →L[ℝ] ℝ) (a b : P), L (1, -a) + L (0, b) = L (1, 0) + L (0, b - a) := by
      intro L a b
      rw [← map_add, ← map_add]; congr 1
      ext
      · simp
      · simp only [Prod.snd_add]; abel
    simp only [hF1l, hF2l, hF3, hF4]
    linear_combination (η sq.1 (pt sq.2 0) * max (Θ sq.1 sq.2 - k) 0 ^ 2) *
      key (fderiv ℝ (Function.uncurry η) (sq.1, pt sq.2 0)) (r⁻¹ • pt (m sq.1) 0) (pt (V₀ sq.1 sq.2) 0)
  -- ### assembly
  have hn : ∀ n, ShiftedIneq Θ V₀ η (d n) (g n) r k s₁ s₂ := fun n => hs₁ n s₂ h12 h2
  set Gn : ℕ → ℝ≥0∞ := fun n => ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
    ENNReal.ofReal (truncGradSq (shiftCutoff (d n) η s) (poissonExtension (Θ s)) k q) with hGn
  set Btn : ℕ → ℝ → ℝ≥0∞ := fun n s => ∫⁻ y,
    ENNReal.ofReal (shiftCutoff (d n) η s (pt y 0) ^ 2 * max (Θ s y - k) 0 ^ 2) with hBtn
  set Ctn : ℕ → ℝ≥0∞ := fun n => ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
    ENNReal.ofReal (cutoffGradSq (shiftCutoff (d n) η s) (poissonExtension (Θ s)) k q) with hCtn
  have hin : ∀ n, Gn n < ⊤ ∧ (Gn n).toReal + (Btn n s₂).toReal / 2 ≤ (Btn n s₁).toReal / 2 +
      (Ctn n).toReal + (∫ sq, F1 n sq ∂μR) + ∫ sq, F2 n sq ∂μR := fun n => by
    obtain ⟨h1, -, h3⟩ := hn n
    refine ⟨h1, ?_⟩
    rw [integral_prod _ (hF1i n), integral_prod _ (hF2i n)]
    exact h3
  set Gl : ℝ≥0∞ := ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
    ENNReal.ofReal (truncGradSq (η s) (poissonExtension (Θ s)) k q) with hGl
  set Btl : ℝ → ℝ≥0∞ := fun s => ∫⁻ y,
    ENNReal.ofReal (η s (pt y 0) ^ 2 * max (Θ s y - k) 0 ^ 2) with hBtl
  set Ctl : ℝ≥0∞ := ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
    ENNReal.ofReal (cutoffGradSq (η s) (poissonExtension (Θ s)) k q) with hCtl
  have hB1t : Btl s₁ ≠ ⊤ := ne_top_of_le_ne_top hbndE (hBt s₁ hs₁I).2
  have hB2t : Btl s₂ ≠ ⊤ := ne_top_of_le_ne_top hbndE (hBt s₂ hs₂I).2
  have hCtt : Ctl ≠ ⊤ := ne_top_of_le_ne_top hbndH hCt.2
  set Sn : ℕ → ℝ := fun n => (Btn n s₁).toReal / 2 + (Ctn n).toReal + (∫ sq, F1 n sq ∂μR) +
    (∫ sq, F2 n sq ∂μR) - (Btn n s₂).toReal / 2 with hSn
  set Sl : ℝ := (Btl s₁).toReal / 2 + Ctl.toReal + (∫ sq, F1l sq ∂μR) + (∫ sq, F2l sq ∂μR) -
    (Btl s₂).toReal / 2 with hSl
  have hSc : Tendsto Sn atTop (𝓝 Sl) := by
    have e1 := (ENNReal.tendsto_toReal hB1t).comp (hBt s₁ hs₁I).1
    have e2 := (ENNReal.tendsto_toReal hB2t).comp (hBt s₂ hs₂I).1
    have e3 := (ENNReal.tendsto_toReal hCtt).comp hCt.1
    exact ((((e1.div_const 2).add e3).add hT1).add hT2).sub (e2.div_const 2)
  have hSn0 : ∀ n, 0 ≤ Sn n := fun n => by
    have := (hin n).2; simp only [hSn]; linarith [ENNReal.toReal_nonneg (a := Gn n)]
  have hSl0 : 0 ≤ Sl := ge_of_tendsto' hSc hSn0
  have hGle : ∀ n, Gn n ≤ ENNReal.ofReal (Sn n) := fun n => by
    rw [ENNReal.le_ofReal_iff_toReal_le (hin n).1.ne (hSn0 n)]
    have := (hin n).2; simp only [hSn]; linarith
  have hlim : Gl ≤ ENNReal.ofReal Sl := by
    refine hGt.trans ?_
    calc liminf Gn atTop ≤ liminf (fun n => ENNReal.ofReal (Sn n)) atTop :=
          liminf_le_liminf (Eventually.of_forall hGle)
      _ = ENNReal.ofReal Sl := (ENNReal.tendsto_ofReal hSc).liminf_eq
  have hGlt : Gl ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim
  have hGlr : Gl.toReal ≤ Sl := ENNReal.toReal_le_of_le_ofReal hSl0 hlim
  refine ⟨hGlt.lt_top, hB2t.lt_top, ?_⟩
  rw [hDT, hDR]
  linarith [hsum]

end CaffarelliVasseur2010
