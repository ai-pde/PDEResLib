import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Translation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Constancy
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# `BV` functions on an interval

On an open interval `Ω ⊆ ℝ` the total variation of `u ∈ BV(Ω; F)` is the smallest pointwise
variation `eVariationOn` (Mathlib's `sup ∑ |v(xᵢ₊₁) - v(xᵢ)|`) of the functions `v = u` a.e. It is
attained by the *good representative* `v(x) = c + Du((-∞, x])`, which is continuous from the right,
and continuous at every point `x` which is not an atom of `|Du|`.

## Main definitions

* `PDEResLib.gradPrimitive Ω u x`: the vector `Du((-∞, x])` of `F`.

## Main results

* `PDEResLib.variation_le_eVariationOn`: `|Dv|(Ω) ≤ eVariationOn v Ω`, on every open `Ω ⊆ ℝ`.
* `PDEResLib.MemBV.exists_ae_eq_const_add_gradPrimitive`: `u = c + Du((-∞, x])` a.e.
* `PDEResLib.MemBV.exists_goodRepresentative`: the good representative.
* `PDEResLib.memBV_iff_exists_boundedVariationOn`: `u ∈ L¹(Ω)` is in `BV(Ω)` iff it is a.e. equal to
  a function of bounded pointwise variation on `Ω`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens ℝ} {u v : ℝ → F}

/-! ### The variation is at most the pointwise variation -/

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The oscillation over a step `t` is controlled by the increment of the pointwise variation. -/
theorem eVariationOn_inter_Iic_add_eNorm_le {S : Set ℝ} {x t : ℝ} (ht : 0 ≤ t) (hx : x ∈ S)
    (hxt : x + t ∈ S) :
    eVariationOn v (S ∩ Iic x) + ‖v (x + t) - v x‖ₑ ≤ eVariationOn v (S ∩ Iic (x + t)) := by
  have h1 := eVariationOn.add_le_union v (s := S ∩ Iic x) (t := {x, x + t}) fun y hy z hz ↦ by
    rcases hz with rfl | rfl
    · exact hy.2
    · exact (mem_Iic.1 hy.2).trans (by linarith)
  rw [eVariationOn.pair, edist_comm, eDist_eq_eNorm_sub] at h1
  refine h1.trans (eVariationOn.mono v ?_)
  rintro y (hy | rfl | rfl)
  · exact ⟨hy.1, (mem_Iic.1 hy.2).trans (by linarith)⟩
  · exact ⟨hx, mem_Iic.2 (by linarith)⟩
  · exact ⟨hxt, mem_Iic.2 le_rfl⟩

/-- The integral of the increments over a step `t` of a monotone function with values in `[0, T]` is
at most `T t`. -/
theorem lintegral_ofReal_monotone_add_sub_le {W : ℝ → ℝ} (hW : Monotone W) {T : ℝ}
    (h0 : ∀ x, 0 ≤ W x) (hT : ∀ x, W x ≤ T) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (W (x + t) - W x) ≤ ENNReal.ofReal (T * t) := by
  have hi (a b : ℝ) : IntervalIntegrable W volume a b := hW.intervalIntegrable
  have hWt : Monotone fun x ↦ W (x + t) := fun x y h ↦ hW (by linarith)
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (W (x + t) - W x) :=
    (hWt.measurable.sub hW.measurable).ennreal_ofReal
  have hn (n : ℕ) : ∫⁻ x in Ioc (-(n : ℝ)) n, ENNReal.ofReal (W (x + t) - W x) ≤
      ENNReal.ofReal (T * t) := by
    have hle : -(n : ℝ) ≤ n := by have := n.cast_nonneg (α := ℝ); linarith
    have hii : IntervalIntegrable (fun x ↦ W (x + t) - W x) volume (-(n : ℝ)) n :=
      hWt.intervalIntegrable.sub (hi _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hii)
      (.of_forall fun x ↦ sub_nonneg.2 (hW (by linarith))),
      ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_sub hWt.intervalIntegrable (hi _ _),
      intervalIntegral.integral_comp_add_right (fun x ↦ W x)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)]
    have h1 : 0 ≤ ∫ x in (-(n : ℝ))..(-n + t), W x :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ h0 x
    have h2 : ∫ x in (n : ℝ)..(n + t), W x ≤ T * t := by
      refine (intervalIntegral.integral_mono_on (by linarith) (hi _ _)
        intervalIntegrable_const fun x _ ↦ hT x).trans_eq ?_
      simp [mul_comm]
    rw [intervalIntegral.integral_symm (-(n : ℝ)) (-n + t),
      intervalIntegral.integral_symm (n : ℝ) (n + t)]
    linarith
  exact le_of_tendsto' ((aecover_Ioc (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop).lintegral_tendsto_of_countably_generated hmeas.aemeasurable) hn

/-- **The total variation is at most the pointwise variation**, on an open subset of `ℝ`. -/
theorem variation_le_eVariationOn (hv : LocallyIntegrableOn v Ω volume) :
    variation volume Ω v ≤ eVariationOn v Ω := by
  rcases eq_or_ne (eVariationOn v Ω) ∞ with hi | hi
  · rw [hi]
    exact le_top
  let W : ℝ → ℝ := fun x ↦ (eVariationOn v (Ω ∩ Iic x)).toReal
  have hWle (x : ℝ) : eVariationOn v (Ω ∩ Iic x) ≤ eVariationOn v Ω :=
    eVariationOn.mono v inter_subset_left
  have hWt (x : ℝ) : eVariationOn v (Ω ∩ Iic x) ≠ ∞ := ne_top_of_le_ne_top hi (hWle x)
  have hW : Monotone W := fun x y h ↦ ENNReal.toReal_mono (hWt y)
    (eVariationOn.mono v (inter_subset_inter_right _ (Iic_subset_Iic.2 h)))
  have key {t : ℝ} (ht : 0 < t) : eLpNorm (fun x ↦ v (x + t • (1 : ℝ)) - v x) 1
      (volume.restrict {x | x ∈ Ω ∧ x + t • (1 : ℝ) ∈ Ω}) ≤
        eVariationOn v Ω * ENNReal.ofReal t := by
    simp only [smul_eq_mul, mul_one]
    set A := {x | x ∈ Ω ∧ x + t ∈ Ω}
    have hA : MeasurableSet A :=
      Ω.isOpen.measurableSet.inter (Ω.isOpen.measurableSet.preimage (measurable_add_const _))
    have hA1 : A ⊆ (fun x ↦ x + t) ⁻¹' Ω := fun x hx ↦ hx.2
    have hA0 : A ⊆ Ω := fun x hx ↦ hx.1
    have hmp : MeasurePreserving (fun x ↦ x + t)
        (volume.restrict ((fun x ↦ x + t) ⁻¹' Ω)) (volume.restrict Ω) :=
      (measurePreserving_add_right volume _).restrict_preimage Ω.isOpen.measurableSet
    have hm : AEStronglyMeasurable (fun x ↦ v (x + t) - v x) (volume.restrict A) :=
      ((hv.aestronglyMeasurable.comp_measurePreserving hmp).mono_measure
        (Measure.restrict_mono hA1 le_rfl)).sub (hv.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hA0 le_rfl))
    rw [eLpNorm_one_eq_lintegral_eNorm hm]
    calc ∫⁻ x in A, ‖v (x + t) - v x‖ₑ ≤ ∫⁻ x in A, ENNReal.ofReal (W (x + t) - W x) := by
          refine setLIntegral_mono' hA fun x hx ↦ ?_
          have h := eVariationOn_inter_Iic_add_eNorm_le (v := v) ht.le (hA0 hx) (hA1 hx)
          have h1 : ‖v (x + t) - v x‖ₑ ≤
              eVariationOn v (Ω ∩ Iic (x + t)) - eVariationOn v (Ω ∩ Iic x) :=
            ENNReal.le_sub_of_add_le_left (hWt x) h
          refine h1.trans_eq ?_
          rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hWt _),
            ENNReal.ofReal_toReal (hWt _)]
      _ ≤ ∫⁻ x, ENNReal.ofReal (W (x + t) - W x) := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal ((eVariationOn v Ω).toReal * t) :=
          lintegral_ofReal_monotone_add_sub_le hW (fun _ ↦ ENNReal.toReal_nonneg)
            (fun x ↦ ENNReal.toReal_mono hi (hWle x)) ht.le
      _ = _ := by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hi]
  have h := variation_le_sum_of_frequently_eLpNorm_sub_le hv
    (OrthonormalBasis.singleton (Fin 1) ℝ) (C := fun _ ↦ eVariationOn v Ω) fun i ↦ by
      refine Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [OrthonormalBasis.singleton_apply] using key (mem_Ioi.1 ht)
  simpa using h

/-! ### The primitive of the gradient measure -/

/-- If, for `μ`-a.e. `z`, eventually `z ∈ s i ↔ z ∈ A` along a filter `l` in `i`, then
`∫_{s i} g dμ → ∫_A g dμ` along `l`, for `g ∈ L¹(μ)`. -/
theorem tendsto_setIntegral_of_eventually_mem_iff {α ι G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α} {g : α → G} (hg : Integrable g μ)
    {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set α} {A : Set α}
    (hs : ∀ i, MeasurableSet (s i)) (hA : MeasurableSet A)
    (h : ∀ᵐ z ∂μ, ∀ᶠ i in l, z ∈ s i ↔ z ∈ A) :
    Tendsto (fun i ↦ ∫ z in s i, g z ∂μ) l (𝓝 (∫ z in A, g z ∂μ)) := by
  simp only [← integral_indicator (hs _), ← integral_indicator hA]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun i ↦ hg.aestronglyMeasurable.indicator (hs i))
    (.of_forall fun i ↦ .of_forall fun z ↦ norm_indicator_le_norm_self _ z) hg.norm ?_
  filter_upwards [h] with z hz
  refine tendsto_const_nhds.congr' (hz.mono fun i hi ↦ ?_)
  by_cases hA' : z ∈ A <;> simp [hA', hi]

/-- The vector `Du((-∞, x])` of `F`. -/
def gradPrimitive (Ω : Opens ℝ) (u : ℝ → F) (x : ℝ) : F :=
  ∫ y in Iic x, HSHom.eval 1 (gradDensity volume Ω u y) ∂variationMeasure volume Ω u

namespace MemBV

/-- The density of `Du` in dimension one is integrable. -/
theorem integrable_eval_gradDensity (hu : MemBV volume Ω u) :
    Integrable (fun y ↦ HSHom.eval 1 (gradDensity volume Ω u y)) (variationMeasure volume Ω u) :=
  (HSHom.eval 1).integrable_comp hu.integrable_gradDensity

/-- Increments of the primitive: `Du((x, y])`. -/
theorem gradPrimitive_sub (hu : MemBV volume Ω u) {x y : ℝ} (h : x ≤ y) :
    gradPrimitive Ω u y - gradPrimitive Ω u x =
      ∫ z in Ioc x y, HSHom.eval 1 (gradDensity volume Ω u z) ∂variationMeasure volume Ω u := by
  rw [gradPrimitive, gradPrimitive, ← Iic_union_Ioc_eq_Iic h,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hu.integrable_eval_gradDensity.integrableOn hu.integrable_eval_gradDensity.integrableOn,
    add_sub_cancel_left]

/-- Increments of the primitive are bounded by `|Du|((x, y])`. -/
theorem norm_gradPrimitive_sub_le (hu : MemBV volume Ω u) {x y : ℝ} (h : x ≤ y) :
    ‖gradPrimitive Ω u y - gradPrimitive Ω u x‖ ≤
      (variationMeasure volume Ω u).real (Ioc x y) := by
  have := hu.isFiniteMeasure_variationMeasure
  rw [hu.gradPrimitive_sub h]
  refine (norm_setIntegral_le_of_norm_le_const_ae (C := 1) (measure_lt_top _ _) ?_).trans_eq
    (one_mul _)
  refine ae_restrict_of_ae ?_
  filter_upwards [hu.norm_gradDensity] with z hz
  exact (HSHom.norm_eval_le _ _).trans (by simp [hz])

/-- The pointwise variation of the primitive is at most `|Du|(Ω)`. -/
theorem eVariationOn_gradPrimitive_le (hu : MemBV volume Ω u) (S : Set ℝ) :
    eVariationOn (gradPrimitive Ω u) S ≤ variation volume Ω u := by
  have := hu.isFiniteMeasure_variationMeasure
  refine iSup_le fun ⟨n, p, hp, _⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (gradPrimitive Ω u (p (i + 1))) (gradPrimitive Ω u (p i))
      ≤ ∑ i ∈ Finset.range n, variationMeasure volume Ω u (Ioc (p i) (p (i + 1))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_dist, dist_eq_norm, ← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hu.norm_gradPrimitive_sub_le (hp i.le_succ))
    _ ≤ variationMeasure volume Ω u univ :=
        sum_measure_le_measure_univ (fun i _ ↦ measurableSet_Ioc.nullMeasurableSet)
          fun i _ j _ hij ↦ (Monotone.pairwise_disjoint_on_Ioc_succ hp hij).aedisjoint
    _ = variation volume Ω u := variationMeasure_univ hu.locallyIntegrableOn

/-- The primitive has the same distributional derivative as `u`. -/
theorem setIntegral_fderiv_smul_gradPrimitive (hu : MemBV volume Ω u) (φ : 𝓓(Ω, ℝ)) (e : ℝ) :
    ∫ x in Ω, fderiv ℝ φ x e • gradPrimitive Ω u x =
      ∫ x in Ω, fderiv ℝ φ x e • u x := by
  have := hu.isFiniteMeasure_variationMeasure
  set ν := variationMeasure volume Ω u
  set s : ℝ → F := fun y ↦ HSHom.eval 1 (gradDensity volume Ω u y)
  have hs : Integrable s ν := hu.integrable_eval_gradDensity
  have hφ : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have hd (x : ℝ) : fderiv ℝ φ x e = e * deriv φ x := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul]
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφ's : HasCompactSupport (deriv φ) := φ.hasCompactSupport.deriv
  have hφ'i : Integrable (deriv φ) := hφ'c.integrable_of_hasCompactSupport hφ's
  -- the integrand on the product
  let A : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hA : MeasurableSet A := measurableSet_le measurable_snd measurable_fst
  have hi : Integrable (A.indicator fun p ↦ deriv φ p.1 • s p.2)
      ((volume : Measure ℝ).prod ν) := (hφ'i.smul_prod hs).indicator hA
  have h1 : ∫ x, deriv φ x • gradPrimitive Ω u x = ∫ y, -φ y • s y ∂ν := by
    calc ∫ x, deriv φ x • gradPrimitive Ω u x
        = ∫ x, ∫ y, A.indicator (fun p ↦ deriv φ p.1 • s p.2) (x, y) ∂ν := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [gradPrimitive, ← integral_indicator measurableSet_Iic, ← integral_smul]
          exact integral_congr_ae (.of_forall fun y ↦
            (indicator_const_smul_apply (Iic x) (deriv φ x) s y).symm)
      _ = ∫ y, (∫ x, A.indicator (fun p ↦ deriv φ p.1 • s p.2) (x, y)) ∂ν :=
          integral_integral_swap (f := fun x y ↦ A.indicator (fun p ↦ deriv φ p.1 • s p.2) (x, y))
            hi
      _ = ∫ y, -φ y • s y ∂ν := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          have h2 : ∀ x, A.indicator (fun p ↦ deriv φ p.1 • s p.2) (x, y) =
              (Ici y).indicator (fun x ↦ deriv φ x • s y) x := fun x ↦ rfl
          simp only [h2]
          rw [integral_indicator measurableSet_Ici, integral_smul_const,
            integral_Ici_eq_integral_Ioi,
            HasCompactSupport.integral_Ioi_deriv_eq hφ φ.hasCompactSupport]
  have h0 (x : ℝ) (hx : x ∉ Ω) : fderiv ℝ φ x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦
      hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ h))]
    rfl
  rw [hu.setIntegral_fderiv_smul_eq, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [h0 x hx, zero_smul]]
  have h3 (x : ℝ) : fderiv ℝ φ x e • gradPrimitive Ω u x = e • deriv φ x • gradPrimitive Ω u x := by
    rw [hd, mul_smul]
  simp only [h3]
  rw [integral_smul, h1, ← integral_smul, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h4 : HSHom.eval e (gradDensity volume Ω u x) = e • s x := by
    rw [← HSHom.eval_smul, smul_eq_mul, mul_one]
  dsimp only
  rw [h4, neg_smul, smul_neg, smul_comm]

/-- The primitive is locally integrable. -/
theorem locallyIntegrableOn_gradPrimitive (hu : MemBV volume Ω u) :
    LocallyIntegrableOn (gradPrimitive Ω u) Ω volume := by
  have := hu.isFiniteMeasure_variationMeasure
  let A : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hA : MeasurableSet A := measurableSet_le measurable_snd measurable_fst
  have hm : AEStronglyMeasurable (gradPrimitive Ω u) volume := by
    have h1 : AEStronglyMeasurable
        (A.indicator fun p ↦ HSHom.eval 1 (gradDensity volume Ω u p.2))
        ((volume : Measure ℝ).prod (variationMeasure volume Ω u)) :=
      hu.integrable_eval_gradDensity.aestronglyMeasurable.comp_snd.indicator hA
    refine h1.integral_prod_right'.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [gradPrimitive, ← integral_indicator measurableSet_Iic]
    rfl
  have hb (x : ℝ) : ‖gradPrimitive Ω u x‖ ≤
      ∫ y, ‖HSHom.eval 1 (gradDensity volume Ω u y)‖ ∂variationMeasure volume Ω u :=
    (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
      hu.integrable_eval_gradDensity.norm (.of_forall fun _ ↦ norm_nonneg _))
  exact ((locallyIntegrable_const (∫ y, ‖HSHom.eval 1 (gradDensity volume Ω u y)‖
    ∂variationMeasure volume Ω u)).mono hm (.of_forall fun x ↦
      (hb x).trans (le_abs_self _))).locallyIntegrableOn _

/-- **`u = c + Du((-∞, x])` a.e.** on an open interval. -/
theorem exists_ae_eq_const_add_gradPrimitive (hΩ : IsPreconnected (Ω : Set ℝ))
    (hu : MemBV volume Ω u) :
    ∃ c : F, u =ᵐ[volume.restrict Ω] fun x ↦ c + gradPrimitive Ω u x := by
  have hP := hu.locallyIntegrableOn_gradPrimitive
  have hD : HasWeakFDeriv volume Ω (u - gradPrimitive Ω u) 0 := by
    have hz (G : Type _) [NormedAddCommGroup G] : LocallyIntegrableOn (0 : ℝ → G) Ω volume :=
      ((integrable_zero ℝ G volume).integrableOn).locallyIntegrableOn
    refine ⟨hz _, fun e ↦ ⟨hu.locallyIntegrableOn.sub hP, hz _, fun φ ↦ ?_⟩⟩
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (integrable_fderiv_testFunction_smul φ e hu.locallyIntegrableOn).integrableOn
      (integrable_fderiv_testFunction_smul φ e hP).integrableOn,
      hu.setIntegral_fderiv_smul_gradPrimitive, sub_self]
    simp
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_hasWeakFDeriv_zero (μ := volume) hΩ hD
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hx
  rw [← hx, Pi.sub_apply, sub_add_cancel]

/-- **The good representative** of `u ∈ BV(Ω)` on an open interval `Ω`: a function `v = u` a.e.
whose pointwise variation on `Ω` is `|Du|(Ω)`, with `|v(y) - v(x)| ≤ |Du|((x, y])` and `v(y) - v(x)
= Du((x, y])`. -/
theorem exists_goodRepresentative (hΩ : IsPreconnected (Ω : Set ℝ)) (hu : MemBV volume Ω u) :
    ∃ v : ℝ → F, u =ᵐ[volume.restrict Ω] v ∧ eVariationOn v Ω = variation volume Ω u ∧
      (∀ x y, x ≤ y → v y - v x =
        ∫ z in Ioc x y, HSHom.eval 1 (gradDensity volume Ω u z) ∂variationMeasure volume Ω u) ∧
      (∀ x, ContinuousWithinAt v (Ici x) x) ∧
      ∀ x, variationMeasure volume Ω u {x} = 0 → ContinuousAt v x := by
  have hfin := hu.isFiniteMeasure_variationMeasure
  obtain ⟨c, hc⟩ := hu.exists_ae_eq_const_add_gradPrimitive hΩ
  refine ⟨fun x ↦ c + gradPrimitive Ω u x, hc, le_antisymm ?_ ?_, fun x y h ↦ ?_, fun x ↦ ?_,
    fun x hx ↦ ?_⟩
  · refine le_trans (le_of_eq ?_) (hu.eVariationOn_gradPrimitive_le Ω)
    simp only [eVariationOn, edist_add_left]
  · rw [variation_congr_ae hc]
    exact variation_le_eVariationOn
      ((locallyIntegrableOn_congr hc).1 hu.locallyIntegrableOn)
  · rw [add_sub_add_left_eq_sub, hu.gradPrimitive_sub h]
  · refine tendsto_const_nhds.add (tendsto_setIntegral_of_eventually_mem_iff
      hu.integrable_eval_gradDensity (fun _ ↦ measurableSet_Iic) measurableSet_Iic
      (.of_forall fun z ↦ ?_))
    rcases le_or_gt z x with hz | hz
    · filter_upwards [self_mem_nhdsWithin] with y hy using iff_of_true (hz.trans hy) hz
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz)] with y hy using
        iff_of_false (notMem_Iic.2 hy) (notMem_Iic.2 hz)
  · refine tendsto_const_nhds.add (tendsto_setIntegral_of_eventually_mem_iff
      hu.integrable_eval_gradDensity (fun _ ↦ measurableSet_Iic) measurableSet_Iic ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx] with z hz
    rcases lt_or_gt_of_ne (show z ≠ x from hz) with hz | hz
    · filter_upwards [Ioi_mem_nhds hz] with y hy using iff_of_true (mem_Iic.2 (le_of_lt hy)) hz.le
    · filter_upwards [Iio_mem_nhds hz] with y hy using
        iff_of_false (notMem_Iic.2 hy) (notMem_Iic.2 hz)


end MemBV

/-- **`BV(Ω)` on an interval**: `u ∈ L¹(Ω)` has bounded variation iff it is a.e. equal to a function
of bounded pointwise variation on `Ω`. -/
theorem memBV_iff_exists_boundedVariationOn (hΩ : IsPreconnected (Ω : Set ℝ))
    (hu : MemLp u 1 (volume.restrict Ω)) :
    MemBV volume Ω u ↔ ∃ v : ℝ → F, u =ᵐ[volume.restrict Ω] v ∧ BoundedVariationOn v Ω := by
  constructor
  · intro h
    obtain ⟨v, hv, hV, -⟩ := h.exists_goodRepresentative hΩ
    exact ⟨v, hv, hV.trans_ne h.2.ne⟩
  · rintro ⟨v, hv, hV⟩
    refine ⟨hu, (variation_congr_ae hv).trans_lt ((variation_le_eVariationOn ?_).trans_lt
      hV.lt_top)⟩
    exact IntegrableOn.locallyIntegrableOn ((memLp_one_iff_integrable.1 hu).congr hv)

end PDEResLib
