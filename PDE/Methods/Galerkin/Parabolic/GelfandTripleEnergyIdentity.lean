import PDE.Methods.Galerkin.Parabolic.GalerkinProjectionConvergence
import PDE.FunctionSpaces.SobolevSpace.WeakDerivativeIntervalPrimitive

/-!
# The energy identity in the Gelfand triple `H¹₀ ⊂ L² ⊂ H⁻¹` (Evans §5.9.2, Theorem 3)

Let `u ∈ L²(0,T;H¹₀(U))` have weak time derivative `u' ∈ L²(0,T;H⁻¹(U))`, i.e.

  `∫₀ᵀ φ'(t) (u(t), v)_{L²} dt = −∫₀ᵀ φ(t) ⟨u'(t), v⟩ dt`  for all `v ∈ H¹₀(U)`, `φ ∈ C_c^∞((0,T))`.

Then `t ↦ ‖u(t)‖²_{L²}` is (a.e. equal to) an absolutely continuous function with

  `‖u(t)‖²_{L²} = α + 2 ∫₀ᵗ ⟨u'(s), u(s)⟩ ds`   for a.e. `t ∈ [0,T]`

(`Parabolic.exists_ae_norm_sq_eq_const_add_integral_pairing`). This is the identity
`d/dt ‖u‖² = 2⟨u', u⟩` of Evans §5.9.2, Theorem 3(iii), in integrated form.

**Route (Galerkin basis instead of time mollification).** With a Galerkin basis `(wₖ)`
(`L²`-orthonormal, `H¹`-orthogonal, `L²`-projections `Pₘ` non-expansive in `H¹`):
* the scalar coefficients `cₖ(t) = (u(t), wₖ)_{L²}` have weak derivative `gₖ(t) = ⟨u'(t), wₖ⟩ ∈ L¹`,
  hence `cₖ = Cₖ := αₖ + ∫₀ᵗ gₖ` a.e. (`SobolevOneDim.ae_eq_const_add_integral_of_weak_deriv`);
* for the absolutely continuous `Cₖ`, `∑_{k<m} Cₖ(t)² − ∑_{k<m} Cₖ(t₀)² = 2∫_{t₀}^t ∑_{k<m} Cₖ gₖ`,
  and `∑_{k<m} Cₖ(s) gₖ(s) = ⟨u'(s), Pₘ u(s)⟩` a.e.;
* `m → ∞`: Parseval gives `∑_{k<m} cₖ(t)² → ‖u(t)‖²` (`GalerkinBasis.tendsto_sum_inner_sq`), and
  `Pₘ u(s) → u(s)` in `H¹₀` (`tendsto_galerkinProj`) with the domination
  `|⟨u'(s), Pₘ u(s)⟩| ≤ ‖u'(s)‖_{H⁻¹} ‖u(s)‖_{H¹}` gives the integrals.

The Galerkin basis requires `U` bounded and nonempty (`exists_galerkinBasis`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Parabolic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

/-! ### Measurability and integrability of the pairings -/

/-- `t ↦ ⟨u'(t), u(t)⟩` is a.e. strongly measurable. -/
lemma aestronglyMeasurable_dual_pairing (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) :
    AEStronglyMeasurable (fun t => (u' t) (u t)) (volume.restrict (Icc (0:ℝ) T)) :=
  (ContinuousLinearMap.id ℝ (H1U0 d U hU →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
    (Lp.aestronglyMeasurable u') (Lp.aestronglyMeasurable u)

/-- `t ↦ ‖u'(t)‖_{H⁻¹} ‖u(t)‖_{H¹}` is integrable on `[0,T]` (product of two `L²` functions). -/
lemma integrable_norm_mul_norm (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) :
    Integrable (fun t => ‖u' t‖ * ‖u t‖) (volume.restrict (Icc (0:ℝ) T)) :=
  ((Lp.memLp u').norm).integrable_mul ((Lp.memLp u).norm)

/-- `t ↦ ⟨u'(t), u(t)⟩` is integrable on `[0,T]`. -/
lemma integrable_dual_pairing (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) :
    Integrable (fun t => (u' t) (u t)) (volume.restrict (Icc (0:ℝ) T)) :=
  (integrable_norm_mul_norm u u').mono' (aestronglyMeasurable_dual_pairing u u')
    (Eventually.of_forall fun t => (u' t).le_opNorm (u t))

/-- `t ↦ Pₘ u(t)` is a.e. strongly measurable. -/
lemma aestronglyMeasurable_galerkinProj (G : GalerkinBasis d U hU) (m : ℕ)
    (u : L2TH10U d U hU T) :
    AEStronglyMeasurable (fun t => galerkinProj G m (u t)) (volume.restrict (Icc (0:ℝ) T)) := by
  have h := (galerkinProjCLM G m).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  refine h.congr (Eventually.of_forall fun t => ?_)
  exact galerkinProjCLM_apply G m (u t)

/-- `t ↦ ⟨u'(t), Pₘ u(t)⟩` is integrable on `[0,T]`, dominated by `‖u'(t)‖ ‖u(t)‖`. -/
lemma integrable_dual_pairing_galerkinProj (G : GalerkinBasis d U hU) (m : ℕ)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) :
    Integrable (fun t => (u' t) (galerkinProj G m (u t))) (volume.restrict (Icc (0:ℝ) T)) := by
  refine (integrable_norm_mul_norm u u').mono'
    ((ContinuousLinearMap.id ℝ (H1U0 d U hU →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      (Lp.aestronglyMeasurable u') (aestronglyMeasurable_galerkinProj G m u))
    (Eventually.of_forall fun t => ?_)
  have h1 : ‖(u' t) (galerkinProj G m (u t))‖ ≤ ‖u' t‖ * ‖galerkinProj G m (u t)‖ :=
    (u' t).le_opNorm _
  have h2 : ‖galerkinProj G m (u t)‖ ≤ ‖u t‖ := galerkinProj_H1_le G m _
  calc ‖(u' t) (galerkinProj G m (u t))‖ ≤ ‖u' t‖ * ‖galerkinProj G m (u t)‖ := h1
    _ ≤ ‖u' t‖ * ‖u t‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- The scalar coefficient `t ↦ (u(t), v)_{L²}` is integrable on `[0,T]`. -/
lemma integrable_inner_toLp (u : L2TH10U d U hU T) (v : H1U0 d U hU) :
    Integrable (fun t => (inner ℝ (WkpU.toLp (u t).val) (WkpU.toLp v.val) : ℝ))
      (volume.restrict (Icc (0:ℝ) T)) := by
  have hu1 : Integrable (fun t => u t) (volume.restrict (Icc (0:ℝ) T)) :=
    (Lp.memLp u).integrable one_le_two
  have hmeas : AEStronglyMeasurable
      (fun t => (inner ℝ (WkpU.toLp (u t).val) (WkpU.toLp v.val) : ℝ))
      (volume.restrict (Icc (0:ℝ) T)) := by
    have h := ((innerSL ℝ (WkpU.toLp v.val)).comp H1U0.toL2CLM).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
    refine h.congr (Eventually.of_forall fun t => ?_)
    show (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (u t).val) : ℝ) = _
    rw [real_inner_comm]
  refine (hu1.norm.mul_const ‖v‖).mono' hmeas (Eventually.of_forall fun t => ?_)
  calc ‖(inner ℝ (WkpU.toLp (u t).val) (WkpU.toLp v.val) : ℝ)‖
      ≤ ‖WkpU.toLp (u t).val‖ * ‖WkpU.toLp v.val‖ := norm_inner_le_norm _ _
    _ ≤ ‖u t‖ * ‖v‖ :=
        mul_le_mul (H1U0.l2_norm_le_norm _) (H1U0.l2_norm_le_norm _) (norm_nonneg _)
          (norm_nonneg _)

/-- The scalar pairing `t ↦ ⟨u'(t), v⟩` is integrable on `[0,T]`. -/
lemma integrable_dual_apply (u' : L2TH10U_dual d U hU T) (v : H1U0 d U hU) :
    Integrable (fun t => (u' t) v) (volume.restrict (Icc (0:ℝ) T)) := by
  have hu1 : Integrable (fun t => u' t) (volume.restrict (Icc (0:ℝ) T)) :=
    (Lp.memLp u').integrable one_le_two
  have hmeas : AEStronglyMeasurable (fun t => (u' t) v) (volume.restrict (Icc (0:ℝ) T)) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u')
    exact h.congr (Eventually.of_forall fun t => rfl)
  exact (hu1.norm.mul_const ‖v‖).mono' hmeas (Eventually.of_forall fun t => (u' t).le_opNorm v)

/-! ### The scalar finite-dimensional identity -/

/-- For absolutely continuous `Cₖ(t) = αₖ + ∫₀ᵗ gₖ` (`gₖ ∈ L¹(0,T)`),
`∑_{k<m} Cₖ(t)² − ∑_{k<m} Cₖ(t₀)² = 2 ∫_{t₀}^t ∑_{k<m} Cₖ gₖ` for `t₀, t ∈ [0,T]`. -/
lemma sum_sq_primitive_sub_eq_integral {T : ℝ} (hT : 0 < T) (g : ℕ → ℝ → ℝ) (α : ℕ → ℝ)
    (hg : ∀ k, IntervalIntegrable (g k) volume 0 T) (m : ℕ) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ∑ k : Fin m, (α k + ∫ s in (0:ℝ)..t, g k s) ^ 2
      - ∑ k : Fin m, (α k + ∫ s in (0:ℝ)..t₀, g k s) ^ 2
      = 2 * ∫ s in t₀..t, ∑ k : Fin m, (α k + ∫ r in (0:ℝ)..s, g k r) * g k s := by
  set C : ℕ → ℝ → ℝ := fun k t => α k + ∫ s in (0:ℝ)..t, g k s with hC
  have hCac : ∀ k, AbsolutelyContinuousOnInterval (C k) 0 T := fun k =>
    (AbsolutelyContinuousOnInterval.const (α k) 0 T).add
      ((hg k).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  have hCderiv : ∀ k, ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (C k) (g k t) t := by
    intro k
    filter_upwards [(hg k).ae_hasDerivAt_integral] with t ht htI
    exact (ht htI 0 left_mem_uIcc).const_add (α k)
  have hsub : uIcc t₀ t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc ht₀ ht
  have hk : ∀ k : Fin m, (C k t) ^ 2 - (C k t₀) ^ 2 = 2 * ∫ s in t₀..t, C k s * g k s := by
    intro k
    have hac : AbsolutelyContinuousOnInterval (C k) t₀ t := (hCac k).mono hsub
    have h1 := hac.integral_deriv_mul_eq_sub hac
    have h2 : ∫ x in t₀..t, deriv (C k) x * C k x + C k x * deriv (C k) x
        = ∫ x in t₀..t, 2 * (C k x * g k x) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hCderiv k] with x hx hxI
      rw [(hx (hsub (uIoc_subset_uIcc hxI))).deriv]
      ring
    rw [h2, intervalIntegral.integral_const_mul] at h1
    rw [sq, sq]
    linarith
  show ∑ k : Fin m, (C k t) ^ 2 - ∑ k : Fin m, (C k t₀) ^ 2
    = 2 * ∫ s in t₀..t, ∑ k : Fin m, C k s * g k s
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun k _ => hk k), ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum]
  intro k _
  exact ((hg k).mono_set hsub).continuousOn_mul ((hCac k).continuousOn.mono hsub)

/-! ### Passage to the limit in the Galerkin projections -/

/-- `⟨u', Pₘ x⟩ = ∑_{k<m} (x, wₖ)_{L²} ⟨u', wₖ⟩`. -/
lemma dual_apply_galerkinProj_eq_sum (G : GalerkinBasis d U hU) (m : ℕ) (w : H1U0_dual d U hU)
    (x : H1U0 d U hU) :
    w (galerkinProj G m x)
      = ∑ k : Fin m, (inner ℝ (WkpU.toLp x.val) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ) * w (G.w (k : ℕ)) := by
  unfold galerkinProj
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]

/-- `∫_S ⟨u'(s), Pₘ u(s)⟩ ds → ∫_S ⟨u'(s), u(s)⟩ ds` for every `S ⊆ [0,T]` (dominated
convergence with the bound `‖u'(s)‖ ‖u(s)‖`). -/
lemma tendsto_setIntegral_dual_pairing_galerkinProj (G : GalerkinBasis d U hU)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) {S : Set ℝ} (hS : S ⊆ Icc 0 T) :
    Tendsto (fun m => ∫ s in S, (u' s) (galerkinProj G m (u s))) atTop
      (𝓝 (∫ s in S, (u' s) (u s))) := by
  have hle : volume.restrict S ≤ volume.restrict (Icc (0:ℝ) T) := Measure.restrict_mono hS le_rfl
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖u' s‖ * ‖u s‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun m =>
      (((ContinuousLinearMap.id ℝ (H1U0 d U hU →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        (Lp.aestronglyMeasurable u') (aestronglyMeasurable_galerkinProj G m u))).mono_measure hle
  · refine Eventually.of_forall fun m => Eventually.of_forall fun s => ?_
    have h1 : ‖(u' s) (galerkinProj G m (u s))‖ ≤ ‖u' s‖ * ‖galerkinProj G m (u s)‖ :=
      (u' s).le_opNorm _
    have h2 : ‖galerkinProj G m (u s)‖ ≤ ‖u s‖ := galerkinProj_H1_le G m _
    calc ‖(u' s) (galerkinProj G m (u s))‖ ≤ ‖u' s‖ * ‖galerkinProj G m (u s)‖ := h1
      _ ≤ ‖u' s‖ * ‖u s‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  · exact (integrable_norm_mul_norm u u').mono_measure hle
  · exact Eventually.of_forall fun s =>
      ((u' s).continuous.tendsto _).comp (tendsto_galerkinProj G (u s))

/-- Interval-integral form of `tendsto_setIntegral_dual_pairing_galerkinProj`. -/
lemma tendsto_intervalIntegral_dual_pairing_galerkinProj (G : GalerkinBasis d U hU)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Tendsto (fun m => ∫ s in t₀..t, (u' s) (galerkinProj G m (u s))) atTop
      (𝓝 (∫ s in t₀..t, (u' s) (u s))) := by
  have hsub : uIoc t₀ t ⊆ Icc 0 T := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ ht)
  have h := (tendsto_setIntegral_dual_pairing_galerkinProj G u u' hsub).const_smul
    (if t₀ ≤ t then (1:ℝ) else -1)
  rw [← intervalIntegral.intervalIntegral_eq_integral_uIoc] at h
  refine h.congr fun m => ?_
  exact (intervalIntegral.intervalIntegral_eq_integral_uIoc _ _ _ _).symm

/-! ### The scalar coefficients -/

/-- For fixed `v ∈ H¹₀`, the coefficient `t ↦ (u(t), v)_{L²}` is a.e. equal to the primitive
`α + ∫₀ᵗ ⟨u'(s), v⟩ ds` (Evans §5.9.2, Theorem 3, scalar form). -/
lemma exists_ae_inner_eq_const_add_integral (hT : 0 < T)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T)
    (hw : ∀ (v : H1U0 d U hU) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T →
      ∫ t in Icc (0:ℝ) T, deriv φ t * inner ℝ (WkpU.toLp (u t).val) (WkpU.toLp v.val)
        = - ∫ t in Icc (0:ℝ) T, φ t * (u' t) v) (v : H1U0 d U hU) :
    ∃ α : ℝ, ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      (inner ℝ (WkpU.toLp (u t).val) (WkpU.toLp v.val) : ℝ) = α + ∫ s in (0:ℝ)..t, (u' s) v :=
  SobolevOneDim.ae_eq_const_add_integral_of_weak_deriv hT (integrable_inner_toLp u v)
    (integrable_dual_apply u' v) (fun φ hφ hφc hφs => hw v φ hφ hφc hφs)

/-! ### The energy identity -/

/-- **Energy identity for the Gelfand triple** (Evans §5.9.2, Theorem 3(iii), integrated form):
if `u' ∈ L²(0,T;H⁻¹)` is the weak time derivative of `u ∈ L²(0,T;H¹₀)`, then for some constant
`α`, `‖u(t)‖²_{L²} = α + 2 ∫₀ᵗ ⟨u'(s), u(s)⟩ ds` for a.e. `t ∈ [0,T]`. -/
theorem exists_ae_norm_sq_eq_const_add_integral_pairing (G : GalerkinBasis d U hU) (hT : 0 < T)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T)
    (hw : ∀ (v : H1U0 d U hU) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T →
      ∫ t in Icc (0:ℝ) T, deriv φ t * inner ℝ (WkpU.toLp (u t).val) (WkpU.toLp v.val)
        = - ∫ t in Icc (0:ℝ) T, φ t * (u' t) v) :
    ∃ α : ℝ, ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      ‖WkpU.toLp (u t).val‖ ^ 2 = α + 2 * ∫ s in (0:ℝ)..t, (u' s) (u s) := by
  -- Step 1: coefficients `cₖ(t) = (u(t), wₖ)` are a.e. the primitives `αₖ + ∫₀ᵗ ⟨u', wₖ⟩`
  choose α hα using fun k => exists_ae_inner_eq_const_add_integral hT u u' hw (G.w k)
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)), ∀ k,
      (inner ℝ (WkpU.toLp (u t).val) (WkpU.toLp (G.w k).val) : ℝ)
        = α k + ∫ s in (0:ℝ)..t, (u' s) (G.w k) := ae_all_iff.2 hα
  have hgII : ∀ k, IntervalIntegrable (fun s => (u' s) (G.w k)) volume 0 T := fun k =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 (integrable_dual_apply u' (G.w k))
  -- Step 2: the finite-dimensional identity, with the pairing `⟨u', Pₘ u⟩` on the right
  have hfin : ∀ (m : ℕ) (t₀ t : ℝ), t₀ ∈ Icc 0 T → t ∈ Icc 0 T →
      ∑ k : Fin m, (α k + ∫ s in (0:ℝ)..t, (u' s) (G.w k)) ^ 2
        - ∑ k : Fin m, (α k + ∫ s in (0:ℝ)..t₀, (u' s) (G.w k)) ^ 2
        = 2 * ∫ s in t₀..t, (u' s) (galerkinProj G m (u s)) := by
    intro m t₀ t ht₀ ht
    rw [sum_sq_primitive_sub_eq_integral hT (fun k s => (u' s) (G.w k)) α hgII m ht₀ ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have h := (ae_restrict_iff' measurableSet_Icc).1 hae
    filter_upwards [h] with s hs hsI
    have hs' := hs (uIcc_subset_Icc ht₀ ht (uIoc_subset_uIcc hsI))
    rw [dual_apply_galerkinProj_eq_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hs' k]
  -- Step 3: a base point `t₀` where all coefficients agree with their primitives
  have hν : volume.restrict (Icc (0:ℝ) T) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_pos.2 hT).ne'
  haveI : NeBot (ae (volume.restrict (Icc (0:ℝ) T))) := ae_neBot.2 hν
  obtain ⟨t₀, ht₀, ht₀I⟩ := (hae.and (ae_restrict_mem measurableSet_Icc)).exists
  have hFII : IntervalIntegrable (fun s => (u' s) (u s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 (integrable_dual_pairing u u')
  refine ⟨‖WkpU.toLp (u t₀).val‖ ^ 2 - 2 * ∫ s in (0:ℝ)..t₀, (u' s) (u s), ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htI
  -- Step 4: `m → ∞` (Parseval on the left, dominated convergence on the right)
  have hL : Tendsto (fun m => ∑ k : Fin m, (α k + ∫ s in (0:ℝ)..t, (u' s) (G.w k)) ^ 2
      - ∑ k : Fin m, (α k + ∫ s in (0:ℝ)..t₀, (u' s) (G.w k)) ^ 2) atTop
      (𝓝 (‖WkpU.toLp (u t).val‖ ^ 2 - ‖WkpU.toLp (u t₀).val‖ ^ 2)) := by
    have h1 := G.tendsto_sum_inner_sq (WkpU.toLp (u t).val)
    have h2 := G.tendsto_sum_inner_sq (WkpU.toLp (u t₀).val)
    refine (h1.sub h2).congr fun m => ?_
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [ht k]
    · exact Finset.sum_congr rfl fun k _ => by rw [ht₀ k]
  have hR : Tendsto (fun m => 2 * ∫ s in t₀..t, (u' s) (galerkinProj G m (u s))) atTop
      (𝓝 (2 * ∫ s in t₀..t, (u' s) (u s))) :=
    (tendsto_intervalIntegral_dual_pairing_galerkinProj G u u' ht₀I htI).const_mul 2
  have heq := tendsto_nhds_unique (hL.congr fun m => hfin m t₀ t ht₀I htI) hR
  have hsplit : (∫ s in (0:ℝ)..t, (u' s) (u s)) - ∫ s in (0:ℝ)..t₀, (u' s) (u s)
      = ∫ s in t₀..t, (u' s) (u s) := by
    refine intervalIntegral.integral_interval_sub_left (hFII.mono_set ?_) (hFII.mono_set ?_)
    · rw [uIcc_of_le htI.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl htI.2
    · rw [uIcc_of_le ht₀I.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht₀I.2
  linarith [heq, hsplit]

end Parabolic
