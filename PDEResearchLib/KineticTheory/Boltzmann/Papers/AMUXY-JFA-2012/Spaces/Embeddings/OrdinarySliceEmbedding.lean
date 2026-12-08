import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.SliceEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.EnergyCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.CompactSupport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.WeakConvolution
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-! # Spatial Sobolev embedding with ordinary velocity square integrability

The `L²_v` analogue of Lemma 4.2 in [AMUXY12]:
`sup_x ‖f(x, ·)‖²_{L²_v} ≲ ∑_{|α| ≤ 2} ‖∂^α_x f‖²_{L²}`,
i.e. `H²(ℝ³_x; L²_v) ⊂ L^∞(ℝ³_x; L²_v)`. It is used together with Lemma 4.2 for the factor estimated
in `L^∞_x` in Propositions 4.3 and 4.6. The bound is proved for smooth compactly supported fields
and passed to weak derivative families by approximation and Fatou's lemma.

## Main results

* `exists_velocityL2_slice_le_spatialPartials`: for a weak derivative family `D` of spatial order
  at most two with components in `L²`, almost every `x` satisfies
  `∫ |D 0 (x, v)|² dv ≤ C ∑_a ‖D a‖²_{L²}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set TopologicalSpace
open scoped ContDiff Convolution ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "Idx" => PhaseMultiIndex 3 3
/-- The derivative index set of spatial order at most two and velocity order zero. -/
local notation "orders" => derivativeOrders 2 0
/-- An admissible phase derivative index in `orders`. -/
local notation "E" => PhaseDerivativeIndex orders

/-- Pass the smooth slice bound to the limit by Fatou after extracting a subsequence. -/
private theorem spatialL2_limit {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {D : Idx → Phase → ℝ} {U : ℕ → Idx → Phase → ℝ}
    (hU : ∀ n a, Measurable (U n a))
    (hD₂ : ∀ a : E, MemLp (D a.val) 2 volume)
    (hU₂ : ∀ n (a : E), MemLp (U n a.val) 2 volume)
    (hL : ∀ a : E, Tendsto (fun n => eLpNorm (U n a.val - D a.val) 2 volume) atTop (𝓝 0))
    (h : ∀ n, ∀ᵐ x ∂(volume : Measure V),
      (∫⁻ v : V, ‖U n 0 (x, v)‖ₑ ^ 2) ≤
        C * ∑ a : E, eLpNorm (U n a.val) 2 volume ^ 2) :
    ∀ᵐ x ∂(volume : Measure V), (∫⁻ v : V, ‖D 0 (x, v)‖ₑ ^ 2) ≤
      C * ∑ a : E, eLpNorm (D a.val) 2 volume ^ 2 := by
  let z : E := ⟨0, (derivativeOrders 2 0).zero_mem⟩
  obtain ⟨m, hm', hpt⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => (hU₂ n z).1) (hD₂ z).1 (hL z)).exists_seq_tendsto_ae
  have hNorm (a : E) : Tendsto (fun n => eLpNorm (U (m n) a.val) 2 volume ^ 2) atTop
      (𝓝 (eLpNorm (D a.val) 2 volume ^ 2)) := by
    have ht := L2Convergence.tendsto_toReal_eLpNorm_two (fun n => hU₂ n a) (hD₂ a) (hL a)
    have ht' := ENNReal.tendsto_ofReal ht
    simp_rw [ENNReal.ofReal_toReal (hU₂ _ a).eLpNorm_ne_top,
      ENNReal.ofReal_toReal (hD₂ a).eLpNorm_ne_top] at ht'
    exact ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp ht').comp hm'.tendsto_atTop
  have hR := ENNReal.Tendsto.const_mul (a := C)
    (tendsto_finsetSum Finset.univ fun a _ => hNorm a) (Or.inr hC)
  have hpt' := Measure.ae_ae_of_ae_prod (show ∀ᵐ z ∂((volume : Measure V).prod volume), _ from hpt)
  filter_upwards [hpt', ae_all_iff.mpr fun n => h (m n)] with x hx hz
  let F (n : ℕ) (v : V) := ‖U (m n) 0 (x, v)‖ₑ ^ 2
  have hF (n : ℕ) : Measurable (F n) :=
    ((hU (m n) 0).comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2
  refine le_trans (le_trans ?_ (lintegral_liminf_le (μ := (volume : Measure V)) (u := atTop) hF)) ?_
  · apply lintegral_mono_ae
    exact hx.mono fun v hv =>
      (((ENNReal.continuous_pow 2).continuousAt.tendsto.comp hv.enorm).liminf_eq.symm).le
  · rw [← hR.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hz)
      (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
      (isCoboundedUnder_ge_of_le atTop (fun _ => le_top))

/-- Bound the multiplicity of ordered derivatives when gathering them by multi-index. -/
private theorem spatial_tuple_sum_le (u : E → ℝ≥0∞) :
    (∑ j : Fin 3, ∑ t : Fin j → Fin 3,
      u ⟨spatialTupleIndex t, spatialTupleIndex_mem_orders t (Nat.le_of_lt_succ j.isLt)⟩) ≤
    (∑ j : Fin 3, (Fintype.card (Fin j → Fin 3) : ℝ≥0∞)) * ∑ a : E, u a := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun t _ =>
    Finset.single_le_sum (f := u) (fun _ _ => bot_le) (Finset.mem_univ _)

/-- Lemma 4.2 for ordinary velocity slices, by the spatial embedding with one sample type. -/
private theorem exists_compact_velocityL2_slice_bound :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ x : V, (∫⁻ v : V, ‖f (x, v)‖ₑ ^ 2) ≤
        C * ∑ a : E, eLpNorm (smoothPhaseDerivatives f a.val) 2 volume ^ 2 := by
  obtain ⟨B, hB, he⟩ := exists_spatialSlice_sq_le (ι := Unit) (volume : Measure V)
  let C := B * ∑ j : Fin 3, (Fintype.card (Fin j → Fin 3) : ℝ≥0∞)
  refine ⟨C, ENNReal.mul_ne_top hB (by simp), ?_⟩
  intro f hf hfc x
  have h := he (fun y _ => y) (fun _ _ => 1) (fun _ => measurable_id)
    (fun _ => measurable_const) hf hfc x
  simp only [Fintype.sum_unique, one_mul] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right
    (spatial_tuple_sum_le (fun a => eLpNorm (smoothPhaseDerivatives f a.val) 2 volume ^ 2)) B

/-- The spatial Sobolev bound for ordinary velocity (L^2) slices.
The derivatives use exactly the spatial order-two weak phase graph:
`∫ |D 0 (x, v)|² dv ≤ C ∑_{|α| ≤ 2} ‖D α‖²_{L²}` for almost every `x`. -/
theorem exists_velocityL2_slice_le_spatialPartials :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {D : Idx → Phase → ℝ}, HasPhaseWeakDerivatives orders D →
      (∀ a, Measurable (D a)) → (∀ a : E, MemLp (D a.val) 2 volume) →
      ∀ᵐ x ∂(volume : Measure V), (∫⁻ v : V, ‖D 0 (x, v)‖ₑ ^ 2) ≤
        C * ∑ a : E, eLpNorm (D a.val) 2 volume ^ 2 := by
  obtain ⟨C, hC, hSmooth⟩ := exists_compact_velocityL2_slice_bound
  refine ⟨C, hC, ?_⟩
  intro D hD hm hLp
  let U (n : ℕ) := weakPhaseProduct (phaseCutoffDerivatives n) D
  have hU (n : ℕ) (a : E) := (ordinaryEnergy_cutoff hm (fun a ha => hLp ⟨a, ha⟩) a).1 n
  have hMeas (n : ℕ) (a : Idx) : Measurable (U n a) := by
    exact weakPhaseProduct_cases (C := fun _ : Unit => phaseCutoffDerivatives n) (D := D) a
      (P := fun G => Measurable (G ())) measurable_zero (fun hf hg => hf.add hg)
      (fun b c _ r => measurable_const.mul
        ((contDiff_phaseCutoffDerivatives n b).continuous.measurable.mul (hm c)))
  refine spatialL2_limit hC hMeas hLp (fun n a => (hU n a).1)
    (fun a => (ordinaryEnergy_cutoff hm (fun a ha => hLp ⟨a, ha⟩) a).2) ?_
  intro n
  let z : E := ⟨0, (derivativeOrders 2 0).zero_mem⟩
  let φ := phaseMollifierBump
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let f (m : ℕ) := mollifyPhaseComponent m (U n 0)
  let S (m : ℕ) := smoothPhaseDerivatives (f m)
  have hs (m : ℕ) : ContDiff ℝ ∞ (f m) :=
    (φ m).hasCompactSupport_normed.contDiff_convolution_left L (φ m).contDiff_normed
      ((hU n z).1.locallyIntegrable (by norm_num))
  have hsc (m : ℕ) : HasCompactSupport (f m) :=
    (φ m).hasCompactSupport_normed.convolution L (hU n z).2.2
  have hW : HasPhaseWeakDerivatives orders (U n) :=
    HasPhaseWeakDerivatives.weakPhaseProduct hD (contDiff_phaseCutoffDerivatives n)
      (fderiv_phaseCutoffDerivatives n)
  have hconv (m : ℕ) :
      HasPhaseWeakDerivatives orders (fun a => mollifyPhaseComponent m (U n a)) :=
    mollify_hasPhaseWeakDerivatives hW (fun a ha => ((hU n ⟨a, ha⟩).1).locallyIntegrable
      (by norm_num)) (φ m).contDiff_normed (φ m).hasCompactSupport_normed
  have hae (m : ℕ) (a : E) :
      S m a.val =ᵐ[volume] mollifyPhaseComponent m (U n a.val) :=
    (smoothPhaseDerivatives_hasWeakDerivatives (I := orders) (hs m)).ae_eq (hconv m)
      (by rw [smoothPhaseDerivatives_zero]) a.val a.property
  refine spatialL2_limit hC
    (fun m a => (contDiff_smoothPhaseDerivatives (hs m) a).continuous.measurable)
    (fun a => (hU n a).1)
    (fun m a => (contDiff_smoothPhaseDerivatives (hs m) a.val).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_smoothPhaseDerivatives (hsc m) a.val)) (fun a => ?_) ?_
  · have h := tendsto_eLpNorm_normed_convolution_sub tendsto_phaseMollifierBump_rOut
      (by norm_num) (by norm_num) (hU n a).1
    exact h.congr (fun m => eLpNorm_congr_ae ((hae m a).symm.sub EventuallyEq.rfl))
  · intro m
    simpa only [S, smoothPhaseDerivatives_zero] using ae_of_all _ (hSmooth (hs m) (hsc m))

end KineticTheory.Boltzmann.AMUXY.JFA
