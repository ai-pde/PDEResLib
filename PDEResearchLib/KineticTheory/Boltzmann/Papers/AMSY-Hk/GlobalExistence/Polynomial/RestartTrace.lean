import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Conservation.VanishingMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealPhaseSobolev
import Mathlib.Analysis.Normed.Module.DoubleDual

/-! # Weak endpoint traces at the original polynomial weight -/

open Filter MeasureTheory Set Metric PDEResLib
open scoped NNReal ENNReal Topology SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- `NormedSpace.inclusionInDoubleDual ℝ H` is surjective. -/
private theorem surjective_inclusionInDoubleDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro L
  let D := InnerProductSpace.toDual ℝ H
  let y := D.symm (L.comp D.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨y, ?_⟩
  ext f
  obtain ⟨x, rfl⟩ := D.surjective f
  change D x y = L (D x)
  have h : D y x = L (D x) :=
    congrArg (fun W : StrongDual ℝ H => W x) (D.apply_symm_apply _)
  rw [show D x y = D y x by exact real_inner_comm _ _]
  exact h

/-- Assume `A` is bounded, `A` is closed, and `A` is convex over `ℝ`. Then `toWeakSpace ℝ H '' A`
is compact. -/
private theorem isCompact_weakImage_of_bounded_closed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : Set H} (hb : Bornology.IsBounded A) (hc : IsClosed A) (hv : Convex ℝ A) :
    IsCompact (toWeakSpace ℝ H '' A) := by
  have hSur : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
    intro z
    obtain ⟨x, hx⟩ := surjective_inclusionInDoubleDual (StrongDual.toWeakDual.symm z)
    refine ⟨toWeakSpace ℝ H x, ?_⟩
    rw [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply, hx]
    exact StrongDual.toWeakDual.apply_symm_apply _
  have hB : Bornology.IsBounded ((toWeakSpace ℝ H) ⁻¹' (toWeakSpace ℝ H '' A)) := by
    rwa [Set.preimage_image_eq _ (toWeakSpace ℝ H).injective]
  have h := NormedSpace.isCompact_closure_of_isBounded ℝ H _ hB
    (by rw [hSur.range_eq]; exact subset_univ _)
  rwa [← hv.toWeakSpace_closure ℝ, hc.closure_eq] at h

/-- The almost-everywhere filter on a positive-length open interval remains nontrivial near its
right endpoint from within the interval. -/
private theorem ae_inf_nhdsWithin_endpoint_neBot {T : ℝ} (hT : 0 < T) :
    (ae (volume.restrict (Ioo 0 T)) ⊓ 𝓝[Ioo 0 T] T).NeBot := by
  rw [inf_neBot_iff]
  intro A hA B hB
  obtain ⟨U, hUo, hTU, hUB⟩ := mem_nhdsWithin.1 hB
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo T hTU
  let b := max 0 (T - ε)
  have hb : b < T := max_lt hT (sub_lt_self T hε)
  have hIncl : Ioo b T ⊆ B ∩ Ioo 0 T := by
    intro t ht
    have ht₀ : 0 < t := (le_max_left 0 (T - ε)).trans_lt ht.1
    have htU : t ∈ U := hεU (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 (T - ε)).trans_lt ht.1], by linarith [ht.2]⟩)
    exact ⟨hUB ⟨htU, ht₀, ht.2⟩, ht₀, ht.2⟩
  by_contra! hnone
  have hsub : Ioo b T ⊆ Aᶜ := by
    intro t ht hAt
    have he : t ∈ A ∩ B := ⟨hAt, (hIncl ht).1⟩
    rwa [hnone] at he
  have hnull : (volume : Measure ℝ).restrict (Ioo 0 T) Aᶜ = 0 := ae_iff.1 hA
  have hz := measure_mono (μ := volume.restrict (Ioo 0 T)) hsub
  rw [hnull, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (fun t ht => (hIncl ht).2), Real.volume_Ioo] at hz
  exact (not_le_of_gt (ENNReal.ofReal_pos.2 (sub_pos.2 hb))) hz

/-- A convex combination, written with complex scalars, of two fields with nonnegative density
has nonnegative density. -/
private theorem hasNonnegativeDensity_convex_combination {m₀ : ℝ≥0} {k : ℝ}
    {f g : PhaseSobolev 0 m₀ k} (hf : f.HasNonnegativeDensity) (hg : g.HasNonnegativeDensity)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a : ℂ) • f + (b : ℂ) • g).HasNonnegativeDensity := by
  let j := PhaseSobolev.derivative (s := 0) (m₀ := m₀) (k := k) none
  letI : TopologicalSpace (PhaseSobolev 0 m₀ k) := inferInstance
  have hcomp : j ((a : ℂ) • f + (b : ℂ) • g) = (a : ℂ) • j f + (b : ℂ) • j g :=
    (j.map_add _ _).trans (congrArg₂ (· + ·) (j.map_smul (a : ℂ) f) (j.map_smul (b : ℂ) g))
  have hsp : ∀ᵐ x : Position ∂volume, j ((a : ℂ) • f + (b : ℂ) • g) x =
      a • j f x + b • j g x := by
    rw [hcomp]
    filter_upwards [Lp.coeFn_add ((a : ℂ) • j f) ((b : ℂ) • j g),
      Lp.coeFn_smul (a : ℂ) (j f), Lp.coeFn_smul (b : ℂ) (j g)] with x hx hax hbx
    exact hx.trans (congrArg₂ (· + ·) hax hbx)
  filter_upwards [hf, hg, hsp] with x hfx hgx hx
  let w := derivativeWeight m₀ k none
  let L := weightedVelocityReal w
  have hL : L (j ((a : ℂ) • f + (b : ℂ) • g) x) = a • L (j f x) + b • L (j g x) := by
    exact (congrArg L hx).trans ((map_add L _ _).trans
      (congrArg₂ (· + ·) (map_smul L a (j f x)) (map_smul L b (j g x))))
  have hvel : ∀ᵐ v : Vel 3 ∂volume, L (j ((a : ℂ) • f + (b : ℂ) • g) x) v =
      a * L (j f x) v + b * L (j g x) v := by
    filter_upwards [Lp.coeFn_add (a • L (j f x)) (b • L (j g x)),
      Lp.coeFn_smul a (L (j f x)), Lp.coeFn_smul b (L (j g x))] with v hv hav hbv
    exact (congrArg (fun y => ⇑y v) hL).trans (hv.trans (congrArg₂ (· + ·) hav hbv))
  filter_upwards [hfx, hgx, hvel, ae_weightedVelocityReal w (j ((a : ℂ) • f + (b : ℂ) • g) x),
    ae_weightedVelocityReal w (j f x), ae_weightedVelocityReal w (j g x)]
    with v hfv hgv hv hv₀ hv₁ hv₂
  have hv' := hv₀.symm.trans
    (hv.trans (congrArg₂ (· + ·) (congrArg (a * ·) hv₁) (congrArg (b * ·) hv₂)))
  have hw := Real.rpow_pos_of_pos (bracket_pos v) w
  have he : (velocityRepresentative (j ((a : ℂ) • f + (b : ℂ) • g) x) v).re =
      a * (velocityRepresentative (j f x) v).re +
        b * (velocityRepresentative (j g x) v).re := by
    apply mul_left_cancel₀ hw.ne'
    linear_combination hv'
  change 0 ≤ stdMaxwellian 3 v + (velocityRepresentative (j ((a : ℂ) • f + (b : ℂ) • g) x) v).re
  rw [he]
  have hpos := add_nonneg (mul_nonneg ha hfv) (mul_nonneg hb hgv)
  change 0 ≤ a * (stdMaxwellian 3 v + (velocityRepresentative (j f x) v).re) +
    b * (stdMaxwellian 3 v + (velocityRepresentative (j g x) v).re) at hpos
  exact hpos.trans_eq (by linear_combination stdMaxwellian 3 v * hab)

private theorem convex_hasNonnegativeDensity (m₀ : ℝ≥0) (k : ℝ) :
    Convex ℝ {f : PhaseSobolev 0 m₀ k | f.HasNonnegativeDensity} :=
  fun _ hf _ hg _ _ ha hb hab => hasNonnegativeDensity_convex_combination hf hg ha hb hab

private theorem exists_weak_cluster_filter {H α : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : Set H}
    (hb : Bornology.IsBounded A) (hc : IsClosed A) (hv : Convex ℝ A)
    {L : Filter α} [L.NeBot] {f : α → H} (hf : ∀ᶠ t in L, f t ∈ A) :
    ∃ z ∈ A, ∃ U : Ultrafilter α, ↑U ≤ L ∧
      ∀ E : H →L[ℝ] ℝ, Tendsto (fun t => E (f t)) (↑U : Filter α) (𝓝 (E z)) := by
  have hComp := isCompact_weakImage_of_bounded_closed_convex hb hc hv
  obtain ⟨U, hUL⟩ := exists_ultrafilter_le L
  let w (t : α) := toWeakSpace ℝ H (f t)
  have hw : (↑(U.map w) : Filter (WeakSpace ℝ H)) ≤ 𝓟 (toWeakSpace ℝ H '' A) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact (hf.filter_mono hUL).mono fun t ht => ⟨f t, ht, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hW⟩ := hComp.ultrafilter_le_nhds (U.map w) hw
  have ht : Tendsto w (U : Filter α) (𝓝 (toWeakSpace ℝ H z)) := by
    simpa only [Ultrafilter.coe_map, Tendsto] using hW
  exact ⟨z, hz, U, hUL, fun E =>
    ((WeakBilin.eval_continuous (topDualPairing ℝ H).flip E).tendsto _).comp ht⟩

/-- The endpoint belongs to the original polynomial space and inherits its
bound, nonnegativity, and hydrodynamic constraints. Its separated moments are
the endpoint values of the primitives used in the pasting theorem. -/
theorem IsLocalSolution.exists_restartTrace {K : CollisionKernel 3}
    {s γ k T δ A : ℝ} {m₀ : ℝ≥0}
    {f₀ : PhaseSobolev 0 m₀ k} {f : ℝ → PhaseSobolev 0 m₀ k}
    (h : IsLocalSolution K s γ T δ f₀ f) (hT : 0 < T)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ A)
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).HasZeroHydroMoments)
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none) :
    ∃ f₁ : PhaseSobolev 0 m₀ k, f₁.IsReal ∧ f₁.HasNonnegativeDensity ∧
      ‖f₁‖ ≤ A ∧ f₁.HasZeroHydroMoments ∧
      ∀ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
        f₁.moment n φ = f₀.moment n φ + ∫ r in (0 : ℝ)..T, (f r).moment n (transportTest n φ) +
          collisionMoment K n φ (f r).density (f r).density := by
  let H := PhaseSobolev 0 m₀ k
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let admissible : Set H := {z | z.IsReal} ∩
    ({z | z.HasNonnegativeDensity} ∩ closedBall (0 : H) A)
  have hAc : IsClosed admissible :=
    (PhaseSobolev.isClosed_isReal 0 m₀ k).inter
      ((PhaseSobolev.isClosed_hasNonnegativeDensity m₀ k).inter isClosed_closedBall)
  have hAv : Convex ℝ admissible :=
    (PhaseSobolev.realSubmodule 0 m₀ k).convex.inter
      ((convex_hasNonnegativeDensity m₀ k).inter (convex_closedBall 0 A))
  have hAb : Bornology.IsBounded admissible :=
    isBounded_closedBall.subset (fun _ hz => hz.2.2)
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  let L : Filter ℝ := ae ν ⊓ 𝓝[Ioo 0 T] T
  haveI : L.NeBot := ae_inf_nhdsWithin_endpoint_neBot hT
  have hw : ∀ᶠ t in L, f t ∈ admissible := by
    apply Eventually.filter_mono inf_le_left
    filter_upwards [h.weak.2.1, h.nonnegative, hA] with t hr hp hb
    exact ⟨hr, hp, by simpa only [mem_closedBall, dist_zero_right] using hb⟩
  obtain ⟨f₁, hf₁, U, hUL, hW⟩ := exists_weak_cluster_filter hAb hAc hAv hw
  have hEval (E : H →L[ℂ] ℂ) :
      Tendsto (fun t => E (f t)) (U : Filter ℝ) (𝓝 (E f₁)) := by
    let R : H →L[ℝ] ℝ := Complex.reCLM.comp (E.restrictScalars ℝ)
    let I : H →L[ℝ] ℝ := Complex.imCLM.comp (E.restrictScalars ℝ)
    have hR := hW R
    have hI := hW I
    change Tendsto (fun t => (E (f t)).re) (U : Filter ℝ) (𝓝 (E f₁).re) at hR
    change Tendsto (fun t => (E (f t)).im) (U : Filter ℝ) (𝓝 (E f₁).im) at hI
    have hC : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) := by fun_prop
    simpa only [Function.comp_def, Complex.re_add_im] using
      (hC.tendsto _).comp (hR.prodMk_nhds hI)
  refine ⟨f₁, hf₁.1, hf₁.2.1, ?_, ?_, ?_⟩
  · simpa only [mem_closedBall, dist_zero_right] using hf₁.2.2
  · refine ⟨hk, fun i => ?_⟩
    let E := (weightedPhaseMacroCoeff hk i).comp (PhaseSobolev.derivative none)
    have he : (fun t => E (f t)) =ᶠ[↑U] (fun _ => 0) :=
      (hzero.mono fun _ hz => hz.choose_spec i).filter_mono (hUL.trans inf_le_left)
    exact tendsto_nhds_unique (hEval E) (tendsto_const_nhds.congr' he.symm)
  · intro n φ
    let E := (phaseMomentCLM (derivativeWeight m₀ k none) n φ).comp
      (PhaseSobolev.derivative none)
    let G (t : ℝ) := (f t).moment n (transportTest n φ) +
      collisionMoment K n φ (f t).density (f t).density
    haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
    let M := (phaseMomentCLM (derivativeWeight m₀ k none) n (transportTest n φ)).comp
      (PhaseSobolev.derivative none)
    have hG : IntegrableOn G (Ioo 0 T) :=
      (M.integrable_comp (h.weak.1.integrable le_top)).add (h.weak.2.2 n φ).2.1
    have hGI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hG
    have hP : ContinuousOn (fun t => f₀.moment n φ + ∫ r in (0 : ℝ)..t, G r) (Icc 0 T) := by
      rw [← uIcc_of_le hT.le]
      exact continuousOn_const.add
        (intervalIntegral.continuousOn_primitive_interval' hGI left_mem_uIcc)
    have hPlim := ((hP T (right_mem_Icc.2 hT.le)).mono Ioo_subset_Icc_self).mono_left
      (hUL.trans inf_le_right)
    have heq := (h.weak.moment_primitive hT n φ).filter_mono (hUL.trans inf_le_left)
    exact tendsto_nhds_unique (hEval E) (hPlim.congr' heq.symm)

end KineticTheory.Boltzmann.AMSY
