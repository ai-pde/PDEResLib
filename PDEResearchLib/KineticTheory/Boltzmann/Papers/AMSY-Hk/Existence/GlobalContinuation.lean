import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalMomentTrace

/-! # Pasting periodic weak solutions at a common time trace -/

open MeasureTheory Filter Set PDEResLib
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `0 < S` and `0 < T`, then `(volume : Measure ℝ).restrict (Ioo 0 (S + T))` equals
`volume.restrict (Ioo 0 S) + volume.restrict (Ioo S (S + T))`. -/
private theorem restrict_Ioo_split {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (volume : Measure ℝ).restrict (Ioo 0 (S + T)) =
      volume.restrict (Ioo 0 S) + volume.restrict (Ioo S (S + T)) := by
  have hd : Disjoint (Ioo 0 S) (Ioo S (S + T)) := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => (lt_asymm h₁.2 h₂.1)
  rw [← Measure.restrict_union hd measurableSet_Ioo]
  apply Measure.restrict_congr_set
  have h : ∀ᵐ t : ℝ ∂volume, t ≠ S := by
    rw [ae_iff]
    simpa only [not_not, setOf_eq_eq_singleton] using measure_singleton (μ := volume) S
  filter_upwards [h] with t ht
  apply propext
  change (0 < t ∧ t < S + T) ↔ (0 < t ∧ t < S) ∨ S < t ∧ t < S + T
  rcases lt_or_gt_of_ne ht with h | h
  · have ht' : t < S + T := by linarith
    simp [h, ht', not_lt_of_ge h.le]
  · have ht' : 0 < t := hS.trans h
    simp [h, ht', not_lt_of_ge h.le]

/-- `fun t => t - S` pushes `volume.restrict (Ioo S (S + T))` forward to `volume.restrict (Ioo 0
T)`. -/
private theorem shiftTime_measurePreserving (S T : ℝ) :
    MeasurePreserving (fun t => t - S)
      (volume.restrict (Ioo S (S + T))) (volume.restrict (Ioo 0 T)) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-S)).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := T))
  rw [preimage_add_const_Ioo] at h
  simpa only [sub_neg_eq_add, neg_neg, zero_add, add_comm T S, sub_eq_add_neg] using h

/-- If `f` belongs to $L^\infty$ with respect to `μ` and `f` belongs to $L^\infty$ with respect to
`ν`, then `f` belongs to $L^\infty$ with respect to `μ + ν`. -/
private theorem memLp_top_add_measure {E : Type*} [NormedAddCommGroup E]
    {μ ν : Measure ℝ} {f : ℝ → E} (hμ : MemLp f ⊤ μ) (hν : MemLp f ⊤ ν) :
    MemLp f ⊤ (μ + ν) := by
  refine ⟨aestronglyMeasurable_add_measure_iff.2 ⟨hμ.1, hν.1⟩, ?_⟩
  rw [eLpNorm_exponent_top]
  have h₁ : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
    rw [eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  have h₂ : ∀ᵐ x ∂ν, ‖f x‖ₑ ≤ eLpNorm f ⊤ ν := by
    rw [eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  refine (eLpNormEssSup_le_of_ae_enorm_bound (ae_add_measure_iff.2
    ⟨h₁.mono (fun _ h => h.trans (le_max_left _ _)),
     h₂.mono (fun _ h => h.trans (le_max_right _ _))⟩)).trans_lt ?_
  exact max_lt hμ.2 hν.2

/-- Assume `0 < S`, `t ∈ Ioo 0 (S + T)`, `∀ r ∈ Ioo 0 S, g r = g₁ r`, `∀ r ∈ Ioo S (S + T), g r =
g₂ (r - S)`, `g` is integrable on `Ioo 0 (S + T)`, and `t ≠ S`. Then `(∫ r in (0 : ℝ)..t, g r)`
equals `if t < S then (∫ r in (0 : ℝ)..t, g₁ r) else (∫ r in (0 : ℝ)..S, g₁ r) + ∫ r in (0 :
ℝ)..(t - S), g₂ r`. -/
private theorem pasting_integral {g g₁ g₂ : ℝ → ℂ} {S T : ℝ}
    (hS : 0 < S) {t : ℝ} (ht : t ∈ Ioo 0 (S + T))
    (h₁ : ∀ r ∈ Ioo 0 S, g r = g₁ r)
    (h₂ : ∀ r ∈ Ioo S (S + T), g r = g₂ (r - S))
    (hg : IntegrableOn g (Ioo 0 (S + T))) (htS : t ≠ S) :
    (∫ r in (0 : ℝ)..t, g r) =
      if t < S then (∫ r in (0 : ℝ)..t, g₁ r) else
        (∫ r in (0 : ℝ)..S, g₁ r) + ∫ r in (0 : ℝ)..(t - S), g₂ r := by
  split
  · rename_i hlt
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr =>
      h₁ r ⟨hr.1, hr.2.trans hlt⟩
  · rename_i hlt
    have hSt : S < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm htS)
    have hgi : ∀ b ∈ Icc 0 (S + T), IntervalIntegrable g volume 0 b :=
      fun b hb => (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.1).2
        (hg.mono_set (Ioo_subset_Ioo_right hb.2))
    have hgS := hgi S ⟨hS.le, hSt.le.trans ht.2.le⟩
    have hgt := hgi t ⟨ht.1.le, ht.2.le⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hgS (hgS.symm.trans hgt)]
    congr 1
    · rw [intervalIntegral.integral_of_le hS.le, intervalIntegral.integral_of_le hS.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo h₁
    · have he := intervalIntegral.integral_comp_add_right g₂ (-S) (a := S) (b := t)
      rw [add_neg_cancel, ← sub_eq_add_neg] at he
      rw [← he, intervalIntegral.integral_of_le hSt.le, intervalIntegral.integral_of_le hSt.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun r hr =>
        h₂ r ⟨hr.1, hr.2.trans ht.2⟩

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Two local weak solutions meeting at the same separated moment trace paste to
a weak solution on the union. The second solution is translated by the first lifespan. -/
theorem IsWeakSolution.paste {K : CollisionKernel 3} {m₀ : ℝ≥0} {k S T : ℝ}
    {f₀ f₁ : WeightedJet 0 m₀ k} {f g : ℝ → WeightedJet 0 m₀ k}
    (hf : IsWeakSolution K S f₀ f) (hg : IsWeakSolution K T f₁ g)
    (hS : 0 < S) (hT : 0 < T)
    (hm : ∀ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
      f₁.moment n φ = f₀.moment n φ + ∫ r in (0 : ℝ)..S, (f r).moment n (transportTest n φ) +
        collisionMoment K n φ (f r).density (f r).density) :
    IsWeakSolution K (S + T) f₀ (fun t => if t < S then f t else g (t - S)) := by
  let z (t : ℝ) := if t < S then f t else g (t - S)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 S)
  let ν := (volume : Measure ℝ).restrict (Ioo S (S + T))
  have hμν : (volume : Measure ℝ).restrict (Ioo 0 (S + T)) = μ + ν :=
    restrict_Ioo_split hS hT
  have hleft : z =ᵐ[μ] f := (ae_restrict_mem measurableSet_Ioo).mono
    fun t ht => if_pos ht.2
  have hright : z =ᵐ[ν] fun t => g (t - S) := (ae_restrict_mem measurableSet_Ioo).mono
    fun t ht => if_neg (not_lt_of_ge ht.1.le)
  have hmp := shiftTime_measurePreserving S T
  have hzLp : MemLp z ⊤ (volume.restrict (Ioo 0 (S + T))) := by
    rw [hμν]
    exact memLp_top_add_measure ((memLp_congr_ae hleft).2 hf.1)
      ((memLp_congr_ae hright).2 (hg.1.comp_measurePreserving hmp))
  have hzreal : ∀ᵐ t ∂volume.restrict (Ioo 0 (S + T)), (z t).IsReal := by
    rw [hμν, ae_add_measure_iff]
    exact ⟨(hf.2.1.and hleft).mono (fun _ h => h.2.symm ▸ h.1),
      ((hmp.quasiMeasurePreserving.ae hg.2.1).and hright).mono
        (fun _ h => h.2.symm ▸ h.1)⟩
  apply IsWeakSolution.of_moment_primitive (add_pos hS hT) hzLp hzreal
  intro n φ
  let c (w : ℝ → WeightedJet 0 m₀ k) (t : ℝ) :=
    collisionMoment K n φ (w t).density (w t).density
  let G (w : ℝ → WeightedJet 0 m₀ k) (t : ℝ) :=
    (w t).moment n (transportTest n φ) + c w t
  have hcz : IntegrableOn (c z) (Ioo 0 (S + T)) := by
    change Integrable (c z) (volume.restrict (Ioo 0 (S + T)))
    rw [hμν]
    exact (((hf.2.2 n φ).2.1).congr
      (hleft.symm.mono fun t ht => by simp [c, ht])).add_measure
        (((hmp.integrable_comp ((hg.2.2 n φ).2.1).aestronglyMeasurable).2
          (hg.2.2 n φ).2.1).congr (hright.symm.mono fun t ht => by simp [c, ht]))
  refine ⟨?_, hcz, ?_⟩
  · rw [hμν, ae_add_measure_iff]
    exact ⟨(((hf.2.2 n φ).1).and hleft).mono (fun _ h => h.2.symm ▸ h.1),
      ((hmp.quasiMeasurePreserving.ae (hg.2.2 n φ).1).and hright).mono
        (fun _ h => h.2.symm ▸ h.1)⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 (S + T))) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let M := (phaseMomentCLM (derivativeWeight m₀ k none) n (transportTest n φ)).comp
    (WeightedJet.component none)
  have htr : IntegrableOn (fun r => (z r).moment n (transportTest n φ)) (Ioo 0 (S + T)) :=
    M.integrable_comp (hzLp.integrable le_top)
  have hG := htr.add hcz
  have hGleft : ∀ r ∈ Ioo 0 S, G z r = G f r := by
    intro r hr
    simp [G, c, z, hr.2]
  have hGright : ∀ r ∈ Ioo S (S + T), G z r = G g (r - S) := by
    intro r hr
    simp [G, c, z, not_lt_of_ge hr.1.le]
  change (fun t => (z t).moment n φ) =ᵐ[volume.restrict (Ioo 0 (S + T))]
    fun t => f₀.moment n φ + ∫ r in (0 : ℝ)..t, G z r
  rw [EventuallyEq, hμν, ae_add_measure_iff]
  constructor
  · filter_upwards [hf.moment_primitive hS n φ, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have hmem : t ∈ Ioo 0 (S + T) := ⟨ht'.1, by linarith [ht'.2]⟩
    change (z t).moment n φ = f₀.moment n φ + ∫ r in (0 : ℝ)..t, G z r
    rw [pasting_integral hS hmem hGleft hGright hG ht'.2.ne, if_pos ht'.2]
    simpa only [z, if_pos ht'.2, G, c] using ht
  · filter_upwards [hmp.quasiMeasurePreserving.ae (hg.moment_primitive hT n φ),
      ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have hmem : t ∈ Ioo 0 (S + T) := ⟨hS.trans ht'.1, ht'.2⟩
    change (z t).moment n φ = f₀.moment n φ + ∫ r in (0 : ℝ)..t, G z r
    rw [pasting_integral hS hmem hGleft hGright hG ht'.1.ne',
      if_neg (not_lt_of_ge ht'.1.le), ← add_assoc]
    simpa only [z, if_neg (not_lt_of_ge ht'.1.le), hm n φ, G, c] using ht

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Pasting at a common trace adds the dissipation budgets and retains the
larger of the two essential supremum bounds. -/
theorem IsLocalSolution.paste {K : CollisionKernel 3} {m₀ : ℝ≥0}
    {s γ k S T δ₁ δ₂ δ : ℝ} {f₀ f₁ : WeightedJet 0 m₀ k} {f g : ℝ → WeightedJet 0 m₀ k}
    (hf : IsLocalSolution K s γ S δ₁ f₀ f) (hg : IsLocalSolution K s γ T δ₂ f₁ g)
    (hS : 0 < S) (hT : 0 < T) (hδ₁ : δ₁ ≤ δ) (hδ₂ : δ₂ ≤ δ)
    (hδ : δ₁ ^ 2 + δ₂ ^ 2 ≤ δ ^ 2)
    (hm : ∀ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
      f₁.moment n φ = f₀.moment n φ + ∫ r in (0 : ℝ)..S, (f r).moment n (transportTest n φ) +
        collisionMoment K n φ (f r).density (f r).density) :
    IsLocalSolution K s γ (S + T) δ f₀ (fun t => if t < S then f t else g (t - S)) := by
  let z (t : ℝ) := if t < S then f t else g (t - S)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 S)
  let ν := (volume : Measure ℝ).restrict (Ioo S (S + T))
  have hμν : (volume : Measure ℝ).restrict (Ioo 0 (S + T)) = μ + ν :=
    restrict_Ioo_split hS hT
  have hmp := shiftTime_measurePreserving S T
  refine ⟨hf.weak.paste hg.weak hS hT hm, ?_, ?_, ?_⟩
  · rw [hμν, ae_add_measure_iff]
    constructor
    · filter_upwards [hf.nonnegative, ae_restrict_mem measurableSet_Ioo] with t ht ht'
      simpa only [z, if_pos ht'.2] using ht
    · filter_upwards [hmp.quasiMeasurePreserving.ae hg.nonnegative,
        ae_restrict_mem measurableSet_Ioo] with t ht ht'
      simpa only [z, if_neg (not_lt_of_ge ht'.1.le)] using ht
  · rw [hμν, eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    rw [ae_add_measure_iff]
    constructor
    · have hEss : ∀ᵐ t ∂μ, ‖f t‖ₑ ≤ eLpNormEssSup f μ := ae_le_eLpNormEssSup
      filter_upwards [hEss, ae_restrict_mem measurableSet_Ioo] with t ht ht'
      simpa only [z, if_pos ht'.2] using ht.trans (hf.bounded.trans
        (ENNReal.ofReal_le_ofReal hδ₁))
    · have hEss : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          ‖g t‖ₑ ≤ eLpNormEssSup g (volume.restrict (Ioo 0 T)) := ae_le_eLpNormEssSup
      filter_upwards [hmp.quasiMeasurePreserving.ae hEss,
        ae_restrict_mem measurableSet_Ioo] with t ht ht'
      simpa only [z, if_neg (not_lt_of_ge ht'.1.le)] using ht.trans (hg.bounded.trans
        (ENNReal.ofReal_le_ofReal hδ₂))
  obtain ⟨F, hF, hFe, hFD⟩ := hf.dissipative
  obtain ⟨G, hG, hGe, hGD⟩ := hg.dissipative
  let u (t : ℝ) := if t < S then F t else G (t - S)
  have hleft : u =ᵐ[μ] F := (ae_restrict_mem measurableSet_Ioo).mono
    fun t ht => if_pos ht.2
  have hright : u =ᵐ[ν] fun t => G (t - S) := (ae_restrict_mem measurableSet_Ioo).mono
    fun t ht => if_neg (not_lt_of_ge ht.1.le)
  have hU₁ := (memLp_congr_ae hleft).2 hF
  have hU₂ := (memLp_congr_ae hright).2 (hG.comp_measurePreserving hmp)
  have hUm := aestronglyMeasurable_add_measure_iff.2 ⟨hU₁.1, hU₂.1⟩
  have hU₁i := (memLp_two_iff_integrable_sq_norm hU₁.1).1 hU₁
  have hU₂i := (memLp_two_iff_integrable_sq_norm hU₂.1).1 hU₂
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [hμν]
    exact (memLp_two_iff_integrable_sq_norm hUm).2 (hU₁i.add_measure hU₂i)
  · rw [hμν, ae_add_measure_iff]
    constructor
    · filter_upwards [hFe, ae_restrict_mem measurableSet_Ioo] with t ht ht'
      simpa only [z, u, if_pos ht'.2] using ht
    · filter_upwards [hmp.quasiMeasurePreserving.ae hGe,
        ae_restrict_mem measurableSet_Ioo] with t ht ht'
      simpa only [z, u, if_neg (not_lt_of_ge ht'.1.le)] using ht
  · change (∫ t, ‖u t‖ ^ 2 ∂volume.restrict (Ioo 0 (S + T))) < δ ^ 2
    rw [hμν, integral_add_measure hU₁i hU₂i,
      integral_congr_ae (hleft.mono fun _ ht => congrArg (fun v => ‖v‖ ^ 2) ht),
      integral_congr_ae (hright.mono fun _ ht => congrArg (fun v => ‖v‖ ^ 2) ht)]
    have hshift : (∫ t, ‖G (t - S)‖ ^ 2 ∂ν) =
        ∫ t in Ioo 0 T, ‖G t‖ ^ 2 := by
      have he : MeasurePreserving (MeasurableEquiv.addRight (-S)) ν
          (volume.restrict (Ioo 0 T)) := by
        simpa only [MeasurableEquiv.coe_addRight, sub_eq_add_neg] using hmp
      simpa only [MeasurableEquiv.coe_addRight, sub_eq_add_neg] using
        he.integral_comp' (fun t => ‖G t‖ ^ 2)
    rw [hshift]
    exact (add_lt_add hFD hGD).trans_le hδ

/-- `fun t => t + S` pushes `volume.restrict (Ioo 0 T)` forward to `volume.restrict (Ioo S (S +
T))`. -/
private theorem forwardTime_measurePreserving (S T : ℝ) :
    MeasurePreserving (fun t => t + S)
      (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo S (S + T))) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) S).restrict_preimage
    (measurableSet_Ioo (a := S) (b := S + T))
  rw [preimage_add_const_Ioo, sub_self, add_sub_cancel_left] at h
  exact h

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Restricting the solution to its second time interval yields the same
autonomous weak equation with the endpoint trace as initial datum. -/
theorem IsWeakSolution.restart {K : CollisionKernel 3} {m₀ : ℝ≥0} {k S T : ℝ}
    {f₀ f₁ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (h : IsWeakSolution K (S + T) f₀ f) (hS : 0 < S) (hT : 0 < T)
    (hm : ∀ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
      f₁.moment n φ = f₀.moment n φ + ∫ r in (0 : ℝ)..S, (f r).moment n (transportTest n φ) +
        collisionMoment K n φ (f r).density (f r).density) :
    IsWeakSolution K T f₁ (fun t => f (t + S)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 (S + T))
  let ν := (volume : Measure ℝ).restrict (Ioo S (S + T))
  have hν : ν ≤ μ := Measure.restrict_mono (Ioo_subset_Ioo_left hS.le) le_rfl
  have hmp := forwardTime_measurePreserving S T
  apply IsWeakSolution.of_moment_primitive hT
    ((h.1.mono_measure hν).comp_measurePreserving hmp)
    (hmp.quasiMeasurePreserving.ae (ae_mono hν h.2.1))
  intro n φ
  obtain ⟨hx, ht, _⟩ := h.2.2 n φ
  have htν : Integrable (fun t => collisionMoment K n φ (f t).density (f t).density) ν :=
    Integrable.mono_measure ht hν
  refine ⟨hmp.quasiMeasurePreserving.ae (ae_mono hν hx),
    (hmp.integrable_comp htν.aestronglyMeasurable).2 htν, ?_⟩
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let M := (phaseMomentCLM (derivativeWeight m₀ k none) n (transportTest n φ)).comp
    (WeightedJet.component none)
  let G (r : ℝ) := (f r).moment n (transportTest n φ) +
    collisionMoment K n φ (f r).density (f r).density
  have hGi : IntegrableOn G (Ioo 0 (S + T)) := (M.integrable_comp (h.1.integrable le_top)).add ht
  have hi : ∀ b ∈ Icc 0 (S + T), IntervalIntegrable G volume 0 b :=
    fun b hb => (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.1).2
      (hGi.mono_set (Ioo_subset_Ioo_right hb.2))
  have he := hmp.quasiMeasurePreserving.ae (ae_mono hν (h.moment_primitive (add_pos hS hT) n φ))
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t ht' htT
  have hSI := hi S ⟨hS.le, by linarith⟩
  have htSI := hi (t + S) ⟨by linarith [htT.1], by linarith [htT.2]⟩
  change (f (t + S)).moment n φ = f₁.moment n φ + ∫ r in (0 : ℝ)..t, G (r + S)
  change (f (t + S)).moment n φ = f₀.moment n φ + ∫ r in (0 : ℝ)..(t + S), G r at ht'
  rw [intervalIntegral.integral_comp_add_right G S, zero_add, hm n φ, add_assoc]
  rw [intervalIntegral.integral_add_adjacent_intervals hSI (hSI.symm.trans htSI)]
  exact ht'

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The translated restriction retains the radius, nonnegativity and
dissipation budget of the original solution. -/
theorem IsLocalSolution.restart {K : CollisionKernel 3} {m₀ : ℝ≥0}
    {s γ k S T δ : ℝ} {f₀ f₁ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (h : IsLocalSolution K s γ (S + T) δ f₀ f) (hS : 0 < S) (hT : 0 < T)
    (hm : ∀ (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)),
      f₁.moment n φ = f₀.moment n φ + ∫ r in (0 : ℝ)..S, (f r).moment n (transportTest n φ) +
        collisionMoment K n φ (f r).density (f r).density) :
    IsLocalSolution K s γ T δ f₁ (fun t => f (t + S)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 (S + T))
  let ν := (volume : Measure ℝ).restrict (Ioo S (S + T))
  have hν : ν ≤ μ := Measure.restrict_mono (Ioo_subset_Ioo_left hS.le) le_rfl
  have hmp := forwardTime_measurePreserving S T
  refine ⟨h.weak.restart hS hT hm, hmp.quasiMeasurePreserving.ae (ae_mono hν h.nonnegative), ?_, ?_⟩
  · rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    have he : ∀ᵐ t ∂μ, ‖f t‖ₑ ≤ eLpNormEssSup f μ := ae_le_eLpNormEssSup
    exact (hmp.quasiMeasurePreserving.ae (ae_mono hν he)).mono fun _ ht =>
      ht.trans h.bounded
  obtain ⟨u, hu, heu, hD⟩ := h.dissipative
  refine ⟨fun t => u (t + S), (hu.mono_measure hν).comp_measurePreserving hmp,
    hmp.quasiMeasurePreserving.ae (ae_mono hν heu), ?_⟩
  have he : MeasurePreserving (MeasurableEquiv.addRight S)
      (volume.restrict (Ioo 0 T)) ν := hmp
  rw [show (∫ t in Ioo 0 T, ‖u (t + S)‖ ^ 2) = ∫ t, ‖u t‖ ^ 2 ∂ν by
    simpa only [MeasurableEquiv.coe_addRight] using he.integral_comp' (fun t => ‖u t‖ ^ 2)]
  exact (integral_mono_measure hν (ae_of_all _ fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hu.1).1 hu)).trans_lt hD

/-- Equality on the first interval and on the translated second interval
identifies the pasted representative almost everywhere. -/
theorem paste_unique_of_ae {E : Type*} {S T U : ℝ} {v f g : ℝ → E}
    (hS : 0 < S) (hT : 0 < T) (hU : S + T = U)
    (h₁ : v =ᵐ[volume.restrict (Ioo 0 S)] f)
    (h₂ : (fun t => v (t + S)) =ᵐ[volume.restrict (Ioo 0 T)] g) :
    v =ᵐ[volume.restrict (Ioo 0 U)] fun t => if t < S then f t else g (t - S) := by
  rw [← hU, EventuallyEq, restrict_Ioo_split hS hT, ae_add_measure_iff]
  constructor
  · filter_upwards [h₁, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    simpa only [if_pos ht'.2] using ht
  · have hh := (shiftTime_measurePreserving S T).quasiMeasurePreserving.ae h₂
    filter_upwards [hh, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    simpa only [sub_add_cancel, if_neg (not_lt_of_ge ht'.1.le)] using ht

end KineticTheory.Boltzmann.AMSY
