import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.TraceTime
import PDEResearchLib.Toolkit.PDE.Continuation.SegmentFamily

/-!
# Joining evolution segments with a common trace and energy bound

An evolution segment on `(a, b)` is a solution of the trace equation of the autonomous problem whose
energy stays below the energy of its initial state and whose terminal trace is the initial state of
the next segment. This file shows that segments can be joined and translated in time, and that a
local solution with an energy bound yields a segment ending at an interior time where the trace and
the bound both hold.

## Main results

* `EvolutionSegment`: the bundled segment.
* `EvolutionSegment.join`, `EvolutionSegment.translate`: concatenation and time translation.
* `exists_evolutionSegment_of_local`: a segment from a local solution.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- On `(a, b)` the piecewise function `(Iio b).piecewise u v` agrees almost everywhere with `u`. -/
private theorem ae_piecewise_of_left {X : Type*} {a b : ℝ} (u v : ℝ → X) :
    (Iio b).piecewise u v =ᵐ[volume.restrict (Ioo a b)] u :=
  (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).mono fun _ ht =>
    piecewise_eq_of_mem (Iio b) u v ht.2

/-- On `(b, c)` the piecewise function `(Iio b).piecewise u v` agrees almost everywhere with `v`. -/
private theorem ae_piecewise_of_right {X : Type*} {b c : ℝ} (u v : ℝ → X) :
    (Iio b).piecewise u v =ᵐ[volume.restrict (Ioo b c)] v :=
  (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).mono fun _ ht =>
    piecewise_eq_of_notMem (Iio b) u v (not_lt_of_gt ht.1)

/-- A function that is square integrable on `(a, b)` and on `(b, c)` is square integrable on
`(a, c)`. -/
private theorem memLp_two_restrict_join {X : Type*} [NormedAddCommGroup X] {a b c : ℝ}
    (hab : a < b) (hbc : b < c) {u : ℝ → X}
    (h₁ : MemLp u 2 (volume.restrict (Ioo a b))) (h₂ : MemLp u 2 (volume.restrict (Ioo b c))) :
    MemLp u 2 (volume.restrict (Ioo a c)) := by
  have hDisjoint : Disjoint (Ioo a b) (Ioo b c) :=
    Set.disjoint_left.2 fun _ hx hy => (not_lt_of_gt hx.2) hy.1
  rw [← Measure.restrict_congr_set (ae_Ioo_join hab hbc), Measure.restrict_union hDisjoint
    measurableSet_Ioo]
  have hM := h₁.1.add_measure h₂.1
  exact (memLp_two_iff_integrable_sq_norm hM).2 (h₁.norm.integrable_sq.add_measure
    h₂.norm.integrable_sq)

section

variable {H W E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedAddCommGroup F]
  (A : W → H) (j : H → E) (r : W → E) (f : W → F) (energy : H → ℝ)

/-- A finite segment that can be restarted from its terminal energy trace. -/
structure EvolutionSegment (a b : ℝ) (u₀ u₁ : H) (u : ℝ → W) : Prop where
  mem : MemLp u 2 (volume.restrict (Ioo a b))
  source : MemLp (f ∘ u) 2 (volume.restrict (Ioo a b))
  trace : IsTracePrimitive a b (j u₀) (j ∘ A ∘ u) (r ∘ u)
  energy_le : ∀ᵐ t ∂volume.restrict (Ioo a b), energy (A (u t)) ≤ energy u₀
  endpoint : j u₁ = j u₀ + ∫ s in a..b, r (u s)
  endpoint_energy_le : energy u₁ ≤ energy u₀

variable {A j r f energy} {a b c : ℝ} {u₀ u₁ u₂ : H} {u v : ℝ → W}

/-- Two segments in succession yield a segment with the same energy bound. -/
theorem EvolutionSegment.join (hab : a < b) (hbc : b < c)
    (h₁ : EvolutionSegment A j r f energy a b u₀ u₁ u)
    (h₂ : EvolutionSegment A j r f energy b c u₁ u₂ v) :
    EvolutionSegment A j r f energy a c u₀ u₂ ((Iio b).piecewise u v) := by
  let w := (Iio b).piecewise u v
  have hl := ae_piecewise_of_left (a := a) (b := b) u v
  have hr := ae_piecewise_of_right (b := b) (c := c) u v
  have hMem := memLp_two_restrict_join hab hbc (h₁.mem.ae_eq hl.symm) (h₂.mem.ae_eq hr.symm)
  have hSource := memLp_two_restrict_join hab hbc
    (h₁.source.ae_eq (hl.symm.fun_comp f)) (h₂.source.ae_eq (hr.symm.fun_comp f))
  have hQ : (Iio b).piecewise (j ∘ A ∘ u) (j ∘ A ∘ v) = j ∘ A ∘ w := by
    ext t
    by_cases h : t ∈ Iio b <;> simp [w, Set.piecewise, h]
  have hR : (Iio b).piecewise (r ∘ u) (r ∘ v) = r ∘ w := by
    ext t
    by_cases h : t ∈ Iio b <;> simp [w, Set.piecewise, h]
  have hTrace := h₁.trace.join hab hbc (h₁.endpoint ▸ h₂.trace)
  rw [hQ, hR] at hTrace
  refine ⟨hMem, hSource, hTrace, ?_, ?_, h₂.endpoint_energy_le.trans h₁.endpoint_energy_le⟩
  · rw [ae_restrict_Ioo_iff_of_le hab.le hbc.le]
    exact ⟨(hl.and h₁.energy_le).mono fun _ ⟨he, h⟩ => he.symm ▸ h,
      (hr.and h₂.energy_le).mono fun _ ⟨he, h⟩ => he.symm ▸ h.trans h₁.endpoint_energy_le⟩
  · rw [h₂.endpoint, h₁.endpoint, add_assoc]
    congr 1
    have hIl : IntervalIntegrable (r ∘ w) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr (h₁.trace.1.congr
        (hl.symm.fun_comp r))
    have hIr : IntervalIntegrable (r ∘ w) volume b c :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hbc.le).mpr (h₂.trace.1.congr
        (hr.symm.fun_comp r))
    change _ = ∫ s in a..c, (r ∘ w) s
    rw [← intervalIntegral.integral_add_adjacent_intervals hIl hIr, ← hR,
      piecewise_primitive_integral_left hab.le le_rfl, piecewise_primitive_integral_right hbc.le]
    rfl

omit [CompleteSpace E] in
/-- Evolution segments depend only on the trajectory up to equality almost everywhere. -/
theorem EvolutionSegment.congr_ae (hab : a ≤ b)
    (h : EvolutionSegment A j r f energy a b u₀ u₁ u)
    (hev : u =ᵐ[volume.restrict (Ioo a b)] v) :
    EvolutionSegment A j r f energy a b u₀ u₁ v := by
  have hq := hev.fun_comp (j ∘ A)
  have hr := hev.fun_comp r
  have hInt : (∫ t in a..b, r (u t)) = ∫ t in a..b, r (v t) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hab]
    apply (ae_restrict_iff' measurableSet_Ioc).mp
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  refine ⟨h.mem.ae_eq hev, h.source.ae_eq (hev.fun_comp f), h.trace.congr_ae hq hr,
    ?_, h.endpoint.trans (congrArg (j u₀ + ·) hInt), h.endpoint_energy_le⟩
  filter_upwards [h.energy_le, hev] with t ht he
  rwa [← he]

/-- The trace evolution gives the locality and gluing required by uniform continuation. -/
theorem isSegmentFamily_evolution (A : W → H) (j : H → E) (r : W → E) (f : W → F)
    (energy : H → ℝ) :
    IsSegmentFamily (fun a b x u y => a ≤ b ∧ EvolutionSegment A j r f energy a b x y u) where
  congr := by
    intro a b x y u v h huv
    exact ⟨h.1, h.2.congr_ae h.1
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => huv (Ioo_subset_Icc_self ht))⟩
  glue := by
    intro a b c x y z u v hab hbc h₁ h₂
    have hac := hab.le.trans hbc.le
    refine ⟨hac, (h₁.2.join hab hbc h₂.2).congr_ae hac ?_⟩
    filter_upwards [(volume : Measure ℝ).ae_ne b |>.filter_mono
      (ae_mono Measure.restrict_le_self)] with t ht
    simp only [piecewise, mem_Iio, mem_Iic, le_iff_lt_or_eq, ht, or_false]

/-- An autonomous segment can start at any time. -/
theorem EvolutionSegment.translate
    (h : EvolutionSegment A j r f energy a b u₀ u₁ u) (d : ℝ) :
    EvolutionSegment A j r f energy (a + d) (b + d) u₀ u₁ (fun t => u (t - d)) := by
  let hpres := measurePreserving_sub_restrict_Ioo a b d
  refine ⟨h.mem.comp_measurePreserving hpres, h.source.comp_measurePreserving hpres,
    h.trace.translate d, hpres.quasiMeasurePreserving.ae h.energy_le, ?_, h.endpoint_energy_le⟩
  rw [intervalIntegral.integral_comp_sub_right (fun s => r (u s)), add_sub_cancel_right,
    add_sub_cancel_right]
  exact h.endpoint

/-- Choose an interior restart time where the trace and energy estimate both hold. -/
theorem exists_evolutionSegment_of_local {T : ℝ} (hT : 0 < T) {u : ℝ → W}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hf : MemLp (f ∘ u) 2 (volume.restrict (Ioo 0 T)))
    (hTrace : IsTracePrimitive 0 T (j u₀) (j ∘ A ∘ u) (r ∘ u))
    (hEnergy : ∀ᵐ t ∂volume.restrict (Ioo 0 T), energy (A (u t)) ≤ energy u₀) :
    ∃ t ∈ Ioo (T / 2) T, EvolutionSegment A j r f energy 0 t u₀ (A (u t)) u := by
  let ν := (volume : Measure ℝ).restrict (Ioo (T / 2) T)
  have hI : Ioo (T / 2) T ⊆ Ioo 0 T := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  haveI : NeBot (ae ν) := by
    apply ae_neBot.mpr
    intro h
    have he := congrArg (fun m : Measure ℝ => m univ) h
    have hle : T ≤ T / 2 := by simpa [ν, Real.volume_Ioo] using he
    linarith
  have he : ∀ᵐ t ∂ν, t ∈ Ioo (T / 2) T ∧
      j (A (u t)) = j u₀ + (∫ s in 0..t, r (u s)) ∧ energy (A (u t)) ≤ energy u₀ :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).and
      (ae_restrict_of_ae_restrict_of_subset hI (hTrace.2.and hEnergy))
  obtain ⟨t, ht, hj, hE⟩ := he.exists
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  let hm := Measure.restrict_mono (μ := (volume : Measure ℝ)) hsub le_rfl
  exact ⟨t, ht, hu.mono_measure hm, hf.mono_measure hm, hTrace.restrict_right ht.2.le,
    ae_restrict_of_ae_restrict_of_subset hsub hEnergy, hj, hE⟩

end

end KineticTheory.Boltzmann.AMUXY.JFA
