import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Continuous

/-!
# Extension by reflection across the endpoints of a time interval

Let `a < b`. The **reflection** `TimeDependent.reflect a b` folds `[2a - b, 2b - a]` onto `[a, b]`:
`t ↦ 2a - t` for `t < a`, `t ↦ t` on `[a, b]`, `t ↦ 2b - t` for `t > b`. For a function `f` on
`(a, b)`, `f ∘ reflect a b` is its **even** extension to `(2a - b, 2b - a)`, and
`reflectSign a b • (g ∘ reflect a b)` (sign `+1` on `[a, b]`, `-1` outside) is the **odd**
extension of `g`. If `g` is the weak derivative of `f`, the odd extension of `g` is the weak
derivative of the even extension of `f` (`HasWeakLineDeriv.comp_reflect`). The extended interval
contains `[a, b]` in its interior, so interior tools (mollification) give results up to the
endpoints of `[a, b]`.

## Main definitions

* `PDEResLib.TimeDependent.reflect a b`: the folding map onto `[a, b]`.
* `PDEResLib.TimeDependent.reflectSign a b`: `1` on `[a, b]`, `-1` outside.

## Main results

* `TimeDependent.ae_reflect`: a property holding a.e. on `(a, b)` holds at `reflect a b t` for
  a.e. `t ∈ (2a - b, 2b - a)`.
* `TimeDependent.memLp_comp_reflect`, `TimeDependent.memLp_reflectSign_smul_comp_reflect`: the even
  and odd extensions of an `Lᵖ(a, b)` function are in `Lᵖ(2a - b, 2b - a)`
  (`TimeDependent.map_reflect_le`: `reflect a b` pushes Lebesgue measure forward to at most three
  times Lebesgue measure).
* `TimeDependent.reflect_sub_reflect_eq_integral`: if `U t - U s = ∫_s^t w` on `[a, b]`, then
  `U (reflect t) - U (reflect s) = ∫_s^t w̄` on `[2a - b, 2b - a]`, `w̄` the odd extension of `w`.
* `HasWeakLineDeriv.comp_reflect`: the even extension of a function with weak derivative
  `w ∈ L¹(a, b)` has the odd extension of `w` as weak derivative on `(2a - b, 2b - a)`.
* `GelfandTriple.MemW.comp_reflect`: the same for `u ∈ Lᵖ(V)`, `u' ∈ L^q(V')`.
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal

noncomputable section

namespace PDEResLib

namespace TimeDependent

/-- The **reflection** onto `[a, b]`: `t ↦ 2a - t` for `t < a`, `t` on `[a, b]`, `2b - t` for
`t > b`. It maps `[2a - b, 2b - a]` onto `[a, b]` (`reflect_mem_Icc`). -/
def reflect (a b t : ℝ) : ℝ :=
  if t < a then 2 * a - t else if t ≤ b then t else 2 * b - t

/-- The sign of the reflection: `1` on `[a, b]`, `-1` outside. The odd extension of `g` is
`t ↦ reflectSign a b t • g (reflect a b t)`. -/
def reflectSign (a b t : ℝ) : ℝ :=
  if t < a then -1 else if t ≤ b then 1 else -1

variable {a b t : ℝ}

/-- If `t < a`, then `reflect a b t` equals `2 * a - t`. -/
theorem reflect_of_lt (h : t < a) : reflect a b t = 2 * a - t := by
  simp [reflect, h]

/-- If `t ∈ Icc a b`, then `reflect a b t` equals `t`. -/
theorem reflect_of_mem_Icc (h : t ∈ Icc a b) : reflect a b t = t := by
  simp [reflect, not_lt.2 h.1, h.2]

/-- If `a ≤ b` and `b < t`, then `reflect a b t` equals `2 * b - t`. -/
theorem reflect_of_gt (hab : a ≤ b) (h : b < t) : reflect a b t = 2 * b - t := by
  simp [reflect, not_lt.2 (hab.trans h.le), not_le.2 h]

/-- If `t < a`, then `reflectSign a b t` equals `-1`. -/
theorem reflectSign_of_lt (h : t < a) : reflectSign a b t = -1 := by
  simp [reflectSign, h]

/-- If `t ∈ Icc a b`, then `reflectSign a b t` equals one. -/
theorem reflectSign_of_mem_Icc (h : t ∈ Icc a b) : reflectSign a b t = 1 := by
  simp [reflectSign, not_lt.2 h.1, h.2]

/-- If `a ≤ b` and `b < t`, then `reflectSign a b t` equals `-1`. -/
theorem reflectSign_of_gt (hab : a ≤ b) (h : b < t) : reflectSign a b t = -1 := by
  simp [reflectSign, not_lt.2 (hab.trans h.le), not_le.2 h]

/-- The norm of `reflectSign a b t` equals one. -/
theorem norm_reflectSign (a b t : ℝ) : ‖reflectSign a b t‖ = 1 := by
  unfold reflectSign; split_ifs <;> simp

/-- `reflect a b` maps `[2a - b, 2b - a]` into `[a, b]`. -/
theorem reflect_mem_Icc (ht : t ∈ Icc (2 * a - b) (2 * b - a)) :
    reflect a b t ∈ Icc a b := by
  unfold reflect
  split_ifs with h1 h2
  · constructor <;> linarith [ht.1]
  · exact ⟨not_lt.1 h1, h2⟩
  · constructor <;> linarith [ht.2]

/-- `reflect a b` is measurable. -/
theorem measurable_reflect (a b : ℝ) : Measurable (reflect a b) :=
  Measurable.ite measurableSet_Iio (measurable_const.sub measurable_id)
    (Measurable.ite measurableSet_Iic measurable_id (measurable_const.sub measurable_id))

/-- `reflectSign a b` is measurable. -/
theorem measurable_reflectSign (a b : ℝ) : Measurable (reflectSign a b) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

/-- If `a < b`, then `Icc a b` is contained in `Ioo (2 * a - b) (2 * b - a)`. -/
theorem Icc_subset_Ioo_reflect (hab : a < b) : Icc a b ⊆ Ioo (2 * a - b) (2 * b - a) :=
  Icc_subset_Ioo (by linarith) (by linarith)

/-- **A.e. statements transfer through the reflection**: if `P` holds a.e. on `(a, b)`, then
`P (reflect a b t)` holds for a.e. `t ∈ (2a - b, 2b - a)`. -/
theorem ae_reflect {P : ℝ → Prop} (h : ∀ᵐ s ∂volume.restrict (Ioo a b), P s) :
    ∀ᵐ t ∂volume.restrict (Ioo (2 * a - b) (2 * b - a)), P (reflect a b t) := by
  have h' : ∀ᵐ s, s ∈ Ioo a b → P s := (ae_restrict_iff' measurableSet_Ioo).1 h
  have ha : ∀ᵐ t, 2 * a - t ∈ Ioo a b → P (2 * a - t) :=
    (volume.measurePreserving_sub_left (2 * a)).quasiMeasurePreserving.ae h'
  have hb : ∀ᵐ t, 2 * b - t ∈ Ioo a b → P (2 * b - t) :=
    (volume.measurePreserving_sub_left (2 * b)).quasiMeasurePreserving.ae h'
  have h0 : ∀ᵐ t : ℝ, t ≠ a := by rw [ae_iff]; simp
  have h1 : ∀ᵐ t : ℝ, t ≠ b := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [h', ha, hb, h0, h1] with t ht hta htb hta' htb' hI
  unfold reflect
  split_ifs with c1 c2
  · exact hta ⟨by linarith, by linarith [hI.1]⟩
  · exact ht ⟨lt_of_le_of_ne (not_lt.1 c1) (Ne.symm hta'), lt_of_le_of_ne c2 htb'⟩
  · exact htb ⟨by linarith [hI.2], by linarith⟩

/-- The push-forward of Lebesgue measure on `(2a - b, 2b - a)` under `reflect a b` is at most three
times Lebesgue measure on `(a, b)`. -/
theorem map_reflect_le (a b : ℝ) :
    Measure.map (reflect a b) (volume.restrict (Ioo (2 * a - b) (2 * b - a))) ≤
      (3 : ℝ≥0∞) • volume.restrict (Ioo a b) := by
  rw [restrict_Ioo_eq_restrict_Icc (a := a) (b := b), Measure.le_iff]
  intro s hs
  set A := s ∩ Icc a b
  have hA : MeasurableSet A := hs.inter measurableSet_Icc
  have hsub : reflect a b ⁻¹' s ∩ Ioo (2 * a - b) (2 * b - a) ⊆
      A ∪ (fun t => 2 * a - t) ⁻¹' A ∪ (fun t => 2 * b - t) ⁻¹' A := by
    intro t ⟨hts, htI⟩
    have hmem := reflect_mem_Icc (a := a) (b := b) (Ioo_subset_Icc_self htI)
    simp only [mem_preimage] at hts
    unfold reflect at hts hmem
    split_ifs at hts hmem with c1 c2
    · exact Or.inl (Or.inr ⟨hts, hmem⟩)
    · exact Or.inl (Or.inl ⟨hts, hmem⟩)
    · exact Or.inr ⟨hts, hmem⟩
  have hpre : ∀ c : ℝ, volume ((fun t => c - t) ⁻¹' A) = volume A := fun c =>
    (volume.measurePreserving_sub_left c).measure_preimage hA.nullMeasurableSet
  rw [Measure.map_apply (measurable_reflect a b) hs,
    Measure.restrict_apply (measurable_reflect a b hs), Measure.smul_apply,
    Measure.restrict_apply hs, smul_eq_mul]
  calc volume (reflect a b ⁻¹' s ∩ Ioo (2 * a - b) (2 * b - a))
      ≤ volume (A ∪ (fun t => 2 * a - t) ⁻¹' A ∪ (fun t => 2 * b - t) ⁻¹' A) :=
        measure_mono hsub
    _ ≤ volume A + volume ((fun t => 2 * a - t) ⁻¹' A) +
          volume ((fun t => 2 * b - t) ⁻¹' A) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ = 3 * volume A := by rw [hpre, hpre]; ring

variable {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞}

/-- The **even extension** `f ∘ reflect a b` of `f ∈ Lᵖ(a, b)` is in `Lᵖ(2a - b, 2b - a)`. -/
theorem memLp_comp_reflect {f : ℝ → X}
    (hf : MemLp f p (volume.restrict (Ioo a b))) :
    MemLp (fun t => f (reflect a b t)) p (volume.restrict (Ioo (2 * a - b) (2 * b - a))) :=
  (hf.of_measure_le_smul (c := 3) (by simp) (map_reflect_le a b)).comp_of_map
    (measurable_reflect a b).aemeasurable

/-- The **odd extension** `reflectSign a b • (f ∘ reflect a b)` of `f ∈ Lᵖ(a, b)` is in
`Lᵖ(2a - b, 2b - a)`. -/
theorem memLp_reflectSign_smul_comp_reflect [NormedSpace ℝ X] {f : ℝ → X}
    (hf : MemLp f p (volume.restrict (Ioo a b))) :
    MemLp (fun t => reflectSign a b t • f (reflect a b t)) p
      (volume.restrict (Ioo (2 * a - b) (2 * b - a))) :=
  (memLp_comp_reflect hf).of_le
    ((measurable_reflectSign a b).aestronglyMeasurable.smul (memLp_comp_reflect hf).aestronglyMeasurable)
    (Eventually.of_forall fun t => by rw [norm_smul, norm_reflectSign, one_mul])

/-- **Fundamental theorem of calculus for the reflection**: if `U t - U s = ∫_s^t w` for
`s, t ∈ [a, b]`, with `w ∈ L¹(a, b)`, then `U (reflect t) - U (reflect s) = ∫_s^t w̄` for
`s, t ∈ [2a - b, 2b - a]`, where `w̄ = reflectSign a b • (w ∘ reflect a b)` is the odd extension
of `w`. -/
theorem reflect_sub_reflect_eq_integral [NormedSpace ℝ X] (hab : a < b) {U w : ℝ → X}
    (hw : IntegrableOn w (Ioo a b))
    (hU : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, U t - U s = ∫ τ in s..t, w τ) :
    ∀ s ∈ Icc (2 * a - b) (2 * b - a), ∀ t ∈ Icc (2 * a - b) (2 * b - a),
      U (reflect a b t) - U (reflect a b s) =
        ∫ τ in s..t, reflectSign a b τ • w (reflect a b τ) := by
  set W : ℝ → X := fun τ => reflectSign a b τ • w (reflect a b τ) with hW
  have hWI : IntegrableOn W (Icc (2 * a - b) (2 * b - a)) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc, ← memLp_one_iff_integrable]
    exact memLp_reflectSign_smul_comp_reflect (memLp_one_iff_integrable.2 hw)
  have hii : ∀ x ∈ Icc (2 * a - b) (2 * b - a), ∀ y ∈ Icc (2 * a - b) (2 * b - a),
      IntervalIntegrable W volume x y := fun x hx y hy =>
    (hWI.mono_set (uIcc_subset_Icc hx hy)).intervalIntegrable
  have haI : a ∈ Icc (2 * a - b) (2 * b - a) := ⟨by linarith, by linarith⟩
  have hbI : b ∈ Icc (2 * a - b) (2 * b - a) := ⟨by linarith, by linarith⟩
  have haab : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbab : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have h0 : ∀ᵐ τ : ℝ, τ ≠ a := by rw [ae_iff]; simp
  have h1 : ∀ᵐ τ : ℝ, τ ≠ b := by rw [ae_iff]; simp
  -- the three pieces
  have hmid : ∀ x ∈ Icc a b, ∫ τ in a..x, W τ = ∫ τ in a..x, w τ := fun x hx =>
    intervalIntegral.integral_congr fun τ hτ => by
      rw [uIcc_of_le hx.1] at hτ
      have hτ' : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans hx.2⟩
      simp [hW, reflectSign_of_mem_Icc hτ', reflect_of_mem_Icc hτ']
  have hleft : ∀ x ∈ Icc (2 * a - b) a, ∫ τ in x..a, W τ = -∫ τ in a..2 * a - x, w τ := by
    intro x hx
    have : ∫ τ in x..a, W τ = ∫ τ in x..a, -w (2 * a - τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h0] with τ hτa hτ
      rw [uIoc_of_le hx.2] at hτ
      have hlt : τ < a := lt_of_le_of_ne hτ.2 hτa
      simp [hW, reflectSign_of_lt hlt, reflect_of_lt hlt]
    rw [this, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
      show 2 * a - a = a by ring]
  have hright : ∀ x ∈ Icc b (2 * b - a), ∫ τ in b..x, W τ = -∫ τ in 2 * b - x..b, w τ := by
    intro x hx
    have : ∫ τ in b..x, W τ = ∫ τ in b..x, -w (2 * b - τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h1] with τ hτb hτ
      rw [uIoc_of_le hx.1] at hτ
      have hgt : b < τ := hτ.1
      simp [hW, reflectSign_of_gt hab.le hgt, reflect_of_gt hab.le hgt]
    rw [this, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
      show 2 * b - b = b by ring]
  -- the primitive from `a`
  have key : ∀ t ∈ Icc (2 * a - b) (2 * b - a), U (reflect a b t) - U a = ∫ τ in a..t, W τ := by
    intro t ht
    rcases lt_or_ge t a with hta | hta
    · have h2 : 2 * a - t ∈ Icc a b := ⟨by linarith, by linarith [ht.1]⟩
      rw [reflect_of_lt hta, intervalIntegral.integral_symm, hleft t ⟨ht.1, hta.le⟩, neg_neg,
        hU a haab _ h2]
    rcases le_or_gt t b with htb | htb
    · rw [reflect_of_mem_Icc ⟨hta, htb⟩, hmid t ⟨hta, htb⟩, hU a haab t ⟨hta, htb⟩]
    · have h2 : 2 * b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith⟩
      rw [reflect_of_gt hab.le htb, ← intervalIntegral.integral_add_adjacent_intervals
        (hii a haI b hbI) (hii b hbI t ht), hmid b hbab, hright t ⟨htb.le, ht.2⟩,
        ← hU a haab b hbab, ← hU (2 * b - t) h2 b hbab]
      abel
  intro s hs t ht
  rw [← intervalIntegral.integral_interval_sub_left (hii a haI t ht) (hii a haI s hs), ← key t ht,
    ← key s hs]
  abel

end TimeDependent

open TimeDependent

variable {a b : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Extension by reflection of a weakly differentiable function**: if `w ∈ L¹(a, b)` is the weak
derivative of `f` on `(a, b)`, then the even extension `f ∘ reflect a b` has the odd extension
`reflectSign a b • (w ∘ reflect a b)` as weak derivative on `(2a - b, 2b - a)`. -/
theorem HasWeakLineDeriv.comp_reflect (hab : a < b) {f w : ℝ → X}
    (h : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ f 1 w) (hw : IntegrableOn w (Ioo a b)) :
    HasWeakLineDeriv volume ⟨Ioo (2 * a - b) (2 * b - a), isOpen_Ioo⟩
      (fun t => f (reflect a b t)) 1 (fun t => reflectSign a b t • w (reflect a b t)) := by
  set W : ℝ → X := fun τ => reflectSign a b τ • w (reflect a b τ) with hW
  obtain ⟨U, -, hUf, hFTC⟩ := h.exists_continuousOn_Icc hab hw
  have hWI : IntegrableOn W (Ioo (2 * a - b) (2 * b - a)) := by
    rw [IntegrableOn, ← memLp_one_iff_integrable]
    exact memLp_reflectSign_smul_comp_reflect (memLp_one_iff_integrable.2 hw)
  have haI : a ∈ Ioo (2 * a - b) (2 * b - a) := ⟨by linarith, by linarith⟩
  have hP := hasWeakLineDeriv_intervalIntegral (Ω := ⟨Ioo (2 * a - b) (2 * b - a), isOpen_Ioo⟩)
    isPreconnected_Ioo haI hWI.locallyIntegrableOn
  have hC : HasWeakLineDeriv volume ⟨Ioo (2 * a - b) (2 * b - a), isOpen_Ioo⟩
      (fun _ => U a) 1 0 :=
    (hasWeakLineDeriv_of_contDiffOn contDiffOn_const 1).congr_ae EventuallyEq.rfl
      (Eventually.of_forall fun t => by simp)
  refine (hC.add hP).congr_ae ?_ (Eventually.of_forall fun t => by simp)
  have hR := reflect_sub_reflect_eq_integral hab hw hFTC
  filter_upwards [ae_reflect hUf, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have haI' : a ∈ Icc (2 * a - b) (2 * b - a) := Ioo_subset_Icc_self haI
  have e := hR a haI' t (Ioo_subset_Icc_self htI)
  rw [reflect_of_mem_Icc ⟨le_rfl, hab.le⟩] at e
  simp only [Pi.add_apply]
  rw [← ht, ← e]
  abel

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : GelfandTriple V H}
  {p q : ℝ≥0∞} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}

/-- **Extension by reflection** of `u ∈ Lᵖ(a, b; V)` with `u' = w ∈ L^q(a, b; V')`, `1 ≤ q`: the
even extension of `u` and the odd extension of `w` satisfy `MemW` on `(2a - b, 2b - a)`. -/
theorem MemW.comp_reflect (hab : a < b) (hq : 1 ≤ q) (h : G.MemW a b p q u w) :
    G.MemW (2 * a - b) (2 * b - a) p q (fun t => u (reflect a b t))
      (fun t => reflectSign a b t • w (reflect a b t)) :=
  ⟨memLp_comp_reflect h.memLp, memLp_reflectSign_smul_comp_reflect h.memLp_deriv,
    h.hasWeakLineDeriv.comp_reflect hab (h.memLp_deriv.integrable hq)⟩

end GelfandTriple

end PDEResLib
