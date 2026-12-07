import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Classical

/-!
# Quasilinear systems: solutions at every time

`IsSolutionOn a hs T w`: `w : ℝ → Hˢ_ℝ` is bounded and measurable on `[0, T]` and
`w(t) = w(0) − ∫₀ᵗ Σₖ Aₖ(w)∂ₖw` in `H^{s−1}` for **every** `t ∈ [0, T]` (not only a.e.). This is the
class used for restarting, reversing and gluing solutions, and for the maximal solution
(`Maximal.lean`). It is equivalent to being a classical solution bounded in `Hˢ`
(`isSolutionOn_of_classical`, `IsSolutionOn.isClassicalSolution`), and by `Continuity.lean` it is
`C([0, T]; Hˢ) ∩ C¹([0, T]; H^{s−1})`.

## Main definitions

* `IsSolutionOn a hs T w`; `AffineCoeff.neg a` (coefficients `−Aₖ`, for time reversal).

## Main statements

* `IsSolutionOn.mono`, `.congr`, `.continuousOn_incl`, `.isQuasiSolution`, `.isClassicalSolution`,
  `isSolutionOn_of_classical`, `isSolutionOn_unique`;
* `exists_isSolutionOn` — local existence for `T ≤ c/(1 + ‖u₀‖)`;
* `IsSolutionOn.shift` (restart at `t₀`), `IsSolutionOn.reverse` (`t ↦ w(t₀ − t)` solves the
  system with `−Aₖ`), `IsSolutionOn.glue`.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

/-- `w` solves `∂ₜw + Σₖ Aₖ(w)∂ₖw = 0` on `[0, T]`: bounded and measurable, with
`w(t) = w(0) − ∫₀ᵗ Σₖ Aₖ(w)∂ₖw` in `H^{s−1}` for every `t ∈ [0, T]`. -/
def IsSolutionOn (hs : (n : ℝ) / 2 + 1 < s) (T : ℝ) (w : ℝ → 𝐇ᵣ[n, m] s) : Prop :=
  (∃ R, ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R) ∧ AEStronglyMeasurable w (volume.restrict (Ioc 0 T)) ∧
  ∀ t ∈ Icc 0 T, inclusion _ (s' := s - 1) (by linarith) (w t : 𝐇[n, m] s) =
    inclusion _ (s' := s - 1) (by linarith) (w 0 : 𝐇[n, m] s) -
      ∫ τ in (0 : ℝ)..t, drift a hs (w τ) (w τ)

variable {a}

/-! ### Auxiliary lemmas -/

variable (a) in
/-- Assume `(n : ℝ) / 2 + 1 < s`, `w` is almost everywhere strongly measurable with respect to
`volume.restrict (Ioc 0 T)`, and `∀ t ∈ Icc 0 T, ‖w t‖ ≤ R`. Then `fun τ => drift a hs (w τ) (w
τ)` is integrable on `Ioc 0 T`. -/
theorem integrableOn_drift_self (hs : (n : ℝ) / 2 + 1 < s) {T R : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (hw : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)))
    (hR : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R) :
    IntegrableOn (fun τ => drift a hs (w τ) (w τ)) (Ioc 0 T) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  obtain ⟨C₀, C₁, hC₀, hC₁, hD⟩ := exists_norm_drift_le a hs (m := m)
  refine Integrable.of_bound ((continuous_drift_self a hs).comp_aestronglyMeasurable hw)
    ((C₀ + C₁) * max R 0 * (1 + max R 0)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun t ht => norm_drift_self_le a hs hC₀ hC₁ hD
    ((hR t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))

variable (a) in
/-- Assume `(n : ℝ) / 2 + 1 < s`, `w` is almost everywhere strongly measurable with respect to
`volume.restrict (Ioc 0 T)`, `∀ t ∈ Icc 0 T, ‖w t‖ ≤ R`, and `t ∈ Icc 0 T`. Then the map `fun τ =>
drift a hs (w τ) (w τ)` is integrable between `0` and `t` with respect to `volume`. -/
theorem intervalIntegrable_drift_self (hs : (n : ℝ) / 2 + 1 < s) {T R t : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (hw : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)))
    (hR : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ => drift a hs (w τ) (w τ)) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
    ((integrableOn_drift_self a hs hw hR).mono_set (Ioc_subset_Ioc_right ht.2))

/-- Assume `(n : ℝ) / 2 + 1 < s`, `∀ τ ∈ Icc 0 T, w' τ = w τ`, and `t ∈ Icc 0 T`. Then `∫ τ in (0
: ℝ)..t, drift a hs (w' τ) (w' τ)` is the integral `∫ τ in (0 : ℝ)..t, drift a hs (w τ) (w τ)`. -/
theorem integral_drift_congr (hs : (n : ℝ) / 2 + 1 < s) {T t : ℝ} {w w' : ℝ → 𝐇ᵣ[n, m] s}
    (hw : ∀ τ ∈ Icc 0 T, w' τ = w τ) (ht : t ∈ Icc 0 T) :
    ∫ τ in (0 : ℝ)..t, drift a hs (w' τ) (w' τ) = ∫ τ in (0 : ℝ)..t, drift a hs (w τ) (w τ) := by
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le ht.1] at hτ
  simp only [hw τ ⟨hτ.1, hτ.2.trans ht.2⟩]

/-- If `w` is almost everywhere strongly measurable with respect to `volume.restrict (Ioc (c + p)
(c + q))`, then `fun t => w (c + t)` is almost everywhere strongly measurable with respect to
`volume.restrict (Ioc p q)`. -/
theorem aestronglyMeasurable_comp_const_add {E : Type*} [TopologicalSpace E] {w : ℝ → E}
    {c p q : ℝ} (h : AEStronglyMeasurable w (volume.restrict (Ioc (c + p) (c + q)))) :
    AEStronglyMeasurable (fun t => w (c + t)) (volume.restrict (Ioc p q)) := by
  have hp := (measurePreserving_add_left volume c).restrict_preimage
    (measurableSet_Ioc (a := c + p) (b := c + q))
  rw [preimage_const_add_Ioc, add_sub_cancel_left, add_sub_cancel_left] at hp
  exact h.comp_measurePreserving hp

/-- If `w` is almost everywhere strongly measurable with respect to `volume.restrict (Ioc (c - q)
(c - p))`, then `fun t => w (c - t)` is almost everywhere strongly measurable with respect to
`volume.restrict (Ioc p q)`. -/
theorem aestronglyMeasurable_comp_const_sub {E : Type*} [TopologicalSpace E] {w : ℝ → E}
    {c p q : ℝ} (h : AEStronglyMeasurable w (volume.restrict (Ioc (c - q) (c - p)))) :
    AEStronglyMeasurable (fun t => w (c - t)) (volume.restrict (Ioc p q)) := by
  have hp := (Measure.measurePreserving_sub_left volume c).restrict_preimage
    (measurableSet_Ico (a := c - q) (b := c - p))
  rw [preimage_const_sub_Ico, sub_sub_cancel, sub_sub_cancel,
    Measure.restrict_congr_set Ico_ae_eq_Ioc] at hp
  exact h.comp_measurePreserving hp

/-- `IsClassicalSolution` only depends on the values on `[0, T]`. -/
theorem isClassicalSolution_congr {T : ℝ} {U U' : ℝ → Sp n → Fin m → ℝ}
    (h : IsClassicalSolution a T U) (hU : ∀ t ∈ Icc 0 T, U' t = U t) :
    IsClassicalSolution a T U' := by
  refine ⟨fun x => (h.1 x).congr fun t ht => by simp only [hU t ht], fun t ht x => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 t ht x
  rw [hU t (Ioo_subset_Icc_self ht)]
  refine ⟨h1, h2.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
  simp only [hU τ (Ioo_subset_Icc_self hτ)]

/-! ### Basic properties -/

/-- Restriction to a shorter interval preserves the solution property. -/
theorem IsSolutionOn.mono {hs : (n : ℝ) / 2 + 1 < s} {T T' : ℝ} (hT' : T' ≤ T)
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) : IsSolutionOn a hs T' w := by
  obtain ⟨⟨R, hR⟩, hm, hid⟩ := h
  exact ⟨⟨R, fun t ht => hR t ⟨ht.1, ht.2.trans hT'⟩⟩,
    hm.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hT') le_rfl),
    fun t ht => hid t ⟨ht.1, ht.2.trans hT'⟩⟩

/-- The solution property is invariant under the stated equality of paths on the time interval. -/
theorem IsSolutionOn.congr {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ} {w w' : ℝ → 𝐇ᵣ[n, m] s}
    (h : IsSolutionOn a hs T w) (hw : ∀ t ∈ Icc 0 T, w' t = w t) : IsSolutionOn a hs T w' := by
  obtain ⟨⟨R, hR⟩, hm, hid⟩ := h
  refine ⟨⟨R, fun t ht => (hw t ht).symm ▸ hR t ht⟩, hm.congr ?_, fun t ht => ?_⟩
  · rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun t ht => (hw t (Ioc_subset_Icc_self ht)).symm
  · rw [hw t ht, hw 0 ⟨le_rfl, ht.1.trans ht.2⟩, integral_drift_congr hs hw ht]
    exact hid t ht

/-- A solution path is continuous on the closed time interval after inclusion into the space of
one lower Sobolev order. -/
theorem IsSolutionOn.continuousOn_incl {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) :
    ContinuousOn (fun t => inclusion _ (s' := s - 1) (by linarith) (w t : 𝐇[n, m] s))
      (Icc 0 T) := by
  obtain ⟨⟨R, hR⟩, hm, hid⟩ := h
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty_of_lt hT]
    exact continuousOn_empty _
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
    (f := fun τ => drift a hs (w τ) (w τ)) (by
      rw [uIcc_of_le hT]
      exact (integrableOn_Icc_iff_integrableOn_Ioc enorm_ne_top).2
        (integrableOn_drift_self a hs hm hR))
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.sub hc).congr fun t ht => hid t ht

/-- A solution on the time interval is a quasilinear solution with its initial trace as initial
data. -/
theorem IsSolutionOn.isQuasiSolution {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) : IsQuasiSolution a hs (w 0) T w := by
  obtain ⟨⟨R, hR⟩, hm, hid⟩ := h
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hRae : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖w t‖ ≤ R :=
    (ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun t ht => hR t (Ioc_subset_Icc_self ht))
  have hF : linRhs a hs w 0 w = fun τ => drift a hs (w τ) (w τ) :=
    funext (linRhs_zero a hs w w)
  refine ⟨⟨MemLp.of_bound hm R hRae, ?_, ?_⟩, R, hRae⟩
  · rw [hF]
    exact integrableOn_drift_self a hs hm hR
  · rw [hF, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun t ht => hid t (Ioc_subset_Icc_self ht)

/-- The pointwise representative of the Sobolev solution is a classical solution on the time
interval. -/
theorem IsSolutionOn.isClassicalSolution {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) :
    IsClassicalSolution a T
      (fun t => pointwise n m (half_lt_of_half_add_one_lt hs) (w t : 𝐇[n, m] s)) := by
  have hr1 : (n : ℝ) / 2 < s - 1 := by linarith
  have hs0 := half_lt_of_half_add_one_lt hs
  have hs1 : s - 1 ≤ s := by linarith
  have hφc : ∀ x i, ContinuousOn (fun t => pointwise n m hs0 (w t : 𝐇[n, m] s) x i)
      (Icc 0 T) := fun x i =>
    ((pointwiseCLM hr1 x i).continuous.comp_continuousOn h.continuousOn_incl).congr
      fun t _ => by simp only [Function.comp_apply, pointwiseCLM_apply, pointwise_incl hr1 hs0 hs1]
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨fun x => continuousOn_pi.2 fun i => hφc x i,
      fun t ht => absurd (ht.1.trans ht.2) (not_lt.2 hT)⟩
  have hq := h.isQuasiSolution
  obtain ⟨⟨R, hR⟩, -, -⟩ := h
  obtain ⟨K, -, hcl⟩ := exists_classical_of_isQuasiSolution a hs (m := m)
  obtain ⟨w', hw'w, -, -, -, hw'cl, -⟩ := hcl hT hq (R := R)
    ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun t ht => hR t (Ioc_subset_Icc_self ht)))
  have heq : ∀ t ∈ Icc 0 T, w' t = w t := by
    intro t ht
    refine Subtype.ext (pointwise_injective hs0 (mem_realSubmodule.1 (w' t).2)
      (mem_realSubmodule.1 (w t).2) ?_)
    funext x i
    have hcont : ContinuousOn (fun τ => (pointwise n m hs0 (w' τ : 𝐇[n, m] s) x i,
        pointwise n m hs0 (w τ : 𝐇[n, m] s) x i)) (Icc 0 T) :=
      ((continuous_apply i).comp_continuousOn (hw'cl.1 x)).prodMk (hφc x i)
    refine mem_diagonal_iff.1 (forall_mem_of_ae hT hcont isClosed_diagonal ?_ t ht)
    filter_upwards [hw'w] with τ hτ
    rw [mem_diagonal_iff, hτ]
  exact isClassicalSolution_congr hw'cl fun t ht => by simp only [heq t ht]

/-- A classical solution satisfying the stated Sobolev hypotheses gives a solution path on the
interval. -/
theorem isSolutionOn_of_classical (hs : (n : ℝ) / 2 + 1 < s) {T : ℝ}
    {w : ℝ → 𝐇ᵣ[n, m] s} (hw : AEStronglyMeasurable w (volume.restrict (Ioc 0 T)))
    (hR : ∃ R, ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R)
    (hcl : IsClassicalSolution a T
      (fun t => pointwise n m (half_lt_of_half_add_one_lt hs) (w t : 𝐇[n, m] s))) :
    IsSolutionOn a hs T w := by
  have hr1 : (n : ℝ) / 2 < s - 1 := by linarith
  have hs0 := half_lt_of_half_add_one_lt hs
  obtain ⟨R, hRb⟩ := hR
  refine ⟨⟨R, hRb⟩, hw, fun t ht => ?_⟩
  have hFt := intervalIntegrable_drift_self a hs hw hRb ht
  have hr : inclusion _ (s' := s - 1) (by linarith) (w 0 : 𝐇[n, m] s)
      - ∫ τ in (0 : ℝ)..t, drift a hs (w τ) (w τ) ∈ realSubmodule (Sp n) (s - 1) (Fin m) :=
    sub_mem ((mem_realSubmodule.1 (w 0).2).inclusion _)
      (intervalIntegral_mem_realSubmodule fun τ => isReal_drift a hs _ _)
  refine pointwise_injective hr1 ((mem_realSubmodule.1 (w t).2).inclusion _)
    (mem_realSubmodule.1 hr) ?_
  funext x i
  have hcomm := (pointwiseCLM hr1 x i).intervalIntegral_comp_comm hFt
  show pointwiseCLM hr1 x i _ = pointwiseCLM hr1 x i _
  rw [map_sub, ← hcomm]
  simp only [pointwiseCLM_apply]
  rw [pointwise_incl _ hs0, pointwise_incl _ hs0]
  have hcont : ContinuousOn (fun τ => pointwise n m hs0 (w τ : 𝐇[n, m] s) x i)
      (Icc 0 t) :=
    ((continuous_apply i).comp_continuousOn (hcl.1 x)).mono (Icc_subset_Icc le_rfl ht.2)
  have hder : ∀ τ ∈ Ioo 0 t, HasDerivAt (fun τ => pointwise n m hs0 (w τ : 𝐇[n, m] s) x i)
      (-(pointwise n m hr1 (drift a hs (w τ) (w τ)) x i)) τ := by
    intro τ hτ
    have h := hasDerivAt_pi.1 (hcl.2 τ ⟨hτ.1, hτ.2.trans_le ht.2⟩ x).2 i
    rw [pointwise_drift a hs hr1]
    simpa using h
  have hint : IntervalIntegrable
      (fun τ => pointwiseCLM hr1 x i (drift a hs (w τ) (w τ))) volume 0 t :=
    ⟨(pointwiseCLM hr1 x i).integrable_comp hFt.1, (pointwiseCLM hr1 x i).integrable_comp hFt.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hder hint.neg
  simp only [intervalIntegral.integral_neg] at hftc
  linarith

/-- Assume `IsSolutionOn a hs T w`, `IsSolutionOn a hs T w'`, and `w' 0 = w 0`. Then for every `t
∈ Icc 0 T`, `w' t` equals `w t`. -/
theorem isSolutionOn_unique {hs : (n : ℝ) / 2 + 1 < s} {T : ℝ} {w w' : ℝ → 𝐇ᵣ[n, m] s}
    (h : IsSolutionOn a hs T w) (h' : IsSolutionOn a hs T w') (h0 : w' 0 = w 0) :
    ∀ t ∈ Icc 0 T, w' t = w t := by
  have hs1 : s - 1 ≤ s := by linarith
  rcases le_or_gt T 0 with hT | hT
  · intro t ht
    rw [le_antisymm (ht.2.trans hT) ht.1, h0]
  have hq := h.isQuasiSolution
  have hq' := h'.isQuasiSolution
  rw [h0] at hq'
  have hae := quasi_uniqueness a hs hq' hq
  intro t ht
  refine Subtype.ext (inclusion_injective hs1 (mem_diagonal_iff.1 (forall_mem_of_ae hT
    (h'.continuousOn_incl.prodMk h.continuousOn_incl) isClosed_diagonal ?_ t ht)))
  filter_upwards [hae] with τ hτ
  rw [mem_diagonal_iff, hτ]

variable (a) in
/-- **Local existence** in the class `IsSolutionOn`. -/
theorem exists_isSolutionOn (hn : 0 < n) (hm : 0 < m) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u₀ : 𝐇ᵣ[n, m] s) (T : ℝ), 0 < T → T ≤ c / (1 + ‖u₀‖) →
      ∃ w : ℝ → 𝐇ᵣ[n, m] s, IsSolutionOn a hs T w ∧ w 0 = u₀ ∧
        ∀ t ∈ Icc 0 T, ‖w t‖ ≤ 2 * ‖u₀‖ + 1 := by
  obtain ⟨c, K, hc, -, hwp⟩ := quasilinear_classicalWellPosed a hn hm hs
  refine ⟨c, hc, fun u₀ T hT hTc => ?_⟩
  obtain ⟨w, -, hwm, hw0, hwR, -, hwcl, -⟩ := hwp u₀ T hT hTc
  exact ⟨w, isSolutionOn_of_classical hs hwm ⟨_, hwR⟩ hwcl, hw0, hwR⟩

/-- Restart at `t₀`. -/
theorem IsSolutionOn.shift {hs : (n : ℝ) / 2 + 1 < s} {T t₀ : ℝ} {w : ℝ → 𝐇ᵣ[n, m] s}
    (h : IsSolutionOn a hs T w) (ht₀ : t₀ ∈ Icc 0 T) :
    IsSolutionOn a hs (T - t₀) (fun t => w (t₀ + t)) := by
  obtain ⟨⟨R, hR⟩, hm, hid⟩ := h
  have hmem : ∀ t ∈ Icc 0 (T - t₀), t₀ + t ∈ Icc 0 T := fun t ht =>
    ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2]⟩
  refine ⟨⟨R, fun t ht => hR _ (hmem t ht)⟩, ?_, fun t ht => ?_⟩
  · refine aestronglyMeasurable_comp_const_add
      (hm.mono_measure (Measure.restrict_mono ?_ le_rfl))
    exact Ioc_subset_Ioc (by linarith [ht₀.1]) (by linarith)
  · have hi1 := intervalIntegrable_drift_self a hs hm hR (hmem t ht)
    have hi2 := intervalIntegrable_drift_self a hs hm hR ht₀
    have hc := intervalIntegral.integral_comp_add_left
      (fun τ => drift a hs (w τ) (w τ)) t₀ (a := 0) (b := t)
    simp only [add_zero] at hc ⊢
    rw [hc, hid _ (hmem t ht), hid _ ht₀,
      ← intervalIntegral.integral_interval_sub_left hi1 hi2]
    abel

/-- Gluing a solution on `[0, T₁]` and one on `[0, T₂]` started from `w₁(T₁)`. -/
theorem IsSolutionOn.glue {hs : (n : ℝ) / 2 + 1 < s} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {w₁ w₂ : ℝ → 𝐇ᵣ[n, m] s} (h₁ : IsSolutionOn a hs T₁ w₁) (h₂ : IsSolutionOn a hs T₂ w₂)
    (h12 : w₂ 0 = w₁ T₁) :
    IsSolutionOn a hs (T₁ + T₂) (fun t => if t ≤ T₁ then w₁ t else w₂ (t - T₁)) := by
  obtain ⟨⟨R₁, hR₁⟩, hm₁, hid₁⟩ := h₁
  obtain ⟨⟨R₂, hR₂⟩, hm₂, hid₂⟩ := h₂
  set W : ℝ → 𝐇ᵣ[n, m] s := fun t => if t ≤ T₁ then w₁ t else w₂ (t - T₁) with hW
  have hW1 : ∀ t ≤ T₁, W t = w₁ t := fun t ht => if_pos ht
  have hW2 : ∀ t, T₁ < t → W t = w₂ (t - T₁) := fun t ht => if_neg (not_le.2 ht)
  have hR : ∀ t ∈ Icc 0 (T₁ + T₂), ‖W t‖ ≤ max R₁ R₂ := by
    intro t ht
    rcases le_or_gt t T₁ with h | h
    · rw [hW1 t h]
      exact (hR₁ t ⟨ht.1, h⟩).trans (le_max_left _ _)
    · rw [hW2 t h]
      exact (hR₂ _ ⟨by linarith, by linarith [ht.2]⟩).trans (le_max_right _ _)
  have hm : AEStronglyMeasurable W (volume.restrict (Ioc 0 (T₁ + T₂))) := by
    rw [← Ioc_union_Ioc_eq_Ioc hT₁ (by linarith : T₁ ≤ T₁ + T₂), aestronglyMeasurable_union_iff]
    constructor
    · refine hm₁.congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun t ht => (hW1 t ht.2).symm
    · have h2 : AEStronglyMeasurable (fun t => w₂ (-T₁ + t))
          (volume.restrict (Ioc T₁ (T₁ + T₂))) := by
        refine aestronglyMeasurable_comp_const_add ?_
        rwa [neg_add_cancel, neg_add_cancel_left]
      refine h2.congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun t ht => by rw [hW2 t ht.1, neg_add_eq_sub]
  refine ⟨⟨_, hR⟩, hm, fun t ht => ?_⟩
  rw [hW1 0 hT₁]
  rcases le_or_gt t T₁ with htT | htT
  · rw [hW1 t htT, integral_drift_congr hs (T := T₁) (fun τ hτ => hW1 τ hτ.2) ⟨ht.1, htT⟩]
    exact hid₁ t ⟨ht.1, htT⟩
  · have hiW1 := intervalIntegrable_drift_self a hs hm hR ⟨hT₁, by linarith⟩
    have hiW2 := intervalIntegrable_drift_self a hs hm hR ht
    rw [← intervalIntegral.integral_add_adjacent_intervals hiW1 (hiW1.symm.trans hiW2),
      integral_drift_congr hs (T := T₁) (fun τ hτ => hW1 τ hτ.2) ⟨hT₁, le_rfl⟩]
    have h2 : ∫ τ in T₁..t, drift a hs (W τ) (W τ)
        = ∫ τ in (0 : ℝ)..(t - T₁), drift a hs (w₂ τ) (w₂ τ) := by
      have hc := intervalIntegral.integral_comp_sub_right
        (fun τ => drift a hs (w₂ τ) (w₂ τ)) T₁ (a := T₁) (b := t)
      simp only [sub_self] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => ?_)
      rw [uIoc_of_le htT.le] at hτ
      simp only [hW2 τ hτ.1]
    have ht2 : t - T₁ ∈ Icc 0 T₂ := ⟨by linarith, by linarith [ht.2]⟩
    rw [h2, hW2 t htT, hid₂ _ ht2, h12, hid₁ T₁ ⟨hT₁, le_rfl⟩]
    abel

variable (a) in
/-- The coefficients `−Aₖ` (time reversal). -/
def AffineCoeff.neg : AffineCoeff n m where
  A0 k := -a.A0 k
  A1 k j := -a.A1 k j
  symm0 k := (a.symm0 k).neg
  symm1 k j := (a.symm1 k j).neg

/-- If `(n : ℝ) / 2 + 1 < s`, then `drift a.neg hs v h` equals `-drift a hs v h`. -/
theorem drift_neg (hs : (n : ℝ) / 2 + 1 < s) (v h : 𝐇ᵣ[n, m] s) :
    drift a.neg hs v h = -drift a hs v h := by
  rw [drift_apply, drift_apply, quasiOp_apply, quasiOp_apply, neg_add]
  congr 1
  · refine ext_component fun i => ?_
    rw [map_neg, comp_opConst, comp_opConst]
    simp only [AffineCoeff.neg, Matrix.neg_apply, Complex.ofReal_neg, neg_smul,
      Finset.sum_neg_distrib]
  · refine ext_component fun i => ?_
    rw [map_neg, comp_opVar, comp_opVar]
    simp only [AffineCoeff.neg, Matrix.neg_apply, Complex.ofReal_neg, neg_smul,
      Finset.sum_neg_distrib]

/-- Time reversal: `t ↦ w(t₀ − t)` solves the system with coefficients `−Aₖ` on `[0, t₀]`. -/
theorem IsSolutionOn.reverse {hs : (n : ℝ) / 2 + 1 < s} {T t₀ : ℝ} {w : ℝ → 𝐇ᵣ[n, m] s}
    (h : IsSolutionOn a hs T w) (ht₀ : t₀ ∈ Icc 0 T) :
    IsSolutionOn a.neg hs t₀ (fun t => w (t₀ - t)) := by
  obtain ⟨⟨R, hR⟩, hm, hid⟩ := h
  have hmem : ∀ t ∈ Icc 0 t₀, t₀ - t ∈ Icc 0 T := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1, ht₀.2]⟩
  refine ⟨⟨R, fun t ht => hR _ (hmem t ht)⟩, ?_, fun t ht => ?_⟩
  · refine aestronglyMeasurable_comp_const_sub
      (hm.mono_measure (Measure.restrict_mono ?_ le_rfl))
    rw [sub_self, sub_zero]
    exact Ioc_subset_Ioc_right ht₀.2
  · have hi1 := intervalIntegrable_drift_self a hs hm hR ht₀
    have hi2 := intervalIntegrable_drift_self a hs hm hR (hmem t ht)
    have hc := intervalIntegral.integral_comp_sub_left
      (fun τ => drift a hs (w τ) (w τ)) t₀ (a := 0) (b := t)
    simp only [sub_zero] at hc ⊢
    simp only [drift_neg, intervalIntegral.integral_neg, hc, sub_neg_eq_add]
    rw [hid _ ht₀, hid _ (hmem t ht), ← intervalIntegral.integral_interval_sub_left hi1 hi2]
    abel

end HyperbolicEquations.Quasilinear

end
