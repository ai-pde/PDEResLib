import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.OneDimensional
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Basic

/-!
# Abstract Galerkin theory: scalar weak derivatives in time

Scalar weak time derivatives on `(0,T)` are the canonical weak derivatives along `1` on the open
interval, `PDEResLib.HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ g 1 h`.

* `hasWeakLineDeriv_Ioo_iff` — on an interval `(a, b)`, `HasWeakLineDeriv` is local
  integrability together with the classical identity `∫_a^b φ' g = -∫_a^b φ h` for all
  `φ ∈ C^∞_c((a, b))`;
* `hasWeakLineDeriv_Ioo_of_integrableOn` — the same identity for `g, h ∈ L¹(a, b)` gives a weak
  derivative;
* `integral_deriv_mul_of_weakDeriv_of_C1` — the identity extends to `C¹` tests supported in
  `(0, T)`;
* `integral_deriv_mul_of_weakDeriv` — integration by parts against `C¹` tests vanishing at `T`
  but not at `0`, with the boundary term given by a continuous representative of `g`;
* `hasWeakLineDeriv_Ioo_iff_C1`, `hasWeakLineDeriv_dual_iff_C1`, `hasWeakLineDeriv_ι_iff_C1` —
  for integrable functions on `(0, T)` (scalar, `V'`-valued, and `ι ∘ u` with an `H`-valued
  derivative), the weak derivative is characterised by `C¹` tests supported in `(0, T)`, tested
  against every `v ∈ V`: the classical formulations of problem statements.

Both integration-by-parts formulas use the primitive representation `g = c + ∫₀ᵗ h` a.e.
(`PDEResLib.HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral_of_integrableOn`). These are the
scalar facts behind the problem-style (pointwise in time) solution concepts.
-/

open MeasureTheory Set Filter Topology TopologicalSpace PDEResLib
open scoped ContDiff RealInnerProductSpace

namespace AbstractGalerkin

/-- On an interval, a set integral over `(a, b)` of a function vanishing off `(a, b)` is the
interval integral from `a` to `b`. -/
private lemma setIntegral_Ioo_eq_intervalIntegral {a b : ℝ} {F : ℝ → ℝ}
    (hF : ∀ t, t ∉ Ioo a b → F t = 0) : ∫ t in Ioo a b, F t = ∫ t in a..b, F t := by
  rcases le_or_gt a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  · have h0 : F = 0 := funext fun t => hF t (by simp [Ioo_eq_empty_of_le hba.le])
    simp [h0]

/-- **Weak derivatives on an interval, classically**: `h` is the weak derivative of `g` on
`(a, b)` iff both are locally integrable on `(a, b)` and `∫_a^b φ' g = -∫_a^b φ h` for every
`φ ∈ C^∞_c((a, b))`. -/
theorem hasWeakLineDeriv_Ioo_iff {a b : ℝ} {g h : ℝ → ℝ} :
    HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ g 1 h ↔
      LocallyIntegrableOn g (Ioo a b) ∧ LocallyIntegrableOn h (Ioo a b) ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
          ∫ t in a..b, deriv φ t * g t = -∫ t in a..b, φ t * h t := by
  rw [hasWeakLineDeriv_iff]
  refine and_congr_right' <| and_congr_right' <| forall_congr' fun φ =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun hs => ?_
  have hz : ∀ t, t ∉ Ioo a b → φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hs h)
  have hz' : ∀ t, t ∉ Ioo a b → deriv φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hs (tsupport_deriv_subset h))
  change ∫ t in Ioo a b, deriv φ t • g t = -∫ t in Ioo a b, φ t • h t ↔ _
  simp only [smul_eq_mul]
  rw [setIntegral_Ioo_eq_intervalIntegral fun t ht => by rw [hz' t ht, zero_mul],
    setIntegral_Ioo_eq_intervalIntegral fun t ht => by rw [hz t ht, zero_mul]]

/-- For `g, h ∈ L¹(a, b)`, the identity `∫_a^b φ' g = -∫_a^b φ h` for every `φ ∈ C^∞_c((a, b))`
makes `h` the weak derivative of `g` on `(a, b)`. -/
theorem hasWeakLineDeriv_Ioo_of_integrableOn {a b : ℝ} {g h : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b)) (hh : IntegrableOn h (Ioc a b))
    (H : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ t in a..b, deriv φ t * g t = -∫ t in a..b, φ t * h t) :
    HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ g 1 h :=
  hasWeakLineDeriv_Ioo_iff.2 ⟨(hg.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn,
    (hh.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn, H⟩

/-- The primitive representation `g = c + ∫₀ᵗ h` a.e. on `(0, T]`. -/
private lemma exists_ae_eq_primitive {T : ℝ} (hT : 0 < T) {g h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioc 0 T)) (hgh : HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ g 1 h) :
    ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), g t = c + ∫ s in (0 : ℝ)..t, h s := by
  obtain ⟨c, hc⟩ :=
    hgh.exists_ae_eq_add_intervalIntegral_of_integrableOn hT (hh.mono_set Ioo_subset_Ioc_self)
  exact ⟨c, by rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]⟩

/-- The indefinite integral of an integrable time function, with any additive constant, is
absolutely continuous on the closed time interval. -/
private lemma ac_primitive {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ} (hh : IntegrableOn h (Ioc 0 T))
    (c : ℝ) : AbsolutelyContinuousOnInterval (fun t => c + ∫ s in (0 : ℝ)..t, h s) 0 T :=
  (contDiffOn_const (c := c) (n := 1)).absolutelyContinuousOnInterval.add
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      hh).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

/-- Integration by parts against the primitive representation `g = c + ∫₀ᵗ h`. -/
private lemma integral_deriv_mul_of_primitive {T : ℝ} (hT : 0 < T) {g h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioc 0 T)) {c : ℝ}
    (hc : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), g t = c + ∫ s in (0 : ℝ)..t, h s)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφT : φ T = 0) :
    ∫ t in (0 : ℝ)..T, deriv φ t * g t = -(φ 0 * c) - ∫ t in (0 : ℝ)..T, φ t * h t := by
  set C : ℝ → ℝ := fun t => c + ∫ s in (0 : ℝ)..t, h s with hC
  have hhI : IntervalIntegrable h volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hh
  have hibp := (ac_primitive hT hh c).integral_mul_deriv_eq_deriv_mul
    hφ.contDiffOn.absolutelyContinuousOnInterval
  have h1 : ∫ t in (0 : ℝ)..T, deriv φ t * g t = ∫ t in (0 : ℝ)..T, C t * deriv φ t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hc] with t ht htI
    rw [uIoc_of_le hT.le] at htI
    rw [ht htI, mul_comm]
  have h2 : ∫ t in (0 : ℝ)..T, deriv C t * φ t = ∫ t in (0 : ℝ)..T, φ t * h t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hhI.ae_hasDerivAt_integral] with t ht htI
    rw [((ht (uIoc_subset_uIcc htI) 0 left_mem_uIcc).const_add c).deriv, mul_comm]
  rw [h1, hibp, hφT, ← hC, h2]
  simp [mul_comm]

/-- Weak derivatives (tested against `C^∞_c`) are also weak derivatives against `C¹` tests
supported in `(0, T)`. -/
theorem integral_deriv_mul_of_weakDeriv_of_C1 {T : ℝ} (hT : 0 < T) {g h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioc 0 T)) (hgh : HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ g 1 h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ Ioo 0 T) :
    ∫ t in (0 : ℝ)..T, deriv φ t * g t = -∫ t in (0 : ℝ)..T, φ t * h t := by
  obtain ⟨c, hc⟩ := exists_ae_eq_primitive hT hh hgh
  have hz : ∀ t, t ∉ Ioo 0 T → φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hφs h)
  rw [integral_deriv_mul_of_primitive hT hh hc hφ (hz T fun h => lt_irrefl T h.2),
    hz 0 fun h => lt_irrefl 0 h.1]
  ring

/-- Integration by parts against a `C¹` test vanishing at `T`: the boundary term at `0` is given
by the continuous representative `gc` of `g`. -/
theorem integral_deriv_mul_of_weakDeriv {T : ℝ} (hT : 0 < T) {g h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioc 0 T)) (hgh : HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ g 1 h)
    {gc : ℝ → ℝ} (hgc : ContinuousOn gc (Icc 0 T))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), gc t = g t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφT : φ T = 0) :
    ∫ t in (0 : ℝ)..T, deriv φ t * g t = -(φ 0 * gc 0) - ∫ t in (0 : ℝ)..T, φ t * h t := by
  obtain ⟨c, hc⟩ := exists_ae_eq_primitive hT hh hgh
  have hcont := (ac_primitive hT hh c).continuousOn
  rw [uIcc_of_le hT.le] at hcont
  have hae' : gc =ᵐ[volume.restrict (Icc 0 T)] fun t => c + ∫ s in (0 : ℝ)..t, h s := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hae, hc] with t h1 h2
    rw [h1, h2]
  have heq := Measure.eqOn_of_ae_eq hae' hgc hcont (by rw [interior_Icc, closure_Ioo hT.ne])
    (left_mem_Icc.2 hT.le)
  rw [integral_deriv_mul_of_primitive hT hh hc hφ hφT, heq]
  simp

/-- **`C¹` tests**: for `g, h ∈ L¹(0, T)`, `h` is the weak derivative of `g` on `(0, T)` iff
`∫₀ᵀ φ' g = -∫₀ᵀ φ h` for every `φ ∈ C¹` with compact support in `(0, T)`. -/
theorem hasWeakLineDeriv_Ioo_iff_C1 {T : ℝ} {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 T))
    (hh : IntegrableOn h (Ioc 0 T)) :
    HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ g 1 h ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
        ∫ t in (0 : ℝ)..T, deriv φ t * g t = -∫ t in (0 : ℝ)..T, φ t * h t := by
  refine ⟨fun hgh φ hφ _ hs => ?_, fun H => hasWeakLineDeriv_Ioo_of_integrableOn hg hh
    fun φ hφ hc hs => H φ (hφ.of_le (by exact_mod_cast le_top)) hc hs⟩
  rcases le_or_gt T 0 with hT | hT
  · have hφ0 : φ = 0 := funext fun t => image_eq_zero_of_notMem_tsupport fun ht =>
      absurd ((hs ht).1.trans (hs ht).2) (not_lt.2 hT)
    subst hφ0
    simp
  · exact integral_deriv_mul_of_weakDeriv_of_C1 hT hh hgh hφ hs

/-- **`C¹` tests, `V'`-valued**: for `f, g ∈ L¹(0, T; V')`, `g` is the weak derivative of `f` on
`(0, T)` iff `∫₀ᵀ φ' f(·) v = -∫₀ᵀ φ g(·) v` for every `v ∈ V` and every `φ ∈ C¹` with compact
support in `(0, T)`. -/
theorem hasWeakLineDeriv_dual_iff_C1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} {f g : ℝ → StrongDual ℝ V} (hf : IntegrableOn f (Ioc 0 T))
    (hg : IntegrableOn g (Ioc 0 T)) :
    HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ f 1 g ↔
      ∀ v : V, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
        ∫ t in (0 : ℝ)..T, deriv φ t * f t v = -∫ t in (0 : ℝ)..T, φ t * g t v := by
  rw [TimeDependent.hasWeakLineDeriv_iff_forall_apply]
  have hC1 := fun v => hasWeakLineDeriv_Ioo_iff_C1 (Integrable.apply_continuousLinearMap hf v)
    (Integrable.apply_continuousLinearMap hg v)
  exact ⟨fun h v => (hC1 v).1 (h.2.2 v), fun h =>
    ⟨(hf.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn,
      (hg.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn, fun v => (hC1 v).2 (h v)⟩⟩

/-- **`C¹` tests, `H`-valued derivative of `ι ∘ u`**: for `u ∈ L¹(0, T; V)` and `w ∈ L¹(0, T; H)`,
`w` is the weak derivative of `ι ∘ u` on `(0, T)` iff `∫₀ᵀ φ' ⟪ιu, ιv⟫ = -∫₀ᵀ φ ⟪w, ιv⟫` for every
`v ∈ V` and every `φ ∈ C¹` with compact support in `(0, T)`. -/
theorem hasWeakLineDeriv_ι_iff_C1 {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T : ℝ} {u : ℝ → V} {w : ℝ → H} (hu : IntegrableOn u (Ioc 0 T))
    (hw : IntegrableOn w (Ioc 0 T)) :
    HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t => G.ι (u t)) 1 w ↔
      ∀ v : V, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
        ∫ t in (0 : ℝ)..T, deriv φ t * ⟪G.ι (u t), G.ι v⟫ =
          -∫ t in (0 : ℝ)..T, φ t * ⟪w t, G.ι v⟫ := by
  rw [G.hasWeakLineDeriv_iff_j, hasWeakLineDeriv_dual_iff_C1
    (f := fun t => G.j (G.ι (u t))) (G.jι.integrable_comp hu) (G.j.integrable_comp hw)]
  have hιu : IntegrableOn (fun t => G.ι (u t)) (Ioc 0 T) := G.ι.integrable_comp hu
  exact ⟨fun h => h.2.2, fun h => ⟨(hιu.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn,
    (hw.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn, h⟩⟩

end AbstractGalerkin
