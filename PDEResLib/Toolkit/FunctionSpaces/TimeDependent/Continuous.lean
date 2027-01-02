import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.OneDimensional

/-!
# The continuous representative on the closed interval: `W^{1,p}(a, b; X) ⊂ C([a, b]; X)`

Let `X` be a real Banach space, `a < b` and `1 ≤ p ≤ ∞`. A function `u : ℝ → X` with a weak
derivative `w ∈ L¹(a, b; X)` on `(a, b)` agrees a.e. on `(a, b)` with a function `ũ` continuous
on the **closed** interval `[a, b]`, with

  `ũ t - ũ s = ∫_s^t w`   for all `s, t ∈ [a, b]`,

and `‖ũ t‖ ≤ (b - a)⁻¹ ‖u‖_{L¹(a, b)} + ‖w‖_{L¹(a, b)}` for `t ∈ [a, b]`. For `u ∈ W^{1,p}(a, b; X)`
this gives the continuous linear map `W^{1,p}(a, b; X) → C([a, b]; X)`, `u ↦ ũ`, with

  `sup_{t ∈ [a, b]} ‖ũ t‖ ≤ ((b - a)^{-1/p} + (b - a)^{1 - 1/p}) ‖u‖_{W^{1,p}(a, b; X)}`

(with `1/∞ = 0`).

## Main results

* `PDEResLib.HasWeakLineDeriv.exists_continuousOn_Icc`: the continuous representative on `[a, b]`
  with the fundamental theorem of calculus, for a weak derivative in `L¹(a, b)`.
* `PDEResLib.TimeDependent.eqOn_Icc_of_ae_eq`: two functions continuous on `[a, b]` and a.e. equal
  on `(a, b)` agree on `[a, b]` (uniqueness of the representative).
* `PDEResLib.TimeDependent.norm_le_of_ae_eq_of_integral` (`L¹` form) and
  `PDEResLib.TimeDependent.norm_le_of_ae_eq_of_memLp` (`Lᵖ` form): the pointwise bound.
* `PDEResLib.TimeDependent.continuousRep hab : W^{1,p}(a, b; X) →L[ℝ] C(Icc a b, X)`: the
  continuous representative as a continuous linear map, characterised by
  `continuousRep_ae_eq` (`IccExtend (continuousRep hab u) = u` a.e. on `(a, b)`) and
  `eq_continuousRep_of_ae_eq` (uniqueness); `continuousRep_sub` (fundamental theorem of
  calculus), `continuousRep_apply_eq` (any representative continuous on `[a, b]` is it),
  `norm_continuousRep_apply_le`, `norm_continuousRep_le` (the bound).
* `PDEResLib.GelfandTriple.MemW.exists_continuousOn_Icc`: for `G.MemW a b p q u w` with `1 ≤ q`,
  `jι ∘ u` has a representative in `C([a, b]; V')`.

## Implementation notes

* The representative is `C + ∫_a^t w` with the constant of the core's
  `HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral_of_integrableOn` (on the open interval);
  the primitive of an integrable function is continuous on the closed interval
  (`intervalIntegral.continuousOn_primitive_interval`), so no extension argument is needed.
* Elements of `C(Icc a b, X)` are compared with functions on `ℝ` through Mathlib's
  `Set.IccExtend` (constant extension outside `[a, b]`).
* The bound is proved by averaging `‖ũ t‖ ≤ ‖u s‖ + ‖w‖_{L¹}` over `s ∈ (a, b)`, and Hölder's
  inequality on `(a, b)` (`TimeDependent.setIntegral_norm_le_eLpNorm`).
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {a b : ℝ}

/-! ### Function level -/

/-- **The continuous representative on the closed interval**: if `w ∈ L¹(a, b; X)` is a weak
derivative of `u` on `(a, b)`, then `u` agrees a.e. on `(a, b)` with a function `ũ` continuous on
`[a, b]` with `ũ t - ũ s = ∫_s^t w` for all `s, t ∈ [a, b]`. -/
theorem HasWeakLineDeriv.exists_continuousOn_Icc (hab : a < b) {u w : ℝ → X}
    (h : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u 1 w) (hw : IntegrableOn w (Ioo a b)) :
    ∃ ũ : ℝ → X, ContinuousOn ũ (Icc a b) ∧ ũ =ᵐ[volume.restrict (Ioo a b)] u ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ũ t - ũ s = ∫ τ in s..t, w τ := by
  obtain ⟨C, hC⟩ := h.exists_ae_eq_add_intervalIntegral_of_integrableOn hab hw
  have hwI : IntegrableOn w (Icc a b) := (integrableOn_Icc_iff_integrableOn_Ioo).2 hw
  have hii : ∀ t ∈ Icc a b, IntervalIntegrable w volume a t := fun t ht ↦
    (hwI.mono_set (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hcont : ContinuousOn (fun t ↦ ∫ τ in a..t, w τ) (Icc a b) := by
    simpa [uIcc_of_le hab.le, hwI] using
      intervalIntegral.continuousOn_primitive_interval (f := w) (μ := volume) (a := a) (b := b)
  refine ⟨fun t ↦ C + ∫ τ in a..t, w τ, continuousOn_const.add hcont, EventuallyEq.symm hC,
    fun s hs t ht ↦ ?_⟩
  rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hii t ht) (hii s hs)]

/-- If `U(t) - U(c) = ∫_c^t w` on `(a, b)` for some `c ∈ (a, b)` and an integrable `w`, and `u = U`
almost everywhere on `(a, b)`, then `w` is the weak derivative of `u`. -/
theorem hasWeakLineDeriv_of_sub_eq_integral {c : ℝ} (hc : c ∈ Ioo a b) {u U w : ℝ → X}
    (hw : IntegrableOn w (Ioo a b)) (hU : U =ᵐ[volume.restrict (Ioo a b)] u)
    (hFTC : ∀ t ∈ Ioo a b, U t - U c = ∫ τ in c..t, w τ) :
    HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u 1 w := by
  have hP := hasWeakLineDeriv_intervalIntegral (Ω := ⟨Ioo a b, isOpen_Ioo⟩) isPreconnected_Ioo hc
    hw.locallyIntegrableOn
  have hC : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun _ ↦ U c) 1 0 :=
    (hasWeakLineDeriv_of_contDiffOn contDiffOn_const 1).congr_ae EventuallyEq.rfl
      (Eventually.of_forall fun t ↦ by simp)
  refine (hC.add hP).congr_ae ?_ (Eventually.of_forall fun t ↦ by simp)
  filter_upwards [hU, ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [Pi.add_apply, ← hFTC t htI, add_sub_cancel, ht]

namespace TimeDependent

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- **Uniqueness of the continuous representative**: two functions continuous on `[a, b]` that
agree a.e. on `(a, b)` agree on `[a, b]`. -/
theorem eqOn_Icc_of_ae_eq (hab : a ≠ b) {f g : ℝ → X} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) :
    EqOn f g (Icc a b) :=
  Measure.eqOn_Icc_of_ae_eq volume hab (by rwa [← restrict_Ioo_eq_restrict_Icc]) hf hg

omit [CompleteSpace X] in
/-- **The pointwise bound, `L¹` form**: if `ũ = u` a.e. on `(a, b)` and
`ũ t - ũ s = ∫_s^t w` on `[a, b]`, with `u, w ∈ L¹(a, b)`, then for `t ∈ [a, b]`,
`‖ũ t‖ ≤ (b - a)⁻¹ ∫_a^b ‖u‖ + ∫_a^b ‖w‖`. -/
theorem norm_le_of_ae_eq_of_integral (hab : a < b) {u w ũ : ℝ → X}
    (hu : IntegrableOn u (Ioo a b)) (hw : IntegrableOn w (Ioo a b))
    (hũ : ũ =ᵐ[volume.restrict (Ioo a b)] u)
    (hFTC : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ũ t - ũ s = ∫ τ in s..t, w τ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖ũ t‖ ≤ (b - a)⁻¹ * (∫ s in Ioo a b, ‖u s‖) + ∫ s in Ioo a b, ‖w s‖ := by
  set K := ∫ s in Ioo a b, ‖w s‖
  have hpos : 0 < b - a := sub_pos.2 hab
  -- `‖ũ t‖ ≤ ‖u s‖ + K` for a.e. `s ∈ (a, b)`
  have hpt : ∀ᵐ s ∂volume.restrict (Ioo a b), ‖ũ t‖ ≤ ‖u s‖ + K := by
    filter_upwards [hũ, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    have hint := norm_intervalIntegral_le_setIntegral_Ioo hw.norm (.of_forall fun _ ↦ le_rfl)
      (Ioo_subset_Icc_self hsI) ht
    rw [← hFTC s (Ioo_subset_Icc_self hsI) t ht, hs] at hint
    exact (norm_le_norm_add_norm_sub' _ (u s)).trans (by gcongr)
  -- average over `s ∈ (a, b)`
  have hmono := integral_mono_ae (integrable_const ‖ũ t‖)
    (hu.norm.add (integrable_const K)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add hu.norm (integrable_const K), setIntegral_const, setIntegral_const,
    Real.volume_real_Ioo_of_le hab.le, smul_eq_mul, smul_eq_mul] at hmono
  rw [inv_mul_eq_div, div_add' _ _ _ hpos.ne', le_div_iff₀ hpos]
  linarith

omit [CompleteSpace X] in
/-- **The pointwise bound, `Lᵖ` form**: under the hypotheses of `norm_le_of_ae_eq_of_integral`
with `u, w ∈ Lᵖ(a, b)`, `1 ≤ p`, for `t ∈ [a, b]`,
`‖ũ t‖ ≤ (b - a)^{-1/p} ‖u‖_{Lᵖ(a, b)} + (b - a)^{1 - 1/p} ‖w‖_{Lᵖ(a, b)}`. -/
theorem norm_le_of_ae_eq_of_memLp (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p) {u w ũ : ℝ → X}
    (hu : MemLp u p (volume.restrict (Ioo a b))) (hw : MemLp w p (volume.restrict (Ioo a b)))
    (hũ : ũ =ᵐ[volume.restrict (Ioo a b)] u)
    (hFTC : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ũ t - ũ s = ∫ τ in s..t, w τ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖ũ t‖ ≤ (b - a) ^ (-p.toReal⁻¹) * (eLpNorm u p (volume.restrict (Ioo a b))).toReal +
      (b - a) ^ (1 - p.toReal⁻¹) * (eLpNorm w p (volume.restrict (Ioo a b))).toReal := by
  have h1 := norm_le_of_ae_eq_of_integral hab (hu.integrable hp) (hw.integrable hp) hũ hFTC ht
  have hU := setIntegral_norm_le_eLpNorm hab.le hp hu
  have hW := setIntegral_norm_le_eLpNorm hab.le hp hw
  have e : (b - a)⁻¹ * (b - a) ^ (1 - p.toReal⁻¹) = (b - a) ^ (-p.toReal⁻¹) := by
    rw [sub_eq_add_neg 1, Real.rpow_add (sub_pos.2 hab), Real.rpow_one,
      inv_mul_cancel_left₀ (sub_pos.2 hab).ne']
  calc ‖ũ t‖ ≤ (b - a)⁻¹ * (∫ s in Ioo a b, ‖u s‖) + ∫ s in Ioo a b, ‖w s‖ := h1
    _ ≤ (b - a)⁻¹ * ((b - a) ^ (1 - p.toReal⁻¹) *
          (eLpNorm u p (volume.restrict (Ioo a b))).toReal) +
        (b - a) ^ (1 - p.toReal⁻¹) * (eLpNorm w p (volume.restrict (Ioo a b))).toReal := by
      gcongr
    _ = _ := by rw [← mul_assoc, e]

/-! ### The continuous linear map `W^{1,p}(a, b; X) → C([a, b]; X)` -/

section Bundled

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The weak derivative of `u ∈ W^{1,p}(a, b; X)` is in `L¹(a, b)`. -/
private theorem integrableOn_weakFDeriv_one (u : W^{1,p}(a, b; X)) :
    IntegrableOn (fun t ↦ weakFDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u t 1) (Ioo a b) :=
  (memLp_weakFDeriv_one u.memWkp le_rfl).integrable Fact.out

/-- **Every `u ∈ W^{1,p}(a, b; X)` has a representative continuous on `[a, b]`**, with
`ũ t - ũ s = ∫_s^t u'` for `s, t ∈ [a, b]` (`u' = weakFDeriv volume (a, b) u · 1`). -/
theorem exists_continuousOn_Icc (hab : a < b) (u : W^{1,p}(a, b; X)) :
    ∃ ũ : ℝ → X, ContinuousOn ũ (Icc a b) ∧ ũ =ᵐ[volume.restrict (Ioo a b)] u ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        ũ t - ũ s = ∫ τ in s..t, weakFDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u τ 1 :=
  (hasWeakLineDeriv_weakFDeriv u.memWkp le_rfl).exists_continuousOn_Icc hab
    (integrableOn_weakFDeriv_one u)

/-- The continuous representative as an element of `C([a, b]; X)` (auxiliary; see
`continuousRep`). -/
private def repAux (hab : a < b) (u : W^{1,p}(a, b; X)) : C(Icc a b, X) :=
  ⟨(Icc a b).domRestrict (exists_continuousOn_Icc hab u).choose,
    (exists_continuousOn_Icc hab u).choose_spec.1.domRestrict⟩

/-- The value of the auxiliary representative at `t`. -/
private theorem repAux_apply (hab : a < b) (u : W^{1,p}(a, b; X)) (t : Icc a b) :
    repAux hab u t = (exists_continuousOn_Icc hab u).choose t :=
  rfl

/-- The auxiliary representative agrees with `u` almost everywhere. -/
private theorem repAux_ae_eq (hab : a < b) (u : W^{1,p}(a, b; X)) :
    IccExtend hab.le (repAux hab u) =ᵐ[volume.restrict (Ioo a b)] u := by
  filter_upwards [(exists_continuousOn_Icc hab u).choose_spec.2.1,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2
  simpa [IccExtend_of_mem _ _ (Ioo_subset_Icc_self h2), repAux_apply] using h1

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Uniqueness, for elements of `C([a, b]; X)`. -/
private theorem eq_of_ae_eq' (hab : a < b) {f g : C(Icc a b, X)} {u : ℝ → X}
    (hf : IccExtend hab.le f =ᵐ[volume.restrict (Ioo a b)] u)
    (hg : IccExtend hab.le g =ᵐ[volume.restrict (Ioo a b)] u) : f = g := by
  ext ⟨t, ht⟩
  have h := eqOn_Icc_of_ae_eq hab.ne (continuous_IccExtend_iff.2 f.continuous).continuousOn
    (continuous_IccExtend_iff.2 g.continuous).continuousOn (hf.trans hg.symm) ht
  rwa [IccExtend_of_mem _ _ ht, IccExtend_of_mem _ _ ht] at h

/-- The auxiliary representative is additive in `u`. -/
private theorem repAux_add (hab : a < b) (u v : W^{1,p}(a, b; X)) :
    repAux hab (u + v) = repAux hab u + repAux hab v := by
  refine eq_of_ae_eq' hab (repAux_ae_eq hab (u + v)) ?_
  exact ((repAux_ae_eq hab u).add (repAux_ae_eq hab v)).trans (WkpSpace.coeFn_add u v).symm

/-- The auxiliary representative is homogeneous in `u`. -/
private theorem repAux_smul (hab : a < b) (c : ℝ) (u : W^{1,p}(a, b; X)) :
    repAux hab (c • u) = c • repAux hab u := by
  refine eq_of_ae_eq' hab (repAux_ae_eq hab (c • u)) ?_
  exact ((repAux_ae_eq hab u).const_smul c).trans (WkpSpace.coeFn_smul c u).symm

/-- The pointwise bound for the representative. -/
private theorem norm_repAux_apply_le (hab : a < b) (u : W^{1,p}(a, b; X)) (t : Icc a b) :
    ‖repAux hab u t‖ ≤ ((b - a) ^ (-p.toReal⁻¹) + (b - a) ^ (1 - p.toReal⁻¹)) * ‖u‖ := by
  obtain ⟨-, h2, h3⟩ := (exists_continuousOn_Icc hab u).choose_spec
  have hb := norm_le_of_ae_eq_of_memLp hab Fact.out (memLp u)
    (memLp_weakFDeriv_one u.memWkp le_rfl) h2 h3 t.property
  refine hb.trans ?_
  rw [add_mul]
  gcongr
  · exact toReal_eLpNorm_le_norm u
  · exact toReal_eLpNorm_weakFDeriv_one_le u le_rfl

/-- **The continuous representative** `W^{1,p}(a, b; X) → C([a, b]; X)`, `1 ≤ p ≤ ∞`, `a < b`, as
a continuous linear map: `continuousRep hab u` is the unique element of `C([a, b]; X)` that agrees
a.e. on `(a, b)` with `u` (`continuousRep_ae_eq`, `eq_continuousRep_of_ae_eq`), and
`‖continuousRep hab u‖ ≤ ((b - a)^{-1/p} + (b - a)^{1 - 1/p}) ‖u‖` (`norm_continuousRep_le`). -/
def continuousRep (hab : a < b) : W^{1,p}(a, b; X) →L[ℝ] C(Icc a b, X) :=
  LinearMap.mkContinuous
    { toFun := repAux hab
      map_add' := repAux_add hab
      map_smul' := repAux_smul hab }
    ((b - a) ^ (-p.toReal⁻¹) + (b - a) ^ (1 - p.toReal⁻¹)) fun u ↦
      (ContinuousMap.norm_le _ (by positivity)).2
        (norm_repAux_apply_le hab u)

/-- **Defining property**: the continuous representative agrees a.e. on `(a, b)` with `u`. -/
theorem continuousRep_ae_eq (hab : a < b) (u : W^{1,p}(a, b; X)) :
    IccExtend hab.le (continuousRep hab u) =ᵐ[volume.restrict (Ioo a b)] u :=
  repAux_ae_eq hab u

/-- **Uniqueness**: an element of `C([a, b]; X)` that agrees a.e. on `(a, b)` with `u` is the
continuous representative. -/
theorem eq_continuousRep_of_ae_eq (hab : a < b) {u : W^{1,p}(a, b; X)} {g : C(Icc a b, X)}
    (hg : IccExtend hab.le g =ᵐ[volume.restrict (Ioo a b)] u) : g = continuousRep hab u :=
  eq_of_ae_eq' hab hg (continuousRep_ae_eq hab u)

/-- Any representative of `u` continuous on `[a, b]` is the continuous representative there. -/
theorem continuousRep_apply_eq (hab : a < b) {u : W^{1,p}(a, b; X)} {ũ : ℝ → X}
    (hc : ContinuousOn ũ (Icc a b)) (hũ : ũ =ᵐ[volume.restrict (Ioo a b)] u) (t : Icc a b) :
    continuousRep hab u t = ũ t := by
  have h := eqOn_Icc_of_ae_eq hab.ne
    (continuous_IccExtend_iff.2 (continuousRep hab u).continuous).continuousOn hc
    ((continuousRep_ae_eq hab u).trans hũ.symm) t.property
  rwa [IccExtend_of_mem _ _ t.property] at h

/-- **Fundamental theorem of calculus** for the continuous representative:
`ũ t - ũ s = ∫_s^t u'` for `s, t ∈ [a, b]`. -/
theorem continuousRep_sub (hab : a < b) (u : W^{1,p}(a, b; X)) (s t : Icc a b) :
    continuousRep hab u t - continuousRep hab u s =
      ∫ τ in (s : ℝ)..t, weakFDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u τ 1 :=
  (exists_continuousOn_Icc hab u).choose_spec.2.2 s s.property t t.property

/-- **The `sup` bound**: `‖ũ t‖ ≤ ((b - a)^{-1/p} + (b - a)^{1 - 1/p}) ‖u‖_{W^{1,p}}` for
`t ∈ [a, b]`. -/
theorem norm_continuousRep_apply_le (hab : a < b) (u : W^{1,p}(a, b; X)) (t : Icc a b) :
    ‖continuousRep hab u t‖ ≤ ((b - a) ^ (-p.toReal⁻¹) + (b - a) ^ (1 - p.toReal⁻¹)) * ‖u‖ :=
  norm_repAux_apply_le hab u t

/-- The norm of `W^{1,p}(a, b; X) → C([a, b]; X)` is at most `(b - a)^{-1/p} + (b - a)^{1 - 1/p}`.
-/
theorem norm_continuousRep_le (hab : a < b) :
    ‖(continuousRep hab : W^{1,p}(a, b; X) →L[ℝ] C(Icc a b, X))‖ ≤
      (b - a) ^ (-p.toReal⁻¹) + (b - a) ^ (1 - p.toReal⁻¹) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end Bundled

end TimeDependent

/-! ### Gelfand triples -/

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : GelfandTriple V H}
  {p q : ℝ≥0∞} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}

/-- For `u ∈ Lᵖ(a, b; V)` with `u' = w ∈ L^q(a, b; V')`, `1 ≤ q`, the function `jι ∘ u` has a
representative in `C([a, b]; V')`, with `ũ t - ũ s = ∫_s^t w`. -/
theorem MemW.exists_continuousOn_Icc (hab : a < b) (h : G.MemW a b p q u w) (hq : 1 ≤ q) :
    ∃ ũ : ℝ → StrongDual ℝ V, ContinuousOn ũ (Icc a b) ∧
      ũ =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.jι (u t)) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ũ t - ũ s = ∫ τ in s..t, w τ :=
  h.hasWeakLineDeriv.exists_continuousOn_Icc hab (h.memLp_deriv.integrable hq)

end GelfandTriple

end PDEResLib
