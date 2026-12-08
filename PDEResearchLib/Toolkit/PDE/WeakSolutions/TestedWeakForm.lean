import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.LionsMagenes
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Continuous
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.DualityExistence

/-!
# Weak formulations tested on fixed vectors

A paper states an evolution equation `u' = w` for a weak solution as a family of scalar identities,
one for each fixed test vector `v` in a set `S` of smooth test functions:

  `-∫ₐᵇ ⟨u(t), v⟩ η'(t) dt = η(a) ⟨u₀, v⟩ + ∫ₐᵇ ⟨w(t), v⟩ η(t) dt`

for every smooth `η` vanishing near `b`. This file turns such identities into the statements of
the Lions–Magenes theory: a weak time derivative in the dual of a Gelfand triple, and the initial
value of the continuous representative. With `GelfandTriple.MemW.map` (`Transfer.lean`) and the
energy identity (`EnergyIdentity.lean`), this justifies the computations of a priori estimates on
weak solutions "as if they were smooth".

## Main results

* `hasWeakLineDeriv_of_forall_integral_mul_deriv_eq`: a scalar paper-form identity gives a weak
  derivative on `(a, b)`.
* `GelfandTriple.memW_of_forall_hasWeakLineDeriv_apply`: weak derivatives of `t ↦ ⟨u(t), v⟩`
  for `v` in a set `S` with dense span give `u' = w` in `V'`, i.e. `G.MemW a b p q u w`.
* `GelfandTriple.memW_of_forall_weak_initial`: the same from the paper-form identities.
* `GelfandTriple.eq_left_of_forall_weak_initial`: the initial value of any continuous
  representative is `u₀`; `GelfandTriple.MemW.continuousRep_left_eq_of_forall_weak_initial`.
* `ae_eq_add_intervalIntegral_of_forall_weak_initial`: a Hilbert-valued weak equation tested on a
  set with dense span is a primitive, `q(t) = q₀ + ∫ₐᵗ w` a.e. (no separability needed).

## Implementation notes

The tests only need a set `S` whose span is dense in `V` (in applications: smooth compactly
supported functions, or tensor products of them). No new notion of solution is introduced: the
results are stated with `HasWeakLineDeriv` and `GelfandTriple.MemW`.

## References

* J.-L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer 1972, Ch. 1 §2–3.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS 2010, §5.9.
* R. Temam, *Navier–Stokes Equations*, North-Holland 1977, Ch. III, Lemma 1.2.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace PDEResLib

open TimeDependent

/-- **A scalar paper-form identity gives a weak derivative**: if for every smooth `η` vanishing
on `[b, ∞)` we have `-∫ₐᵇ q η' = η(a) c + ∫ₐᵇ w η`, then `w` is the weak derivative of `q` on
`(a, b)`. -/
theorem hasWeakLineDeriv_of_forall_integral_mul_deriv_eq {a b c : ℝ} (hab : a < b) {q w : ℝ → ℝ}
    (hq : LocallyIntegrableOn q (Ioo a b)) (hw : IntegrableOn w (Ioo a b))
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      -∫ t in Ioo a b, q t * deriv η t = η a * c + ∫ t in Ioo a b, w t * η t) :
    HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ q 1 w := by
  have hae := ae_eq_add_integral_of_forall_integral_mul_deriv_eq hq hw h
  set t₀ := (a + b) / 2 with ht₀def
  have ht₀ : t₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hP := hasWeakLineDeriv_intervalIntegral (Ω := ⟨Ioo a b, isOpen_Ioo⟩) isPreconnected_Ioo
    ht₀ hw.locallyIntegrableOn
  have hC := (hasWeakFDeriv_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    (c + ∫ s in a..t₀, w s)).2 1
  have hsum := hC.add hP
  have hwI : IntegrableOn w (Icc a b) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hw
  refine hsum.congr_ae ?_ (Eventually.of_forall fun t => by simp)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hi : ∀ x ∈ Icc a b, IntervalIntegrable w volume a x := fun x hx =>
    (hwI.mono_set (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hi' : IntervalIntegrable w volume t₀ t :=
    (hi t₀ (Ioo_subset_Icc_self ht₀)).symm.trans (hi t (Ioo_subset_Icc_self htI))
  simp only [Pi.add_apply]
  rw [ht, add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (hi t₀ (Ioo_subset_Icc_self ht₀)) hi']

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (G : GelfandTriple V H)
  {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}

omit [CompleteSpace V] in
private theorem locallyIntegrableOn_of_memLp {E : Type*} [NormedAddCommGroup E]
    {r : ℝ≥0∞} (hr : 1 ≤ r) {f : ℝ → E} (hf : MemLp f r (volume.restrict (Ioo a b))) :
    LocallyIntegrableOn f (Ioo a b) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  exact IntegrableOn.locallyIntegrableOn (hf.integrable hr)

/-- **Tested weak derivatives give `u' = w` in `V'`**: if `u ∈ Lᵖ(a, b; V)`, `w ∈ L^q(a, b; V')`
(`1 ≤ p, q`) and, for every `v` in a set `S` whose span is dense in `V`, `t ↦ w t v` is the weak
derivative of `t ↦ ⟨ι u(t), ι v⟩`, then `G.MemW a b p q u w`. -/
theorem memW_of_forall_hasWeakLineDeriv_apply {S : Set V}
    (hS : Dense (Submodule.span ℝ S : Set V)) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : MemLp u p (volume.restrict (Ioo a b))) (hw : MemLp w q (volume.restrict (Ioo a b)))
    (h : ∀ v ∈ S, HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t => G.jι (u t) v) 1 (fun t => w t v)) :
    G.MemW a b p q u w := by
  have hf : LocallyIntegrableOn (fun t => G.jι (u t)) (Ioo a b) :=
    locallyIntegrableOn_of_memLp hp (G.jι.comp_memLp' hu)
  have hg : LocallyIntegrableOn w (Ioo a b) := locallyIntegrableOn_of_memLp hq hw
  refine ⟨hu, hw, ?_⟩
  rw [hasWeakLineDeriv_iff_integral]
  refine ⟨hf, hg, fun φ => ContinuousLinearMap.ext_on hS fun v hv => ?_⟩
  have hv' := (hasWeakLineDeriv_iff_integral.1 (h v hv)).2.2 φ
  rw [neg_apply,
    ContinuousLinearMap.integral_apply (integrable_fderiv_testFunction_smul φ 1 hf),
    ContinuousLinearMap.integral_apply (integrable_testFunction_smul φ hg)]
  simpa using hv'

/-- **Paper-form weak identities give `u' = w` in `V'`**: the identities
`-∫ₐᵇ ⟨ι u, ι v⟩ η' = η(a) ⟨u₀, ι v⟩ + ∫ₐᵇ w(t) v η` for `v ∈ S` (dense span) and all smooth `η`
vanishing on `[b, ∞)` give `G.MemW a b p q u w`. -/
theorem memW_of_forall_weak_initial (hab : a < b) {S : Set V}
    (hS : Dense (Submodule.span ℝ S : Set V)) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : MemLp u p (volume.restrict (Ioo a b))) (hw : MemLp w q (volume.restrict (Ioo a b)))
    (u₀ : H) (h : ∀ v ∈ S, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      -∫ t in Ioo a b, G.jι (u t) v * deriv η t =
        η a * ⟪u₀, G.ι v⟫ + ∫ t in Ioo a b, w t v * η t) :
    G.MemW a b p q u w := by
  refine G.memW_of_forall_hasWeakLineDeriv_apply hS hp hq hu hw fun v hv => ?_
  have hwv : MemLp (fun t => w t v) q (volume.restrict (Ioo a b)) :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' hw
  haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  exact hasWeakLineDeriv_of_forall_integral_mul_deriv_eq hab
    (locallyIntegrableOn_of_memLp hp ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp'
      (G.jι.comp_memLp' hu)))
    (hwv.integrable hq) (h v hv)

/-- **The initial value from the paper-form identities**: if `ũ` is continuous on `[a, b]` and
agrees a.e. with `ι ∘ u` on `(a, b)`, and the paper-form identities hold for `v` in a set with
dense span, then `ũ a = u₀`. -/
theorem eq_left_of_forall_weak_initial (hab : a < b) {S : Set V}
    (hS : Dense (Submodule.span ℝ S : Set V)) {ũ : ℝ → H} (hc : ContinuousOn ũ (Icc a b))
    (hae : ũ =ᵐ[volume.restrict (Ioo a b)] fun t => G.ι (u t))
    (hw : IntegrableOn w (Ioo a b)) (u₀ : H)
    (h : ∀ v ∈ S, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      -∫ t in Ioo a b, G.jι (u t) v * deriv η t =
        η a * ⟪u₀, G.ι v⟫ + ∫ t in Ioo a b, w t v * η t) :
    ũ a = u₀ := by
  have key : ∀ v ∈ S, ⟪ũ a, G.ι v⟫ = ⟪u₀, G.ι v⟫ := by
    intro v hv
    have hwv : IntegrableOn (fun t => w t v) (Ioo a b) :=
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hw
    have hqc : ContinuousOn (fun t => ⟪ũ t, G.ι v⟫) (Icc a b) :=
      hc.inner continuousOn_const
    have hql : LocallyIntegrableOn (fun t => G.jι (u t) v) (Ioo a b) := by
      refine (hqc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        |>.congr_fun_ae ?_ |>.locallyIntegrableOn
      filter_upwards [hae] with t ht
      simp [ht, jι_apply]
    have hprim := ae_eq_add_integral_of_forall_integral_mul_deriv_eq hql hwv (h v hv)
    have hwI : IntegrableOn (fun t => w t v) (Icc a b) := by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hwv
    have hpc : ContinuousOn (fun t => ⟪u₀, G.ι v⟫ + ∫ s in a..t, w s v) (Icc a b) := by
      have := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
        (f := fun t => w t v) (by rwa [uIcc_of_le hab.le])
      rw [uIcc_of_le hab.le] at this
      exact continuousOn_const.add this
    have heq := eqOn_Icc_of_ae_eq hab hqc hpc (by
      filter_upwards [hae, hprim] with t ht ht'
      rw [ht, ← ht', jι_apply])
    simpa using heq (left_mem_Icc.2 hab.le)
  have hj : G.j (ũ a - u₀) = 0 :=
    ContinuousLinearMap.ext_on hS fun v hv => by
      simp [j_apply, key v hv]
  exact sub_eq_zero.1 (G.j_injective (by simpa using hj))

/-- **The initial value of the Lions–Magenes representative**: under `G.MemW a b p q u w`
(`p, q` conjugate) and the paper-form identities, `G.continuousRep a b u a = u₀`. -/
theorem MemW.continuousRep_left_eq_of_forall_weak_initial [p.HolderConjugate q] (hab : a < b)
    {G : GelfandTriple V H} (hW : G.MemW a b p q u w) {S : Set V}
    (hS : Dense (Submodule.span ℝ S : Set V)) (u₀ : H)
    (h : ∀ v ∈ S, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      -∫ t in Ioo a b, G.jι (u t) v * deriv η t =
        η a * ⟪u₀, G.ι v⟫ + ∫ t in Ioo a b, w t v * η t) :
    G.continuousRep a b u a = u₀ := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  exact G.eq_left_of_forall_weak_initial hab hS (hW.continuousOn_continuousRep hab)
    (hW.continuousRep_ae_eq hab) (hW.memLp_deriv.integrable (ENNReal.HolderConjugate.one_le q p))
    u₀ h

end GelfandTriple

/-! ### Hilbert-valued weak equations -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ}

/-- **A Hilbert-valued weak equation is a primitive**: if `q, w ∈ L¹(a, b; E)` and, for `v` in a
set with dense span, `-∫ₐᵇ ⟪q, v⟫ η' = η(a) ⟪q₀, v⟫ + ∫ₐᵇ ⟪w, v⟫ η` for all smooth `η` vanishing on
`[b, ∞)`, then `q(t) = q₀ + ∫ₐᵗ w` for a.e. `t ∈ (a, b)`. No separability of `E` is needed. -/
theorem ae_eq_add_intervalIntegral_of_forall_weak_initial {S : Set E}
    (hS : Dense (Submodule.span ℝ S : Set E)) {q w : ℝ → E} {q₀ : E}
    (hq : IntegrableOn q (Ioo a b)) (hw : IntegrableOn w (Ioo a b))
    (he : ∀ v ∈ S, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      -∫ t in Ioo a b, ⟪q t, v⟫ * deriv η t = η a * ⟪q₀, v⟫ + ∫ t in Ioo a b, ⟪w t, v⟫ * η t) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), q t = q₀ + ∫ s in a..t, w s := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.2 hba)]
  let G := GelfandTriple.refl E
  let J := InnerProductSpace.toDual ℝ E
  have hJ (x : E) : G.jι x = J x := by
    ext v; simp [G, J, GelfandTriple.jι_apply, GelfandTriple.refl_ι]
  have hw' : IntegrableOn (fun t => innerSL ℝ (w t)) (Ioo a b) := (innerSL (E := E) ℝ).integrable_comp hw
  have h' : ∀ v ∈ S, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      -∫ t in Ioo a b, G.jι (q t) v * deriv η t =
        η a * ⟪q₀, G.ι v⟫ + ∫ t in Ioo a b, innerSL ℝ (w t) v * η t := fun v hv η hη hb => by
    simpa [G, GelfandTriple.jι_apply, GelfandTriple.refl_ι] using he v hv η hη hb
  have hW := G.memW_of_forall_weak_initial hab hS le_rfl le_rfl
    (memLp_one_iff_integrable.2 hq) (memLp_one_iff_integrable.2 hw') q₀ h'
  obtain ⟨ũ, hc, hae, hdiff⟩ := hW.exists_continuousOn_Icc hab le_rfl
  have hc' : ContinuousOn (fun t => J.symm (ũ t)) (Icc a b) :=
    J.symm.continuous.comp_continuousOn hc
  have hae' : (fun t => J.symm (ũ t)) =ᵐ[volume.restrict (Ioo a b)] fun t => G.ι (q t) := by
    filter_upwards [hae] with t ht
    simp [ht, hJ, G, GelfandTriple.refl_ι]
  have h0 := G.eq_left_of_forall_weak_initial hab hS hc' hae' hw' q₀ h'
  filter_upwards [hae', ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hti : IntervalIntegrable w volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).2
      (hw.mono_set (Ioo_subset_Ioo_right htI.2.le))
  have hd := hdiff a (left_mem_Icc.2 hab.le) t (Ioo_subset_Icc_self htI)
  rw [(innerSL ℝ).intervalIntegral_comp_comm hti] at hd
  apply J.injective
  have hu (s : ℝ) : ũ s = J (J.symm (ũ s)) := (J.apply_symm_apply _).symm
  simp only [G, GelfandTriple.refl_ι, ContinuousLinearMap.id_apply] at ht
  rw [← ht, map_add, ← h0, ← hu, ← sub_eq_iff_eq_add', ← hu, hd]
  ext v
  simp [J]
  rfl

end Hilbert

end PDEResLib
