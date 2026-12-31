import PDEResLib.Toolkit.FunctionalAnalysis.Duality.GelfandTriple
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

/-!
# Functions of time with values in a Banach space: conventions

The conventions of the time-dependent layer (design note
`Sobolev/Design-Note/TIME-DEPENDENT-2026-11-28.md`, D1–D3). Time runs in an **open** interval
`(a, b)` with general endpoints; `X` is a real Banach space.

* `Lᵖ(a, b; X)` is Mathlib's `Lp X p (volume.restrict (Ioo a b))`; function-level statements use
  `MemLp u p (volume.restrict (Ioo a b))`. No new Bochner type.
* The weak time derivative is the core's `HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u 1 w`
  (local integrability built in). No new predicate.
* `W^{k,p}(a, b; X)` is the core's `WkpSpace volume ⟨Ioo a b, isOpen_Ioo⟩ p k X`, written with
  the scoped notation `W^{k,p}(a, b; X)` (`open scoped PDEResLib.TimeDependent`). No new type.
* For a Gelfand triple `V ⊂ H ⊂ V'` (`PDEResLib.GelfandTriple`), "`u ∈ Lᵖ(a, b; V)` with
  `u' ∈ L^q(a, b; V')`" is the predicate `GelfandTriple.MemW`: the derivative is the weak
  derivative of `jι ∘ u : (a, b) → V'`.

## Main definitions

* `W^{k,p}(a, b; X)`: notation for `WkpSpace volume ⟨Ioo a b, isOpen_Ioo⟩ p k X`, with a scoped
  unexpander (`TimeDependent.unexpandWkpSpace`) so that goals display it.
* `PDEResLib.GelfandTriple.MemW G a b p q u w`: `u ∈ Lᵖ(a, b; V)`, `w ∈ L^q(a, b; V')`, and `w`
  is the weak derivative of `t ↦ jι (u t)` on `(a, b)`.

## Main results

* Interval conventions: `TimeDependent.memLp_restrict_Ioo_iff_Icc` (and `_Ioc`),
  `TimeDependent.intervalIntegral_eq_setIntegral_Ioo`, `TimeDependent.intervalIntegrable_of_memLp`
  (for `1 ≤ p`), `TimeDependent.memLp_of_continuousOn_Icc`,
  `TimeDependent.abs_intervalIntegral_le_setIntegral` (`|∫_s^t g| ≤ ∫_a^b G` for `|g| ≤ G`), and
  Hölder's inequality on a bounded interval, `TimeDependent.setIntegral_norm_le_eLpNorm`:
  `∫_a^b ‖f‖ ≤ (b - a)^{1 - 1/p} ‖f‖_{Lᵖ(a, b)}` (`TimeDependent.lintegral_enorm_le_eLpNorm` in
  `ℝ≥0∞`), on subintervals (`TimeDependent.norm_intervalIntegral_le_of_memLp`), and for a pairing
  (`TimeDependent.integral_norm_mul_norm_le`: `∫ ‖f‖ ‖g‖ ≤ ‖f‖_p ‖g‖_q`, `p, q` conjugate), with
  the convergence `∫ ‖Fₙ‖ ‖g‖ → 0` also for `q = ∞` (`TimeDependent.tendsto_integral_norm_mul_norm`,
  dominated convergence). The measures `volume.restrict (Ioo a b)`, `volume.restrict (Ioc a b)`
  and `volume.restrict (Icc a b)` are equal (Mathlib's `restrict_Ioo_eq_restrict_Ioc`,
  `restrict_Ioo_eq_restrict_Icc`), so a.e. statements and set integrals transfer by rewriting.
* `TimeDependent.memWkp_one_iff_hasWeakLineDeriv`: on an open `Ω ⊆ ℝ`, `u ∈ W^{1,p}(Ω; X)` iff
  `u ∈ Lᵖ(Ω)` and `u` has a weak derivative along `1` in `Lᵖ(Ω)`.
* For `u ∈ W^{k,p}(Ω; X)`, `k ≥ 1`: `t ↦ weakFDeriv volume Ω u t 1` is a weak derivative of `u`
  (`TimeDependent.hasWeakLineDeriv_weakFDeriv`); on `Ω = (a, b)` it is in `Lᵖ(a, b)`
  (`TimeDependent.memLp_weakFDeriv_one`) with `‖u'‖_{Lᵖ} ≤ ‖u‖_{W^{k,p}}`
  (`TimeDependent.toReal_eLpNorm_weakFDeriv_one_le`), and `‖u‖_{Lᵖ} ≤ ‖u‖_{W^{k,p}}`
  (`TimeDependent.toReal_eLpNorm_le_norm`, `TimeDependent.memLp`).
* Testing weak derivatives: `TimeDependent.hasWeakLineDeriv_iff_forall_apply` (a `V'`-valued weak
  derivative is one when evaluated at every `v ∈ V`) and `GelfandTriple.hasWeakLineDeriv_iff_j`
  (an `H`-valued weak derivative is one after applying `j : H → V'`).
* `GelfandTriple.MemW`: uniqueness of the derivative (`MemW.deriv_ae_eq`), a.e. congruence,
  linearity (`memW_zero`, `MemW.add`, `MemW.neg`, `MemW.sub`, `MemW.const_smul`), and
  `GelfandTriple.memW_of_memWkp`: a function in `W^{1,p}(a, b; V)` is in `MemW` with `q = p`.

## Implementation notes

* **Notation, not `abbrev`.** `W^{k,p}(a, b; X)` unfolds syntactically to the core's `WkpSpace`,
  so every instance of the core (normed group, normed space, completeness, inner product for
  `p = 2`) applies without any new instance declaration. An `abbrev` would add a head symbol
  for which no instance is indexed (see `Sobolev/Design-Note/INSTANCES-2026-11-28.md`).
* **Two independent exponents in `MemW`.** `MemW G a b p q u w` asks `u ∈ Lᵖ(V)` and
  `w ∈ L^q(V')` for arbitrary `p q : ℝ≥0∞`; the Hölder conjugacy `p.HolderConjugate q` of the
  Lions–Magenes theorem is a hypothesis of that theorem, not of the predicate. Other uses need
  non-conjugate pairs (for the three-dimensional Navier–Stokes equations `u ∈ L²(V)`,
  `u' ∈ L^{4/3}(V')`; Aubin–Lions–Simon `u ∈ Lᵖ`, `u' ∈ Lʳ`).
* **The derivative is an explicit argument of `MemW`**, as in `HasWeakLineDeriv`; it is unique
  a.e. (`MemW.deriv_ae_eq`).
* **`volume.restrict (Ioo a b)`, not `volume.restrict ↑⟨Ioo a b, _⟩`.** Statements of this layer
  write the measure with `Ioo a b`; the core's lemmas for `Ω = ⟨Ioo a b, _⟩` produce the coerced
  form, which is equal by definition but is not seen through by instance search
  (`IsFiniteMeasure`, used by `MemLp.integrable`).
* **`MemLp` algebra for `V'`-valued maps.** Mathlib's `MemLp.add` and `MemLp.zero` are stated
  for an `ESeminormedAddMonoid ε`; for `ε = StrongDual ℝ V` their elaboration times out unless
  the value type is given explicitly (`MemLp.add (ε := StrongDual ℝ V)`), since unifying the
  pending instance with the operator-norm structure unfolds the latter. A Mathlib-level problem
  (as `MemLp.zero` in `Sobolev/Design-Note/INSTANCES-2026-11-28.md`); `MemLp.sub`, `.neg` and
  `.const_smul` (stated for normed groups) are unaffected. `MemW.add` and `memW_zero` hide it.
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal RealInnerProductSpace Interval Topology

noncomputable section

namespace PDEResLib

namespace TimeDependent

/-- `W^{k,p}(a, b; X)`: the Sobolev space `W^{k,p}` of functions of time `t ∈ (a, b)` with values
in the Banach space `X`, i.e. the core's `WkpSpace volume ⟨Ioo a b, isOpen_Ioo⟩ p k X`. -/
scoped notation "W^{" k "," p "}(" a ", " b "; " X ")" =>
  PDEResLib.WkpSpace (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    (TopologicalSpace.Opens.mk (Set.Ioo a b) isOpen_Ioo) p k X

/-- Pretty-print `WkpSpace volume ⟨Ioo a b, _⟩ p k X` as `W^{k,p}(a, b; X)` (scoped with the
notation). -/
@[scoped app_unexpander PDEResLib.WkpSpace]
def unexpandWkpSpace : Lean.PrettyPrinter.Unexpander
  | `($_ volume { carrier := Ioo $a $b, is_open' := $_ } $p $k $X) => `(W^{$k,$p}($a, $b; $X))
  | _ => throw ()

variable {X : Type*} [NormedAddCommGroup X]

/-! ### Interval conventions -/

section Interval

variable {a b : ℝ} {μ : Measure ℝ} [NullSingletonClass μ] {p : ℝ≥0∞} {f : ℝ → X}

/-- `Lᵖ(a, b)` does not see the endpoints: `Ioo` and `Icc`. -/
theorem memLp_restrict_Ioo_iff_Icc :
    MemLp f p (μ.restrict (Ioo a b)) ↔ MemLp f p (μ.restrict (Icc a b)) := by
  rw [restrict_Ioo_eq_restrict_Icc]

/-- `Lᵖ(a, b)` does not see the endpoints: `Ioo` and `Ioc`. -/
theorem memLp_restrict_Ioo_iff_Ioc :
    MemLp f p (μ.restrict (Ioo a b)) ↔ MemLp f p (μ.restrict (Ioc a b)) := by
  rw [restrict_Ioo_eq_restrict_Ioc]

/-- The interval integral over `a ≤ b` is the set integral over `(a, b)`. -/
theorem intervalIntegral_eq_setIntegral_Ioo [NormedSpace ℝ X] (hab : a ≤ b) (f : ℝ → X) :
    ∫ t in a..b, f t ∂μ = ∫ t in Ioo a b, f t ∂μ := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- A function in `Lᵖ(a, b)`, `1 ≤ p`, is interval integrable on `[a, b]` (finite measure). -/
theorem intervalIntegrable_of_memLp [IsFiniteMeasure (μ.restrict (Ioo a b))] (hab : a ≤ b)
    (hp : 1 ≤ p) (hf : MemLp f p (μ.restrict (Ioo a b))) : IntervalIntegrable f μ a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (hf.integrable hp)

/-- **Hölder's inequality on a bounded interval**, `ℝ≥0∞` form: for `1 ≤ p`,
`∫_a^b ‖f‖ ≤ ‖f‖_{Lᵖ(a, b)} (b - a)^{1 - 1/p}` (with `1/∞ = 0`). -/
theorem lintegral_enorm_le_eLpNorm (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b))) :
    ∫⁻ t in Ioo a b, ‖f t‖ₑ ≤
      eLpNorm f p (volume.restrict (Ioo a b)) * ENNReal.ofReal (b - a) ^ (1 - p.toReal⁻¹) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf
  rwa [eLpNorm_one_eq_lintegral_eNorm (by fun_prop), Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_one, div_one, one_div] at h

/-- **Hölder's inequality on a bounded interval**: for `1 ≤ p` and `f ∈ Lᵖ(a, b)`,
`∫_a^b ‖f‖ ≤ (b - a)^{1 - 1/p} ‖f‖_{Lᵖ(a, b)}` (with `1/∞ = 0`). -/
theorem setIntegral_norm_le_eLpNorm (hab : a ≤ b) (hp : 1 ≤ p)
    (hf : MemLp f p (volume.restrict (Ioo a b))) :
    ∫ t in Ioo a b, ‖f t‖ ≤
      (b - a) ^ (1 - p.toReal⁻¹) * (eLpNorm f p (volume.restrict (Ioo a b))).toReal := by
  have hr : 0 ≤ 1 - p.toReal⁻¹ := by
    rw [sub_nonneg, ← ENNReal.toReal_inv]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ENNReal.inv_le_one.2 hp)
  rw [integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable, mul_comm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hr ENNReal.ofReal_ne_top))
      (lintegral_enorm_le_eLpNorm hp hf.aestronglyMeasurable)).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

/-- **Hölder's inequality on a subinterval**: for `1 ≤ p`, `f ∈ Lᵖ(a, b; X)` and `s, t ∈ [a, b]`,
`‖∫_s^t f‖ ≤ |t - s|^{1 - 1/p} ‖f‖_{Lᵖ(a, b)}` (with `1/∞ = 0`). -/
theorem norm_intervalIntegral_le_of_memLp [NormedSpace ℝ X] (hp : 1 ≤ p)
    (hf : MemLp f p (volume.restrict (Ioo a b))) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∫ τ in s..t, f τ‖ ≤
      |t - s| ^ (1 - p.toReal⁻¹) * (eLpNorm f p (volume.restrict (Ioo a b))).toReal := by
  wlog hst : s ≤ t generalizing s t
  · rw [intervalIntegral.integral_symm, norm_neg, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  have hμ : volume.restrict (Ioo s t) ≤ volume.restrict (Ioo a b) :=
    Measure.restrict_mono (Ioo_subset_Ioo hs.1 ht.2) le_rfl
  calc ‖∫ τ in s..t, f τ‖ ≤ ∫ τ in s..t, ‖f τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hst
    _ = ∫ τ in Ioo s t, ‖f τ‖ := intervalIntegral_eq_setIntegral_Ioo hst _
    _ ≤ (t - s) ^ (1 - p.toReal⁻¹) * (eLpNorm f p (volume.restrict (Ioo s t))).toReal :=
        setIntegral_norm_le_eLpNorm hst hp (hf.mono_measure hμ)
    _ ≤ |t - s| ^ (1 - p.toReal⁻¹) * (eLpNorm f p (volume.restrict (Ioo a b))).toReal := by
        rw [abs_of_nonneg (sub_nonneg.2 hst)]
        exact mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ hμ))
          (Real.rpow_nonneg (sub_nonneg.2 hst) _)

omit [NullSingletonClass μ] in
/-- **Hölder's inequality** for the product of the norms of `f ∈ Lᵖ` and `g ∈ L^q`, `p, q`
conjugate: `∫ ‖f‖ ‖g‖ ≤ ‖f‖_{Lᵖ} ‖g‖_{L^q}`. -/
theorem integral_norm_mul_norm_le {Y : Type*} [NormedAddCommGroup Y] {q : ℝ≥0∞}
    [p.HolderConjugate q] {g : ℝ → Y} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    ∫ t, ‖f t‖ * ‖g t‖ ∂μ ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  have hm : AEStronglyMeasurable (fun t ↦ ‖f t‖ * ‖g t‖) μ :=
    hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (p := p) (q := q) (r := 1)
    (fun x y ↦ ‖x‖ * ‖y‖) 1 (fun _ _ ↦ hm) hf.aestronglyMeasurable hg.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, one_mul])
  rw [one_mul, eLpNorm_one_eq_lintegral_eNorm hm] at h
  calc ∫ t, ‖f t‖ * ‖g t‖ ∂μ = ∫ t, ‖‖f t‖ * ‖g t‖‖ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun t ↦ (Real.norm_of_nonneg (by positivity)).symm)
    _ = (∫⁻ t, ‖‖f t‖ * ‖g t‖‖ₑ ∂μ).toReal := integral_norm_eq_lintegral_eNorm hm
    _ ≤ _ := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h

omit [NullSingletonClass μ] in
/-- **Convergence of a pairing**, `p, q` conjugate: if `g ∈ Lᵖ`, `Fₙ → 0` a.e., `‖Fₙ‖_{L^q} ≤ M`,
and `‖Fₙ‖_{L^q} → 0` in case `q < ∞`, then `∫ ‖Fₙ‖ ‖g‖ → 0` (Hölder's inequality for `q < ∞`,
dominated convergence for `q = ∞`). -/
theorem tendsto_integral_norm_mul_norm {Y : Type*} [NormedAddCommGroup Y] {q : ℝ≥0∞}
    [p.HolderConjugate q] {g : ℝ → Y} {F : ℕ → ℝ → X} (hg : MemLp g p μ)
    (hF : ∀ n, MemLp (F n) q μ) (hFae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ F n t) atTop (𝓝 0)) {M : ℝ}
    (hM : ∀ n, (eLpNorm (F n) q μ).toReal ≤ M)
    (hFq : q ≠ ⊤ → Tendsto (fun n ↦ eLpNorm (F n) q μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ t, ‖F n t‖ * ‖g t‖ ∂μ) atTop (𝓝 0) := by
  rcases eq_or_ne q ⊤ with rfl | hq
  · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).1 rfl
    have hb : ∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ M := fun n ↦ by
      filter_upwards [ae_le_eLpNormEssSup (f := F n) (μ := μ)] with t ht
      rw [← eLpNorm_exponent_top (hF n).aestronglyMeasurable] at ht
      simpa using (ENNReal.toReal_mono (hF n).eLpNorm_ne_top ht).trans (hM n)
    simpa using tendsto_integral_of_dominated_convergence (F := fun n t ↦ ‖F n t‖ * ‖g t‖)
      (f := fun _ ↦ 0)
      (fun t ↦ M * ‖g t‖) (fun n ↦
        (hF n).aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm)
      ((memLp_one_iff_integrable.1 hg).norm.const_mul M)
      (fun n ↦ (hb n).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      (hFae.mono fun t ht ↦ by simpa using ht.norm.mul_const ‖g t‖)
  · refine squeeze_zero (fun n ↦ integral_nonneg fun t ↦ by positivity)
      (fun n ↦ integral_norm_mul_norm_le (hF n) hg) ?_
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hFq hq)).mul_const
      (eLpNorm g p μ).toReal

/-- A function continuous on `[a, b]` is in `Lᵖ(a, b)`. -/
theorem memLp_of_continuousOn_Icc (hf : ContinuousOn f (Icc a b)) :
    MemLp f p (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  rw [restrict_Ioo_eq_restrict_Icc]
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- For `s, t ∈ [a, b]` and `|g| ≤ G` a.e. on `(a, b)` with `G ∈ L¹(a, b)`,
`|∫_s^t g| ≤ ∫_a^b G`. -/
theorem abs_intervalIntegral_le_setIntegral {g G : ℝ → ℝ} (hG : IntegrableOn G (Ioo a b))
    (hgG : ∀ᵐ τ ∂volume.restrict (Ioo a b), |g τ| ≤ G τ) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : |∫ τ in s..t, g τ| ≤ ∫ τ in Ioo a b, G τ := by
  have hG' : IntegrableOn G (Ioc a b) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact hG
  have hgG' : ∀ᵐ τ ∂volume.restrict (Ioc a b), |g τ| ≤ G τ := by
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  have hsub : Ι s t ⊆ Ioc a b := fun x hx ↦
    ⟨lt_of_le_of_lt (le_inf hs.1 ht.1) hx.1, hx.2.trans (sup_le hs.2 ht.2)⟩
  rw [← integral_Ioc_eq_integral_Ioo]
  calc |∫ τ in s..t, g τ| = ‖∫ τ in s..t, g τ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ τ in Ι s t, ‖g τ‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ τ in Ι s t, G τ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (hG'.mono_set hsub)
          ((ae_restrict_of_ae_restrict_of_subset hsub hgG').mono fun τ h ↦ by
            simpa only [Real.norm_eq_abs] using h)
    _ ≤ ∫ τ in Ioc a b, G τ :=
        setIntegral_mono_set hG' (hgG'.mono fun τ h ↦ (abs_nonneg _).trans h)
          (Filter.Eventually.of_forall hsub)

end Interval

/-! ### Weak derivatives of `V'`-valued functions -/

section Dual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens ℝ}

/-- **Weak derivatives in `V' = StrongDual ℝ V` are tested pointwise**: for `f, g : ℝ → V'`
locally integrable on `Ω`, `g` is the weak derivative of `f` iff `t ↦ g t v` is the weak
derivative of `t ↦ f t v` for every `v ∈ V`. -/
theorem hasWeakLineDeriv_iff_forall_apply {f g : ℝ → StrongDual ℝ V} :
    HasWeakLineDeriv volume Ω f 1 g ↔ LocallyIntegrableOn f Ω ∧ LocallyIntegrableOn g Ω ∧
      ∀ v : V, HasWeakLineDeriv volume Ω (fun t ↦ f t v) 1 (fun t ↦ g t v) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun v ↦
    h.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)⟩, fun ⟨hf, hg, h⟩ ↦ ?_⟩
  rw [hasWeakLineDeriv_iff_integral]
  refine ⟨hf, hg, fun φ ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hv := (hasWeakLineDeriv_iff_integral.1 (h v)).2.2 φ
  rw [neg_apply,
    ContinuousLinearMap.integral_apply (integrable_fderiv_testFunction_smul φ 1 hf),
    ContinuousLinearMap.integral_apply (integrable_testFunction_smul φ hg)]
  simpa using hv

end Dual

/-! ### One-dimensional `W^{1,p}` -/

section OneDimensional

variable [NormedSpace ℝ X] [CompleteSpace X] {Ω : Opens ℝ} {p : ℝ≥0∞} {k : ℕ} {u : ℝ → X}

/-- **`W^{1,p}` in one dimension**: on an open set `Ω ⊆ ℝ`, `u ∈ W^{1,p}(Ω; X)` iff `u ∈ Lᵖ(Ω)`
and `u` has a weak derivative along `1` in `Lᵖ(Ω)`. -/
theorem memWkp_one_iff_hasWeakLineDeriv :
    MemWkp volume Ω p 1 u ↔ MemLp u p (volume.restrict Ω) ∧
      ∃ w, HasWeakLineDeriv volume Ω u 1 w ∧ MemLp w p (volume.restrict Ω) := by
  rw [memWkp_one_iff]
  refine ⟨fun ⟨hu, Df, hDf, hp⟩ ↦ ⟨hu, fun t ↦ Df t 1, hDf.2 1,
    (ContinuousLinearMap.apply ℝ X (1 : ℝ)).comp_memLp' hp⟩, fun ⟨hu, w, hw, hp⟩ ↦ ⟨hu, ?_⟩⟩
  let L : X →L[ℝ] ℝ →L[ℝ] X :=
    (ContinuousLinearMap.toSpanSingletonCLE : X ≃L[ℝ] ℝ →L[ℝ] X).toContinuousLinearMap
  refine ⟨fun t ↦ L (w t), ?_, L.comp_memLp' hp⟩
  rw [hasWeakFDeriv_iff_basis (Module.Basis.singleton Unit ℝ)]
  refine ⟨hw.1, L.locallyIntegrableOn_comp hw.2.1, fun _ ↦ ?_⟩
  simpa [L] using hw

/-- For `u ∈ W^{k,p}(Ω; X)`, `k ≥ 1`, `t ↦ weakFDeriv volume Ω u t 1` is a weak derivative of `u`
along `1`. -/
theorem hasWeakLineDeriv_weakFDeriv (hu : MemWkp volume Ω p k u) (hk : 1 ≤ k) :
    HasWeakLineDeriv volume Ω u 1 (fun t ↦ weakFDeriv volume Ω u t 1) :=
  (hu.hasWeakFDeriv_weakFDeriv hk).2 1

/-! The remaining statements are on the time interval `(a, b)`, with the measure written
`volume.restrict (Ioo a b)` rather than `volume.restrict ↑⟨Ioo a b, _⟩` (the core's form for
`Ω = ⟨Ioo a b, _⟩`): the two are equal by definition, but instance search (e.g. for
`IsFiniteMeasure`) does not see through the coercion of `Opens`. -/

variable {a b : ℝ}

/-- For `u ∈ W^{k,p}(a, b; X)`, `k ≥ 1`, the weak derivative `t ↦ weakFDeriv volume (a, b) u t 1`
is in `Lᵖ(a, b)`. -/
theorem memLp_weakFDeriv_one (hu : MemWkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k u) (hk : 1 ≤ k) :
    MemLp (fun t ↦ weakFDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u t 1) p
      (volume.restrict (Ioo a b)) :=
  (ContinuousLinearMap.apply ℝ X (1 : ℝ)).comp_memLp' (hu.memLp_weakFDeriv hk)

/-- An element of `W^{k,p}(a, b; X)` is in `Lᵖ(a, b)`. -/
theorem memLp (u : W^{k,p}(a, b; X)) : MemLp u p (volume.restrict (Ioo a b)) :=
  u.memWkp.memLp

variable [Fact (1 ≤ p)]

/-- `‖u‖_{Lᵖ(a, b)} ≤ ‖u‖_{W^{k,p}(a, b)}`. -/
theorem toReal_eLpNorm_le_norm (u : W^{k,p}(a, b; X)) :
    (eLpNorm u p (volume.restrict (Ioo a b))).toReal ≤ ‖u‖ := by
  rw [WkpSpace.coeFn_def]
  exact WkpSpace.norm_toLp_le u

/-- `‖u'‖_{Lᵖ(a, b)} ≤ ‖u‖_{W^{k,p}(a, b)}` for the weak derivative
`u' = weakFDeriv volume (a, b) u · 1`, `k ≥ 1`. -/
theorem toReal_eLpNorm_weakFDeriv_one_le (u : W^{k,p}(a, b; X)) (hk : 1 ≤ k) :
    (eLpNorm (fun t ↦ weakFDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u t 1) p
      (volume.restrict (Ioo a b))).toReal ≤ ‖u‖ := by
  refine le_trans ?_ (WkpSpace.toReal_eLpNorm_le_norm u hk)
  rw [← eLpNorm_weakFDeriv]
  refine ENNReal.toReal_mono (u.memWkp.memLp_weakFDeriv hk).eLpNorm_ne_top
    (eLpNorm_mono ((u.memWkp.memLp_weakFDeriv hk).aestronglyMeasurable.apply_continuousLinearMap _)
    fun t ↦ ?_)
  simpa using (weakFDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u t).le_opNorm 1

end OneDimensional

end TimeDependent

/-! ### Gelfand triples: `u ∈ Lᵖ(V)`, `u' ∈ L^q(V')` -/

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (G : GelfandTriple V H)

/-- **`u ∈ Lᵖ(a, b; V)` with `u' = w ∈ L^q(a, b; V')`** for a Gelfand triple `V ⊂ H ⊂ V'`:
`u ∈ Lᵖ(a, b; V)`, `w ∈ L^q(a, b; V')`, and `w` is the weak derivative on `(a, b)` of
`t ↦ jι (u t) ∈ V'`. -/
def MemW (a b : ℝ) (p q : ℝ≥0∞) (u : ℝ → V) (w : ℝ → StrongDual ℝ V) : Prop :=
  MemLp u p (volume.restrict (Ioo a b)) ∧ MemLp w q (volume.restrict (Ioo a b)) ∧
    HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ G.jι (u t)) 1 w

variable {G} {a b : ℝ} {p q : ℝ≥0∞} {u u₁ u₂ : ℝ → V} {w w₁ w₂ : ℝ → StrongDual ℝ V}

namespace MemW

/-- If `G.MemW a b p q u w`, then `u` belongs to $L^{p}$ with respect to `volume.restrict (Ioo a
b)`. -/
theorem memLp (h : G.MemW a b p q u w) : MemLp u p (volume.restrict (Ioo a b)) :=
  h.1

/-- If `G.MemW a b p q u w`, then `w` belongs to $L^{q}$ with respect to `volume.restrict (Ioo a
b)`. -/
theorem memLp_deriv (h : G.MemW a b p q u w) : MemLp w q (volume.restrict (Ioo a b)) :=
  h.2.1

/-- A time-Sobolev pair satisfies the weak derivative identity along the time direction on the
open interval. -/
theorem hasWeakLineDeriv (h : G.MemW a b p q u w) :
    HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ G.jι (u t)) 1 w :=
  h.2.2

/-- `ι ∘ u ∈ Lᵖ(a, b; H)`. -/
theorem memLp_ι (h : G.MemW a b p q u w) :
    MemLp (fun t ↦ G.ι (u t)) p (volume.restrict (Ioo a b)) :=
  G.ι.comp_memLp' h.1

/-- `jι ∘ u ∈ Lᵖ(a, b; V')`. -/
theorem memLp_jι (h : G.MemW a b p q u w) :
    MemLp (fun t ↦ G.jι (u t)) p (volume.restrict (Ioo a b)) :=
  G.jι.comp_memLp' h.1

/-- **Uniqueness of the time derivative**: two derivatives of `u` agree a.e. on `(a, b)`. -/
theorem deriv_ae_eq (h₁ : G.MemW a b p q u w₁) (h₂ : G.MemW a b p q u w₂) :
    w₁ =ᵐ[volume.restrict (Ioo a b)] w₂ :=
  h₁.hasWeakLineDeriv.ae_eq h₂.hasWeakLineDeriv

/-- `MemW` only depends on the a.e. classes of `u` and `w` on `(a, b)`. -/
theorem congr_ae (h : G.MemW a b p q u₁ w₁) (hu : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂)
    (hw : w₁ =ᵐ[volume.restrict (Ioo a b)] w₂) : G.MemW a b p q u₂ w₂ :=
  ⟨h.1.ae_eq hu, h.2.1.ae_eq hw, h.2.2.congr_ae (hu.fun_comp G.jι) hw⟩

/-- The time-Sobolev derivative of a sum is the sum of the derivatives in the Gelfand triple. -/
theorem add (h₁ : G.MemW a b p q u₁ w₁) (h₂ : G.MemW a b p q u₂ w₂) :
    G.MemW a b p q (u₁ + u₂) (w₁ + w₂) := by
  refine ⟨h₁.1.add h₂.1, MemLp.add (ε := StrongDual ℝ V) h₁.2.1 h₂.2.1,
    (h₁.2.2.add h₂.2.2).congr_ae (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl⟩
  simp

/-- Negating both a time-Sobolev function and its weak derivative preserves the time-Sobolev
relation. -/
theorem neg (h : G.MemW a b p q u w) : G.MemW a b p q (-u) (-w) := by
  refine ⟨h.1.neg, h.2.1.neg,
    h.2.2.neg.congr_ae (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl⟩
  simp

/-- The time-Sobolev derivative of a difference is the difference of the derivatives in the
Gelfand triple. -/
theorem sub (h₁ : G.MemW a b p q u₁ w₁) (h₂ : G.MemW a b p q u₂ w₂) :
    G.MemW a b p q (u₁ - u₂) (w₁ - w₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- A constant multiple of a pair `(u, w)` in the space is in the space. -/
theorem const_smul (c : ℝ) (h : G.MemW a b p q u w) : G.MemW a b p q (c • u) (c • w) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c,
    (h.2.2.const_smul c).congr_ae (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl⟩
  simp

end MemW

/-- The zero pair is in the space. -/
theorem memW_zero : G.MemW a b p q 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero (ε := StrongDual ℝ V),
    (hasWeakLineDeriv_zero (F := StrongDual ℝ V)).congr_ae
      (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl⟩
  simp

/-- **Weak derivatives in `H` are tested in `V'`**: for `f, g : ℝ → H` locally integrable on `Ω`,
`g` is the weak derivative of `f` iff `j ∘ g` is the weak derivative of `j ∘ f` (`j` is
injective). -/
theorem hasWeakLineDeriv_iff_j {Ω : Opens ℝ} {f g : ℝ → H} :
    HasWeakLineDeriv volume Ω f 1 g ↔ LocallyIntegrableOn f Ω ∧ LocallyIntegrableOn g Ω ∧
      HasWeakLineDeriv volume Ω (fun t ↦ G.j (f t)) 1 (fun t ↦ G.j (g t)) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.continuousLinearMap_comp G.j⟩, fun ⟨hf, hg, h⟩ ↦ ?_⟩
  rw [hasWeakLineDeriv_iff_integral] at h ⊢
  refine ⟨hf, hg, fun φ ↦ G.j_injective ?_⟩
  rw [map_neg, ← G.j.integral_comp_comm (integrable_fderiv_testFunction_smul φ 1 hf),
    ← G.j.integral_comp_comm (integrable_testFunction_smul φ hg)]
  simpa using h.2.2 φ

/-- A function in `W^{1,p}(a, b; V)` satisfies `MemW` with `q = p`, its derivative being the image
under `jι` of its weak derivative in `V`. -/
theorem memW_of_memWkp (hu : MemWkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1 u) :
    G.MemW a b p p u (fun t ↦ G.jι (weakFDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u t 1)) :=
  ⟨hu.memLp, G.jι.comp_memLp' (TimeDependent.memLp_weakFDeriv_one hu le_rfl),
    (TimeDependent.hasWeakLineDeriv_weakFDeriv hu le_rfl).continuousLinearMap_comp G.jι⟩

end GelfandTriple

end PDEResLib
