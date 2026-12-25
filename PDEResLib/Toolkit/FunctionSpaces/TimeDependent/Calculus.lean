import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.LionsMagenes
import PDEResLib.Toolkit.ODE.AbsolutelyContinuous

/-!
# Calculus of functions of time: product rules and the energy identity

Product rules for vector-valued functions of time, in the form used by energy methods.

* **Primitives.** If `P t - P s = ∫_s^t p` and `Q t - Q s = ∫_s^t q` on `[a, b]` (`p, q ∈ L¹`,
  values in Banach spaces) and `B` is a bounded bilinear map, then
  `B (P t) (Q t) - B (P s) (Q s) = ∫_s^t (B (p τ) (Q τ) + B (P τ) (q τ))`
  (`TimeDependent.integral_eq_sub_of_bilinear`); for a symmetric real form,
  `B (P t) (P t) - B (P s) (P s) = 2 ∫_s^t B (p τ) (P τ)`
  (`TimeDependent.two_mul_integral_eq_sub_of_bilinear_symm`).
* **Gelfand triples** (from the Lions–Magenes theorem, `TimeDependent/LionsMagenes.lean`): for
  `u ∈ Lᵖ(a, b; V)` with `u' = w ∈ L^q(a, b; V')`, `p, q` conjugate (`1 ≤ p ≤ ∞`), and
  `ũ = G.continuousRep a b u`:
  `d/dt ‖ũ‖² = 2 ⟨w, u⟩` as a weak derivative (`GelfandTriple.MemW.hasWeakLineDeriv_norm_sq`), a.e.
  (`GelfandTriple.MemW.ae_hasDerivAt_norm_sq`), with `‖ũ‖²` absolutely continuous
  (`GelfandTriple.MemW.absolutelyContinuousOnInterval_norm_sq`); and the polarised identity
  `⟪ũ₁ t, ũ₂ t⟫ = ⟪ũ₁ s, ũ₂ s⟫ + ∫_s^t (⟨w₁, u₂⟩ + ⟨w₂, u₁⟩)`
  (`GelfandTriple.MemW.inner_continuousRep_eq`).

## Main results

* `TimeDependent.absolutelyContinuousOnInterval_of_sub_eq_integral`,
  `TimeDependent.ae_hasDerivAt_of_sub_eq_integral`: a primitive of `p ∈ L¹(a, b)` is absolutely
  continuous on `[a, b]` and has derivative `p` a.e.
* `TimeDependent.integral_eq_sub_of_bilinear`,
  `TimeDependent.two_mul_integral_eq_sub_of_bilinear_symm`, and the integrability of the integrand,
  `TimeDependent.intervalIntegrable_bilinear_of_sub_eq_integral`.
* `GelfandTriple.MemW.hasWeakLineDeriv_norm_sq`, `GelfandTriple.MemW.ae_hasDerivAt_norm_sq`,
  `GelfandTriple.MemW.absolutelyContinuousOnInterval_norm_sq`,
  `GelfandTriple.MemW.norm_continuousRep_sq_sub_eq` (energy identity, primitive form),
  `GelfandTriple.MemW.inner_continuousRep_eq`, `GelfandTriple.MemW.intervalIntegrable_apply`.

## Implementation notes

The product rule for primitives is proved as Mathlib's scalar product rule for absolutely continuous
functions: `B (P τ) (Q τ) - ∫_a^τ (B p Q + B P q)` is absolutely continuous (its increments are
dominated by those of `∫ (‖p‖ + ‖q‖)`) with derivative `0` a.e. (Lebesgue's differentiation
theorem), hence constant (`AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero`, valid for
Banach-valued functions).
-/

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal RealInnerProductSpace Interval

noncomputable section

namespace PDEResLib

namespace TimeDependent

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a b : ℝ}

/-! ### Primitives -/

/-- A primitive of `p ∈ L¹(a, b)` (`P t - P s = ∫_s^t p` on `[a, b]`) is absolutely continuous on
`[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_sub_eq_integral (hab : a ≤ b) {P p : ℝ → X}
    (hp : IntegrableOn p (Ioo a b))
    (hP : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, P t - P s = ∫ τ in s..t, p τ) :
    AbsolutelyContinuousOnInterval P a b := by
  have hpI : IntervalIntegrable p volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hp
  refine AbsolutelyContinuousOnInterval.of_dist_le_mul
    (hpI.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc) zero_le_one
    fun x hx y hy => ?_
  rw [uIcc_of_le hab] at hx hy
  rw [one_mul, dist_eq_norm, hP y hy x hx, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left (hpI.norm.mono_set (by
      rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.2 hab) hx))
      (hpI.norm.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.2 hab) hy))]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- A primitive of `p ∈ L¹(a, b)` (`P t - P s = ∫_s^t p` on `[a, b]`) has derivative `p x` at a.e.
`x ∈ (a, b)` (Lebesgue's differentiation theorem). -/
theorem ae_hasDerivAt_of_sub_eq_integral [CompleteSpace X] {P p : ℝ → X}
    (hp : IntegrableOn p (Ioo a b))
    (hP : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, P t - P s = ∫ τ in s..t, p τ) :
    ∀ᵐ x, x ∈ Ioo a b → HasDerivAt P (p x) x := by
  rcases lt_or_ge a b with hab | hab
  swap
  · exact Eventually.of_forall fun x hx => absurd (hx.1.trans hx.2) (not_lt.2 hab)
  have hpI : IntervalIntegrable p volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hp
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  filter_upwards [hpI.ae_hasDerivAt_integral] with x hx hxI
  have hd := (hx (Ioo_subset_Icc_self.trans Icc_subset_uIcc hxI) a left_mem_uIcc).const_add (P a)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
  rw [← hP a ha y (Ioo_subset_Icc_self hy)]
  abel

/-- **Integrability against a primitive**: if `B` is a bounded bilinear map, `p ∈ L¹(a, b; X)`
and `Q t - Q s = ∫_s^t q` on `[a, b]` with `q ∈ L¹(a, b; Y)`, then `τ ↦ B (p τ) (Q τ)` is
interval integrable on `[a, b]` (`Q` is continuous, hence bounded, on `[a, b]`). -/
theorem intervalIntegrable_bilinear_of_sub_eq_integral (hab : a ≤ b) (B : X →L[ℝ] Y →L[ℝ] Z)
    {p : ℝ → X} {Q q : ℝ → Y} (hp : IntegrableOn p (Ioo a b)) (hq : IntegrableOn q (Ioo a b))
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Q t - Q s = ∫ τ in s..t, q τ) :
    IntervalIntegrable (fun τ => B (p τ) (Q τ)) volume a b := by
  have hQac := absolutelyContinuousOnInterval_of_sub_eq_integral hab hq hQ
  obtain ⟨MQ, hMQ⟩ := hQac.exists_bound
  have hpI : IntervalIntegrable p volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hp
  have hQm : AEStronglyMeasurable Q (volume.restrict (Ι a b)) :=
    (hQac.continuousOn.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  refine (hpI.norm.mul_const (‖B‖ * MQ)).mono_fun' (B.aestronglyMeasurable_comp₂
    hpI.def'.aestronglyMeasurable hQm) ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun τ hτ => ?_)
  calc ‖B (p τ) (Q τ)‖ ≤ ‖B‖ * ‖p τ‖ * ‖Q τ‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * ‖p τ‖ * MQ := by gcongr; exact hMQ τ (uIoc_subset_uIcc hτ)
    _ = ‖p τ‖ * (‖B‖ * MQ) := by ring

/-- **Product rule for primitives**: let `B : X × Y → Z` be a bounded bilinear map,
`p ∈ L¹(a, b; X)`, `q ∈ L¹(a, b; Y)`, and `P t - P s = ∫_s^t p`, `Q t - Q s = ∫_s^t q` for
`s, t ∈ [a, b]`. Then
`∫_s^t (B (p τ) (Q τ) + B (P τ) (q τ)) = B (P t) (Q t) - B (P s) (Q s)` for `s, t ∈ [a, b]`. -/
theorem integral_eq_sub_of_bilinear [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) {P p : ℝ → X} {Q q : ℝ → Y} (hp : IntegrableOn p (Ioo a b))
    (hq : IntegrableOn q (Ioo a b))
    (hP : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, P t - P s = ∫ τ in s..t, p τ)
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Q t - Q s = ∫ τ in s..t, q τ) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ τ in s..t, (B (p τ) (Q τ) + B (P τ) (q τ)) = B (P t) (Q t) - B (P s) (Q s) := by
  have hab : a ≤ b := hs.1.trans hs.2
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hPac := absolutelyContinuousOnInterval_of_sub_eq_integral hab hp hP
  have hQac := absolutelyContinuousOnInterval_of_sub_eq_integral hab hq hQ
  obtain ⟨MP, hMP⟩ := hPac.exists_bound
  obtain ⟨MQ, hMQ⟩ := hQac.exists_bound
  have hMP0 : 0 ≤ MP := (norm_nonneg _).trans (hMP a left_mem_uIcc)
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hMQ a left_mem_uIcc)
  have hpI : IntervalIntegrable p volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hp
  have hqI : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hq
  -- the integrand
  set g : ℝ → Z := fun τ => B (p τ) (Q τ) + B (P τ) (q τ) with hg
  have hgI : IntervalIntegrable g volume a b :=
    (intervalIntegrable_bilinear_of_sub_eq_integral hab B hp hq hQ).add
      (intervalIntegrable_bilinear_of_sub_eq_integral hab B.flip hq hp hP)
  have hgIoo : IntegrableOn g (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hgI
  have hii : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable g volume x y := fun x hx y hy =>
    hgI.mono_set (by rw [hu]; exact uIcc_subset_Icc hx hy)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  -- `B (P τ) (Q τ)` is absolutely continuous
  set N : ℝ → ℝ := fun τ => ∫ r in a..τ, (‖p r‖ + ‖q r‖) with hN
  have hNI : IntervalIntegrable (fun r => ‖p r‖ + ‖q r‖) volume a b := hpI.norm.add hqI.norm
  have hNac : AbsolutelyContinuousOnInterval N a b :=
    hNI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hBac : AbsolutelyContinuousOnInterval (fun τ => B (P τ) (Q τ)) a b := by
    refine hNac.of_dist_le_mul (C := ‖B‖ * (MP + MQ)) (by positivity) fun x hx y hy => ?_
    rw [hu] at hx hy
    have hNxy : N x - N y = ∫ r in y..x, (‖p r‖ + ‖q r‖) :=
      intervalIntegral.integral_interval_sub_left (hNI.mono_set (by
        rw [hu]; exact uIcc_subset_Icc ha hx))
        (hNI.mono_set (by rw [hu]; exact uIcc_subset_Icc ha hy))
    have hPxy : ‖P x - P y‖ ≤ |∫ r in y..x, ‖p r‖| := by
      rw [hP y hy x hx]; exact intervalIntegral.norm_integral_le_abs_integral_norm
    have hQxy : ‖Q x - Q y‖ ≤ |∫ r in y..x, ‖q r‖| := by
      rw [hQ y hy x hx]; exact intervalIntegral.norm_integral_le_abs_integral_norm
    have hsum : |∫ r in y..x, ‖p r‖| + |∫ r in y..x, ‖q r‖| = |N x - N y| := by
      have hpyx : IntervalIntegrable (fun r => ‖p r‖) volume y x :=
        hpI.norm.mono_set (by rw [hu]; exact uIcc_subset_Icc hy hx)
      have hqyx : IntervalIntegrable (fun r => ‖q r‖) volume y x :=
        hqI.norm.mono_set (by rw [hu]; exact uIcc_subset_Icc hy hx)
      rw [hNxy, intervalIntegral.integral_add hpyx hqyx]
      rcases le_total y x with hyx | hxy
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hyx fun _ _ => norm_nonneg _),
          abs_of_nonneg (intervalIntegral.integral_nonneg hyx fun _ _ => norm_nonneg _),
          abs_of_nonneg (add_nonneg (intervalIntegral.integral_nonneg hyx fun _ _ => norm_nonneg _)
            (intervalIntegral.integral_nonneg hyx fun _ _ => norm_nonneg _))]
      · simp only [intervalIntegral.integral_symm x y]
        have h1 := intervalIntegral.integral_nonneg (μ := volume) hxy fun r _ => norm_nonneg (p r)
        have h2 := intervalIntegral.integral_nonneg (μ := volume) hxy fun r _ => norm_nonneg (q r)
        rw [abs_neg, abs_neg, abs_of_nonneg h1, abs_of_nonneg h2, ← neg_add, abs_neg,
          abs_of_nonneg (add_nonneg h1 h2)]
    have hsplit : B (P x) (Q x) - B (P y) (Q y) = B (P x - P y) (Q x) + B (P y) (Q x - Q y) := by
      simp only [map_sub, sub_apply]; abel
    rw [dist_eq_norm, hsplit, Real.dist_eq, ← hsum]
    have hx' := hMQ x (hu ▸ hx)
    have hy' := hMP y (hu ▸ hy)
    calc ‖B (P x - P y) (Q x) + B (P y) (Q x - Q y)‖
        ≤ ‖B‖ * ‖P x - P y‖ * ‖Q x‖ + ‖B‖ * ‖P y‖ * ‖Q x - Q y‖ :=
          (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
      _ ≤ ‖B‖ * |∫ r in y..x, ‖p r‖| * MQ + ‖B‖ * MP * |∫ r in y..x, ‖q r‖| := by gcongr
      _ ≤ ‖B‖ * (MP + MQ) * (|∫ r in y..x, ‖p r‖| + |∫ r in y..x, ‖q r‖|) := by
          have h1 := mul_nonneg (mul_nonneg (norm_nonneg B) hMP0)
            (abs_nonneg (∫ r in y..x, ‖p r‖))
          have h2 := mul_nonneg (mul_nonneg (norm_nonneg B) hMQ0)
            (abs_nonneg (∫ r in y..x, ‖q r‖))
          nlinarith
  -- `E τ = B (P τ) (Q τ) - ∫_a^τ g` is constant
  have hGac : AbsolutelyContinuousOnInterval (fun τ => ∫ r in a..τ, g r) a b :=
    absolutelyContinuousOnInterval_of_sub_eq_integral hab hgIoo fun x hx y hy =>
      intervalIntegral.integral_interval_sub_left (hii a ha y hy) (hii a ha x hx)
  have hEac := hBac.sub hGac
  have hE0 : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt (fun τ => B (P τ) (Q τ) - ∫ r in a..τ, g r) 0 x := by
    have h0 : ∀ᵐ x : ℝ, x ≠ a := by rw [ae_iff]; simp
    have h1 : ∀ᵐ x : ℝ, x ≠ b := by rw [ae_iff]; simp
    filter_upwards [ae_hasDerivAt_of_sub_eq_integral hp hP, ae_hasDerivAt_of_sub_eq_integral hq hQ,
      ae_hasDerivAt_of_sub_eq_integral hgIoo (fun x hx y hy =>
        intervalIntegral.integral_interval_sub_left (hii a ha y hy) (hii a ha x hx)), h0, h1]
      with x hPd hQd hGd hxa hxb hx
    rw [hu] at hx
    have hxI : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
    refine ((B.hasDerivAt_of_bilinear (fun _ => hPd hxI) (fun _ => hQd hxI)).sub
      (hGd hxI)).congr_deriv ?_
    simp only [hg]
    abel
  obtain ⟨C, hC⟩ := hEac.const_of_ae_hasDerivAt_zero hE0
  have hCs := hC s (hu ▸ hs)
  have hCt := hC t (hu ▸ ht)
  rw [← intervalIntegral.integral_interval_sub_left (hii a ha t ht) (hii a ha s hs)]
  simp only [Pi.sub_apply] at hCs hCt
  rw [sub_eq_iff_eq_add] at hCs hCt
  rw [hCs, hCt]
  abel

/-- **Product rule for primitives, symmetric form**: if `B` is a symmetric bounded bilinear form,
`p ∈ L¹(a, b; X)` and `P t - P s = ∫_s^t p` on `[a, b]`, then
`2 ∫_s^t B (p τ) (P τ) = B (P t) (P t) - B (P s) (P s)` for `s, t ∈ [a, b]`. -/
theorem two_mul_integral_eq_sub_of_bilinear_symm [CompleteSpace X] (B : X →L[ℝ] X →L[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) {P p : ℝ → X} (hp : IntegrableOn p (Ioo a b))
    (hP : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, P t - P s = ∫ τ in s..t, p τ) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    2 * ∫ τ in s..t, B (p τ) (P τ) = B (P t) (P t) - B (P s) (P s) := by
  rw [← integral_eq_sub_of_bilinear B hp hp hP hP hs ht, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [hB (P τ) (p τ)]
  ring

end TimeDependent

open TimeDependent

/-! ### Gelfand triples: the energy identity as a product rule -/

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : GelfandTriple V H}
  {a b : ℝ} {p q : ℝ≥0∞} {u u₁ u₂ : ℝ → V} {w w₁ w₂ : ℝ → StrongDual ℝ V}

namespace MemW

variable [p.HolderConjugate q]

/-- The pairing `t ↦ ⟨w t, u t⟩` is interval integrable on `[s, t] ⊆ [a, b]`. -/
theorem intervalIntegrable_apply (h : G.MemW a b p q u w) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : IntervalIntegrable (fun τ => w τ (u τ)) volume s t := by
  refine (IntegrableOn.mono_set ?_ (uIcc_subset_Icc hs ht)).intervalIntegrable
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
  exact h.integrableOn_apply

/-- **The energy identity, primitive form**: `‖ũ t‖² - ‖ũ s‖² = ∫_s^t 2 ⟨w, u⟩` for
`s, t ∈ [a, b]`, `ũ = G.continuousRep a b u`. -/
theorem norm_continuousRep_sq_sub_eq (hab : a < b)
    (h : G.MemW a b p q u w) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖G.continuousRep a b u t‖ ^ 2 - ‖G.continuousRep a b u s‖ ^ 2 =
      ∫ τ in s..t, 2 * w τ (u τ) := by
  rw [intervalIntegral.integral_const_mul, h.norm_continuousRep_sq_eq hab hs ht]
  ring

/-- **`‖ũ‖²` is absolutely continuous** on `[a, b]`, `ũ = G.continuousRep a b u`. -/
theorem absolutelyContinuousOnInterval_norm_sq (hab : a < b) (h : G.MemW a b p q u w) :
    AbsolutelyContinuousOnInterval (fun t => ‖G.continuousRep a b u t‖ ^ 2) a b :=
  absolutelyContinuousOnInterval_of_sub_eq_integral hab.le (h.integrableOn_apply.const_mul 2)
    fun _ hs _ ht => h.norm_continuousRep_sq_sub_eq hab hs ht

/-- **Product rule, a.e. form**: `d/dt ‖ũ t‖² = 2 ⟨w t, u t⟩` for a.e. `t ∈ (a, b)`,
`ũ = G.continuousRep a b u`. -/
theorem ae_hasDerivAt_norm_sq (hab : a < b) (h : G.MemW a b p q u w) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (fun t => ‖G.continuousRep a b u t‖ ^ 2) (2 * w t (u t)) t :=
  (ae_restrict_iff' measurableSet_Ioo).2 <| ae_hasDerivAt_of_sub_eq_integral
    (h.integrableOn_apply.const_mul 2) fun _ hs _ ht =>
      h.norm_continuousRep_sq_sub_eq hab hs ht

/-- **Product rule, weak form**: on `(a, b)`, the weak derivative of `t ↦ ‖ι (u t)‖²` is
`t ↦ 2 ⟨w t, u t⟩`. -/
theorem hasWeakLineDeriv_norm_sq (hab : a < b) (h : G.MemW a b p q u w) :
    HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t => ‖G.ι (u t)‖ ^ 2) 1
      (fun t => 2 * w t (u t)) := by
  have hc : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hP := hasWeakLineDeriv_intervalIntegral (Ω := ⟨Ioo a b, isOpen_Ioo⟩) isPreconnected_Ioo hc
    (IntegrableOn.locallyIntegrableOn (h.integrableOn_apply.const_mul 2))
  have hC : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun _ => ‖G.continuousRep a b u ((a + b) / 2)‖ ^ 2) 1 0 :=
    (hasWeakLineDeriv_of_contDiffOn contDiffOn_const 1).congr_ae EventuallyEq.rfl
      (Eventually.of_forall fun t => by simp)
  refine (hC.add hP).congr_ae ?_ (Eventually.of_forall fun t => by simp)
  filter_upwards [h.continuousRep_ae_eq hab, ae_restrict_mem measurableSet_Ioo] with t ht htI
  simp only [Pi.add_apply]
  rw [← ht, ← h.norm_continuousRep_sq_sub_eq hab (Ioo_subset_Icc_self hc)
    (Ioo_subset_Icc_self htI)]
  ring

/-- **Integration by parts on a Gelfand triple** (the polarised energy identity): for
`G.MemW a b p q u₁ w₁`, `G.MemW a b p q u₂ w₂`, `p, q` conjugate, and `s, t ∈ [a, b]`,
`⟪ũ₁ t, ũ₂ t⟫ = ⟪ũ₁ s, ũ₂ s⟫ + ∫_s^t (⟨w₁, u₂⟩ + ⟨w₂, u₁⟩)`, `ũᵢ = G.continuousRep a b uᵢ`. -/
theorem inner_continuousRep_eq (hab : a < b)
    (h₁ : G.MemW a b p q u₁ w₁) (h₂ : G.MemW a b p q u₂ w₂) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    ⟪G.continuousRep a b u₁ t, G.continuousRep a b u₂ t⟫ =
      ⟪G.continuousRep a b u₁ s, G.continuousRep a b u₂ s⟫ +
        ∫ τ in s..t, (w₁ τ (u₂ τ) + w₂ τ (u₁ τ)) := by
  have hadd := h₁.add h₂
  have hsub := h₁.sub h₂
  have hc₁ := h₁.continuousOn_continuousRep hab
  have hc₂ := h₂.continuousOn_continuousRep hab
  have eadd : EqOn (G.continuousRep a b (u₁ + u₂))
      (G.continuousRep a b u₁ + G.continuousRep a b u₂) (Icc a b) :=
    G.eqOn_continuousRep hab (hc₁.add hc₂) <| by
      filter_upwards [h₁.continuousRep_ae_eq hab, h₂.continuousRep_ae_eq hab]
        with τ e₁ e₂
      simp only [Pi.add_apply, map_add, e₁, e₂]
  have esub : EqOn (G.continuousRep a b (u₁ - u₂))
      (G.continuousRep a b u₁ - G.continuousRep a b u₂) (Icc a b) :=
    G.eqOn_continuousRep hab (hc₁.sub hc₂) <| by
      filter_upwards [h₁.continuousRep_ae_eq hab, h₂.continuousRep_ae_eq hab]
        with τ e₁ e₂
      simp only [Pi.sub_apply, map_sub, e₁, e₂]
  have Eadd := hadd.norm_continuousRep_sq_eq hab hs ht
  have Esub := hsub.norm_continuousRep_sq_eq hab hs ht
  rw [eadd ht, eadd hs, Pi.add_apply, Pi.add_apply, norm_add_sq_real, norm_add_sq_real] at Eadd
  rw [esub ht, esub hs, Pi.sub_apply, Pi.sub_apply, norm_sub_sq_real, norm_sub_sq_real] at Esub
  have hI : (∫ τ in s..t, (w₁ + w₂) τ ((u₁ + u₂) τ)) - ∫ τ in s..t, (w₁ - w₂) τ ((u₁ - u₂) τ) =
      2 * ∫ τ in s..t, (w₁ τ (u₂ τ) + w₂ τ (u₁ τ)) := by
    rw [← intervalIntegral.integral_sub (hadd.intervalIntegrable_apply hs ht)
      (hsub.intervalIntegrable_apply hs ht), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub, add_apply, sub_apply]
    ring
  linarith

end MemW

end GelfandTriple

end PDEResLib
