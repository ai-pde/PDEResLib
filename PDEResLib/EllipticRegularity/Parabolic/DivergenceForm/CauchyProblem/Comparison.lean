import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.Existence
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Nash.GlobalEnergy

/-!
# Comparison and uniqueness for the Cauchy problem

Weak solutions of `∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ` in `L²(H¹)` are determined by their
initial value in `L²(ℝᵈ)`, and estimates of the initial value hold at all later times.

## Main results

* `IsWeakSubsolution.ae_eLpNorm_posPart_le`: `‖(u(t) − k)₊‖₂ ≤ ‖(f − k)₊‖₂` for `k ≥ 0`.
* `IsWeakSubsolution.ae_le_of_initial_le`: the **maximum principle** for the Cauchy problem.
* `IsWeakSolution.ae_eq_of_hasInitialValue`: **uniqueness** for the Cauchy problem.
* `IsWeakSubsolution.ae_lintegral_le`: `∫ u₊(t) ≤ ∫ f₊`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- The times after `T₀` accumulate at `T₀`, also outside null sets. -/
theorem neBot_nhds_inf_ae {T₀ T₁ : ℝ} (h : T₀ < T₁) :
    (𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁))).NeBot := by
  refine inf_neBot_iff.2 fun {s} hs {s'} hs' ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  have h1 : 0 < volume (Ioo T₀ (min T₁ (T₀ + ε))) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
    exact lt_min h (by linarith)
  have h2 : (ae (volume.restrict (Ioo T₀ (min T₁ (T₀ + ε))))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact h1.ne'
  obtain ⟨t, ht1, ht2⟩ := ((ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo_right (min_le_left T₁ (T₀ + ε))) hs').and
      (ae_restrict_mem measurableSet_Ioo)).exists
  refine ⟨t, hball ?_, ht1⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht2.1)]
  linarith [ht2.2.trans_le (min_le_right T₁ (T₀ + ε))]

/-- Times in a set of full measure, before a given time, are eventually reached at `T₀`. -/
theorem eventually_mem_and_le {T₀ T₁ t : ℝ} (ht : T₀ < t) {S : Set ℝ}
    (hS : ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁), s ∈ S) :
    ∀ᶠ s in 𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁)), s ∈ S ∧ s ≤ t := by
  have h1 : ∀ᶠ s in 𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁)), s ∈ S := hS.filter_mono inf_le_right
  have h2 : ∀ᶠ s in 𝓝 T₀, s ≤ t := Iic_mem_nhds ht
  exact h1.and (h2.filter_mono inf_le_left)

/-- A property of almost every point on almost every slice holds almost everywhere on the
product. -/
theorem ae_prod_of_ae_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite ν] {p : X × Y → Prop} (hp : NullMeasurableSet {z | p z} (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p (x, y)) : ∀ᵐ z ∂μ.prod ν, p z := by
  have h1 := hp.compl.toMeasurable_ae_eq
  have h2 : (μ.prod ν) (toMeasurable (μ.prod ν) {z | p z}ᶜ) = 0 := by
    rw [Measure.measure_prod_null (measurableSet_toMeasurable _ _)]
    filter_upwards [h, Measure.ae_ae_of_ae_prod h1] with x h3 h4
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h3, h4] with y h5 h6 h7
    exact h6.1 h7 h5
  rw [measure_toMeasurable] at h2
  exact h2

variable {d : ℕ+} {T₀ T₁ lam Lam B : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {Du Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {f g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Linear combinations of initial values. -/
theorem HasInitialValue.add_const_mul (h : HasInitialValue T₀ T₁ ⊤ u f)
    (h' : HasInitialValue T₀ T₁ ⊤ v g) (c : ℝ)
    (hu : MemL2H1 T₀ T₁ ⊤ u Du) (hv : MemL2H1 T₀ T₁ ⊤ v Dv)
    (hg : MemLp g 2 volume) :
    HasInitialValue T₀ T₁ ⊤ (fun z ↦ u z + c * v z) fun x ↦ f x + c * g x := by
  have h1 := Tendsto.add h (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |c|) h'
    (Or.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ ↦ zero_le) ?_
  refine (inf_le_right : 𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁)) ≤ _) ?_
  filter_upwards [ae_memLp_slice hu.memLp, ae_memLp_slice hv.memLp] with t h2 h3
  simp only [Opens.coe_top, Measure.restrict_univ] at h2 h3 ⊢
  have e : (fun x ↦ u (t, x) + c * v (t, x) - (f x + c * g x)) =
      (fun x ↦ u (t, x) - f x) + fun x ↦ c * (v (t, x) - g x) := by
    ext x
    simp only [Pi.add_apply]
    ring
  rw [e]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((h3.sub hg).aestronglyMeasurable.const_mul c) (.of_forall fun x ↦ ?_) 2
  rw [norm_mul, Real.norm_eq_abs]
  rfl

/-- The initial value of `−u`. -/
theorem HasInitialValue.neg (h : HasInitialValue T₀ T₁ ⊤ u f) :
    HasInitialValue T₀ T₁ ⊤ (-u) (-f) := by
  refine h.congr fun t ↦ ?_
  rw [← eLpNorm_neg]
  congr 1
  ext x
  simp only [Pi.neg_apply]
  ring

/-- **The truncations of a subsolution** are bounded in `L²` by those of the initial value. -/
theorem IsWeakSubsolution.ae_eLpNorm_posPart_le (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), eLpNorm (fun x ↦ max (u (t, x) - k) 0) 2 volume ≤
      eLpNorm (fun x ↦ max (f x - k) 0) 2 volume := by
  obtain ⟨S, hS, hST, hSi, hle⟩ := h.exists_forall_global_sq_sub_le hA hk
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice h.1.memLp
  set S' := S ∩ {t | MemLp (fun x ↦ u (t, x)) 2 volume}
  have hS' : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S' := hS.and hslice
  have hpm {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : MemLp w 2 volume) :
      AEStronglyMeasurable (fun x ↦ max (w x - k) 0) volume :=
    (hw.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  filter_upwards [hS'] with t₂ h2
  have hT : T₀ < t₂ := (hST h2.1).1
  have := neBot_nhds_inf_ae (hT.trans (hST h2.1).2)
  have hlim := (Tendsto.const_add (eLpNorm (fun x ↦ max (f x - k) 0) 2 volume) hi)
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_mem_and_le hT hS'] with t₁ h1
  simp only [Opens.coe_top, Measure.restrict_univ]
  have h3 : eLpNorm (fun x ↦ max (u (t₂, x) - k) 0) 2 volume ≤
      eLpNorm (fun x ↦ max (u (t₁, x) - k) 0) 2 volume := by
    have e (t : ℝ) (ht : t ∈ S') : eLpNorm (fun x ↦ max (u (t, x) - k) 0) 2 volume ^ 2 =
        ENNReal.ofReal (∫ x, max (u (t, x) - k) 0 ^ 2) := by
      rw [eLpNorm_two_sq (hpm ht.2), ofReal_integral_eq_lintegral_ofReal (hSi t ht.1)
        (.of_forall fun x ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_of_nonneg (le_max_right _ _), ENNReal.ofReal_pow (le_max_right _ _)]
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [e t₂ h2, e t₁ h1.1]
    refine ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right ?_).trans
      (hle t₁ h1.1.1 t₂ h2.1 h1.2))
    exact mul_nonneg (by linarith [hA.lam_pos]) (integral_nonneg fun z ↦ sq_nonneg _)
  refine h3.trans ?_
  have h4 : eLpNorm (fun x ↦ max (u (t₁, x) - k) 0 - max (f x - k) 0) 2 volume ≤
      eLpNorm (fun x ↦ u (t₁, x) - f x) 2 volume := by
    refine eLpNorm_mono ((hpm h1.1.2).sub (hpm hf)) fun x ↦ ?_
    have := abs_max_sub_max_le_abs (u (t₁, x) - k) (f x - k) 0
    rwa [sub_sub_sub_cancel_right] at this
  have e2 : (fun x ↦ max (u (t₁, x) - k) 0) = (fun x ↦ max (f x - k) 0) +
      fun x ↦ max (u (t₁, x) - k) 0 - max (f x - k) 0 := by
    ext x
    simp
  rw [e2]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl h4)

/-- **The maximum principle for the Cauchy problem**: if `f ≤ k` with `k ≥ 0`, then `u ≤ k`. -/
theorem IsWeakSubsolution.ae_le_of_initial_le (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) {k : ℝ} (hk : 0 ≤ k) (hfk : ∀ᵐ x, f x ≤ k) :
    ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))), u z ≤ k := by
  have h0 : eLpNorm (fun x ↦ max (f x - k) 0) 2 volume = 0 := by
    rw [eLpNorm_congr_ae (g := 0) (hfk.mono fun x hx ↦ by simpa using hx), eLpNorm_zero]
  have hm : NullMeasurableSet {z | u z ≤ k} ((volume.restrict (Ioo T₀ T₁)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    have h1 := h.1.memLp.aestronglyMeasurable
    rw [restrict_timeCylinder, Opens.coe_top, Measure.restrict_univ] at h1
    exact nullMeasurableSet_le h1.aemeasurable aemeasurable_const
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  refine ae_prod_of_ae_ae hm ?_
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice h.1.memLp
  filter_upwards [h.ae_eLpNorm_posPart_le hA hf hi hk, hslice] with t h1 h2
  rw [h0, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff two_ne_zero] at h1
  filter_upwards [h1] with x hx
  simpa using hx

/-- **Positivity**: a solution with nonnegative initial value is nonnegative. -/
theorem IsWeakSolution.ae_nonneg (h : IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) (hf0 : ∀ᵐ x, 0 ≤ f x) :
    ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))), 0 ≤ u z := by
  have h1 := (show IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 (-u) (-Du) by
    simpa using h.neg.isWeakSubsolution).ae_le_of_initial_le hA hf.neg hi.neg le_rfl
      (hf0.mono fun x hx ↦ by simpa using hx)
  exact h1.mono fun z hz ↦ by simpa using hz

/-- **Uniqueness for the Cauchy problem**: two weak solutions in `L²(H¹)` with the same initial
value are equal almost everywhere. -/
theorem IsWeakSolution.ae_eq_of_hasInitialValue (h : IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (h' : IsWeakSolution T₀ T₁ ⊤ A 0 0 0 v Dv)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) (hi' : HasInitialValue T₀ T₁ ⊤ v f) :
    u =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))))] v := by
  have h0 (x : EuclideanSpace ℝ (Fin d)) : f x + -1 * f x = 0 := by ring
  have h1 := (h.add_const_mul h' hA (-1)).ae_nonneg hA (f := fun _ ↦ 0) .zero
    (by simpa only [h0] using hi.add_const_mul hi' (-1) h.1 h'.1 hf) (by simp)
  have h2 := (h'.add_const_mul h hA (-1)).ae_nonneg hA (f := fun _ ↦ 0) .zero
    (by simpa only [h0] using hi'.add_const_mul hi (-1) h'.1 h.1 hf) (by simp)
  filter_upwards [h1, h2] with z h3 h4
  linarith

/-- The square of the `L²` norm is the sum of those of the positive and negative parts. -/
theorem eLpNorm_sq_eq_add_posPart {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : MemLp w 2 volume) :
    eLpNorm w 2 volume ^ 2 = eLpNorm (fun x ↦ max (w x - 0) 0) 2 volume ^ 2 +
      eLpNorm (fun x ↦ max (-w x - 0) 0) 2 volume ^ 2 := by
  have h1 : AEStronglyMeasurable (fun x ↦ max (w x - 0) 0) volume :=
    (hw.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  have h2 : AEStronglyMeasurable (fun x ↦ max (-w x - 0) 0) volume :=
    (hw.aestronglyMeasurable.neg.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  rw [eLpNorm_two_sq hw.aestronglyMeasurable, eLpNorm_two_sq h1, eLpNorm_two_sq h2,
    ← lintegral_add_left' (h1.eNorm.pow_const _)]
  refine lintegral_congr fun x ↦ ?_
  simp only [sub_zero]
  rcases le_total 0 (w x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    simp
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
    simp

/-- **The square integral is nonincreasing**: `‖u(t)‖₂ ≤ ‖f‖₂` for almost every `t`. -/
theorem IsWeakSolution.ae_eLpNorm_le (h : IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) :
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), eLpNorm (fun x ↦ u (t, x)) 2 volume ≤
      eLpNorm f 2 volume := by
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice h.1.memLp
  have h' : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 (-u) (-Du) := by
    simpa using h.neg.isWeakSubsolution
  filter_upwards [h.isWeakSubsolution.ae_eLpNorm_posPart_le hA hf hi le_rfl,
    h'.ae_eLpNorm_posPart_le hA hf.neg hi.neg le_rfl, hslice] with t h1 h2 h3
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [eLpNorm_sq_eq_add_posPart h3, eLpNorm_sq_eq_add_posPart hf]
  exact add_le_add (pow_le_pow_left h1 2) (pow_le_pow_left h2 2)

/-- The function `√(y₊² + δ²) − δ` at two points. -/
private theorem sqrt_posPart_le_add {δ : ℝ} (hδ : 0 < δ) (y y' : ℝ) :
    √(max y 0 ^ 2 + δ ^ 2) - δ ≤ √(max y' 0 ^ 2 + δ ^ 2) - δ +
      δ⁻¹ * ((|y - y'| + |y'|) * |y - y'|) := by
  set p := max y 0
  set q := max y' 0
  have hp : 0 ≤ p := le_max_right _ _
  have hq : 0 ≤ q := le_max_right _ _
  have h1 : p ≤ q + |y - y'| := by
    have := (abs_le.1 (abs_max_sub_max_le_abs y y' 0)).2
    linarith
  have h2 : q ≤ |y'| := max_le (le_abs_self _) (abs_nonneg _)
  have h3 : 0 ≤ |y - y'| := abs_nonneg _
  set m := |y - y'|
  set s := √(q ^ 2 + δ ^ 2)
  have hs : δ ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs2 : s ^ 2 = q ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  set e := δ⁻¹ * ((m + |y'|) * m) with he
  have he0 : 0 ≤ e := by positivity
  have h4 : √(p ^ 2 + δ ^ 2) ≤ s + e := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : δ * e = (m + |y'|) * m := by
      rw [he]
      field_simp
    have h6 : p ^ 2 ≤ (q + m) ^ 2 := pow_le_pow_left₀ hp h1 2
    have h7 : δ * e ≤ s * e := mul_le_mul_of_nonneg_right hs he0
    have h8 : q * m ≤ |y'| * m := mul_le_mul_of_nonneg_right h2 h3
    nlinarith [sq_nonneg e, mul_nonneg h3 h3]
  linarith

/-- The Cauchy–Schwarz inequality as a lower integral. -/
theorem lintegral_mul_le_eLpNorm_mul_eLpNorm_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w w' : X → ℝ} (hw : AEStronglyMeasurable w μ) (hw' : AEStronglyMeasurable w' μ) :
    ∫⁻ x, ‖w x‖ₑ * ‖w' x‖ₑ ∂μ ≤ eLpNorm w 2 μ * eLpNorm w' 2 μ := by
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hw hw'
  rw [eLpNorm_one_eq_lintegral_eNorm (hw.smul hw')] at h1
  simpa only [Pi.smul_apply', smul_eq_mul, eNorm_mul] using h1

/-- **The mass of the positive part** of a subsolution is at most that of the initial value. -/
theorem IsWeakSubsolution.ae_lintegral_le (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) :
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∫⁻ x, ENNReal.ofReal (u (t, x)) ≤
      ∫⁻ x, ENNReal.ofReal (f x) := by
  have hδ (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice h.1.memLp
  choose S hS hle using fun n : ℕ ↦ h.exists_forall_sqrt_posPart_le hA (hδ n)
  filter_upwards [ae_all_iff.2 hS, hslice, ae_restrict_mem measurableSet_Ioo] with t₂ h2 hm₂ hT
  refine lintegral_ofReal_le_of_forall_sqrt hm₂.aestronglyMeasurable.aemeasurable fun n ↦ ?_
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have := neBot_nhds_inf_ae (hT.1.trans hT.2)
  -- the limit `t₁ → T₀`
  have hlim : Tendsto (fun t ↦ (∫⁻ x, ENNReal.ofReal (f x)) + ENNReal.ofReal δ⁻¹ *
      ((eLpNorm (fun x ↦ u (t, x) - f x) 2 volume + eLpNorm f 2 volume) *
        eLpNorm (fun x ↦ u (t, x) - f x) 2 volume))
      (𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁))) (𝓝 (∫⁻ x, ENNReal.ofReal (f x))) := by
    have h3 : Tendsto (fun t ↦ eLpNorm (fun x ↦ u (t, x) - f x) 2 volume)
        (𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁))) (𝓝 0) := by simpa [HasInitialValue] using hi
    have h4 := ENNReal.Tendsto.mul (h3.add_const (eLpNorm f 2 volume))
      (Or.inr ENNReal.zero_ne_top) h3 (Or.inr (by simpa using hf.eLpNorm_ne_top))
    have h5 := Tendsto.const_add (∫⁻ x, ENNReal.ofReal (f x))
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal δ⁻¹) h4 (Or.inr ENNReal.ofReal_ne_top))
    simpa using h5
  refine ge_of_tendsto hlim ?_
  have hS' : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S n ∩ {t | MemLp (fun x ↦ u (t, x)) 2 volume} :=
    (hS n).and hslice
  filter_upwards [eventually_mem_and_le hT.1 hS'] with t₁ h1
  refine (hle n t₁ h1.1.1 t₂ (h2 n) h1.2).trans ?_
  have hd := h1.1.2.sub hf
  have hdm : AEMeasurable (fun x ↦ ‖u (t₁, x) - f x‖ₑ) volume := hd.aestronglyMeasurable.eNorm
  have hfm : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume := hf.aestronglyMeasurable.eNorm
  calc ∫⁻ x, ENNReal.ofReal (√(max (u (t₁, x)) 0 ^ 2 + δ ^ 2) - δ)
      ≤ ∫⁻ x, (ENNReal.ofReal (f x) + ENNReal.ofReal δ⁻¹ *
          ((‖u (t₁, x) - f x‖ₑ + ‖f x‖ₑ) * ‖u (t₁, x) - f x‖ₑ)) := by
        refine lintegral_mono fun x ↦ ?_
        have h3 := sqrt_posPart_le_add (hδ n) (u (t₁, x)) (f x)
        have h4 := (sqrt_posPart_facts (hδ n) (f x) 0).2.2.1
        refine (ENNReal.ofReal_le_ofReal (h3.trans (add_le_add h4 le_rfl))).trans ?_
        refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
        · rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
        · rw [ENNReal.ofReal_mul (inv_nonneg.2 (hδ n).le), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          simp only [← Real.norm_eq_abs, ofReal_norm]
          exact le_rfl
    _ = (∫⁻ x, ENNReal.ofReal (f x)) + ENNReal.ofReal δ⁻¹ *
          ∫⁻ x, (‖u (t₁, x) - f x‖ₑ + ‖f x‖ₑ) * ‖u (t₁, x) - f x‖ₑ := by
        rw [lintegral_add_left' hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
        have h5 : AEStronglyMeasurable (fun x ↦ ‖u (t₁, x) - f x‖ + ‖f x‖) volume :=
          hd.aestronglyMeasurable.norm.add hf.aestronglyMeasurable.norm
        have h6 := lintegral_mul_le_eLpNorm_mul_eLpNorm_two h5 hd.aestronglyMeasurable
        refine (lintegral_congr fun x ↦ ?_).trans_le (h6.trans (mul_le_mul' ?_ le_rfl))
        · have h7 : ‖‖u (t₁, x) - f x‖ + ‖f x‖‖ₑ = ‖u (t₁, x) - f x‖ₑ + ‖f x‖ₑ := by
            rw [Real.eNorm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
              ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
          rw [h7]
          rfl
        · have h8 : eLpNorm (fun x ↦ ‖u (t₁, x) - f x‖) 2 volume =
              eLpNorm (fun x ↦ u (t₁, x) - f x) 2 volume :=
            eLpNorm_norm _ hd.aestronglyMeasurable
          have h9 : eLpNorm (fun x ↦ ‖f x‖) 2 volume = eLpNorm f 2 volume :=
            eLpNorm_norm f hf.aestronglyMeasurable
          rw [← h8, ← h9]
          exact eLpNorm_add_le one_le_two

end EllipticRegularity.Parabolic
