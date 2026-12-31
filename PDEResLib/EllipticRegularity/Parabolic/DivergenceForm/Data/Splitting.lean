import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.Source
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Data.SupBound
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Cylinder

/-!
# Particular solutions bounded by the data

On every backward cylinder `Q_R(z)` the equation `∂ₜv − ∇·(A ∇v) + b·∇v = f − ∇·F` has a solution
that is bounded by the size of the data. The difference of any solution and this particular solution
solves the equation without data, so that the regularity theorems for the equation without data
extend to the equation with data.

## Main definitions

* `parabolicDataNorm`: the size `R^{1 − (d+2)/s} ‖F‖_{L^s(Q_R(z))} + R^{2 − (d+2)/q}
  ‖f‖_{L^q(Q_R(z))}` of the data.

## Main results

* `parabolicDataNorm_le`: the size of the data on small cylinders.
* `exists_ae_abs_le_of_hasInitialValue_zero`: the bound of solutions on the whole space with initial
  value zero.
* `exists_isWeakSolution_abs_le_dataNorm`: the particular solution.

## Implementation notes

The coefficients are extended by `lam • id` and by zero to the whole space, and the particular
solution is the solution of the Cauchy problem on the whole space with initial value zero.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-! ### The size of the data -/

/-- The size `R^{1 − (d+2)/s} ‖F‖_{L^s(Q_R(z))} + R^{2 − (d+2)/q} ‖f‖_{L^q(Q_R(z))}` of the
data. -/
def parabolicDataNorm (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (q s : ℝ≥0)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ) : ℝ :=
  R ^ (1 - ((d : ℝ) + 2) / s) * (eLpNorm F s (volume.restrict (cylinder z R))).toReal +
    R ^ (2 - ((d : ℝ) + 2) / q) * (eLpNorm f q (volume.restrict (cylinder z R))).toReal

/-- The power `min (1 − (d+2)/s) (2 − (d+2)/q)` of the radius in the size of the data. -/
def parabolicDataExponent (d : ℕ+) (q s : ℝ≥0) : ℝ :=
  min (1 - ((d : ℝ) + 2) / s) (2 - ((d : ℝ) + 2) / q)

variable {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q s : ℝ≥0}
  {z : ℝ × EuclideanSpace ℝ (Fin d)} {R : ℝ}

/-- The exponent of the data is positive for `s > d + 2` and `q > (d + 2)/2`. -/
theorem parabolicDataExponent_pos (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) :
    0 < parabolicDataExponent d q s := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  refine lt_min (sub_pos.2 ((div_lt_one (by linarith)).2 hds)) (sub_pos.2 ?_)
  exact (div_lt_iff₀ (by linarith)).2 hdq

/-- The size of the data is nonnegative. -/
theorem parabolicDataNorm_nonneg (hR : 0 ≤ R) : 0 ≤ parabolicDataNorm f F q s z R := by
  unfold parabolicDataNorm
  positivity

/-- The size of zero data is zero. -/
@[simp] theorem parabolicDataNorm_zero : parabolicDataNorm (d := d) 0 0 q s z R = 0 := by
  simp [parabolicDataNorm]

/-- **The size of the data on a small cylinder** `Q_r(w) ⊆ Q_R(z)` is at most `(r/R)^β` times the
size on the large cylinder. -/
theorem parabolicDataNorm_le {w : ℝ × EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (h : cylinder w r ⊆ cylinder z R) (hf : MemLp f q (volume.restrict (cylinder z R)))
    (hF : MemLp F s (volume.restrict (cylinder z R))) :
    parabolicDataNorm f F q s w r ≤
      (r / R) ^ parabolicDataExponent d q s * parabolicDataNorm f F q s z R := by
  have hR : 0 < R := hr.trans_le hrR
  have h1 := ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono h le_rfl))
  have h2 := ENNReal.toReal_mono hF.eLpNorm_ne_top
    (eLpNorm_mono_measure F (Measure.restrict_mono h le_rfl))
  have key {γ : ℝ} (hγ : parabolicDataExponent d q s ≤ γ) :
      r ^ γ ≤ (r / R) ^ parabolicDataExponent d q s * R ^ γ := by
    have h3 : r ^ γ = (r / R) ^ γ * R ^ γ := by
      rw [← Real.mul_rpow (by positivity) hR.le, div_mul_cancel₀ _ hR.ne']
    rw [h3]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hR).2 hrR) hγ) (by positivity)
  unfold parabolicDataNorm
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul (key (min_le_left _ _)) h2 ENNReal.toReal_nonneg (by positivity))
    (mul_le_mul (key (min_le_right _ _)) h1 ENNReal.toReal_nonneg (by positivity))

/-! ### The solution with initial value zero -/

/-- **The bound by the data for solutions** on the whole space with initial value zero, for data
that vanishes outside a set of measure at most `m R^{d+2}`. -/
theorem exists_ae_abs_le_of_hasInitialValue_zero (d : ℕ+) {q s : ℝ≥0} (hq : 2 ≤ q)
    (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) {lam : ℝ} (hlam : 0 < lam) (κ m : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (Lam B R N : ℝ)
      (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))), IsWeakSolution T₀ T₁ ⊤ A b f F u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b → HasInitialValue T₀ T₁ ⊤ u 0 →
      0 < R → T₁ - T₀ = R ^ 2 → B * R ≤ κ → (∀ z ∉ Q, f z = 0 ∧ F z = 0) →
      volume.restrict (Ioo T₀ T₁ ×ˢ univ) Q ≤ ENNReal.ofReal (m * R ^ ((d : ℝ) + 2)) →
      MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) →
      MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) →
      MemLp f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) →
      MemLp F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) → 0 ≤ N →
      R ^ (1 - ((d : ℝ) + 2) / s) *
        (eLpNorm F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal ≤ N →
      R ^ (2 - ((d : ℝ) + 2) / q) *
        (eLpNorm f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal ≤ N →
      ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ univ), |u z| ≤ C * N := by
  obtain ⟨C, hC, h⟩ := exists_ae_le_of_hasInitialValue_zero d hq hdq hds hlam κ m
  refine ⟨C, hC, fun T₀ T₁ A b F f u Du Lam B R N Q hu hA hi hR hTR hκ hQ hQm hf2 hF2 hf hF hN hNF
    hNf ↦ ?_⟩
  have hi' : HasInitialValue T₀ T₁ ⊤ (-u) 0 := by simpa using hi.neg
  have h1 (n : ℕ) : ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ univ),
      |u z| ≤ C * (N + 1 / ((n : ℝ) + 1)) := by
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 := h T₀ T₁ A b F f u Du Lam B R (N + 1 / ((n : ℝ) + 1)) Q hu.isWeakSubsolution hA hi hR
      hTR hκ hQ hQm hf2 hF2 hf hF (by positivity) (by linarith) (by linarith)
    have h3 := h T₀ T₁ A b (-F) (-f) (-u) (-Du) Lam B R (N + 1 / ((n : ℝ) + 1)) Q
      hu.neg.isWeakSubsolution hA hi' hR hTR hκ (fun z hz ↦ by simp [hQ z hz]) hQm hf2.neg hF2.neg
      hf.neg hF.neg (by positivity) (by rw [eLpNorm_neg]; linarith) (by rw [eLpNorm_neg]; linarith)
    filter_upwards [h2, h3] with z h4 h5
    rw [Pi.neg_apply] at h5
    exact abs_le.2 ⟨by linarith, h4⟩
  filter_upwards [ae_all_iff.2 h1] with z hz
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add N |>.const_mul C
  rw [add_zero] at h2
  exact ge_of_tendsto' h2 hz

/-- Elliptic coefficients on an open set, extended to a time strip. -/
private theorem IsEllipticCoeff.extend {T₀ T₁ lam Lam B : ℝ}
    {Q : Opens (ℝ × EuclideanSpace ℝ (Fin d))}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsEllipticCoeff Q lam Lam B A b) :
    ∃ A' b', IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam (max lam Lam) B A' b' ∧
      A =ᵐ[volume.restrict (Q : Set (ℝ × EuclideanSpace ℝ (Fin d)))] A' ∧
      b =ᵐ[volume.restrict (Q : Set (ℝ × EuclideanSpace ℝ (Fin d)))] b' := by
  classical
  have hm : MeasurableSet (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))) := Q.isOpen.measurableSet
  have hsplit {p : ℝ × EuclideanSpace ℝ (Fin d) → Prop}
      (h1 : ∀ᵐ z ∂volume.restrict (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))), p z)
      (h2 : ∀ z ∉ Q, p z) :
      ∀ᵐ z ∂volume.restrict ((timeCylinder T₀ T₁ ⊤ : Opens (ℝ × EuclideanSpace ℝ (Fin d))) :
        Set (ℝ × EuclideanSpace ℝ (Fin d))), p z := by
    refine ae_restrict_of_ae ?_
    filter_upwards [(ae_restrict_iff' hm).1 h1] with z hz
    by_cases hzQ : z ∈ Q
    · exact hz hzQ
    · exact h2 z hzQ
  refine ⟨(Q : Set (ℝ × EuclideanSpace ℝ (Fin d))).piecewise A fun _ ↦
      lam • ContinuousLinearMap.id ℝ _,
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))).piecewise b fun _ ↦ 0,
    ⟨h.lam_pos, ?_, hsplit ?_ ?_, hsplit ?_ ?_, ?_, hsplit ?_ ?_, h.bound_nonneg⟩, ?_, ?_⟩
  · exact (AEStronglyMeasurable.piecewise hm.nullMeasurableSet h.aestronglyMeasurable
      aestronglyMeasurable_const).restrict
  · filter_upwards [h.lower, ae_restrict_mem hm] with z hz hzQ
    rwa [piecewise_eq_of_mem _ _ _ hzQ]
  · intro z hz ξ
    rw [piecewise_eq_of_notMem _ _ _ hz]
    simp [real_inner_smul_left]
  · filter_upwards [h.upper, ae_restrict_mem hm] with z hz hzQ
    rw [piecewise_eq_of_mem _ _ _ hzQ]
    exact hz.trans (le_max_right _ _)
  · intro z hz
    rw [piecewise_eq_of_notMem _ _ _ hz, norm_smul, Real.norm_of_nonneg h.lam_pos.le]
    exact (mul_le_of_le_one_right h.lam_pos.le ContinuousLinearMap.norm_id_le).trans
      (le_max_left _ _)
  · exact (AEStronglyMeasurable.piecewise hm.nullMeasurableSet h.aestronglyMeasurable_drift
      aestronglyMeasurable_const).restrict
  · filter_upwards [h.drift_le, ae_restrict_mem hm] with z hz hzQ
    rwa [piecewise_eq_of_mem _ _ _ hzQ]
  · intro z hz
    rw [piecewise_eq_of_notMem _ _ _ hz, norm_zero]
    exact h.bound_nonneg
  · exact (piecewise_ae_eq_restrict hm.nullMeasurableSet).symm
  · exact (piecewise_ae_eq_restrict hm.nullMeasurableSet).symm

/-- The restriction of the measure on a time strip to a cylinder. -/
theorem restrict_strip_restrict {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
    {T₀ T₁ : ℝ} {Ω : Opens E} [SecondCountableTopology E] :
    (volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set E))).restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) =
      volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) := by
  rw [Measure.restrict_restrict (timeCylinder T₀ T₁ Ω).isOpen.measurableSet, inter_eq_left.2]
  exact prod_mono Subset.rfl (subset_univ _)

/-- **Extension of a problem to the whole space.** Square integrable data on `Q_R(z)` is extended by
zero. The solution `v` on the whole space with initial value zero, for extended coefficients, solves
the original equation on `Q_R(z)`. -/
theorem exists_isWeakSolution_extension {A : ℝ × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {lam Lam B : ℝ} (hR : 0 < R)
    (hA : IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b)
    (hf : MemLp f 2 (volume.restrict (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R))))
    (hF : MemLp F 2 (volume.restrict (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)))) :
    ∃ A' b' v Dv, IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 ⊤) lam (max lam Lam) B A' b' ∧
      IsWeakSolution (z.1 - R ^ 2) z.1 ⊤ A' b'
        ((timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R) : Set _).indicator f)
        ((timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R) : Set _).indicator F) v Dv ∧
      HasInitialValue (z.1 - R ^ 2) z.1 ⊤ v 0 ∧
      IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b f F v Dv := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact d.pos :
      0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
  set T₀ := z.1 - R ^ 2 with hT₀
  have hT : T₀ < z.1 := sub_lt_self _ (pow_pos hR 2)
  set Q := timeCylinder T₀ z.1 (openBall z.2 R) with hQ
  have hm : MeasurableSet (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))) := Q.isOpen.measurableSet
  have hr := restrict_strip_restrict (T₀ := T₀) (T₁ := z.1) (Ω := openBall z.2 R)
  obtain ⟨A', b', hA', hAA, hbb⟩ := hA.extend (T₀ := T₀) (T₁ := z.1)
  obtain ⟨v, Dv, hv, -, hi⟩ := exists_isWeakSolution_of_data (Ω := ⊤)
    (f := (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))).indicator f)
    (F := (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))).indicator F) (u₀ := 0) univ_nonempty hT hA'
    ((memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (by
      change MemLp f 2 ((volume.restrict (Ioo T₀ z.1 ×ˢ univ)).restrict _)
      rwa [hr]))
    ((memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (by
      change MemLp F 2 ((volume.restrict (Ioo T₀ z.1 ×ˢ univ)).restrict _)
      rwa [hr])) MemLp.zero
  refine ⟨A', b', v, Dv, hA', hv, hi, ?_⟩
  have h1 := (hv.mono le_rfl le_rfl (le_top : openBall z.2 R ≤ ⊤)).congr_coeff hAA hbb
  refine ⟨h1.1, fun φ ↦ (h1.2 φ).trans (setIntegral_congr_fun hm fun y hy ↦ ?_)⟩
  rw [indicator_of_mem hy f, indicator_of_mem hy F]

/-- **The particular solution**: on the cylinder `Q_R(z)` the equation
`∂ₜv − ∇·(A ∇v) + b·∇v = f − ∇·F` with `f ∈ L^q`, `F ∈ L^s`, `q ≥ 2`, `q > (d + 2)/2`, `s > d + 2`
has a weak solution with
`|v| ≤ C (R^{1 − (d+2)/s} ‖F‖_{L^s(Q_R(z))} + R^{2 − (d+2)/q} ‖f‖_{L^q(Q_R(z))})`. -/
theorem exists_isWeakSolution_abs_le_dataNorm (d : ℕ+) {q s : ℝ≥0} (hq : 2 ≤ q)
    (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) {lam : ℝ} (hlam : 0 < lam) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (Lam B : ℝ), 0 < R →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → MemLp f q (volume.restrict (cylinder z R)) →
      MemLp F s (volume.restrict (cylinder z R)) →
      ∃ (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
        (Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b f F v Dv ∧
        ∀ᵐ y ∂volume.restrict (cylinder z R), |v y| ≤ C * parabolicDataNorm f F q s z R := by
  obtain ⟨C, hC, h⟩ := exists_ae_abs_le_of_hasInitialValue_zero d hq hdq hds hlam κ
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  refine ⟨C, hC, fun z R A b F f Lam B hR hA hκ hf hF ↦ ?_⟩
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hs2 : 2 ≤ s := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  set T₀ := z.1 - R ^ 2 with hT₀
  set Q := timeCylinder T₀ z.1 (openBall z.2 R) with hQ
  have hQs : (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))) ⊆ Ioo T₀ z.1 ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  have hm : MeasurableSet (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))) := Q.isOpen.measurableSet
  rw [restrict_cylinder, ← hT₀, ← hQ] at hf hF ⊢
  have hr := restrict_strip_restrict (T₀ := T₀) (T₁ := z.1) (Ω := openBall z.2 R)
  have hfin : IsFiniteMeasure (volume.restrict (Q : Set (ℝ × EuclideanSpace ℝ (Fin d)))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (volume_cylinder_ne_top _ _ _ _).lt_top⟩
  have hvol : volume (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ ((d : ℝ) + 2)) := by
    change (volume.prod volume) (Ioo T₀ z.1 ×ˢ ball z.2 R) ≤ _
    rw [Measure.prod_prod, Real.volume_Ioo, hT₀, sub_sub_cancel,
      Measure.addHaar_ball volume _ hR.le, finrank_euclideanSpace_fin, Real.rpow_add hR,
      Real.rpow_natCast, Real.rpow_two, mul_comm (volume.real _),
      ENNReal.ofReal_mul (by positivity), ofReal_measureReal measure_ball_lt_top.ne,
      ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_comm (ENNReal.ofReal (R ^ 2))]
  have hf2 := hf.mono_exponent (by exact_mod_cast hq : (2 : ℝ≥0∞) ≤ q)
  have hF2 := hF.mono_exponent (by exact_mod_cast hs2 : (2 : ℝ≥0∞) ≤ s)
  obtain ⟨A', b', v, Dv, hA', hv, hi, hvQ⟩ := exists_isWeakSolution_extension hR hA hf2 hF2
  set f' := (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))).indicator f
  set F' := (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))).indicator F
  have hf' : MemLp f' q (volume.restrict (Ioo T₀ z.1 ×ˢ univ)) :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (by rwa [hr])
  have hF' : MemLp F' s (volume.restrict (Ioo T₀ z.1 ×ˢ univ)) :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (by rwa [hr])
  have hf2' : MemLp f' 2 (volume.restrict (Ioo T₀ z.1 ×ˢ univ)) :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (by rwa [hr])
  have hF2' : MemLp F' 2 (volume.restrict (Ioo T₀ z.1 ×ˢ univ)) :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (by rwa [hr])
  have hN : 0 ≤ parabolicDataNorm f F q s z R := parabolicDataNorm_nonneg hR.le
  have hN1 : 0 ≤ R ^ (1 - ((d : ℝ) + 2) / s) *
      (eLpNorm F s (volume.restrict (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))))).toReal := by
    positivity
  have hN2 : 0 ≤ R ^ (2 - ((d : ℝ) + 2) / q) *
      (eLpNorm f q (volume.restrict (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))))).toReal := by
    positivity
  have hNe : parabolicDataNorm f F q s z R = R ^ (1 - ((d : ℝ) + 2) / s) *
      (eLpNorm F s (volume.restrict (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))))).toReal +
      R ^ (2 - ((d : ℝ) + 2) / q) *
        (eLpNorm f q (volume.restrict (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))))).toReal := by
    rw [parabolicDataNorm, restrict_cylinder]
  have hbd := h T₀ z.1 A' b' F' f' v Dv (max lam Lam) B R (parabolicDataNorm f F q s z R)
    (Q : Set _) hv hA' hi hR (sub_sub_cancel _ _) hκ
    (fun y hy ↦ ⟨indicator_of_notMem hy f, indicator_of_notMem hy F⟩)
    ((Measure.restrict_apply_le _ _).trans hvol) hf2' hF2' hf' hF' hN
    (by rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet, hr, hNe]; linarith)
    (by rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet, hr, hNe]; linarith)
  exact ⟨v, Dv, hvQ, ae_restrict_of_ae_restrict_of_subset hQs hbd⟩

end EllipticRegularity.Parabolic
