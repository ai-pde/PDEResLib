import PDEResLib.EllipticRegularity.Elliptic.Boundary.Reflection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Reflection of weak solutions

A weak solution in `B ∩ H`, whose extension by zero is in `H¹(B)`, is extended to an odd function
with respect to an oblique reflection across the hyperplane `∂H`. The extension solves an equation
in divergence form with reflected coefficients, which are elliptic and satisfy at every point `z`
of the half-space the same Hölder condition as `A`, if the direction of the reflection is
conormal for `A(z)`.

## Main results

* `IsWeakSolution.reflectGlue`: the equation for the odd extension.
* `IsEllipticCoeff.reflectGlue`: the ellipticity of the reflected coefficients.
* `conormal_reflection_coeff`: the conormal reflection does not change the matrix at `z`.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped Distributions Topology ContDiff ENNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ℓ : E →L[ℝ] ℝ} {v : E} {c : ℝ}

/-- The adjoint of the linear part of the reflection. -/
def reflectionAdjoint (ℓ : E →L[ℝ] ℝ) (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.adjoint (reflectionLinear ℓ v)

/-- The defining property of the adjoint. -/
theorem inner_reflectionAdjoint (x y : E) :
    inner ℝ (reflectionAdjoint ℓ v x) y = inner ℝ x (reflectionLinear ℓ v y) :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The adjoint of the linear part is an involution. -/
theorem reflectionAdjoint_self (hv : ℓ v = 1) (x : E) :
    reflectionAdjoint ℓ v (reflectionAdjoint ℓ v x) = x :=
  ext_inner_right ℝ fun y ↦ by
    rw [inner_reflectionAdjoint, inner_reflectionAdjoint, reflectionLinear_self hv]

/-- The bound for the norm of the adjoint. -/
theorem norm_reflectionAdjoint_le (ℓ : E →L[ℝ] ℝ) (v : E) :
    ‖reflectionAdjoint ℓ v‖ ≤ reflectionBound ℓ v :=
  (LinearIsometryEquiv.norm_map _ _).trans_le (norm_reflectionLinear_le ℓ v)

/-- The reflected matrix `T A Tᵀ`. -/
def reflectCoeff (ℓ : E →L[ℝ] ℝ) (v : E) (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (reflectionLinear ℓ v).comp (A.comp (reflectionAdjoint ℓ v))

/-- The value of the reflected matrix. -/
theorem reflectCoeff_apply (A : E →L[ℝ] E) (x : E) :
    reflectCoeff ℓ v A x = reflectionLinear ℓ v (A (reflectionAdjoint ℓ v x)) := rfl

/-- The reflection of matrices is bounded. -/
theorem norm_reflectCoeff_le (A : E →L[ℝ] E) :
    ‖reflectCoeff ℓ v A‖ ≤ reflectionBound ℓ v ^ 2 * ‖A‖ := by
  have h0 : 0 ≤ reflectionBound ℓ v := zero_le_one.trans (one_le_reflectionBound ℓ v)
  calc ‖reflectCoeff ℓ v A‖ ≤ ‖reflectionLinear ℓ v‖ * (‖A‖ * ‖reflectionAdjoint ℓ v‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ reflectionBound ℓ v * (‖A‖ * reflectionBound ℓ v) := by
        gcongr
        exacts [norm_reflectionLinear_le ℓ v, norm_reflectionAdjoint_le ℓ v]
    _ = _ := by ring

/-- The reflection of matrices is additive. -/
theorem reflectCoeff_sub (A₁ A₂ : E →L[ℝ] E) :
    reflectCoeff ℓ v (A₁ - A₂) = reflectCoeff ℓ v A₁ - reflectCoeff ℓ v A₂ := by
  ext x
  simp [reflectCoeff_apply]

/-- The reflection of matrices is continuous. -/
theorem continuous_reflectCoeff : Continuous (reflectCoeff ℓ v) := by
  unfold reflectCoeff
  fun_prop

/-- **The conormal reflection.** Let `A₀` be symmetric and `n` the vector which represents `ℓ`. If
`v = A₀ n / ⟪A₀ n, n⟫`, then the reflection along `v` does not change `A₀`. -/
theorem conormal_reflection_coeff {A₀ : E →L[ℝ] E} (hA : ∀ x y, inner ℝ (A₀ x) y = inner ℝ x (A₀ y))
    {n : E} (hn : ∀ x, ℓ x = inner ℝ n x) (hv : ℓ v = 1) {t : ℝ} (ht : A₀ n = t • v) :
    reflectCoeff ℓ v A₀ = A₀ := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  have h1 : ∀ x, reflectionAdjoint ℓ v x = x - (2 * inner ℝ v x) • n := fun x ↦
    ext_inner_right ℝ fun y ↦ by
      rw [inner_reflectionAdjoint, reflectionLinear_apply, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, hn, real_inner_comm v x]
      simp
      ring
  have h3 : ℓ (A₀ x) = t * inner ℝ v x := by
    rw [hn, ← hA, ht, inner_smul_left]
    simp
  rw [reflectCoeff_apply, h1, map_sub, map_smul, ht, map_sub, map_smul, map_smul,
    reflectionLinear_apply, reflectionLinear_apply, hv, h3]
  congr 1
  module

variable [MeasurableSpace E] [BorelSpace E] {B B' U : Opens E} {A : E → E →L[ℝ] E} {b F : E → E}
  {f u : E → ℝ} {lam Lam : ℝ}

/-- The weak differential of a function whose extension by zero from the half-space is in
`H¹(B)`. -/
theorem hasWeakFDeriv_indicator_halfSpace (hv : ℓ v = 1)
    (hu : MemWkp volume B 2 1 ((halfSpace ℓ c : Set E).indicator u)) :
    HasWeakFDeriv volume B ((halfSpace ℓ c : Set E).indicator u)
      ((halfSpace ℓ c : Set E).indicator (weakFDeriv volume (B ⊓ halfSpace ℓ c) u)) := by
  set w := (halfSpace ℓ c : Set E).indicator u with hw
  have hm : MeasurableSet (halfSpace ℓ c : Set E) := (halfSpace ℓ c).isOpen.measurableSet
  refine (hu.hasWeakFDeriv_weakFDeriv le_rfl).congr_ae .rfl ?_
  have h1 : ∀ᵐ x ∂volume.restrict ((B ⊓ halfSpace ℓ c : Opens E) : Set E),
      weakFDeriv volume B w x = weakFDeriv volume (B ⊓ halfSpace ℓ c) u x := by
    have h2 : w =ᵐ[volume.restrict ((B ⊓ halfSpace ℓ c : Opens E) : Set E)] u := by
      filter_upwards [ae_restrict_mem (B ⊓ halfSpace ℓ c : Opens E).isOpen.measurableSet]
        with x hx using indicator_of_mem hx.2 u
    filter_upwards [weakFDeriv_ae_eq_of_le hu (inf_le_left : B ⊓ halfSpace ℓ c ≤ B),
      weakFDeriv_congr_ae (μ := volume) h2] with x hx1 hx2
    rw [← hx1, hx2]
  have h3 : ∀ᵐ x ∂volume.restrict ((B ⊓ halfSpace (-ℓ) (-c) : Opens E) : Set E),
      weakFDeriv volume B w x = 0 := by
    have h2 : w =ᵐ[volume.restrict ((B ⊓ halfSpace (-ℓ) (-c) : Opens E) : Set E)] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_mem (B ⊓ halfSpace (-ℓ) (-c) : Opens E).isOpen.measurableSet]
        with x hx
      have h4 : -c < -ℓ x := hx.2
      exact indicator_of_notMem (fun h : c < ℓ x ↦ by linarith) u
    filter_upwards [weakFDeriv_ae_eq_of_le hu (inf_le_left : B ⊓ halfSpace (-ℓ) (-c) ≤ B),
      weakFDeriv_congr_ae (μ := volume) h2,
      (hasWeakFDeriv_const (μ := volume) (Ω := B ⊓ halfSpace (-ℓ) (-c))
        (0 : ℝ)).weakFDeriv_ae_eq] with x hx1 hx2 hx3
    rw [← hx1, hx2, hx3]
    rfl
  rw [ae_restrict_iff' (Opens.isOpen _).measurableSet] at h1 h3
  refine (ae_restrict_iff' B.isOpen.measurableSet).2 ?_
  filter_upwards [h1, h3, ae_apply_ne (c := c) hv] with x hx1 hx3 hne hxB
  rcases lt_or_gt_of_ne hne with hx | hx
  · rw [hx3 ⟨hxB, neg_lt_neg hx⟩, indicator_of_notMem fun h : c < ℓ x ↦ lt_asymm hx h]
  · rw [hx1 ⟨hxB, hx⟩, indicator_of_mem (show x ∈ (halfSpace ℓ c : Set E) from hx)]

/-- **The equation for the odd extension.** -/
theorem IsWeakSolution.reflectGlue (hu : IsWeakSolution (B ⊓ halfSpace ℓ c) A b f F u)
    (hv : ℓ v = 1) (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B) (hBB : B' ≤ B)
    (hfin : volume (B : Set E) ≠ ⊤)
    (hu0 : MemWkp volume B 2 1 ((halfSpace ℓ c : Set E).indicator u))
    (hP : IntegrableOn (fun x ↦ A x (weakGrad (B ⊓ halfSpace ℓ c) u x))
      (B ⊓ halfSpace ℓ c : Opens E))
    (hF : IntegrableOn F (B ⊓ halfSpace ℓ c : Opens E))
    (hb : IntegrableOn (fun x ↦ weakFDeriv volume (B ⊓ halfSpace ℓ c) u x (b x))
      (B ⊓ halfSpace ℓ c : Opens E)) (hf : IntegrableOn f (B ⊓ halfSpace ℓ c : Opens E)) :
    IsWeakSolution B' (EllipticRegularity.reflectGlue ℓ hv c A fun x ↦ reflectCoeff ℓ v (A x))
      (EllipticRegularity.reflectGlue ℓ hv c b fun x ↦ reflectionLinear ℓ v (b x))
      (EllipticRegularity.reflectGlue ℓ hv c f fun x ↦ -f x)
      (EllipticRegularity.reflectGlue ℓ hv c F fun x ↦ -reflectionLinear ℓ v (F x))
      (EllipticRegularity.reflectGlue ℓ hv c u fun x ↦ -u x) := by
  set U := B ⊓ halfSpace ℓ c with hU
  have hUfin : IsFiniteMeasure (volume.restrict (U : Set E)) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left hfin)
  set Du := weakFDeriv volume U u with hDu
  set T := reflectionLinear ℓ v with hT
  have m1 : MemLp u 2 (volume.restrict (U : Set E)) := hu.1.memLp
  have m2 : MemLp Du 2 (volume.restrict (U : Set E)) := hu.1.memLp_weakFDeriv le_rfl
  have m3 : MemLp (fun x ↦ -(Du x).comp T) 2 (volume.restrict (U : Set E)) :=
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip T).comp_memLp' m2).neg
  have hw := hasWeakFDeriv_reflectGlue hv hB hBB (m1.integrable one_le_two)
    (m2.integrable one_le_two) (hasWeakFDeriv_indicator_halfSpace hv hu0)
  have hwm : MemWkp volume B' 2 1 (EllipticRegularity.reflectGlue ℓ hv c u fun x ↦ -u x) :=
    memWkp_one_iff.2 ⟨memLp_reflectGlue hv hB hBB m1 m1.neg, _, hw,
      memLp_reflectGlue hv hB hBB m2 m3⟩
  set w := EllipticRegularity.reflectGlue ℓ hv c u fun x ↦ -u x with hwdef
  set P := fun x ↦ A x (weakGrad U u x) with hPdef
  set q := fun x ↦ Du x (b x) with hq
  -- the gradient, the flux and the drift term of the extension
  have hgrad : ∀ x, ℓ x ≤ c → (InnerProductSpace.toDual ℝ E).symm
      (-(Du (hyperplaneReflection ℓ hv c x)).comp T) =
        -reflectionAdjoint ℓ v (weakGrad U u (hyperplaneReflection ℓ hv c x)) := fun x _ ↦
    ext_inner_right ℝ fun y ↦ by
      rw [InnerProductSpace.toDual_symm_apply, inner_neg_left, inner_reflectionAdjoint,
        inner_weakGrad]
      rfl
  have e1 : (fun x ↦ EllipticRegularity.reflectGlue ℓ hv c A (fun x ↦ reflectCoeff ℓ v (A x)) x
      (weakGrad B' w x)) =ᵐ[volume.restrict (B' : Set E)]
        EllipticRegularity.reflectGlue ℓ hv c P fun x ↦ -T (P x) := by
    filter_upwards [hw.weakFDeriv_ae_eq] with x hx
    rw [weakGrad, hx]
    rcases lt_or_ge c (ℓ x) with h | h
    · simp only [reflectGlue_of_lt hv h]
      rfl
    · simp only [reflectGlue_of_le hv h]
      rw [hgrad x h, map_neg, reflectCoeff_apply, reflectionAdjoint_self hv]
  have e2 : (fun x ↦ weakFDeriv volume B' w x
      (EllipticRegularity.reflectGlue ℓ hv c b (fun x ↦ T (b x)) x))
      =ᵐ[volume.restrict (B' : Set E)]
        EllipticRegularity.reflectGlue ℓ hv c q fun x ↦ -q x := by
    filter_upwards [hw.weakFDeriv_ae_eq] with x hx
    rw [hx]
    rcases lt_or_ge c (ℓ x) with h | h
    · simp only [reflectGlue_of_lt hv h, hq]
    · simp only [reflectGlue_of_le hv h, hq, neg_apply, ContinuousLinearMap.comp_apply, hT,
        reflectionLinear_self hv]
  have hTint {g : E → E} (hg : IntegrableOn g U volume) :
      IntegrableOn (fun x ↦ -T (g x)) U volume := Integrable.neg (T.integrable_comp hg)
  have j1 := Integrable.congr (integrableOn_reflectGlue hv hB hBB hP (hTint hP)) e1.symm
  have hneg {g : E → ℝ} (hg : IntegrableOn g U volume) :
      IntegrableOn (fun x ↦ -g x) U volume := Integrable.neg hg
  have j2 := Integrable.congr (integrableOn_reflectGlue hv hB hBB hb (hneg hb)) e2.symm
  refine (isWeakSolution_iff_integral_eq_zero hwm j1
    (integrableOn_reflectGlue hv hB hBB hF (hTint hF)) j2
    (integrableOn_reflectGlue hv hB hBB hf (hneg hf))).2 fun φ ↦ ?_
  rw [← integral_reflectGlue_eq_zero hv hB hBB (hP.sub hF) (hb.sub hf)
    ((isWeakSolution_iff_integral_eq_zero hu.1 hP hF hb hf).1 hu) φ]
  refine integral_congr_ae ?_
  filter_upwards [e1, e2] with x h1 h2
  rw [h1, h2]
  rcases lt_or_ge c (ℓ x) with h | h
  · simp only [reflectGlue_of_lt hv h, Pi.sub_apply]
  · simp only [reflectGlue_of_le hv h, Pi.sub_apply, map_sub, map_neg, hT]
    ring

/-- **The ellipticity of the reflected coefficients.** -/
theorem IsEllipticCoeff.reflectGlue (hA : IsEllipticCoeff (B ⊓ halfSpace ℓ c) lam Lam A)
    (hv : ℓ v = 1) (hB : ∀ x ∈ B', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ B) (hBB : B' ≤ B)
    {L : ℝ} (hL : reflectionBound ℓ v ≤ L) :
    IsEllipticCoeff B' (lam / L ^ 2) (L ^ 2 * Lam)
      (EllipticRegularity.reflectGlue ℓ hv c A fun x ↦ reflectCoeff ℓ v (A x)) := by
  have hL1 : 1 ≤ L := (one_le_reflectionBound ℓ v).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hlam := hA.lam_pos
  have hup : ∀ A₁ : E →L[ℝ] E, ‖A₁‖ ≤ Lam → ‖A₁‖ ≤ L ^ 2 * Lam ∧
      ‖reflectCoeff ℓ v A₁‖ ≤ L ^ 2 * Lam := fun A₁ h ↦ by
    have h0 : 0 ≤ Lam := (norm_nonneg _).trans h
    refine ⟨h.trans (le_mul_of_one_le_left h0 (one_le_pow₀ hL1)),
      (norm_reflectCoeff_le A₁).trans ?_⟩
    have := zero_le_one.trans (one_le_reflectionBound ℓ v)
    gcongr
  have hlow : ∀ A₁ : E →L[ℝ] E, (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₁ ξ) ξ) → ∀ ξ : E,
      lam / L ^ 2 * ‖ξ‖ ^ 2 ≤ inner ℝ (reflectCoeff ℓ v A₁ ξ) ξ := fun A₁ h ξ ↦ by
    have h1 : ‖ξ‖ ≤ L * ‖reflectionAdjoint ℓ v ξ‖ := by
      have h2 := (reflectionAdjoint ℓ v).le_of_opNorm_le
        ((norm_reflectionAdjoint_le ℓ v).trans hL) (reflectionAdjoint ℓ v ξ)
      rwa [reflectionAdjoint_self hv] at h2
    rw [reflectCoeff_apply, real_inner_comm, ← inner_reflectionAdjoint, real_inner_comm]
    refine le_trans ?_ (h _)
    calc lam / L ^ 2 * ‖ξ‖ ^ 2 ≤ lam / L ^ 2 * (L * ‖reflectionAdjoint ℓ v ξ‖) ^ 2 := by gcongr
      _ = _ := by field_simp
  refine ⟨by positivity, aestronglyMeasurable_reflectGlue hv hB hBB hA.aestronglyMeasurable
    (continuous_reflectCoeff.comp_aestronglyMeasurable hA.aestronglyMeasurable), ?_, ?_⟩
  · refine ae_reflectGlue hv hB hBB (p := fun A₁ : E →L[ℝ] E ↦ ∀ ξ : E,
      lam / L ^ 2 * ‖ξ‖ ^ 2 ≤ inner ℝ (A₁ ξ) ξ) ?_ ?_
    · filter_upwards [hA.lower] with x hx ξ
      refine le_trans ?_ (hx ξ)
      gcongr
      exact div_le_self hlam.le (one_le_pow₀ hL1)
    · filter_upwards [hA.lower] with x hx using hlow _ hx
  · refine ae_reflectGlue hv hB hBB (p := fun A₁ : E →L[ℝ] E ↦ ‖A₁‖ ≤ L ^ 2 * Lam) ?_ ?_
    · filter_upwards [hA.upper] with x hx using (hup _ hx).1
    · filter_upwards [hA.upper] with x hx using (hup _ hx).2

end EllipticRegularity
