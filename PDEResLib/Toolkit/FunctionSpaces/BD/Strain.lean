import PDEResLib.Toolkit.FunctionSpaces.BD.SymmetricPart
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Convergence

/-!
# Functions of bounded deformation

Let `E` be a finite-dimensional inner product space and `u : E → E` a vector field which is locally
integrable on `Ω`. Its distributional *strain* (symmetric gradient) `Eu = (Du + Duᵀ) / 2` is the
functional `Φ ↦ -∫_Ω ⟪u, div (sym Φ)⟫` on test fields with values in `Hom(E, E)`. The field has
*bounded deformation*, `u ∈ BD(Ω)`, if `u ∈ L¹(Ω)` and `Eu` is a finite measure
(Temam–Strang; Ambrosio–Coscia–Dal Maso).

The strain is the composition of the gradient with the symmetric part, so the theory of functionals
of finite mass applies as for `BV`.

## Main definitions

* `PDEResLib.strainFunctional μ Ω u`, `PDEResLib.strainVariation μ Ω u`: the functional `Eu` and
  its total mass `|Eu|(Ω)`.
* `PDEResLib.strainMeasure μ Ω u`, `PDEResLib.strainDensity μ Ω u`: the measure `|Eu|` and the
  polar density.
* `PDEResLib.MemBD μ Ω u`.

## Main results

* `PDEResLib.strainVariation_le_iff`: `|Eu|(Ω)` is computed on symmetric test fields.
* `PDEResLib.strainVariation_le_variation`, `PDEResLib.MemBV.memBD`: `BV(Ω; E) ⊂ BD(Ω)`.
* `PDEResLib.MemBD.integral_inner_fieldDiv_eq`: integration by parts against `Eu`.
* `PDEResLib.HasWeakFDeriv.strainMeasure_eq`: `|Eu| = |sym ∇u| dx` for weakly differentiable `u`.
* `PDEResLib.strainVariation_le_liminf`: lower semicontinuity.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω Ω' : Opens E} {u v : E → E}

/-! ### The strain functional -/

/-- The symmetric part of a test field. -/
def symTest (Φ : 𝓓(Ω, HSHom E E)) : 𝓓(Ω, HSHom E E) := TestFunction.postcompCLM HSHom.sym Φ

omit [MeasurableSpace E] [BorelSpace E] in
/-- The values of the symmetric part of a test field. -/
@[simp]
theorem symTest_apply (Φ : 𝓓(Ω, HSHom E E)) (x : E) : symTest Φ x = HSHom.sym (Φ x) := rfl

/-- **The strain** `Eu = (Du + Duᵀ) / 2` as a functional on test fields. It is `0` if `u` is not
locally integrable on `Ω`. -/
def strainFunctional (μ : Measure E) (Ω : Opens E) (u : E → E) : 𝓓(Ω, HSHom E E) →ₗ[ℝ] ℝ :=
  gradFunctional μ Ω u ∘ₗ
    (TestFunction.postcompCLM HSHom.sym : 𝓓(Ω, HSHom E E) →L[ℝ] 𝓓(Ω, HSHom E E)).toLinearMap

/-- The strain is the gradient on the symmetric part of the test field. -/
theorem strainFunctional_apply (Φ : 𝓓(Ω, HSHom E E)) :
    strainFunctional μ Ω u Φ = gradFunctional μ Ω u (symTest Φ) := rfl

/-- The strain functional of a locally integrable field. -/
theorem strainFunctional_apply_eq (hu : LocallyIntegrableOn u Ω μ) (Φ : 𝓓(Ω, HSHom E E)) :
    strainFunctional μ Ω u Φ = -∫ x in Ω, ⟪u x, fieldDiv (symTest Φ) x⟫ ∂μ := by
  rw [strainFunctional_apply, gradFunctional_apply hu]

/-- The strain functional on symmetric test fields is the gradient functional. -/
theorem strainFunctional_symTest (Φ : 𝓓(Ω, HSHom E E)) :
    strainFunctional μ Ω u (symTest Φ) = strainFunctional μ Ω u Φ := by
  rw [strainFunctional_apply, strainFunctional_apply]
  congr 1
  ext x : 1
  simp

/-- The strain functional depends only on the a.e. class. -/
theorem strainFunctional_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    strainFunctional μ Ω u = strainFunctional μ Ω v := by
  rw [strainFunctional, strainFunctional, gradFunctional_congr_ae h]

/-- The strain functional is additive. -/
theorem strainFunctional_add (hu : LocallyIntegrableOn u Ω μ) (hv : LocallyIntegrableOn v Ω μ) :
    strainFunctional μ Ω (u + v) = strainFunctional μ Ω u + strainFunctional μ Ω v := by
  refine LinearMap.ext fun Φ ↦ ?_
  rw [LinearMap.add_apply, strainFunctional_apply_eq (hu.add hv), strainFunctional_apply_eq hu,
    strainFunctional_apply_eq hv, ← neg_add, ← integral_add
      (integrable_inner_fieldDiv hu _).integrableOn (integrable_inner_fieldDiv hv _).integrableOn]
  simp only [Pi.add_apply, inner_add_left]

/-- The strain functional is homogeneous. -/
theorem strainFunctional_const_smul (hu : LocallyIntegrableOn u Ω μ) (c : ℝ) :
    strainFunctional μ Ω (c • u) = c • strainFunctional μ Ω u := by
  refine LinearMap.ext fun Φ ↦ ?_
  rw [LinearMap.smul_apply, strainFunctional_apply_eq (hu.smul c), strainFunctional_apply_eq hu,
    smul_eq_mul, mul_neg, ← integral_const_mul]
  simp only [Pi.smul_apply, real_inner_smul_left]

/-! ### The total strain -/

/-- The total mass `|Eu|(Ω)` of the strain. -/
def strainVariation (μ : Measure E) (Ω : Opens E) (u : E → E) : ℝ≥0∞ :=
  functionalMass (strainFunctional μ Ω u) Ω

/-- **`|Eu|(Ω)` is the supremum of `∫_Ω ⟪u, div Φ⟫` over symmetric test fields `|Φ| ≤ 1`.** -/
theorem strainVariation_le_iff (hu : LocallyIntegrableOn u Ω μ) {C : ℝ≥0∞} :
    strainVariation μ Ω u ≤ C ↔ ∀ Φ : 𝓓(Ω, HSHom E E), (∀ x, HSHom.transpose (Φ x) = Φ x) →
      (∀ x, ‖Φ x‖ ≤ 1) → ENNReal.ofReal (∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ) ≤ C := by
  rw [strainVariation, functionalMass_le_iff]
  constructor
  · intro h Φ hs hΦ
    have e : symTest (-Φ) = -Φ := by
      ext x : 1
      rw [symTest_apply, FunLike.coe_neg, Pi.neg_apply, map_neg, HSHom.sym_eq_self_iff.2 (hs x)]
    have h1 := h (-Φ) (-Φ).tsupport_subset fun x ↦ by
      rw [FunLike.coe_neg, Pi.neg_apply, norm_neg]
      exact hΦ x
    rw [strainFunctional_apply, e, map_neg, gradFunctional_apply hu, neg_neg] at h1
    exact h1
  · intro h Φ _ hΦ
    have e : symTest (-Φ) = -symTest Φ := by
      ext x : 1
      rw [symTest_apply, FunLike.coe_neg, FunLike.coe_neg, Pi.neg_apply, Pi.neg_apply, map_neg,
        symTest_apply]
    have h1 := h (symTest (-Φ)) (fun x ↦ HSHom.transpose_sym _) fun x ↦ by
      rw [symTest_apply, FunLike.coe_neg, Pi.neg_apply]
      exact (HSHom.norm_sym_le _).trans (by rw [norm_neg]; exact hΦ x)
    rw [strainFunctional_apply]
    refine le_trans (le_of_eq ?_) h1
    rw [← neg_neg (∫ x in Ω, _ ∂μ), ← gradFunctional_apply hu, e, map_neg, neg_neg]

/-- **The strain is controlled by the gradient**: `|Eu|(Ω) ≤ |Du|(Ω)`. -/
theorem strainVariation_le_variation (hu : LocallyIntegrableOn u Ω μ) :
    strainVariation μ Ω u ≤ variation μ Ω u :=
  (strainVariation_le_iff hu).2 fun Φ _ hΦ ↦ ofReal_integral_le_variation Φ hΦ

/-- The total strain depends only on the a.e. class. -/
theorem strainVariation_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    strainVariation μ Ω u = strainVariation μ Ω v := by
  rw [strainVariation, strainVariation, strainFunctional_congr_ae h]

/-- The mass of the strain functional on an open subset is the total strain there. -/
theorem functionalMass_strainFunctional (hu : LocallyIntegrableOn u Ω μ) (V : Opens E)
    (hV : V ≤ Ω) : functionalMass (strainFunctional μ Ω u) V = strainVariation μ V u := by
  have hu' := hu.mono_set hV
  have key (Φ : 𝓓(Ω, HSHom E E)) (Ψ : 𝓓(V, HSHom E E)) (h : (Φ : E → HSHom E E) = Ψ) :
      strainFunctional μ Ω u Φ = strainFunctional μ V u Ψ := by
    have e : (symTest Φ : E → HSHom E E) = symTest Ψ := funext fun x ↦ by
      rw [symTest_apply, symTest_apply, h]
    rw [strainFunctional_apply_eq hu, strainFunctional_apply_eq hu',
      setIntegral_inner_fieldDiv_eq_integral, setIntegral_inner_fieldDiv_eq_integral, e]
  refine le_antisymm (functionalMass_le_iff.2 fun Φ hΦV hΦ ↦ ?_)
    (functionalMass_le_iff.2 fun Φ _ hΦ ↦ ?_)
  · let Ψ : 𝓓(V, HSHom E E) := ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, hΦV⟩
    rw [key Φ Ψ rfl]
    exact ofReal_apply_le_functionalMass Ψ.tsupport_subset hΦ
  · let Ψ : 𝓓(Ω, HSHom E E) := ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, Φ.tsupport_subset.trans hV⟩
    rw [← key Ψ Φ rfl]
    exact ofReal_apply_le_functionalMass Φ.tsupport_subset hΦ

/-- The total strain is monotone in the open set. -/
theorem strainVariation_mono (hu : LocallyIntegrableOn u Ω μ) (h : Ω' ≤ Ω) :
    strainVariation μ Ω' u ≤ strainVariation μ Ω u := by
  rw [← functionalMass_strainFunctional hu Ω' h]
  exact functionalMass_mono h

/-- The total strain is subadditive. -/
theorem strainVariation_add_le (hu : LocallyIntegrableOn u Ω μ) (hv : LocallyIntegrableOn v Ω μ) :
    strainVariation μ Ω (u + v) ≤ strainVariation μ Ω u + strainVariation μ Ω v := by
  refine functionalMass_le_iff.2 fun Φ hV hΦ ↦ ?_
  rw [strainFunctional_add hu hv, LinearMap.add_apply]
  exact ENNReal.ofReal_add_le.trans (add_le_add (ofReal_apply_le_functionalMass hV hΦ)
    (ofReal_apply_le_functionalMass hV hΦ))

/-- The total strain of a multiple. -/
theorem strainVariation_const_smul_le (hu : LocallyIntegrableOn u Ω μ) (c : ℝ) :
    strainVariation μ Ω (c • u) ≤ ‖c‖ₑ * strainVariation μ Ω u := by
  refine functionalMass_le_iff.2 fun Φ hV hΦ ↦ ?_
  have h := ofReal_abs_apply_le_mul_functionalMass (L := strainFunctional μ Ω u) hV zero_le_one hΦ
  rw [ENNReal.ofReal_one, one_mul] at h
  rw [strainFunctional_const_smul hu, LinearMap.smul_apply, smul_eq_mul]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c), ← Real.norm_eq_abs c, ofReal_norm]
  gcongr
  exact h

/-- **Lower semicontinuity of the strain** for convergence in `L¹_loc(Ω)`. -/
theorem strainVariation_le_liminf {ι : Type*} {l : Filter ι} {w : ι → E → E}
    (hw : ∀ i, LocallyIntegrableOn (w i) Ω μ) (hu : LocallyIntegrableOn u Ω μ)
    (h : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict K)) l (𝓝 0)) :
    strainVariation μ Ω u ≤ liminf (fun i ↦ strainVariation μ Ω (w i)) l :=
  functionalMass_le_liminf (fun Φ ↦ tendsto_gradFunctional hw hu h (symTest Φ)) Ω

/-! ### Functions of bounded deformation -/

/-- **Functions of bounded deformation**: `u ∈ L¹(Ω)` with `|Eu|(Ω) < ∞`. -/
def MemBD (μ : Measure E) (Ω : Opens E) (u : E → E) : Prop :=
  MemLp u 1 (μ.restrict Ω) ∧ strainVariation μ Ω u < ∞

/-- **Functions of bounded variation have bounded deformation.** -/
theorem MemBV.memBD (hu : MemBV μ Ω u) : MemBD μ Ω u :=
  ⟨hu.1, (strainVariation_le_variation hu.locallyIntegrableOn).trans_lt hu.2⟩

/-- The measure `|Eu|` on `E`, concentrated on `Ω`. -/
def strainMeasure (μ : Measure E) (Ω : Opens E) (u : E → E) : Measure E :=
  functionalMeasure (strainFunctional μ Ω u)

/-- The polar density of the strain. -/
def strainDensity (μ : Measure E) (Ω : Opens E) (u : E → E) : E → HSHom E E :=
  functionalDensity (strainFunctional μ Ω u)

/-- `|Eu|(V)` is the total strain on `V`, for open `V ⊆ Ω`. -/
theorem strainMeasure_apply_opens (hu : LocallyIntegrableOn u Ω μ) (V : Opens E) (hV : V ≤ Ω) :
    strainMeasure μ Ω u V = strainVariation μ V u := by
  rw [strainMeasure, functionalMeasure_apply_of_isOpen V.isOpen,
    functionalMass_strainFunctional hu V hV]

/-- `|Eu|(V)` is the total strain on `V ∩ Ω`, for every open `V`. -/
theorem strainMeasure_apply_of_isOpen (hu : LocallyIntegrableOn u Ω μ) (V : Opens E) :
    strainMeasure μ Ω u V = strainVariation μ (V ⊓ Ω) u := by
  rw [strainMeasure, functionalMeasure_apply_of_isOpen V.isOpen, ← functionalMass_inter,
    ← Opens.coe_inf, functionalMass_strainFunctional hu _ inf_le_right]

/-- The total mass of `|Eu|`. -/
theorem strainMeasure_univ : strainMeasure μ Ω u univ = strainVariation μ Ω u :=
  functionalMeasure_univ _

/-- `|Eu| ≤ |Du|` as measures. -/
theorem MemBV.strainMeasure_le (hu : MemBV μ Ω u) :
    strainMeasure μ Ω u ≤ variationMeasure μ Ω u := by
  have := hu.isFiniteMeasure_variationMeasure
  refine measure_le_of_forall_isOpen fun V hV ↦ ?_
  have h1 := strainMeasure_apply_of_isOpen hu.locallyIntegrableOn ⟨V, hV⟩
  have h2 := variationMeasure_apply_of_isOpen hu.locallyIntegrableOn ⟨V, hV⟩
  simp only [Opens.coe_mk] at h1 h2
  rw [h1, h2]
  exact strainVariation_le_variation (hu.locallyIntegrableOn.mono_set inf_le_right)

namespace MemBD

/-- A function of bounded deformation is locally integrable. -/
theorem locallyIntegrableOn (hu : MemBD μ Ω u) : LocallyIntegrableOn u Ω μ :=
  IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1 hu.1)

/-- `|Eu|` is a finite measure for `u ∈ BD(Ω)`. -/
theorem isFiniteMeasure_strainMeasure (hu : MemBD μ Ω u) :
    IsFiniteMeasure (strainMeasure μ Ω u) := ⟨by rw [strainMeasure_univ]; exact hu.2⟩

/-- Bounded deformation depends only on the a.e. class. -/
theorem congr_ae (hu : MemBD μ Ω u) (h : u =ᵐ[μ.restrict Ω] v) : MemBD μ Ω v :=
  ⟨(memLp_congr_ae h).1 hu.1, by rw [← strainVariation_congr_ae h]; exact hu.2⟩

/-- Sums of functions of bounded deformation. -/
theorem add (hu : MemBD μ Ω u) (hv : MemBD μ Ω v) : MemBD μ Ω (u + v) :=
  ⟨hu.1.add hv.1, (strainVariation_add_le hu.locallyIntegrableOn hv.locallyIntegrableOn).trans_lt
    (ENNReal.add_lt_top.2 ⟨hu.2, hv.2⟩)⟩

/-- Multiples of functions of bounded deformation. -/
theorem const_smul (hu : MemBD μ Ω u) (c : ℝ) : MemBD μ Ω (c • u) :=
  ⟨hu.1.const_smul c, (strainVariation_const_smul_le hu.locallyIntegrableOn c).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hu.2)⟩

/-- Restriction to a smaller open set. -/
theorem mono (hu : MemBD μ Ω u) (h : Ω' ≤ Ω) : MemBD μ Ω' u :=
  ⟨hu.1.mono_measure (Measure.restrict_mono h le_rfl),
    (strainVariation_mono hu.locallyIntegrableOn h).trans_lt hu.2⟩

/-- **Integration by parts against the strain**: `∫_Ω ⟪u, div Φ⟫ = -∫ ⟪σ, Φ⟫ d|Eu|` for symmetric
test fields `Φ`. -/
theorem integral_inner_fieldDiv_eq (hu : MemBD μ Ω u) (Φ : 𝓓(Ω, HSHom E E))
    (hΦ : ∀ x, HSHom.transpose (Φ x) = Φ x) :
    ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ ∂μ = -∫ x, ⟪strainDensity μ Ω u x, Φ x⟫ ∂strainMeasure μ Ω u := by
  have := hu.isFiniteMeasure_strainMeasure
  have : IsFiniteMeasure (functionalMeasure (strainFunctional μ Ω u)) := this
  have e : symTest Φ = Φ := by
    ext x : 1
    exact HSHom.sym_eq_self_iff.2 (hΦ x)
  have h := apply_eq_integral_functionalDensity (L := strainFunctional μ Ω u) Φ
  rw [strainFunctional_apply, e, gradFunctional_apply hu.locallyIntegrableOn] at h
  rw [strainMeasure, strainDensity, ← h, neg_neg]

/-- The polar density has norm one. -/
theorem norm_strainDensity (hu : MemBD μ Ω u) :
    ∀ᵐ x ∂strainMeasure μ Ω u, ‖strainDensity μ Ω u x‖ = 1 := by
  have := hu.isFiniteMeasure_strainMeasure
  have : IsFiniteMeasure (functionalMeasure (strainFunctional μ Ω u)) := this
  exact norm_functionalDensity (L := strainFunctional μ Ω u)

end MemBD

/-! ### Weakly differentiable fields -/

/-- The strain functional of a weakly differentiable field. -/
theorem HasWeakFDeriv.strainFunctional_eq [μ.IsAddHaarMeasure] {Du : E → E →L[ℝ] E}
    (h : HasWeakFDeriv μ Ω u Du)
    (Φ : 𝓓(Ω, HSHom E E)) : strainFunctional μ Ω u Φ =
      ∫ x in Ω, ⟪HSHom.sym (HSHom.ofCLM E E (Du x)), Φ x⟫ ∂μ := by
  rw [strainFunctional_apply_eq h.locallyIntegrableOn, h.setIntegral_inner_fieldDiv_eq_neg, neg_neg]
  simp only [symTest_apply, HSHom.inner_sym_left]

/-- **For a weakly differentiable field `|Eu| = |sym ∇u| dx`.** -/
theorem HasWeakFDeriv.strainMeasure_eq [μ.IsAddHaarMeasure] {Du : E → E →L[ℝ] E}
    (h : HasWeakFDeriv μ Ω u Du)
    (hD : IntegrableOn (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) Ω μ) :
    strainMeasure μ Ω u =
      (μ.restrict Ω).withDensity fun x ↦ ‖HSHom.sym (HSHom.ofCLM E E (Du x))‖ₑ :=
  functionalMeasure_eq_withDensity hD h.strainFunctional_eq

/-- The total strain of a weakly differentiable field. -/
theorem HasWeakFDeriv.strainVariation_eq [μ.IsAddHaarMeasure] {Du : E → E →L[ℝ] E}
    (h : HasWeakFDeriv μ Ω u Du) :
    strainVariation μ Ω u = ∫⁻ x in Ω, ‖HSHom.sym (HSHom.ofCLM E E (Du x))‖ₑ ∂μ := by
  have hD : LocallyIntegrableOn (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) Ω μ := fun x hx ↦ by
    obtain ⟨s, hs, hi⟩ := h.locallyIntegrableOn_deriv x hx
    exact ⟨s, hs, (HSHom.sym ∘L ((HSHom.ofCLM E E : (E →L[ℝ] E) →L[ℝ] HSHom E E))).integrable_comp
      hi⟩
  exact functionalMass_eq_setLIntegral hD h.strainFunctional_eq Ω le_rfl

end PDEResLib
