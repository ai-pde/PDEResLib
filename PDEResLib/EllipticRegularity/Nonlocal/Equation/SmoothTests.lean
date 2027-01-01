import PDEResLib.EllipticRegularity.Nonlocal.Equation.WeakSolutions
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Density
import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.SmoothTestFunctionDensity
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Smooth test functions suffice

The weak formulation of `L_K u = f` in `Nonlocal/Equation/WeakSolutions.lean` uses all test
functions in `H^s` with compact support. This file proves that smooth ones suffice.

## Main results

* `exists_abs_nonlocalForm_le_young`: a bound of the form, uniform in the kernel, with a free
  parameter.
* `HasLocalEnergy.exists_abs_nonlocalForm_le`: for `u` of local energy the form is a bounded
  functional of the test functions supported in a fixed compact subset of `Ω`.
* `isNonlocalWeakSol_of_contDiff`: the equation for smooth test functions with compact support
  implies the equation for all test functions, for `f` locally square integrable.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal Topology ContDiff Convolution

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The square of a finite Gagliardo seminorm as a Bochner integral. -/
theorem integral_sq_sub_eq_toReal_sq (hφ : fracDiffENorm volume univ 2 s φ < ⊤) :
    ∫ z : E × E, (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ∂(volume.prod volume) =
      (fracDiffENorm volume univ 2 s φ).toReal ^ 2 := by
  rw [fracDiffENorm, ← L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two
    (memLp_fracDiffQuot two_ne_zero hφ), Measure.restrict_univ]
  simp only [fracDiffQuot_two_sq]

/-- The square of the Gagliardo seminorm of a test function as a Bochner integral. -/
theorem IsNonlocalTest.integral_sq_sub (hφ : IsNonlocalTest s Ω φ) :
    ∫ z : E × E, (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ∂(volume.prod volume) =
      (fracDiffENorm volume univ 2 s φ).toReal ^ 2 :=
  integral_sq_sub_eq_toReal_sq hφ.energy

/-- Multiples of test functions are test functions. -/
theorem IsNonlocalTest.const_mul (hφ : IsNonlocalTest s Ω φ) (c : ℝ) :
    IsNonlocalTest s Ω fun x ↦ c * φ x where
  memLp := hφ.memLp.const_mul c
  energy := by
    have h := fracDiffENorm_const_smul (μ := volume) (Ω := univ) (p := 2) (s := s) c φ
    exact h ▸ ENNReal.mul_lt_top eNorm_lt_top hφ.energy
  compact := hφ.compact.mul_left
  subset := tsupport_mul_subset_right.trans hφ.subset

/-- Differences of test functions are test functions. -/
theorem IsNonlocalTest.sub (hφ : IsNonlocalTest s Ω φ) (hψ : IsNonlocalTest s Ω ψ) :
    IsNonlocalTest s Ω (φ - ψ) where
  memLp := hφ.memLp.sub hψ.memLp
  energy := (fracDiffENorm_sub_le one_le_two).trans_lt (ENNReal.add_lt_top.2
    ⟨hφ.energy, hψ.energy⟩)
  compact := hφ.compact.sub hψ.compact
  subset := (tsupport_sub φ ψ).trans (union_subset hφ.subset hψ.subset)

/-- The form is homogeneous in the test function. -/
theorem nonlocalForm_const_mul_right (K : E → E → ℝ) (u φ : E → ℝ) (c : ℝ) :
    nonlocalForm K u (fun x ↦ c * φ x) = c * nonlocalForm K u φ := by
  rw [nonlocalForm, nonlocalForm, mul_left_comm, ← integral_const_mul c]
  congr 2 with z
  simp only [nonlocalIntegrand]
  ring

/-- The form is homogeneous in the first argument. -/
theorem nonlocalForm_const_mul_left (K : E → E → ℝ) (u φ : E → ℝ) (c : ℝ) :
    nonlocalForm K (fun x ↦ c * u x) φ = c * nonlocalForm K u φ := by
  rw [nonlocalForm, nonlocalForm, mul_left_comm, ← integral_const_mul c]
  congr 2 with z
  simp only [nonlocalIntegrand]
  ring

/-- The energy is quadratic. -/
theorem gagliardoSq_const_mul (s a : ℝ) (φ : E → ℝ) :
    gagliardoSq s (fun x ↦ a * φ x) = a ^ 2 * gagliardoSq s φ := by
  rw [gagliardoSq, gagliardoSq, ← integral_const_mul]
  congr 1 with z
  ring

/-- The form is additive in the test function. -/
theorem nonlocalForm_sub_right (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hu : HasLocalEnergy s Ω u) (hΩ : IsOpen Ω) (hφ : IsNonlocalTest s Ω φ)
    (hψ : IsNonlocalTest s Ω ψ) :
    nonlocalForm K u (φ - ψ) = nonlocalForm K u φ - nonlocalForm K u ψ := by
  have h := nonlocalForm_add_right_of_integrable (integrable_nonlocalIntegrand hs hK hu hΩ
    (hφ.sub hψ)) (integrable_nonlocalIntegrand hs hK hu hΩ hψ)
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-! ### A bound of the form -/

/-- Local energy functions are stable under multiples. -/
theorem HasLocalEnergy.const_mul {u : E → ℝ} (h : HasLocalEnergy s Ω u) (c : ℝ) :
    HasLocalEnergy s Ω fun x ↦ c * u x where
  weighted := (h.weighted.integrable.const_mul c).congr (.of_forall fun x ↦ by ring)
  memLp C hC hC' := (h.memLp C hC hC').const_mul c
  energy C hC hC' := by
    have e : (fun x ↦ c * u x) = c • u := rfl
    rw [e, fracDiffENorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top (h.energy C hC hC')

/-- The local energy density of the bound of the form: `∬_{C × C} |u(x) − u(y)|² |x − y|^{−d−2s}`
and `∫_C u²`. -/
def localEnergySq (s : ℝ) (C : Set E) (u : E → ℝ) : ℝ :=
  (∫ z : E × E, (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
    ∂((volume.restrict C).prod (volume.restrict C))) + ∫ x in C, u x ^ 2

/-- The local energy is nonnegative. -/
theorem localEnergySq_nonneg (s : ℝ) (C : Set E) (u : E → ℝ) : 0 ≤ localEnergySq s C u :=
  add_nonneg (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The local energy is quadratic. -/
theorem localEnergySq_const_mul (s : ℝ) (C : Set E) (u : E → ℝ) (c : ℝ) :
    localEnergySq s C (fun x ↦ c * u x) = c ^ 2 * localEnergySq s C u := by
  simp only [localEnergySq, mul_add, ← integral_const_mul]
  congr 1 <;> congr 1 with x <;> ring

/-- The weighted integral is homogeneous. -/
theorem weightedIntegral_const_mul (s : ℝ) (u : E → ℝ) (c : ℝ) :
    weightedIntegral s (fun x ↦ c * u x) = |c| * weightedIntegral s u := by
  simp only [weightedIntegral, ← integral_const_mul, abs_mul, mul_assoc]

/-- `∫ |φ| ≤ |C|^{1/2} (∫ φ²)^{1/2}` for `φ ∈ L²` which vanishes outside `C`. -/
theorem integral_abs_le_sqrt_mul {C : Set E} (hC : IsCompact C) {φ : E → ℝ}
    (hφ : MemLp φ 2 volume) (h0 : ∀ x ∉ C, φ x = 0) :
    ∫ x, |φ x| ≤ √(volume C).toReal * √(∫ x, φ x ^ 2) := by
  have : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.2 hC.measure_lt_top.ne
  have h1 : MemLp (fun _ ↦ (1 : ℝ)) 2 (volume.restrict C) := memLp_const 1
  have h := L2Convergence.integral_abs_mul_le h1 (hφ.restrict C)
  rw [L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq h1,
    L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq (hφ.restrict C)] at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) fun x hx ↦ by simp [h0 x hx],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) (f := fun x ↦ φ x ^ 2) fun x hx ↦ by
      simp [h0 x hx]]
  simpa [Measure.real] using h

/-- The bound of the form with the parameter `1`. -/
private theorem exists_abs_nonlocalForm_le_young_one (hs : 0 < s) (Lam A : ℝ) {C C' : Set E}
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ interior C') :
    ∃ B : ℝ, 0 < B ∧ ∀ (lam : ℝ) (Ω : Set E) (K : E → E → ℝ) (u φ : E → ℝ),
      IsNonlocalKernel s lam Lam A K → IsOpen Ω → C' ⊆ Ω → HasLocalEnergy s Ω u →
      IsNonlocalTest s Ω φ → (∀ x ∉ C, φ x = 0) → |nonlocalForm K u φ| ≤
        B * (localEnergySq s C' u + (gagliardoSq s φ + ∫ x, φ x ^ 2) +
          weightedIntegral s u * √(∫ x, φ x ^ 2)) := by
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight_of_subset_interior (d := d) hs hC hCC'
  set W := ∫ y : E, (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))
  have hW0 : 0 ≤ W := integral_nonneg fun _ ↦ by positivity
  set V := √(volume C).toReal
  refine ⟨|Lam| + 1 + |A| + |Lam| * M * (W + V), by positivity,
    fun lam Ω K u φ hK _ hC'Ω hu hφ h0 ↦ ?_⟩
  have hbd := (integrable_nonlocalIntegrand_and_integral_abs_le hs hK hu hφ hM0 h0 hM
    (hCC'.trans interior_subset) hC' hC'Ω).2
  rw [hu.integral_formTailMajorant hs hφ] at hbd
  have hu2 := (integrable_indicator_iff hC'.measurableSet).2 (hu.memLp C' hC'Ω hC').integrable_sq
  have h1 : ∫ x, |u x * φ x| ≤ (∫ x in C', u x ^ 2) + ∫ x, φ x ^ 2 := by
    rw [← integral_indicator hC'.measurableSet, ← integral_add hu2 hφ.memLp.integrable_sq]
    refine integral_mono (hu.integrable_mul hφ).abs (hu2.add hφ.memLp.integrable_sq) fun x ↦ ?_
    by_cases hx : x ∈ C'
    · simp only [indicator_of_mem hx, abs_mul]
      nlinarith [sq_nonneg (|u x| - |φ x|), sq_abs (u x), sq_abs (φ x)]
    · simp [h0 x fun h ↦ hx (interior_subset (hCC' h)), hx]
  have h2 := mul_le_mul_of_nonneg_right (integral_abs_le_sqrt_mul hC hφ.memLp h0)
    (weightedIntegral_nonneg s u)
  rw [localEnergySq]
  set X := ∫ z : E × E, (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
    ∂((volume.restrict C').prod (volume.restrict C'))
  set Y := ∫ x in C', u x ^ 2
  set Z := ∫ x, φ x ^ 2
  have hX : 0 ≤ X := integral_nonneg fun _ ↦ by positivity
  have hY : 0 ≤ Y := integral_nonneg fun _ ↦ sq_nonneg _
  have hZ : 0 ≤ Z := integral_nonneg fun _ ↦ sq_nonneg _
  have hG := gagliardoSq_nonneg s φ
  have hR : 0 ≤ weightedIntegral s u * √Z :=
    mul_nonneg (weightedIntegral_nonneg s u) (Real.sqrt_nonneg _)
  set S := X + Y + (gagliardoSq s φ + Z) + weightedIntegral s u * √Z with hS
  have hS0 : 0 ≤ S := by positivity
  calc |nonlocalForm K u φ| ≤ 1 / 2 * ∫ z, |nonlocalIntegrand K u φ z| ∂(volume.prod volume) := by
        rw [nonlocalForm, abs_mul, abs_of_pos one_half_pos]
        gcongr
        exact abs_integral_le_integral_abs
    _ ≤ 1 / 2 *
        ((|Lam| + 1) * S + |Lam| * S + 2 * |A| * S + |Lam| * M * (2 * (S * W + V * S))) := by
        refine mul_le_mul_of_nonneg_left (hbd.trans ?_) one_half_pos.le
        have h3 : (∫ x, |φ x|) * weightedIntegral s u ≤ V * S := by
          refine h2.trans ?_
          rw [mul_assoc, mul_comm √Z]
          gcongr
          linarith
        gcongr
        · linarith
        · linarith
        · exact le_abs_self A
        · linarith
        · linarith
    _ ≤ _ := by linarith [mul_nonneg (abs_nonneg Lam) hS0]

/-- **A bound of the form with a free parameter**, uniform in the kernel: if `φ` vanishes outside
the compact set `C`, which lies in the interior of `C'`, then for every `δ > 0` `|E_K(u, φ)| ≤ B (δ
P(u) + δ⁻¹ ([φ]² + ∫ φ²) + (∫ |u| (1 + |y|)^{−d−2s}) (∫ φ²)^{1/2})`, where `P(u)` is the local
energy of `u` on `C'`. -/
theorem exists_abs_nonlocalForm_le_young (hs : 0 < s) (Lam A : ℝ) {C C' : Set E}
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ interior C') :
    ∃ B : ℝ, 0 < B ∧ ∀ (lam : ℝ) (Ω : Set E) (K : E → E → ℝ) (u φ : E → ℝ),
      IsNonlocalKernel s lam Lam A K → IsOpen Ω → C' ⊆ Ω → HasLocalEnergy s Ω u →
      IsNonlocalTest s Ω φ → (∀ x ∉ C, φ x = 0) → ∀ δ : ℝ, 0 < δ → |nonlocalForm K u φ| ≤
        B * (δ * localEnergySq s C' u + δ⁻¹ * (gagliardoSq s φ + ∫ x, φ x ^ 2) +
          weightedIntegral s u * √(∫ x, φ x ^ 2)) := by
  obtain ⟨B, hB, h⟩ := exists_abs_nonlocalForm_le_young_one hs Lam A hC hC' hCC'
  refine ⟨B, hB, fun lam Ω K u φ hK hΩ hC'Ω hu hφ h0 δ hδ ↦ ?_⟩
  have ha : 0 < √δ := Real.sqrt_pos.2 hδ
  have := h lam Ω K _ _ hK hΩ hC'Ω (hu.const_mul √δ) (hφ.const_mul (√δ)⁻¹) fun x hx ↦ by
    simp [h0 x hx]
  simp only [mul_pow, integral_const_mul] at this
  rw [nonlocalForm_const_mul_left, nonlocalForm_const_mul_right, mul_inv_cancel_left₀ ha.ne',
    localEnergySq_const_mul, gagliardoSq_const_mul, weightedIntegral_const_mul, inv_pow,
    Real.sq_sqrt hδ.le, abs_of_pos ha, Real.sqrt_mul (by positivity), Real.sqrt_inv] at this
  refine this.trans_eq ?_
  field_simp

/-- **The form is bounded on test functions** supported in a compact `C ⊆ Ω`, for the squares of
the `L²` norm and the energy. -/
theorem HasLocalEnergy.exists_abs_nonlocalForm_le_of_sq_le (hs : 0 < s)
    (hK : IsNonlocalKernel s lam Lam A K) (hu : HasLocalEnergy s Ω u) (hΩ : IsOpen Ω) {C : Set E}
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ, IsNonlocalTest s Ω φ → tsupport φ ⊆ C → ∀ N : ℝ, 0 < N →
      ∫ x, φ x ^ 2 ≤ N ^ 2 → gagliardoSq s φ ≤ N ^ 2 → |nonlocalForm K u φ| ≤ B * N := by
  obtain ⟨C', hC', hCC', hC'Ω⟩ := exists_compact_between hC hΩ hCΩ
  obtain ⟨B, hB, h⟩ := exists_abs_nonlocalForm_le_young (d := d) hs Lam A hC hC' hCC'
  have hP := localEnergySq_nonneg s C' u
  have hW := weightedIntegral_nonneg s u
  refine ⟨B * (localEnergySq s C' u + 2 + weightedIntegral s u), by positivity,
    fun φ hφ hφC N hN h2 hen ↦ (h lam Ω K u φ hK hΩ hC'Ω hu hφ (fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφC h)) N hN).trans ?_⟩
  rw [mul_assoc]
  gcongr
  calc _ ≤ N * localEnergySq s C' u + N⁻¹ * (N ^ 2 + N ^ 2) + weightedIntegral s u * N := by
        gcongr
        exact Real.sqrt_le_iff.2 ⟨hN.le, h2⟩
    _ = _ := by
        field_simp
        ring

/-- **The form is bounded on test functions** supported in a compact `C ⊆ Ω`, normalized version. -/
theorem HasLocalEnergy.exists_abs_nonlocalForm_le_of_le_one (hs : 0 < s)
    (hK : IsNonlocalKernel s lam Lam A K) (hu : HasLocalEnergy s Ω u) (hΩ : IsOpen Ω) {C : Set E}
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ, IsNonlocalTest s Ω φ → tsupport φ ⊆ C → ∫ x, φ x ^ 2 ≤ 1 →
      (fracDiffENorm volume univ 2 s φ).toReal ≤ 1 → |nonlocalForm K u φ| ≤ B := by
  obtain ⟨B, hB, h⟩ := hu.exists_abs_nonlocalForm_le_of_sq_le hs hK hΩ hC hCΩ
  refine ⟨B, hB, fun φ hφ hφC h2 hen ↦ ?_⟩
  simpa using h φ hφ hφC 1 one_pos (by simpa using h2)
    (hφ.integral_sq_sub.trans_le (pow_le_pow_left₀ ENNReal.toReal_nonneg hen 2))

/-- **The form is a bounded functional** of the test functions supported in a compact `C ⊆ Ω`, for
the norm of `H^s`. -/
theorem HasLocalEnergy.exists_abs_nonlocalForm_le (hs : 0 < s)
    (hK : IsNonlocalKernel s lam Lam A K) (hu : HasLocalEnergy s Ω u) (hΩ : IsOpen Ω) {C : Set E}
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ, IsNonlocalTest s Ω φ → tsupport φ ⊆ C → ∀ N : ℝ, 0 < N →
      eLpNorm φ 2 volume ≤ ENNReal.ofReal N →
      fracDiffENorm volume univ 2 s φ ≤ ENNReal.ofReal N → |nonlocalForm K u φ| ≤ B * N := by
  obtain ⟨B, hB, h⟩ := hu.exists_abs_nonlocalForm_le_of_sq_le hs hK hΩ hC hCΩ
  refine ⟨B, hB, fun φ hφ hφC N hN h2 hen ↦ h φ hφ hφC N hN ?_ (hφ.integral_sq_sub.trans_le
    (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hN.le hen) 2))⟩
  rw [L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two hφ.memLp]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hN.le h2) 2

/-- `|∫ f ψ| ≤ ‖f‖_{L²(C)} ‖ψ‖_{L²}` for `ψ` supported in `C`. -/
theorem abs_integral_mul_le_of_support {C : Set E} (hf : MemLp f 2 (volume.restrict C))
    (_hψ : AEStronglyMeasurable ψ volume) (hψC : ∀ x ∉ C, ψ x = 0) {N : ℝ} (hN : 0 ≤ N)
    (h : eLpNorm ψ 2 volume ≤ ENNReal.ofReal N) :
    |∫ x, f x * ψ x| ≤ (eLpNorm f 2 (volume.restrict C)).toReal * N := by
  have hψ2 : MemLp ψ 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ENNReal.ofReal_lt_top)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) fun x hx ↦ by simp [hψC x hx]]
  refine (L2Convergence.abs_integral_mul_le hf (hψ2.restrict C)).trans ?_
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal hN
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h)

/-- **Approximation by smooth test functions** in the norm of `H^s`, with supports in a fixed
neighbourhood of the support. -/
theorem IsNonlocalTest.exists_contDiff_close (hφ : IsNonlocalTest s Ω φ) {δ : ℝ} (hδ : 0 < δ)
    (hδΩ : cthickening δ (tsupport φ) ⊆ Ω) {N : ℝ} (hN : 0 < N) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ IsNonlocalTest s Ω ψ ∧
      tsupport ψ ⊆ cthickening δ (tsupport φ) ∧ eLpNorm (ψ - φ) 2 volume ≤ ENNReal.ofReal N ∧
      fracDiffENorm volume univ 2 s (ψ - φ) ≤ ENNReal.ofReal N := by
  set η : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hr : ∀ n, (η n).rOut = 1 / ((n : ℝ) + 1) := fun n ↦ bumpOfRadius_rOut (by positivity)
  have hη : Tendsto (fun n ↦ (η n).rOut) atTop (𝓝 0) := by
    simp only [hr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := tendsto_eLpNorm_normed_convolution_sub (μ := volume) hη one_le_two
    ENNReal.ofNat_ne_top hφ.memLp
  have h2 := tendsto_fracDiffENorm_normed_convolution_sub (μ := volume) (s := s) hη one_le_two
    ENNReal.ofNat_ne_top hφ.memLp hφ.energy.ne
  have hN' : 0 < ENNReal.ofReal N := ENNReal.ofReal_pos.2 hN
  obtain ⟨n, hn1, hn2, hn3⟩ := ((h1.eventually (ge_mem_nhds hN')).and
    ((h2.eventually (ge_mem_nhds hN')).and (hη.eventually (ge_mem_nhds hδ)))).exists
  set ψ := (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hloc := hφ.memLp.locallyIntegrable one_le_two
  have hsupp := PDEResLib.SmoothTestFunctionDensity.tsupport_normed_convolution_subset
    (μ := volume) (η n) φ hn3
  have hsm : ContDiff ℝ ∞ ψ := (η n).hasCompactSupport_normed.contDiff_convolution_left _
    (η n).contDiff_normed hloc
  have hcomp : HasCompactSupport ψ :=
    hφ.compact.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp
  have eψ : ψ = (ψ - φ) + φ := (sub_add_cancel ψ φ).symm
  refine ⟨ψ, hsm, ⟨hsm.continuous.memLp_of_hasCompactSupport hcomp, ?_, hcomp,
    hsupp.trans hδΩ⟩, hsupp, hn1, hn2⟩
  rw [eψ]
  exact (fracDiffENorm_add_le one_le_two).trans_lt (ENNReal.add_lt_top.2
    ⟨hn2.trans_lt ENNReal.ofReal_lt_top, hφ.energy⟩)

/-- **Smooth test functions suffice**: if `E(u, φ) = ∫ f φ` for all `φ ∈ C_c^∞(Ω)`, then `u` is a
weak solution of `L_K u = f`. -/
theorem isNonlocalWeakSol_of_contDiff (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hΩ : IsOpen Ω) (hu : HasLocalEnergy s Ω u)
    (hf : ∀ C ⊆ Ω, IsCompact C → MemLp f 2 (volume.restrict C))
    (h : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      nonlocalForm K u φ = ∫ x, f x * φ x) : IsNonlocalWeakSol s Ω K f u := by
  refine ⟨hu, fun φ hφ ↦ ?_⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hφ.compact.exists_cthickening_subset_open hΩ hφ.subset
  have hC : IsCompact (cthickening δ (tsupport φ)) := hφ.compact.cthickening
  have hfC := hf _ hδΩ hC
  obtain ⟨B, hB, hform⟩ := hu.exists_abs_nonlocalForm_le hs hK hΩ hC hδΩ
  set F := (eLpNorm f 2 (volume.restrict (cthickening δ (tsupport φ)))).toReal
  have key (N : ℝ) (hN : 0 < N) : |nonlocalForm K u φ - ∫ x, f x * φ x| ≤ (B + F) * N := by
    obtain ⟨ψ, hψ, hψt, hψs, h1, h2⟩ := hφ.exists_contDiff_close hδ hδΩ hN
    have hsupp : tsupport (ψ - φ) ⊆ cthickening δ (tsupport φ) :=
      (tsupport_sub ψ φ).trans (union_subset hψs (self_subset_cthickening _))
    have e1 := hform _ (hψt.sub hφ) hsupp N hN h1 h2
    have e2 := abs_integral_mul_le_of_support hfC (hψt.sub hφ).memLp.aestronglyMeasurable
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)) hN.le h1
    have i {χ : E → ℝ} (hχ : IsNonlocalTest s Ω χ)
        (hχC : tsupport χ ⊆ cthickening δ (tsupport φ)) : Integrable fun x ↦ f x * χ x :=
      (integrableOn_iff_integrable_of_support_subset ((Function.support_mul_subset_right _ _).trans
        ((subset_tsupport χ).trans hχC))).1 (hfC.integrable_mul (hχ.memLp.restrict _))
    simp only [Pi.sub_apply, mul_sub] at e2
    rw [integral_sub (i hψt hψs) (i hφ (self_subset_cthickening _)), abs_sub_comm] at e2
    rw [nonlocalForm_sub_right hs hK hu hΩ hψt hφ, h ψ hψ hψt.compact hψt.subset,
      abs_sub_comm] at e1
    linarith [abs_sub_le (nonlocalForm K u φ) (∫ x, f x * ψ x) (∫ x, f x * φ x),
      abs_sub_comm (∫ x, f x * ψ x) (∫ x, f x * φ x)]
  have hlim : Tendsto (fun N : ℝ ↦ (B + F) * N) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (B + F)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)))

end EllipticRegularity
