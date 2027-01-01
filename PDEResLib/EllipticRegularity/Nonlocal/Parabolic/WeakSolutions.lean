import PDEResLib.EllipticRegularity.Nonlocal.Equation.Dirichlet
import PDEResLib.EllipticRegularity.Nonlocal.Equation.SmoothTests
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Weak solutions of parabolic nonlocal equations

The equation is `∂ₜu + L_{K(t)} u = f` on `I × Ω`, where `I` is a set of times (an open, half-open
or closed interval), `Ω ⊆ EuclideanSpace ℝ (Fin d)` is open and `K(t)` is a measurable family of
kernels of order `2s`, not necessarily symmetric.

A solution is a jointly measurable function which is a continuous path in `L²_loc(Ω)`, has locally
finite `H^s` energy, and is integrable against `(1 + |y|)^{−d−2s}`. The equation is integrated over
time intervals and tested with functions of the space variable:
`∫ u(b) φ − ∫ u(a) φ + ∫_a^b E_{K(t)}(u(t), φ) dt = ∫_a^b ∫ f φ`.
Nothing is assumed about the time derivative.

## Main definitions

* `IsParabolicNonlocalKernel`: families of kernels.
* `HasParabolicEnergy s I Ω u`: the class of functions.
* `IsParabolicNonlocalSub`, `IsParabolicNonlocalSuper`, `IsParabolicNonlocalSol`.

## Main results

* `exists_abs_nonlocalForm_le_young`: a bound of the form, uniform in the kernel, with a free
  parameter.
* `HasParabolicEnergy.integrable_nonlocalForm`: the form of a solution with a fixed test function is
  integrable in time, so the definition contains no junk values.

## References

* M. Felsinger, M. Kassmann, *Local regularity for parabolic nonlocal operators*, Comm. Partial
  Differential Equations 38 (2013).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Families of kernels of order `2s`**, measurable in time, with uniform constants. -/
structure IsParabolicNonlocalKernel (s lam Lam A : ℝ) (K : ℝ → E → E → ℝ) : Prop where
  /-- The family is jointly measurable. -/
  measurable : Measurable fun p : ℝ × E × E ↦ K p.1 p.2.1 p.2.2
  /-- Almost every member is a kernel of order `2s`. -/
  kernel : ∀ᵐ t : ℝ, IsNonlocalKernel s lam Lam A (K t)

/-- **Functions of parabolic energy** on `I × Ω`: measurable, continuous paths in `L²_loc(Ω)`, with
locally finite `H^s` energy and integrable against `(1 + |y|)^{−d−2s}`. -/
structure HasParabolicEnergy (s : ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) : Prop where
  /-- Joint measurability. -/
  measurable : Measurable (Function.uncurry u)
  /-- Local square integrability at every time. -/
  memLp : ∀ C ⊆ Ω, IsCompact C → ∀ t ∈ I, MemLp (u t) 2 (volume.restrict C)
  /-- Continuity in `L²_loc`. -/
  tendsto : ∀ C ⊆ Ω, IsCompact C → ∀ t ∈ I,
    Tendsto (fun τ ↦ ∫ x in C, (u τ x - u t x) ^ 2) (𝓝[I] t) (𝓝 0)
  /-- Local finiteness of the energy. -/
  energy : ∀ C ⊆ Ω, IsCompact C → ∀ a b, Icc a b ⊆ I →
    Integrable (fun p : ℝ × E × E ↦
      (u p.1 p.2.1 - u p.1 p.2.2) ^ 2 * ‖p.2.1 - p.2.2‖ ^ (-((d : ℝ) + 2 * s)))
      ((volume.restrict (Icc a b)).prod ((volume.restrict C).prod (volume.restrict C)))
  /-- Integrability at infinity. -/
  weighted : ∀ a b, Icc a b ⊆ I →
    Integrable (fun p : ℝ × E ↦ u p.1 p.2 * (1 + ‖p.2‖) ^ (-((d : ℝ) + 2 * s)))
      ((volume.restrict (Icc a b)).prod volume)

/-- **Weak subsolutions** of `∂ₜu + L_{K(t)} u ≤ f` on `I × Ω`. -/
def IsParabolicNonlocalSub (s : ℝ) (I : Set ℝ) (Ω : Set E) (K : ℝ → E → E → ℝ)
    (f u : ℝ → E → ℝ) : Prop :=
  HasParabolicEnergy s I Ω u ∧ ∀ a b, a ≤ b → Icc a b ⊆ I → ∀ φ, IsNonlocalTest s Ω φ →
    (∀ x, 0 ≤ φ x) → (∫ x, u b x * φ x) - (∫ x, u a x * φ x) +
      (∫ t in a..b, nonlocalForm (K t) (u t) φ) ≤ ∫ t in a..b, ∫ x, f t x * φ x

/-- **Weak supersolutions** of `∂ₜu + L_{K(t)} u ≥ f` on `I × Ω`. -/
def IsParabolicNonlocalSuper (s : ℝ) (I : Set ℝ) (Ω : Set E) (K : ℝ → E → E → ℝ)
    (f u : ℝ → E → ℝ) : Prop :=
  HasParabolicEnergy s I Ω u ∧ ∀ a b, a ≤ b → Icc a b ⊆ I → ∀ φ, IsNonlocalTest s Ω φ →
    (∀ x, 0 ≤ φ x) → (∫ t in a..b, ∫ x, f t x * φ x) ≤
      (∫ x, u b x * φ x) - (∫ x, u a x * φ x) + ∫ t in a..b, nonlocalForm (K t) (u t) φ

/-- **Weak solutions** of `∂ₜu + L_{K(t)} u = f` on `I × Ω`. -/
def IsParabolicNonlocalSol (s : ℝ) (I : Set ℝ) (Ω : Set E) (K : ℝ → E → E → ℝ)
    (f u : ℝ → E → ℝ) : Prop :=
  HasParabolicEnergy s I Ω u ∧ ∀ a b, a ≤ b → Icc a b ⊆ I → ∀ φ, IsNonlocalTest s Ω φ →
    (∫ x, u b x * φ x) - (∫ x, u a x * φ x) + (∫ t in a..b, nonlocalForm (K t) (u t) φ) =
      ∫ t in a..b, ∫ x, f t x * φ x

variable {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### Elementary operations -/

/-- A weak solution is a subsolution. -/
theorem IsParabolicNonlocalSol.sub (h : IsParabolicNonlocalSol s I Ω K f u) :
    IsParabolicNonlocalSub s I Ω K f u :=
  ⟨h.1, fun a b hab hI φ hφ _ ↦ (h.2 a b hab hI φ hφ).le⟩

/-- A weak solution is a supersolution. -/
theorem IsParabolicNonlocalSol.super (h : IsParabolicNonlocalSol s I Ω K f u) :
    IsParabolicNonlocalSuper s I Ω K f u :=
  ⟨h.1, fun a b hab hI φ hφ _ ↦ (h.2 a b hab hI φ hφ).ge⟩

/-- The class is stable under `u ↦ −u`. -/
theorem HasParabolicEnergy.neg (h : HasParabolicEnergy s I Ω u) :
    HasParabolicEnergy s I Ω fun t x ↦ -u t x where
  measurable := h.measurable.neg
  memLp C hC hC' t ht := (h.memLp C hC hC' t ht).neg
  tendsto C hC hC' t ht := by
    refine (h.tendsto C hC hC' t ht).congr fun τ ↦ ?_
    congr 1 with x
    ring
  energy C hC hC' a b hab := by
    refine (h.energy C hC hC' a b hab).congr (.of_forall fun p ↦ ?_)
    ring
  weighted a b hab := by
    refine (h.weighted a b hab).neg.congr (.of_forall fun p ↦ ?_)
    simp only [Pi.neg_apply, neg_mul]

/-- The class is stable under sums. -/
theorem HasParabolicEnergy.add {v : ℝ → E → ℝ} (h : HasParabolicEnergy s I Ω u)
    (h' : HasParabolicEnergy s I Ω v) : HasParabolicEnergy s I Ω fun t x ↦ u t x + v t x where
  measurable := h.measurable.add h'.measurable
  memLp C hC hC' t ht := (h.memLp C hC hC' t ht).add (h'.memLp C hC hC' t ht)
  tendsto C hC hC' t ht := by
    have h1 := ((h.tendsto C hC hC' t ht).const_mul 2).add ((h'.tendsto C hC hC' t ht).const_mul 2)
    rw [mul_zero, add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun τ ↦ integral_nonneg fun x ↦ sq_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hi : Integrable (fun x ↦ (u τ x - u t x) ^ 2) (volume.restrict C) :=
      ((h.memLp C hC hC' τ hτ).sub (h.memLp C hC hC' t ht)).integrable_sq
    have hi' : Integrable (fun x ↦ (v τ x - v t x) ^ 2) (volume.restrict C) :=
      ((h'.memLp C hC hC' τ hτ).sub (h'.memLp C hC hC' t ht)).integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul 2) (hi'.const_mul
      2)]
    refine integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
      ((hi.const_mul 2).add (hi'.const_mul 2)) (.of_forall fun x ↦ ?_)
    dsimp only
    nlinarith [sq_nonneg (u τ x - u t x - (v τ x - v t x))]
  energy C hC hC' a b hab := by
    have hu := h.measurable
    have hv := h'.measurable
    refine Integrable.mono' (((h.energy C hC hC' a b hab).const_mul 2).add
      ((h'.energy C hC hC' a b hab).const_mul 2)) ?_ (.of_forall fun p ↦ ?_)
    · have h1 : Measurable fun p : ℝ × E × E ↦ u p.1 p.2.1 :=
        hu.comp (measurable_fst.prodMk measurable_snd.fst)
      have h2 : Measurable fun p : ℝ × E × E ↦ u p.1 p.2.2 :=
        hu.comp (measurable_fst.prodMk measurable_snd.snd)
      have h3 : Measurable fun p : ℝ × E × E ↦ v p.1 p.2.1 :=
        hv.comp (measurable_fst.prodMk measurable_snd.fst)
      have h4 : Measurable fun p : ℝ × E × E ↦ v p.1 p.2.2 :=
        hv.comp (measurable_fst.prodMk measurable_snd.snd)
      exact (((h1.add h3).sub (h2.add h4)).pow_const 2 |>.mul
        (by fun_prop : Measurable fun p : ℝ × E × E ↦
          ‖p.2.1 - p.2.2‖ ^ (-((d : ℝ) + 2 * s)))).aestronglyMeasurable
    · have hk : 0 ≤ ‖p.2.1 - p.2.2‖ ^ (-((d : ℝ) + 2 * s)) := by positivity
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_assoc, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hk
      nlinarith [sq_nonneg (u p.1 p.2.1 - u p.1 p.2.2 - (v p.1 p.2.1 - v p.1 p.2.2))]
  weighted a b hab := by
    refine ((h.weighted a b hab).add (h'.weighted a b hab)).congr (.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply, add_mul]

/-- `−u` is a subsolution for `−f` if `u` is a supersolution for `f`. -/
theorem IsParabolicNonlocalSuper.neg (h : IsParabolicNonlocalSuper s I Ω K f u) :
    IsParabolicNonlocalSub s I Ω K (fun t x ↦ -f t x) fun t x ↦ -u t x := by
  refine ⟨h.1.neg, fun a b hab hI φ hφ hφ0 ↦ ?_⟩
  have := h.2 a b hab hI φ hφ hφ0
  simp only [nonlocalForm_neg_left, neg_mul, integral_neg, intervalIntegral.integral_neg]
  linarith

/-- `−u` is a supersolution for `−f` if `u` is a subsolution for `f`. -/
theorem IsParabolicNonlocalSub.neg (h : IsParabolicNonlocalSub s I Ω K f u) :
    IsParabolicNonlocalSuper s I Ω K (fun t x ↦ -f t x) fun t x ↦ -u t x := by
  refine ⟨h.1.neg, fun a b hab hI φ hφ hφ0 ↦ ?_⟩
  have := h.2 a b hab hI φ hφ hφ0
  simp only [nonlocalForm_neg_left, neg_mul, integral_neg, intervalIntegral.integral_neg]
  linarith

/-- Weak solutions are stable under `u ↦ −u`. -/
theorem IsParabolicNonlocalSol.neg (h : IsParabolicNonlocalSol s I Ω K f u) :
    IsParabolicNonlocalSol s I Ω K (fun t x ↦ -f t x) fun t x ↦ -u t x := by
  refine ⟨h.1.neg, fun a b hab hI φ hφ ↦ ?_⟩
  have := h.2 a b hab hI φ hφ
  simp only [nonlocalForm_neg_left, neg_mul, integral_neg, intervalIntegral.integral_neg]
  linarith

/-- Restriction of the class to smaller sets. -/
theorem HasParabolicEnergy.mono {I' : Set ℝ} {Ω' : Set E} (h : HasParabolicEnergy s I Ω u)
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) : HasParabolicEnergy s I' Ω' u where
  measurable := h.measurable
  memLp C hC hC' t ht := h.memLp C (hC.trans hΩ) hC' t (hI ht)
  tendsto C hC hC' t ht :=
    (h.tendsto C (hC.trans hΩ) hC' t (hI ht)).mono_left (nhdsWithin_mono _ hI)
  energy C hC hC' a b hab := h.energy C (hC.trans hΩ) hC' a b (hab.trans hI)
  weighted a b hab := h.weighted a b (hab.trans hI)

/-- Restriction of subsolutions. -/
theorem IsParabolicNonlocalSub.mono {I' : Set ℝ} {Ω' : Set E}
    (h : IsParabolicNonlocalSub s I Ω K f u) (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsParabolicNonlocalSub s I' Ω' K f u :=
  ⟨h.1.mono hI hΩ, fun a b hab hab' φ hφ ↦ h.2 a b hab (hab'.trans hI) φ (hφ.mono hΩ)⟩

/-- Restriction of supersolutions. -/
theorem IsParabolicNonlocalSuper.mono {I' : Set ℝ} {Ω' : Set E}
    (h : IsParabolicNonlocalSuper s I Ω K f u) (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsParabolicNonlocalSuper s I' Ω' K f u :=
  ⟨h.1.mono hI hΩ, fun a b hab hab' φ hφ ↦ h.2 a b hab (hab'.trans hI) φ (hφ.mono hΩ)⟩

/-- Restriction of solutions. -/
theorem IsParabolicNonlocalSol.mono {I' : Set ℝ} {Ω' : Set E}
    (h : IsParabolicNonlocalSol s I Ω K f u) (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsParabolicNonlocalSol s I' Ω' K f u :=
  ⟨h.1.mono hI hΩ, fun a b hab hab' φ hφ ↦ h.2 a b hab (hab'.trans hI) φ (hφ.mono hΩ)⟩

/-! ### Time slices -/

/-- Finite energy on a set from integrability of `|g(x) − g(y)|² |x − y|^{−d−2s}`. -/
theorem fracDiffENorm_lt_top_of_integrableOn {S : Set E} {g : E → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict S))
    (h : Integrable (fun z : E × E ↦ (g z.1 - g z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      ((volume.restrict S).prod (volume.restrict S))) : fracDiffENorm volume S 2 s g < ⊤ := by
  refine ((memLp_two_iff_integrable_sq (hg.fracDiffQuot 2 s)).2 ?_).eLpNorm_lt_top
  simpa only [fracDiffQuot_two_sq] using h

/-- **Almost every time slice** of a function of parabolic energy is of local energy in every open
set with compact closure in `Ω`. -/
theorem HasParabolicEnergy.ae_hasLocalEnergy (h : HasParabolicEnergy s I Ω u) {C : Set E}
    (hC : C ⊆ Ω) (hC' : IsCompact C) {a b : ℝ} (hab : Icc a b ⊆ I) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasLocalEnergy s (interior C) (u t) := by
  filter_upwards [(h.energy C hC hC' a b hab).prod_right_ae, (h.weighted a b hab).prod_right_ae,
    ae_restrict_mem measurableSet_Icc] with t h1 h2 ht
  exact ⟨h2, fun D hD _ ↦ (h.memLp C hC hC' t (hab ht)).mono_measure
    (Measure.restrict_mono (hD.trans interior_subset) le_rfl), fun D hD _ ↦
      (fracDiffENorm_mono_set (hD.trans interior_subset) _).trans_lt
        (fracDiffENorm_lt_top_of_integrableOn (h.memLp C hC hC' t (hab ht)).aestronglyMeasurable
          h1)⟩

/-! ### A bound of the form -/

/-- Local energy functions are stable under multiples. -/
theorem HasLocalEnergy.const_mul {u : E → ℝ} (h : HasLocalEnergy s Ω u) (c : ℝ) :
    HasLocalEnergy s Ω fun x ↦ c * u x where
  weighted := by
    refine (h.weighted.integrable.const_mul c).congr (.of_forall fun x ↦ ?_)
    ring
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

/-- The integral `∫ |u(y)| (1 + |y|)^{−d−2s} dy`. -/
def weightedIntegral (s : ℝ) (u : E → ℝ) : ℝ :=
  ∫ y, |u y| * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))

/-- The local energy is nonnegative. -/
theorem localEnergySq_nonneg (s : ℝ) (C : Set E) (u : E → ℝ) : 0 ≤ localEnergySq s C u :=
  add_nonneg (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The weighted integral is nonnegative. -/
theorem weightedIntegral_nonneg (s : ℝ) (u : E → ℝ) : 0 ≤ weightedIntegral s u :=
  integral_nonneg fun _ ↦ by positivity

/-- The local energy is quadratic. -/
theorem localEnergySq_const_mul (s : ℝ) (C : Set E) (u : E → ℝ) (c : ℝ) :
    localEnergySq s C (fun x ↦ c * u x) = c ^ 2 * localEnergySq s C u := by
  simp only [localEnergySq, mul_add, ← integral_const_mul]
  congr 1 <;> congr 1 with x <;> ring

/-- The weighted integral is homogeneous. -/
theorem weightedIntegral_const_mul (s : ℝ) (u : E → ℝ) (c : ℝ) :
    weightedIntegral s (fun x ↦ c * u x) = |c| * weightedIntegral s u := by
  simp only [weightedIntegral, ← integral_const_mul]
  congr 1 with x
  rw [abs_mul]
  ring

/-- `∫ |φ| ≤ |C|^{1/2} (∫ φ²)^{1/2}` for `φ ∈ L²` which vanishes outside `C`. -/
theorem integral_abs_le_sqrt_mul {C : Set E} (hC : IsCompact C) {φ : E → ℝ}
    (hφ : MemLp φ 2 volume) (h0 : ∀ x ∉ C, φ x = 0) :
    ∫ x, |φ x| ≤ √(volume C).toReal * √(∫ x, φ x ^ 2) := by
  have h1 : MemLp (C.indicator fun _ : E ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hC.measurableSet.nullMeasurableSet 1 (.inr hC.measure_lt_top.ne)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure E))
    Real.HolderConjugate.two_two (f := C.indicator fun _ ↦ (1 : ℝ)) (g := fun x ↦ |φ x|)
    (.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (.of_forall fun x ↦ abs_nonneg _) (by simpa using h1)
    (by rw [ENNReal.ofReal_ofNat]; exact hφ.abs)
  have e1 : ∀ x, C.indicator (fun _ ↦ (1 : ℝ)) x * |φ x| = |φ x| := fun x ↦ by
    by_cases hx : x ∈ C <;> simp [hx, h0]
  have e2 : ∀ x, C.indicator (fun _ ↦ (1 : ℝ)) x ^ (2 : ℝ) = C.indicator (fun _ ↦ (1 : ℝ)) x :=
    fun x ↦ by by_cases hx : x ∈ C <;> simp [hx]
  simp only [e1, e2, Real.rpow_two, sq_abs] at h
  rw [integral_indicator_const _ hC.measurableSet, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at h
  exact h

/-- The integral of a combination of five functions. -/
private theorem integral_combination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f₁ f₂ f₃ f₄ f₅ : X → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) (c₁ c₂ c₃ : ℝ) :
    Integrable (fun x ↦ c₁ * f₁ x + c₂ * f₂ x + f₃ x + c₃ * (f₄ x + f₅ x)) μ ∧
      ∫ x, (c₁ * f₁ x + c₂ * f₂ x + f₃ x + c₃ * (f₄ x + f₅ x)) ∂μ =
        c₁ * ∫ x, f₁ x ∂μ + c₂ * ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ +
          c₃ * (∫ x, f₄ x ∂μ + ∫ x, f₅ x ∂μ) := by
  have i₁₂ : Integrable (fun x ↦ c₁ * f₁ x + c₂ * f₂ x) μ := (h₁.const_mul c₁).add (h₂.const_mul c₂)
  have i₁₂₃ : Integrable (fun x ↦ c₁ * f₁ x + c₂ * f₂ x + f₃ x) μ := i₁₂.add h₃
  have i₄₅ : Integrable (fun x ↦ c₃ * (f₄ x + f₅ x)) μ := (h₄.add h₅).const_mul c₃
  refine ⟨i₁₂₃.add i₄₅, ?_⟩
  rw [integral_add i₁₂₃ i₄₅, integral_add i₁₂ h₃, integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add h₄ h₅]

/-- The integral of the absolute value of the integrand of the form, for `φ` vanishing outside
`C`. -/
private theorem integral_abs_nonlocalIntegrand_le {C C' Ω : Set E} {K : E → E → ℝ} {u φ : E → ℝ}
    {M : ℝ} (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K) (hΩ : IsOpen Ω)
    (hu : HasLocalEnergy s Ω u) (hφ : IsNonlocalTest s Ω φ) (hM0 : 0 ≤ M)
    (h0 : ∀ x ∉ C, φ x = 0) (hM : ∀ x ∈ C, ∀ y ∉ C',
      ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤ M * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)))
    (hCC' : C ⊆ C') (hC' : IsCompact C') (hC'Ω : C' ⊆ Ω) :
    ∫ z, |nonlocalIntegrand K u φ z| ∂(volume.prod volume) ≤
      (|Lam| + 1) * (∫ z : E × E, (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
        ∂((volume.restrict C').prod (volume.restrict C'))) + |Lam| * gagliardoSq s φ +
      2 * A * (∫ x, φ x ^ 2) +
      |Lam| * M * (2 * ∫ z, formTailMajorant s u φ z ∂(volume.prod volume)) := by
  have hG : Integrable (fun z : E × E ↦ (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      ((volume.restrict C').prod (volume.restrict C')) :=
    integrable_sq_sub_of_fracDiffENorm_lt_top (hu.energy _ hC'Ω hC')
  have hG₁ : Integrable ((C' ×ˢ C').indicator
      fun z : E × E ↦ (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)))
      (volume.prod volume) := by
    rwa [integrable_indicator_iff (hC'.measurableSet.prod hC'.measurableSet), IntegrableOn,
      ← Measure.prod_restrict]
  have hH := integrable_add_sq_mul_kernelDrift hK hφ.memLp
  have hF := integrable_formTailMajorant hs hu hφ
  have hF' : Integrable (fun z : E × E ↦ formTailMajorant s u φ z.swap) (volume.prod volume) :=
    hF.swap
  have e1 : ∫ z, (C' ×ˢ C').indicator (fun z : E × E ↦ (u z.1 - u z.2) ^ 2 *
      ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) z ∂(volume.prod volume) =
        ∫ z : E × E, (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
          ∂((volume.restrict C').prod (volume.restrict C')) := by
    rw [integral_indicator (hC'.measurableSet.prod hC'.measurableSet), Measure.prod_restrict]
  have e2 : ∫ z : E × E, formTailMajorant s u φ z.swap ∂(volume.prod volume) =
      ∫ z, formTailMajorant s u φ z ∂(volume.prod volume) := integral_prod_swap _
  obtain ⟨hi, he⟩ := integral_combination hG₁ hφ.integrable_sq_sub hH.1 hF hF' (|Lam| + 1) |Lam|
    (|Lam| * M)
  refine (integral_mono_ae (integrable_nonlocalIntegrand hs hK hu hΩ hφ).abs hi ?_).trans ?_
  · filter_upwards [hK.ae_bounds] with z ⟨h1, h1', h2, h2'⟩
    have hL : ∀ {t}, t ≤ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) →
        t ≤ |Lam| * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := fun h ↦
      h.trans (mul_le_mul_of_nonneg_right (le_abs_self Lam) (by positivity))
    refine (abs_nonlocalIntegrand_le_majorant hCC' hM0 hM h0 hK.lam_pos h1 h1' (hL h2)
      (hL h2')).trans (le_of_eq ?_)
    ring
  · rw [he, e1, e2, ← two_mul]
    have h3 := hH.2
    unfold gagliardoSq
    linarith

/-- The bound of the form with the parameter `1`. -/
private theorem exists_abs_nonlocalForm_le_young_one (hs : 0 < s) (Lam A : ℝ) {C C' : Set E}
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ interior C') :
    ∃ B : ℝ, 0 < B ∧ ∀ (lam : ℝ) (Ω : Set E) (K : E → E → ℝ) (u φ : E → ℝ),
      IsNonlocalKernel s lam Lam A K → IsOpen Ω → C' ⊆ Ω → HasLocalEnergy s Ω u →
      IsNonlocalTest s Ω φ → (∀ x ∉ C, φ x = 0) → |nonlocalForm K u φ| ≤
        B * (localEnergySq s C' u + (gagliardoSq s φ + ∫ x, φ x ^ 2) +
          weightedIntegral s u * √(∫ x, φ x ^ 2)) := by
  obtain ⟨δ, hδ, hδC⟩ := hC.exists_cthickening_subset_open isOpen_interior hCC'
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight (d := d) hs hC hδ
  have hfar : ∀ x ∈ C, ∀ y ∉ C', δ ≤ ‖x - y‖ := fun x hx y hy ↦ by
    by_contra h
    exact hy (interior_subset (hδC (mem_cthickening_of_dist_le y x δ _ hx
      (by rw [dist_comm, dist_eq_norm]; linarith))))
  set W := ∫ y : E, (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) with hW
  have hWi : Integrable fun y : E ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) := by
    simpa only [one_mul] using (integrableWeighted_const (d := d)
      (show 0 < 2 * s by positivity) 1).integrable
  have hW0 : 0 ≤ W := integral_nonneg fun _ ↦ by positivity
  set V := √(volume C).toReal
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  refine ⟨|Lam| + 1 + |A| + |Lam| * M * (W + V), by positivity, fun lam Ω K u φ hK hΩ hC'Ω hu hφ h0
    ↦ ?_⟩
  have hum := hu.memLp C' hC'Ω hC'
  have hφ2 := hφ.memLp.integrable_sq
  have huw : Integrable fun y : E ↦ |u y| * (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)) := by
    refine hu.weighted.integrable.norm.congr (.of_forall fun y ↦ ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s)))]
  have hT : ∫ z, formTailMajorant s u φ z ∂(volume.prod volume) ≤
      1 / 2 * ((∫ x in C', u x ^ 2) + ∫ x, φ x ^ 2) * W +
        V * √(∫ x, φ x ^ 2) * weightedIntegral s u := by
    have e : ∫ z, formTailMajorant s u φ z ∂(volume.prod volume) =
        (∫ x, |u x * φ x|) * W + (∫ x, |φ x|) * weightedIntegral s u := by
      rw [hW, weightedIntegral, ← integral_prod_mul, ← integral_prod_mul, ← integral_add
        ((hu.integrable_mul hφ).abs.mul_prod hWi) (hφ.integrable.abs.mul_prod huw)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [formTailMajorant]
    have h1 : ∫ x, |u x * φ x| ≤ 1 / 2 * ((∫ x in C', u x ^ 2) + ∫ x, φ x ^ 2) := by
      rw [← integral_indicator hC'.measurableSet, ← integral_add
        ((integrable_indicator_iff hC'.measurableSet).2 hum.integrable_sq) hφ2,
        ← integral_const_mul]
      refine integral_mono (hu.integrable_mul hφ).abs ((((integrable_indicator_iff
        hC'.measurableSet).2 hum.integrable_sq).add hφ2).const_mul _) fun x ↦ ?_
      by_cases hx : x ∈ C'
      · simp only [indicator_of_mem hx, abs_mul]
        nlinarith [sq_nonneg (|u x| - |φ x|), sq_abs (u x), sq_abs (φ x)]
      · have : φ x = 0 := h0 x fun h ↦ hx (interior_subset (hCC' h))
        simp [this, hx]
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 hW0) (mul_le_mul_of_nonneg_right
      (integral_abs_le_sqrt_mul hC hφ.memLp h0) (weightedIntegral_nonneg s u))
  have hbd := integral_abs_nonlocalIntegrand_le hs hK hΩ hu hφ hM0 h0
    (fun x hx y hy ↦ hM x hx y (hfar x hx y hy)) (hCC'.trans interior_subset) hC' hC'Ω
  have hform : |nonlocalForm K u φ| ≤ 1 / 2 * ∫ z, |nonlocalIntegrand K u φ z|
      ∂(volume.prod volume) := by
    rw [nonlocalForm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
  set X := ∫ z : E × E, (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
    ∂((volume.restrict C').prod (volume.restrict C')) with hX
  set Y := ∫ x in C', u x ^ 2 with hY
  have hX0 : 0 ≤ X := integral_nonneg fun _ ↦ by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun _ ↦ sq_nonneg _
  set Z := ∫ x, φ x ^ 2
  have hZ0 : 0 ≤ Z := integral_nonneg fun _ ↦ sq_nonneg _
  have hg0 := gagliardoSq_nonneg s φ
  have hN0 := weightedIntegral_nonneg s u
  have hloc : localEnergySq s C' u = X + Y := rfl
  rw [hloc]
  set R := weightedIntegral s u * √Z with hR
  have hR0 : 0 ≤ R := by positivity
  have hLM : 0 ≤ |Lam| * M := by positivity
  have h1 := mul_le_mul_of_nonneg_left hT hLM
  have h2 : A * Z ≤ |A| * Z := mul_le_mul_of_nonneg_right (le_abs_self A) hZ0
  have hLp := abs_nonneg Lam
  have hAp := abs_nonneg A
  have h3 : 1 / 2 * ((|Lam| + 1) * X + |Lam| * gagliardoSq s φ + 2 * A * Z +
      |Lam| * M * (2 * ∫ z, formTailMajorant s u φ z ∂(volume.prod volume))) ≤
        (|Lam| + 1) * X + |Lam| * gagliardoSq s φ + |A| * Z +
          |Lam| * M * ((Y + Z) * W + V * R) := by
    have : |Lam| * M * (1 / 2 * (Y + Z) * W + V * √Z * weightedIntegral s u) ≤
        |Lam| * M * ((Y + Z) * W + V * R) := by
      refine mul_le_mul_of_nonneg_left ?_ hLM
      have : 0 ≤ (Y + Z) * W := by positivity
      rw [hR]
      linarith
    have a1 : 0 ≤ (|Lam| + 1) * X := by positivity
    have a2 : 0 ≤ |Lam| * gagliardoSq s φ := by positivity
    linarith
  refine hform.trans ((mul_le_mul_of_nonneg_left hbd (by norm_num)).trans (h3.trans ?_))
  set G := gagliardoSq s φ
  have b1 : 0 ≤ |A| * (X + Y + G + R) := by positivity
  have b2 : 0 ≤ (|Lam| + 1) * (Y + Z + R) + G := by positivity
  have b3 : 0 ≤ |Lam| * M * (W * (X + G + R) + V * (X + Y + G + Z)) := by positivity
  linarith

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
  have ha2 : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hu' : HasLocalEnergy s Ω fun x ↦ √δ * u x := hu.const_mul _
  have := h lam Ω K _ _ hK hΩ hC'Ω hu' (hφ.const_mul (√δ)⁻¹) fun x hx ↦ by simp [h0 x hx]
  have e2 : ∫ x, ((√δ)⁻¹ * φ x) ^ 2 = δ⁻¹ * ∫ x, φ x ^ 2 := by
    simp only [mul_pow, inv_pow, ha2, integral_const_mul]
  rw [nonlocalForm_const_mul_left, nonlocalForm_const_mul_right, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul, localEnergySq_const_mul, gagliardoSq_const_mul,
    weightedIntegral_const_mul, ha2, e2, inv_pow, ha2, abs_of_pos ha, Real.sqrt_mul (by positivity),
    Real.sqrt_inv] at this
  refine this.trans (le_of_eq ?_)
  field_simp

/-! ### Integrability in time -/

/-- The form depends measurably on parameters. -/
theorem stronglyMeasurable_nonlocalForm {X : Type*} [MeasurableSpace X] {K : X → E → E → ℝ}
    {u φ : X → E → ℝ} (hK : Measurable fun p : X × E × E ↦ K p.1 p.2.1 p.2.2)
    (hu : Measurable (Function.uncurry u)) (hφ : Measurable (Function.uncurry φ)) :
    StronglyMeasurable fun x ↦ nonlocalForm (K x) (u x) (φ x) := by
  have h1 : Measurable fun p : X × E × E ↦ u p.1 p.2.1 :=
    hu.comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable fun p : X × E × E ↦ u p.1 p.2.2 :=
    hu.comp (measurable_fst.prodMk measurable_snd.snd)
  have h3 : Measurable fun p : X × E × E ↦ φ p.1 p.2.1 :=
    hφ.comp (measurable_fst.prodMk measurable_snd.fst)
  have h4 : Measurable fun p : X × E × E ↦ φ p.1 p.2.2 :=
    hφ.comp (measurable_fst.prodMk measurable_snd.snd)
  have h5 : Measurable fun p : X × E × E ↦ K p.1 p.2.2 p.2.1 :=
    hK.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have h : Measurable fun p : X × E × E ↦ nonlocalIntegrand (K p.1) (u p.1) (φ p.1) p.2 :=
    (h1.sub h2).mul ((h3.mul hK).sub (h4.mul h5))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.prod volume)).const_mul (1 / 2)

/-- **Integrals of products along continuous paths in `L²`** are continuous. -/
theorem continuousOn_integral_mul_of_tendsto_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : ℝ → X → ℝ} (hF : ∀ t ∈ I, MemLp (F t) 2 μ) (hG : ∀ t ∈ I, MemLp (G t) 2 μ)
    (hF' : ∀ t ∈ I, Tendsto (fun τ ↦ ∫ x, (F τ x - F t x) ^ 2 ∂μ) (𝓝[I] t) (𝓝 0))
    (hG' : ∀ t ∈ I, Tendsto (fun τ ↦ ∫ x, (G τ x - G t x) ^ 2 ∂μ) (𝓝[I] t) (𝓝 0)) :
    ContinuousOn (fun t ↦ ∫ x, F t x * G t x ∂μ) I := by
  have key : ∀ {F : ℝ → X → ℝ}, (∀ t ∈ I, MemLp (F t) 2 μ) →
      (∀ t ∈ I, Tendsto (fun τ ↦ ∫ x, (F τ x - F t x) ^ 2 ∂μ) (𝓝[I] t) (𝓝 0)) → ∀ t : I,
      Tendsto (fun τ : I ↦ eLpNorm (F τ - F t) 2 μ) (𝓝 t) (𝓝 0) := fun h h' t ↦
    L2Convergence.tendsto_eLpNorm_two_of_tendsto_integral_sq
      (.of_forall fun τ ↦ (h τ τ.2).sub (h t t.2)) (tendsto_nhdsWithin_iff_subtype t.2 _ _ |>.1
        (h' t t.2))
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  exact fun t ↦ L2Convergence.tendsto_integral_mul (fun τ : I ↦ hF τ τ.2) (fun τ ↦ hG τ τ.2)
    (hF t t.2) (hG t t.2) (key hF hF' t) (key hG hG' t)

/-- `∫_C u(t)²` is continuous in time. -/
theorem HasParabolicEnergy.continuousOn_setIntegral_sq (h : HasParabolicEnergy s I Ω u) {C : Set E}
    (hC : C ⊆ Ω) (hC' : IsCompact C) : ContinuousOn (fun t ↦ ∫ x in C, u t x ^ 2) I := by
  simpa only [sq] using continuousOn_integral_mul_of_tendsto_sq (h.memLp C hC hC')
    (h.memLp C hC hC') (h.tendsto C hC hC') (h.tendsto C hC hC')

/-- `∫ u(t) φ` is continuous in time for square integrable `φ` with compact support in `Ω`. -/
theorem HasParabolicEnergy.continuousOn_integral_mul (h : HasParabolicEnergy s I Ω u) {C : Set E}
    (hC : C ⊆ Ω) (hC' : IsCompact C) {φ : E → ℝ} (hφ : MemLp φ 2 volume) (h0 : ∀ x ∉ C, φ x = 0) :
    ContinuousOn (fun t ↦ ∫ x, u t x * φ x) I := by
  have e : ∀ t, ∫ x, u t x * φ x = ∫ x in C, u t x * φ x := fun t ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [h0 x hx, mul_zero]).symm
  simp only [e]
  exact continuousOn_integral_mul_of_tendsto_sq (G := fun _ ↦ φ) (h.memLp C hC hC')
    (fun _ _ ↦ hφ.restrict C) (h.tendsto C hC hC') (by simp [tendsto_const_nhds])

/-- The local energy is integrable in time. -/
theorem HasParabolicEnergy.integrableOn_localEnergySq (h : HasParabolicEnergy s I Ω u) {C : Set E}
    (hC : C ⊆ Ω) (hC' : IsCompact C) {a b : ℝ} (hab : Icc a b ⊆ I) :
    IntegrableOn (fun t ↦ localEnergySq s C (u t)) (Icc a b) :=
  (h.energy C hC hC' a b hab).integral_prod_left.add
    ((h.continuousOn_setIntegral_sq hC hC').mono hab).integrableOn_Icc

/-- The weighted integral is integrable in time. -/
theorem HasParabolicEnergy.integrableOn_weightedIntegral (h : HasParabolicEnergy s I Ω u) {a b : ℝ}
    (hab : Icc a b ⊆ I) : IntegrableOn (fun t ↦ weightedIntegral s (u t)) (Icc a b) := by
  refine (h.weighted a b hab).norm.integral_prod_left.congr (.of_forall fun t ↦ ?_)
  simp only [weightedIntegral]
  congr 1 with y
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]

/-- **The form of a function of parabolic energy with a fixed test function** is integrable in
time. -/
theorem HasParabolicEnergy.integrableOn_nonlocalForm (hs : 0 < s)
    (hK : IsParabolicNonlocalKernel s lam Lam A K) (h : HasParabolicEnergy s I Ω u)
    (hΩ : IsOpen Ω) {φ : E → ℝ} (hφ : IsNonlocalTest s Ω φ) {a b : ℝ} (hab : Icc a b ⊆ I) :
    IntegrableOn (fun t ↦ nonlocalForm (K t) (u t) φ) (Icc a b) := by
  obtain ⟨C, hC, hφC, hCΩ⟩ := exists_compact_between hφ.compact hΩ hφ.subset
  obtain ⟨D, hD, hCD, hDΩ⟩ := exists_compact_between hC hΩ hCΩ
  obtain ⟨B, hB, hbd⟩ := exists_abs_nonlocalForm_le_young (d := d) hs Lam A hφ.compact hC hφC
  obtain ⟨ψ, hψ, hφψ⟩ := hφ.memLp.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun t ↦ nonlocalForm (K t) (u t) φ)
      (volume.restrict (Icc a b)) := by
    simp only [nonlocalForm_congr_ae_right hφψ]
    exact (stronglyMeasurable_nonlocalForm (φ := fun _ ↦ ψ) hK.measurable h.measurable
      (hψ.measurable.comp measurable_snd)).aestronglyMeasurable
  refine Integrable.mono' ((((h.integrableOn_localEnergySq hCΩ hC hab).const_mul 1).add
    (integrable_const (1⁻¹ * (gagliardoSq s φ + ∫ x, φ x ^ 2)))).add
      ((h.integrableOn_weightedIntegral hab).mul_const √(∫ x, φ x ^ 2)) |>.const_mul B) hm ?_
  filter_upwards [h.ae_hasLocalEnergy hDΩ hD hab, ae_restrict_of_ae hK.kernel] with t h1 h2
  exact hbd lam (interior D) (K t) (u t) φ h2 isOpen_interior hCD h1
    ⟨hφ.memLp, hφ.energy, hφ.compact, (hφC.trans interior_subset).trans hCD⟩
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx) 1 one_pos

end EllipticRegularity
