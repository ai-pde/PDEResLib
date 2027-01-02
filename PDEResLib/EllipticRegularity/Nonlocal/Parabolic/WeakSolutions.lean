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
    have hi := ((h.memLp C hC hC' τ hτ).sub (h.memLp C hC hC' t ht)).integrable_sq.const_mul 2
    have hi' := ((h'.memLp C hC hC' τ hτ).sub (h'.memLp C hC hC' t ht)).integrable_sq.const_mul 2
    rw [← integral_const_mul, ← integral_const_mul]
    refine (integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _) (hi.add hi')
      (.of_forall fun x ↦ ?_)).trans_eq (integral_add hi hi')
    simp only [Pi.add_apply, Pi.sub_apply]
    nlinarith [sq_nonneg (u τ x - u t x - (v τ x - v t x))]
  energy C hC hC' a b hab := by
    have hu := h.measurable
    have hv := h'.measurable
    refine Integrable.mono' (((h.energy C hC hC' a b hab).const_mul 2).add
      ((h'.energy C hC hC' a b hab).const_mul 2)) (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_assoc, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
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

/-! ### Integrability in time -/

/-- The form depends measurably on parameters. -/
theorem stronglyMeasurable_nonlocalForm {X : Type*} [MeasurableSpace X] {K : X → E → E → ℝ}
    {u φ : X → E → ℝ} (hK : Measurable fun p : X × E × E ↦ K p.1 p.2.1 p.2.2)
    (hu : Measurable (Function.uncurry u)) (hφ : Measurable (Function.uncurry φ)) :
    StronglyMeasurable fun x ↦ nonlocalForm (K x) (u x) (φ x) := by
  have hK' : Measurable fun p : X × E × E ↦ K p.1 p.2.2 p.2.1 :=
    hK.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have h : Measurable fun p : X × E × E ↦ nonlocalIntegrand (K p.1) (u p.1) (φ p.1) p.2 := by
    unfold nonlocalIntegrand
    fun_prop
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
