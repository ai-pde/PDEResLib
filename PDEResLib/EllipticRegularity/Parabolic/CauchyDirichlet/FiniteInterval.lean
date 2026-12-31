import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.Existence
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.TimeFactors

/-!
# The Cauchy–Dirichlet problem on a finite time interval
 On a finite time interval `(0, T)` the sign of the coefficient `c` is not relevant, because the
factor `e^{κt}` changes `c` by the constant `κ`. The coefficients and the data on `(0, T) × Ω`
extend to all times. For data which vanish at the time zero this gives solutions with zero initial
and boundary values.

## Main results

* `IsClassicalSolution.exp_smul`: the change of the coefficient `c`.
* `exists_isClassicalSolution_of_tendsto_zero`: existence for data which vanish at the time zero.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter IV.
-/

open Metric Set Filter Bornology TopologicalSpace
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {α lam M N T : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **The factor `e^{κt}`** changes the coefficient `c` by `κ`. -/
theorem IsClassicalSolution.exp_smul {U : Set (ℝ × 𝔼 d)}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c f u : ℝ × (𝔼 d) → ℝ}
    (hu : IsClassicalSolution U A b c f u) (κ : ℝ) :
    IsClassicalSolution U A b (fun z ↦ c z + κ) (fun z ↦ Real.exp (κ * z.1) • f z)
      fun z ↦ Real.exp (κ * z.1) • u z := by
  have hp : ∀ z ∈ U, HasDerivAt (fun t ↦ Real.exp (κ * t)) (Real.exp (κ * z.1) * κ) z.1 :=
    fun z _ ↦ by simpa using ((hasDerivAt_id z.1).const_mul κ).exp
  obtain ⟨h1, h2, h3⟩ := derivatives_time_smul (p' := fun t ↦ Real.exp (κ * t) * κ) hu.isC21On hp
  refine ⟨hu.isC21On.time_smul (p' := fun t ↦ Real.exp (κ * t) * κ) hp
    (by fun_prop), fun z hz ↦ ?_⟩
  rw [h1 hz, h3, h2]
  beta_reduce
  rw [hu.equation z hz, hessianTrace_smul, smul_apply]
  simp only [smul_eq_mul]
  ring

/-- The bounds of the factor `e^{κt}` for bounded times. -/
theorem exists_parabolicHolderBound_exp {E : Type*} [NormedAddCommGroup E] (hα : 0 ≤ α)
    (hα1 : α ≤ 1) {κ : ℝ} (hκ : 0 ≤ κ) (T : ℝ) (B : Set E) :
    ∃ P, ParabolicHolderBound α P (fun z : ℝ × E ↦ Real.exp (κ * z.1)) (Iio T ×ˢ B) ∧
      ParabolicHolderBound α P (fun z : ℝ × E ↦ Real.exp (κ * z.1) * κ) (Iio T ×ˢ B) := by
  have h0 : ∀ t ∈ Iio T, |Real.exp (κ * t)| ≤ Real.exp (κ * T) := fun t ht ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    gcongr
    exact (mem_Iio.1 ht).le
  have h1 : ∀ t ∈ Iio T, ∀ s ∈ Iio T,
      |Real.exp (κ * t) - Real.exp (κ * s)| ≤ Real.exp (κ * T) * κ * |t - s| := fun t ht s hs ↦
    (convex_Iio T).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun t ↦ Real.exp (κ * t)) (f' := fun t ↦ Real.exp (κ * t) * κ)
      (fun r _ ↦ by simpa using (((hasDerivAt_id r).const_mul κ).exp).hasDerivWithinAt)
      (fun r hr ↦ by
        rw [norm_mul, Real.norm_of_nonneg hκ]
        gcongr
        exact h0 r hr) hs ht
  have h2 := parabolicHolderBound_comp_fst (E := E) (P := Real.exp (κ * T))
    (L := Real.exp (κ * T) * κ) hα hα1 (by positivity) (by positivity) h0 h1 B
  have h3 := HolderBound.const_smul (X := ParabolicSpace E) h2 κ
  refine ⟨(2 * Real.exp (κ * T) + Real.exp (κ * T) * κ) +
    ‖κ‖ * (2 * Real.exp (κ * T) + Real.exp (κ * T) * κ),
    HolderBound.mono (X := ParabolicSpace E) h2 Subset.rfl
      (le_add_of_nonneg_right (by positivity)), ?_⟩
  refine HolderBound.congr (X := ParabolicSpace E) (HolderBound.mono (X := ParabolicSpace E) h3
    Subset.rfl (le_add_of_nonneg_left (by positivity))) fun z _ ↦ ?_
  exact mul_comm _ _

variable {Ω : Opens (𝔼 d)} {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d}
  {c f : ℝ × (𝔼 d) → ℝ}

/-- **Existence for data which vanish at the time zero.** Let the coefficients and `f` be bounded in
`C^{α,α/2}((0, T) × Ω)`, where `A` is symmetric and elliptic, and let `f(t, x) → 0` as `t → 0`. Then
there is a solution in `C^{2+α,1+α/2}` with zero initial and boundary values. It is extended by zero
to negative times. -/
theorem exists_isClassicalSolution_of_tendsto_zero (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hT : 0 < T) (hlam : 0 < lam)
    (hlow : ∀ z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hsym : ∀ z ∈ Ioo 0 T ×ˢ (Ω : Set (𝔼 d)), ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η))
    (hA : ParabolicHolderBound α M A (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hb : ParabolicHolderBound α M b (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hc : ParabolicHolderBound α M c (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hf : ParabolicHolderBound α N f (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))))
    (hf0 : ∀ x ∈ Ω, Tendsto f (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] (0, x)) (𝓝 0)) :
    ∃ u, IsClassicalSolution (Ioo 0 T ×ˢ (Ω : Set (𝔼 d))) A b c f u ∧
      IsCausal α (Iio T) Ω u := by
  have hM : 0 ≤ M := HolderBound.nonneg (X := ParabolicSpace (𝔼 d)) hA
  -- the extension of the coefficients and of the data
  obtain ⟨A₁, hA1, hA2, hA3, -⟩ := hA.exists_extension_time hT hα
  obtain ⟨b₁, hb1, hb2, -, -⟩ := hb.exists_extension_time hT hα
  obtain ⟨c₁, hc1, hc2, -, -⟩ := hc.exists_extension_time hT hα
  obtain ⟨f₁, hf1, hf2, -, hf4⟩ := hf.exists_extension_time hT hα
  have hlow1 : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₁ z ξ) ξ := by
    intro z hz ξ
    have h1 : IsClosed {L : (𝔼 d) →L[ℝ] 𝔼 d | lam * ‖ξ‖ ^ 2 ≤ inner ℝ (L ξ) ξ} :=
      isClosed_le continuous_const (by fun_prop)
    exact closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hlow y hy ξ) h1 (hA3 z hz)
  have hsym1 : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), ∀ ξ η,
      inner ℝ (A₁ z ξ) η = inner ℝ ξ (A₁ z η) := by
    intro z hz ξ η
    have h1 : IsClosed {L : (𝔼 d) →L[ℝ] 𝔼 d | inner ℝ (L ξ) η = inner ℝ ξ (L η)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hsym y hy ξ η) h1 (hA3 z hz)
  have hf0' : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), z.1 ≤ 0 → f₁ z = 0 := fun z hz hz0 ↦ by
    have hne : (𝓝[Ioo 0 T ×ˢ (Ω : Set (𝔼 d))] ((0 : ℝ), z.2)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioo hT.ne]
      exact ⟨left_mem_Icc.2 hT.le, subset_closure hz.2⟩
    exact tendsto_nhds_unique (hf4 z.1 hz0 z.2 hz.2) (hf0 z.2 hz.2)
  -- the factor `e^{-Mt}` for positive times
  have hq : ParabolicHolderBound α (2 * 1 + M)
      (fun z : ℝ × (𝔼 d) ↦ Real.exp (-(M * max z.1 0))) (univ ×ˢ (Ω : Set (𝔼 d))) := by
    refine parabolicHolderBound_comp_fst (p := fun t ↦ Real.exp (-(M * max t 0))) hα.le hα1.le hM
      zero_le_one (fun t _ ↦ ?_) (fun t _ s _ ↦ ?_) _
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      positivity
    · refine (abs_exp_neg_sub_le (by positivity) (by positivity)).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs t s 0) hM
  have hg : ParabolicHolderBound α (2 * ((2 * 1 + M) * N))
      (fun z ↦ Real.exp (-(M * max z.1 0)) • f₁ z) (univ ×ˢ (Ω : Set (𝔼 d))) := hq.smul hf2
  have hc2' : ParabolicHolderBound α (M + M) (fun z ↦ c₁ z + -M) (univ ×ˢ (Ω : Set (𝔼 d))) :=
    HolderBound.add (X := ParabolicSpace (𝔼 d)) hc2 (parabolicHolderBound_const
      (by rw [norm_neg, Real.norm_of_nonneg hM]) _)
  have hMM : M ≤ M + M := le_add_of_nonneg_left hM
  obtain ⟨v, hv, hvc⟩ := exists_isClassicalSolution_of_nonpos hΩb hα hα1 hbd hlam hlow1 hsym1
    (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hA2 Subset.rfl hMM)
    (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hb2 Subset.rfl hMM) hc2'
    (fun z hz ↦ by
      have h1 := HolderBound.norm_le (X := ParabolicSpace (𝔼 d)) hc2 z hz
      linarith [le_abs_self (c₁ z), Real.norm_eq_abs (c₁ z)]) hg
    fun z hz hz0 ↦ by simp [hf0' z hz hz0]
  -- the solution
  have hsub : Iio T ×ˢ (Ω : Set (𝔼 d)) ⊆ univ ×ˢ (Ω : Set (𝔼 d)) :=
    prod_mono (subset_univ _) Subset.rfl
  have hopen : IsOpen (Iio T ×ˢ (Ω : Set (𝔼 d)) : Set (ℝ × 𝔼 d)) := isOpen_Iio.prod Ω.isOpen
  have hu := (hv.mono hsub).exp_smul M
  obtain ⟨P, hP, hP'⟩ := exists_parabolicHolderBound_exp hα.le hα1.le hM T (Ω : Set (𝔼 d))
  obtain ⟨K, hK⟩ := hvc.exists_bound
  refine ⟨fun z ↦ Real.exp (M * z.1) • v z, ?_, hu.isC21On, ⟨_, (hK.mono hsub le_rfl).time_smul
    (p := fun t ↦ Real.exp (M * t)) (p' := fun t ↦ Real.exp (M * t) * M)
    (hv.isC21On.mono hsub) (fun z _ ↦ by simpa using ((hasDerivAt_id z.1).const_mul M).exp)
    hP hP'⟩, fun t _ x hx ↦ ?_, fun z hz hz0 ↦ by simp [hvc.eq_zero z (hsub hz) hz0]⟩
  · have hsub' : Ioo 0 T ×ˢ (Ω : Set (𝔼 d)) ⊆ Iio T ×ˢ (Ω : Set (𝔼 d)) :=
      prod_mono (fun _ h ↦ h.2) Subset.rfl
    refine ⟨hu.isC21On.mono hsub', fun z hz ↦ ?_⟩
    rw [hu.equation z (hsub' hz), hA1 hz, hb1 hz, hc1 hz, hf1 hz, max_eq_left hz.1.1.le,
      neg_add_cancel_right]
    congr 1
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  · simpa using (hvc.tendsto_zero t (mem_univ t) x hx).const_smul (Real.exp (M * t))

end EllipticRegularity.Parabolic
