import PDEResLib.EllipticRegularity.Elliptic.Schauder.ConstantCoefficients
import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Solutions
import PDEResLib.EllipticRegularity.Parabolic.Schauder.SpaceTime

/-!
# The maximum principle for parabolic equations in non-divergence form

Let `Ω` be a bounded open set. A function with `∂ₜw ≤ tr(A D²w) + b·∇w` in `(T₀, T₁] × Ω`, which is
continuous up to the boundary, is bounded by its maximum on the parabolic boundary, that is, on the
bottom `t = T₀` and on the lateral boundary `x ∈ ∂Ω`. The matrix `A(t, x)` only needs to be
nonnegative, and nothing is assumed about the continuity or the boundedness of `A` and `b`.

## Main results

* `hessianTrace_nonpos`: the trace of a nonnegative matrix with a nonpositive bilinear form.
* `le_of_timeDeriv_le`: the **weak maximum principle**.

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Chapter 2.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter II.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace `tr(A B)` of a nonnegative matrix `A` with a nonpositive symmetric form `B` is
nonpositive. -/
theorem hessianTrace_nonpos {A : E →L[ℝ] E} (hA : ∀ ξ, 0 ≤ inner ℝ (A ξ) ξ)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v) (hB0 : ∀ v, B v v ≤ 0) :
    hessianTrace A B ≤ 0 := by
  obtain ⟨b, m, hm, hb⟩ := exists_diagonal_basis (lam := 0) (fun ξ ↦ by simpa using hA ξ)
    (le_refl ‖A‖)
  rw [hessianTrace_eq_sum_of_diagonal b hb hB]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hm i).1 (hB0 _)

/-- At a local maximum of a function of class `C²` the trace `tr(A D²f)` with a nonnegative matrix
`A` is nonpositive. -/
theorem hessianTrace_fderiv_fderiv_nonpos_of_isLocalMax {A : E →L[ℝ] E}
    (hA : ∀ ξ, 0 ≤ inner ℝ (A ξ) ξ) {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax f x) : hessianTrace A (fderiv ℝ (fderiv ℝ f) x) ≤ 0 := by
  refine hessianTrace_nonpos hA (fun v w ↦ (hf.isSymmSndFDerivAt (by simp)) v w) fun v ↦ ?_
  have h := fderiv_fderiv_self_nonneg_of_isLocalMin hf.neg hmax.neg v
  have h1 : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  change 0 ≤ fderiv ℝ (fderiv ℝ (-f)) x v v at h
  rw [h1, fderiv_neg] at h
  simpa using h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The time derivative is nonnegative at a point where the function is not smaller than at earlier
times. -/
theorem timeDeriv_nonneg_of_le {w : ℝ × E → ℝ} {z : ℝ × E} {T₀ : ℝ} (hT : T₀ < z.1)
    (hd : DifferentiableAt ℝ (fun s ↦ w (s, z.2)) z.1)
    (hmax : ∀ s ∈ Ioo T₀ z.1, w (s, z.2) ≤ w z) : 0 ≤ timeDeriv w z := by
  refine ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (show T₀ - z.1 < 0 by linarith)] with h hh
  refine smul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hh.2.le) (sub_nonpos.2 ?_)
  exact hmax (z.1 + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-- **The weak maximum principle.** If `∂ₜw ≤ tr(A D²w) + b·∇w` in `(T₀, T₁] × Ω` with a bounded
open set `Ω` and a nonnegative matrix `A`, and if `w ≤ M` on the parabolic boundary, then
`w ≤ M`. -/
theorem le_of_timeDeriv_le {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {T₀ T₁ M : ℝ}
    {A : ℝ × E → E →L[ℝ] E} {b : ℝ × E → E} {w : ℝ × E → ℝ}
    (hw : ContinuousOn w (Icc T₀ T₁ ×ˢ closure Ω))
    (hA : ∀ z ∈ Ioc T₀ T₁ ×ˢ Ω, ∀ ξ, 0 ≤ inner ℝ (A z ξ) ξ)
    (ht : ∀ z ∈ Ioc T₀ T₁ ×ˢ Ω, DifferentiableAt ℝ (fun s ↦ w (s, z.2)) z.1)
    (hx : ∀ z ∈ Ioc T₀ T₁ ×ˢ Ω, ContDiffAt ℝ 2 (fun y ↦ w (z.1, y)) z.2)
    (hle : ∀ z ∈ Ioc T₀ T₁ ×ˢ Ω, timeDeriv w z ≤
      hessianTrace (A z) (spaceFDeriv (spaceFDeriv w) z) + spaceFDeriv w z (b z))
    (hbot : ∀ x ∈ closure Ω, w (T₀, x) ≤ M)
    (hlat : ∀ t ∈ Icc T₀ T₁, ∀ x ∈ frontier Ω, w (t, x) ≤ M) :
    ∀ z ∈ Icc T₀ T₁ ×ˢ closure Ω, w z ≤ M := by
  intro z hz
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- the maximum of `w − η (t − T₀)`
  have hz0 : 0 < z.1 - T₀ + 1 := by linarith [hz.1.1]
  set η := ε / (z.1 - T₀ + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod hb.isCompact_closure).exists_isMaxOn ⟨z, hz⟩
    (hw.sub (by fun_prop : Continuous fun y : ℝ × E ↦ η * (y.1 - T₀)).continuousOn)
  have hmax' : ∀ y ∈ Icc T₀ T₁ ×ˢ closure Ω, w y - η * (y.1 - T₀) ≤ w p - η * (p.1 - T₀) :=
    fun y hy ↦ hmax hy
  have hpM : w p ≤ M := by
    by_contra hpM
    have hpT : T₀ < p.1 := lt_of_le_of_ne hp.1.1 fun h ↦ hpM (by
      have := hbot p.2 hp.2
      rwa [h] at this)
    have hpΩ : p.2 ∈ Ω := by
      by_contra h
      exact hpM (hlat p.1 hp.1 p.2 ⟨hp.2, by rwa [hΩ.interior_eq]⟩)
    have hpU : p ∈ Ioc T₀ T₁ ×ˢ Ω := ⟨⟨hpT, hp.1.2⟩, hpΩ⟩
    have h1 : 0 ≤ timeDeriv w p - η := by
      have h2 : HasDerivAt (fun s ↦ w (s, p.2) - η * (s - T₀)) (timeDeriv w p - η) p.1 := by
        simpa [timeDeriv] using
          (ht p hpU).hasDerivAt.fun_sub (((hasDerivAt_id p.1).sub_const T₀).const_mul η)
      rw [← h2.deriv]
      exact timeDeriv_nonneg_of_le (w := fun y ↦ w y - η * (y.1 - T₀)) hpT h2.differentiableAt
        fun s hs ↦ hmax' (s, p.2) ⟨⟨hs.1.le, hs.2.le.trans hp.1.2⟩, hp.2⟩
    have h2 : IsLocalMax (fun y ↦ w (p.1, y)) p.2 := by
      filter_upwards [hΩ.mem_nhds hpΩ] with y hy
      simpa using hmax' (p.1, y) ⟨hp.1, subset_closure hy⟩
    have h3 : spaceFDeriv w p = 0 := h2.fderiv_eq_zero
    have h4 := hle p hpU
    have h5 : hessianTrace (A p) (spaceFDeriv (spaceFDeriv w) p) ≤ 0 :=
      hessianTrace_fderiv_fderiv_nonpos_of_isLocalMax (f := fun y ↦ w (p.1, y)) (hA p hpU)
        (hx p hpU) h2
    rw [h3, zero_apply, add_zero] at h4
    linarith
  have h1 := hmax' z hz
  have h2 : 0 ≤ η * (p.1 - T₀) := mul_nonneg hη0.le (sub_nonneg.2 hp.1.1)
  have h3 : η * (z.1 - T₀ + 1) = ε := div_mul_cancel₀ _ hz0.ne'
  linarith

end EllipticRegularity.Parabolic
