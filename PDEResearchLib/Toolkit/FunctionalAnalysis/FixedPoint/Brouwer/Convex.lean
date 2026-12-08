import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import PDEResearchLib.Toolkit.FunctionalAnalysis.FixedPoint.Brouwer.Ball

/-!
# Brouwer's fixed point theorem for compact convex sets

A continuous self-map of a nonempty compact convex subset of a finite-dimensional real normed
space has a fixed point.

This is the form used in step 2 of Evans' proof of Schauder's theorem
(`pde_latex/PDE/Methods/FixedPoint/SchauderFixedPoint.tex`), where Brouwer is applied to the
convex hull `K_ε` of finitely many points.

The proof reduces to the unit ball (`exists_mem_closedBall_fixedPoint_of_mapsTo`) in two steps.

* A continuous linear equivalence with `ℝᵈ` transports the problem to Euclidean space.
* There, `K` is a retract of a large ball via the nearest-point projection `P_K`, which is
  `1`-Lipschitz. A fixed point `z` of `f ∘ P_K` lies in `K`, so `P_K z = z` and `f z = z`.
-/

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace FixedPoint.Brouwer

section Projection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A nearest point of the complete convex set `K` to `u`, characterized by the variational
inequality `⟪u - P u, w - P u⟫ ≤ 0` for `w ∈ K`. -/
theorem exists_nearest {K : Set F} (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K)
    (u : F) : ∃ v ∈ K, ∀ w ∈ K, inner ℝ (u - v) (w - v) ≤ 0 := by
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hK u
  exact ⟨v, hv, (norm_eq_iInf_iff_real_inner_le_zero hK hv).mp hmin⟩

/-- A retraction onto a nonempty complete convex set that is `1`-Lipschitz. -/
theorem exists_lipschitz_retraction {K : Set F} (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) :
    ∃ P : F → F, LipschitzWith 1 P ∧ MapsTo P univ K ∧ ∀ x ∈ K, P x = x := by
  choose P hPK hPvar using exists_nearest hne hc hK
  refine ⟨P, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x _ => hPK x, fun x hx => ?_⟩
  · simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have h1 := hPvar x (P y) (hPK y)
    have h2 := hPvar y (P x) (hPK x)
    have key : ‖P x - P y‖ ^ 2 ≤ inner ℝ (x - y) (P x - P y) := by
      have : inner ℝ (x - y) (P x - P y) - ‖P x - P y‖ ^ 2
          = -(inner ℝ (x - P x) (P y - P x)) - inner ℝ (y - P y) (P x - P y) := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_comm]
        ring
      linarith
    have hcs := real_inner_le_norm (x - y) (P x - P y)
    rcases (norm_nonneg (P x - P y)).lt_or_eq with hpos | hzero
    · nlinarith
    · rw [← hzero]
      exact norm_nonneg _
  · have h := hPvar x x hx
    have : inner ℝ (x - P x) (x - P x) ≤ 0 := h
    rw [real_inner_self_eq_norm_sq] at this
    have : ‖x - P x‖ = 0 := by nlinarith [norm_nonneg (x - P x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

end Projection

variable {n : ℕ}

/-- **Brouwer's fixed point theorem** for nonempty compact convex subsets of `ℝⁿ`. -/
theorem exists_fixedPoint_of_isCompact_of_convex_euclidean {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  obtain ⟨P, hPlip, hPK, hPid⟩ := exists_lipschitz_retraction hne hK.isComplete hconv
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0 + 1 with hRdef
  have hR : 0 < R := by positivity
  have hKR : K ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (by
    simp only [hRdef]; linarith [le_max_left R₀ 0]))
  set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => R⁻¹ • f (P (R • z))
    with hhdef
  have hcomp : Continuous fun z : EuclideanSpace ℝ (Fin n) => P (R • z) :=
    hPlip.continuous.comp (continuous_const_smul R)
  have hhc : ContinuousOn h (closedBall 0 1) := by
    refine (continuous_const_smul R⁻¹).comp_continuousOn ?_
    exact hf.comp_continuous hcomp (fun z => hPK (mem_univ _)) |>.continuousOn
  have hhmaps : MapsTo h (closedBall 0 1) (closedBall 0 1) := by
    intro z _
    have hfz : f (P (R • z)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
      hKR (hmaps (hPK (mem_univ _)))
    rw [mem_closedBall_zero_iff] at hfz ⊢
    rw [hhdef, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    calc R⁻¹ * ‖f (P (R • z))‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hfz (by positivity)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  obtain ⟨z, -, hz⟩ := exists_mem_closedBall_fixedPoint_of_mapsTo hhc hhmaps
  have hRz : f (P (R • z)) = R • z := by
    have := congrArg (fun v => R • v) hz
    simpa [hhdef, smul_smul, mul_inv_cancel₀ hR.ne'] using this
  have hmem : R • z ∈ K := hRz ▸ hmaps (hPK (mem_univ _))
  refine ⟨R • z, hmem, ?_⟩
  rw [← hPid _ hmem]
  exact hRz.trans (hPid _ hmem).symm

/-- **Brouwer's fixed point theorem.** A continuous self-map of a nonempty compact convex subset
of a finite-dimensional real normed space has a fixed point. -/
theorem exists_fixedPoint_of_isCompact_of_convex_of_finiteDimensional {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) {f : V → V}
    (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  set e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  set K' := e '' K
  set f' := fun y => e (f (e.symm y))
  have hK' : IsCompact K' := hK.image e.continuous
  have hconv' : Convex ℝ K' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • z, hconv hx hz ha hb hab, by simp⟩
  have hmaps' : MapsTo f' K' K' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hmaps hx, by simp [f']⟩
  have hf' : ContinuousOn f' K' := by
    refine e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_fixedPoint_of_isCompact_of_convex_euclidean hK' hconv'
      (hne.image e) hf' hmaps'
  refine ⟨x, hx, e.injective ?_⟩
  simpa [f'] using hy

end FixedPoint.Brouwer
