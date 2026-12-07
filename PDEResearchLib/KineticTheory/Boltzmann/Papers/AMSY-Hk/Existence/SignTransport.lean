import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.NonNegativity
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.PeriodicDivergenceTheorem
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Periodic

/-! # Periodic transport cancellation in the negative-part energy -/

open MeasureTheory Set PDEResLib TopologicalSpace
open scoped InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The derivative of `(fun x : ℝ => (min x 0) ^ 2 / 2)` at `r` is `min r 0`. -/
theorem hasDerivAt_half_negative_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ => (min x 0) ^ 2 / 2) (min r 0) r := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε, hε, fun x hxr hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have h := signedNegativePart_sq_remainder_le r (x - r)
  rw [show r + (x - r) = x by ring] at h
  have hh : |min x 0 ^ 2 / 2 - min r 0 ^ 2 / 2 - min r 0 * (x - r)| ≤ (x - r) ^ 2 / 2 :=
    h
  rw [slope_def_field]
  have hr : x ≠ r := by simpa only [mem_compl_iff, mem_singleton_iff] using hxr
  have hden : x - r ≠ 0 := sub_ne_zero.mpr hr
  have he :
      ((min x 0) ^ 2 / 2 - (min r 0) ^ 2 / 2) / (x - r) - min r 0 =
        ((min x 0) ^ 2 - (min r 0) ^ 2 - 2 * min r 0 * (x - r)) / (2 * (x - r)) := by
    field_simp
  rw [he, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp : 0 < |x - r| := abs_pos.mpr hden
  apply (div_lt_iff₀ (mul_pos two_pos hp)).mpr
  rw [show min x 0 ^ 2 - min r 0 ^ 2 - 2 * min r 0 * (x - r) =
    2 * (min x 0 ^ 2 / 2 - min r 0 ^ 2 / 2 - min r 0 * (x - r)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * ((x - r) ^ 2 / 2) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = |x - r| * |x - r| := by rw [← sq, sq_abs]; ring
    _ < ε * (2 * |x - r|) := by nlinarith only [mul_lt_mul_of_pos_right hx hp, mul_pos hε hp]

/-- The transport contribution to the signed energy vanishes on each
smooth periodic spatial slice, with velocity held fixed. -/
theorem integral_periodic_signed_transport_eq_zero {n : ℕ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : PeriodicDivergence.IsUnitPeriodic u) (v : Fin (n + 1) → ℝ) :
    ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1,
      min (u x) 0 * ∑ i, v i * PeriodicDivergence.pd i u x = 0 := by
  let F (x : Fin (n + 1) → ℝ) := ((min (u x) 0) ^ 2 / 2) • v
  let DF (x : Fin (n + 1) → ℝ) :=
    (min (u x) 0 • fderiv ℝ u x).smulRight v
  have hc : Continuous F :=
    (((hu.continuous.min continuous_const).pow 2).div_const 2).smul continuous_const
  have hd (x : Fin (n + 1) → ℝ) : HasFDerivAt F (DF x) x :=
    (((hasDerivAt_half_negative_sq (u x)).comp_hasFDerivAt x
      (hu.differentiable one_ne_zero x).hasFDerivAt).smul_const v)
  have hp : PeriodicDivergence.IsUnitPeriodic F := fun x i => by simp only [F, hper x i]
  have hEq (x : Fin (n + 1) → ℝ) :
      (∑ i, DF x (Pi.single i 1) i) =
        min (u x) 0 * ∑ i, v i * PeriodicDivergence.pd i u x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [DF, PeriodicDivergence.pd, mul_left_comm, mul_comm]
  have hd' : Continuous fun x => ∑ i, DF x (Pi.single i 1) i := by
    simp_rw [hEq]
    refine (hu.continuous.min continuous_const).mul (continuous_finsetSum _ fun i _ => ?_)
    exact continuous_const.mul ((hu.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
      continuous_const)
  simpa only [hEq] using PeriodicDivergence.integral_divergence_eq_zero F DF hc hd hp hd'

/-- A partial derivative cancels against the signed part on the spatial torus. -/
theorem integral_signed_partial_torus_eq_zero {d : Type*} [Fintype d] [DecidableEq d]
    (i : d) (u a : C(UnitAddTorus d, ℝ))
    (hu : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ d => u (TorusSobolev.toTorus x)))
    (ha : ∀ x : EuclideanSpace ℝ d, a (TorusSobolev.toTorus x) =
      fderiv ℝ (fun y => u (TorusSobolev.toTorus y)) x (EuclideanSpace.single i 1)) :
    ∫ x : UnitAddTorus d, min (u x) 0 * a x = 0 := by
  let H (z : ℝ) := (min z 0) ^ 2 / 2
  have hc : ContDiff ℝ 1 H := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hasDerivAt_half_negative_sq x).differentiableAt, ?_⟩
    have he : deriv H = fun x => min x 0 :=
      funext fun x => (hasDerivAt_half_negative_sq x).deriv
    rw [he]
    exact continuous_id.min continuous_const
  let F : C(UnitAddTorus d, ℂ) := ⟨fun x => ((H (u x) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (hc.continuous.comp u.continuous)⟩
  let G : C(UnitAddTorus d, ℂ) := ⟨fun x => ((min (u x) 0 * a x : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((u.continuous.min continuous_const).mul a.continuous)⟩
  have hF : ContDiff ℝ 1 (F ∘ TorusSobolev.toTorus) :=
    Complex.ofRealCLM.contDiff.comp (hc.comp hu)
  let v : EuclideanSpace ℝ d := EuclideanSpace.single i 1
  have hD (x : EuclideanSpace ℝ d) :
      fderiv ℝ (F ∘ TorusSobolev.toTorus) x v = G (TorusSobolev.toTorus x) := by
    have h := (hasDerivAt_half_negative_sq (u (TorusSobolev.toTorus x))).comp_hasFDerivAt x
      (hu.differentiable one_ne_zero x).hasFDerivAt
    have hh := (Complex.ofRealCLM.hasFDerivAt (x := H (u (TorusSobolev.toTorus x)))).comp x h
    change fderiv ℝ (Complex.ofRealCLM ∘ H ∘ fun x => u (TorusSobolev.toTorus x)) x v = _
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, G,
      smul_apply, smul_eq_mul, v, ← ha]
    rfl
  have hw := (hasWeakLineDeriv_of_contDiffOn hF.contDiffOn v :
    HasWeakLineDeriv volume (⊤ : Opens (EuclideanSpace ℝ d))
      (F ∘ TorusSobolev.toTorus) v (fun x => fderiv ℝ (F ∘ TorusSobolev.toTorus) x v))
  rw [show (fun x => fderiv ℝ (F ∘ TorusSobolev.toTorus) x v) =
    G ∘ TorusSobolev.toTorus from funext hD] at hw
  have hInt (f : C(UnitAddTorus d, ℂ)) : Integrable f volume :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := TorusSobolev.mFourierCoeff_eq_of_hasWeakLineDeriv (hInt F) (hInt G)
    (subset_univ _) hw 0
  simp only [UnitAddTorus.mFourierCoeff, neg_zero, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, one_smul, Pi.zero_apply, Int.cast_zero, mul_zero] at he
  exact Complex.ofReal_injective
    ((integral_complex_ofReal (f := fun x => min (u x) 0 * a x)).symm.trans
      (by simpa only [G, ContinuousMap.coe_mk, zero_mul, Complex.ofReal_zero] using he))

/-- Extending the smooth signed transport cancellation uses only strong
convergence in the energy pivot and continuity of the transport map on
the solution space. -/
theorem signed_transport_cancel_of_dense {E X V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X] [MeasurableSpace V]
    {μ : Measure X} {ν : Measure V}
    (U A : E →L[ℝ] Lp (Lp ℝ 2 ν) 2 μ) {S : Set E} (hS : Dense S)
    (h : ∀ f ∈ S, ⟪A f, fiberNegativePartL2 (U f)⟫_ℝ = 0) (f : E) :
    ⟪A f, fiberNegativePartL2 (U f)⟫_ℝ = 0 := by
  let Z := {f | ⟪A f, fiberNegativePartL2 (U f)⟫_ℝ = 0}
  have hZ : IsClosed Z := isClosed_eq
    (A.continuous.inner (lipschitzWith_fiberNegativePartL2.continuous.comp U.continuous))
    continuous_const
  exact closure_minimal h hZ (hS f)

end KineticTheory.Boltzmann.AMSY
