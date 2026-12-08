import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.LinearRieszLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.TimeSchwartzSlice

/-! # Time-dependent compact physical tests in the regularized space

The physical weak formulation of (1.3) uses space–time tests `φ(t, z)`. The framework equation uses
`C¹` curves in the regularized test space. This file shows that lifting a compactly supported
space–time Schwartz test slice by slice gives such a curve, and that the lift commutes with `∂ₜ`.

## Main results

* `tendsto_weightedRieszLiftLinear_of_commonSupport`: the lift is continuous for Schwartz
  convergence with a common support.
* `compactSchwartzTimeSlice`: the slice `φ(t, ·)` as a compact test.
* `hasDerivAt_weightedRieszLift_timeSlice`: `d/dt N(φ(t)) = N(∂ₜφ(t))`.
* `contDiff_weightedRieszLift_timeSlice`: the lifted curve is `C¹`.

## Implementation notes

All convergence statements reduce to Schwartz convergence of the slices with a common compact
support. On such tests the lift is bounded by two Schwartz seminorms
(`exists_weightedRieszLiftLinear_norm_le`).
-/

open Filter Function MeasureTheory Metric PDEResLib Set
open scoped ContDiff LineDeriv SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "Q" => 𝓢(ℝ × Phase, ℝ)

/-! ### Continuity of the lift on tests with a common support -/

/-- If two functions are supported in the same ball, so is their difference. -/
private theorem tsupport_sub_of_common {f g : Phase → ℝ} {R : ℝ}
    (hf : tsupport f ⊆ ball 0 R) (hg : tsupport g ⊆ ball 0 R) :
    tsupport (f - g) ⊆ ball 0 R := by
  refine (closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport g))).trans
    (union_subset hf hg)
  intro z hz
  contrapose! hz
  have h₁ := image_eq_zero_of_notMem_tsupport (fun h => hz (Or.inl h))
  have h₂ := image_eq_zero_of_notMem_tsupport (fun h => hz (Or.inr h))
  simp only [notMem_support, Pi.sub_apply, h₁, h₂, sub_self]

/-- The lift is continuous on families of tests with a common compact support and convergence in the
Schwartz topology. By linearity and `exists_weightedRieszLiftLinear_norm_le`, `‖N(fᵢ) - N(g)‖` is
bounded by the first two Schwartz seminorms of `fᵢ - g`, which tend to zero. -/
theorem tendsto_weightedRieszLiftLinear_of_commonSupport {ι : Type*} {l : Filter ι}
    {N M : ℕ} {p : A → ℝ} (hp : Antitone p) {R : ℝ} {f : ι → S} {g : S}
    (hf : ∀ᶠ i in l, tsupport (f i : Phase → ℝ) ⊆ ball 0 R)
    (hg : tsupport (g : Phase → ℝ) ⊆ ball 0 R)
    (h : Tendsto (fun i => compactCoreSchwartz (f i)) l (𝓝 (compactCoreSchwartz g))) :
    Tendsto (fun i => weightedRieszLiftLinear (N := N) (M := M) hp (f i)) l
      (𝓝 (weightedRieszLiftLinear hp g)) := by
  obtain ⟨C, _, hC⟩ := exists_weightedRieszLiftLinear_norm_le (N := N) (M := M) hp R
  let L := weightedRieszLiftLinear (N := N) (M := M) hp
  let P (k : ℕ) := SchwartzMap.seminorm ℝ 0 k (E := Phase) (F := ℝ)
  have hP (k : ℕ) : Continuous (P k) :=
    (schwartz_withSeminorms ℝ Phase ℝ).continuous_seminorm (0, k)
  have hDiff : Tendsto (fun i => compactCoreSchwartz (f i - g)) l (𝓝 0) := by
    have he (i : ι) : compactCoreSchwartz (f i - g) =
        compactCoreSchwartz (f i) - compactCoreSchwartz g := by ext z; rfl
    simpa only [he, sub_self] using h.sub (tendsto_const_nhds (x := compactCoreSchwartz g))
  have hSem (k : ℕ) : Tendsto (fun i => P k (compactCoreSchwartz (f i - g))) l (𝓝 0) := by
    have ht : Tendsto (fun i => P k (compactCoreSchwartz (f i - g))) l (𝓝 (P k 0)) :=
      ((hP k).tendsto (0 : 𝓢(Phase, ℝ))).comp hDiff
    rwa [map_zero] at ht
  have hBound : Tendsto (fun i => C * (P 0 (compactCoreSchwartz (f i - g)) +
      P 1 (compactCoreSchwartz (f i - g)))) l (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((hSem 0).add (hSem 1)).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hf] with i hi
  change ‖L (f i) - L g‖ ≤ _
  rw [← map_sub]
  exact hC (f i - g) (tsupport_sub_of_common hi hg)

/-! ### Time slices of space–time tests -/

/-- A time slice of a test supported in a ball is supported in the same ball. -/
private theorem tsupport_timeSlice_subset_ball {f : Q} {R : ℝ}
    (hf : tsupport (f : ℝ × Phase → ℝ) ⊆ ball 0 R) (t : ℝ) :
    tsupport (schwartzTimeSlice f t : Phase → ℝ) ⊆ ball 0 R := by
  have h := tsupport_comp_subset_preimage (f : ℝ × Phase → ℝ)
    (continuous_const.prodMk continuous_id : Continuous (fun z : Phase => (t, z)))
  refine h.trans fun z hz => mem_ball_zero_iff.mpr ?_
  exact (norm_snd_le (t, z)).trans_lt (mem_ball_zero_iff.mp (hf hz))

/-- The time slice `φ(t, ·)` of a compactly supported space–time Schwartz test, as a compact phase
test. -/
def compactSchwartzTimeSlice (f : Q) (hf : HasCompactSupport f) (t : ℝ) : S :=
  ⟨schwartzTimeSlice f t, (schwartzTimeSlice f t).smooth', by
    obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_ball (0 : ℝ × Phase)
    exact (isCompact_closedBall (0 : Phase) R).of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_timeSlice_subset_ball hR t).trans ball_subset_closedBall)⟩

/-- The Schwartz function underlying a compact time slice is the Schwartz time slice. -/
@[simp]
theorem compactCoreSchwartz_compactSchwartzTimeSlice (f : Q) (hf : HasCompactSupport f) (t : ℝ) :
    compactCoreSchwartz (compactSchwartzTimeSlice f hf t) = schwartzTimeSlice f t := by
  ext z
  rfl

/-- The time derivative of a test is supported in the support of the test. -/
private theorem tsupport_timeLineDeriv_subset (f : Q) :
    tsupport (↑(∂_{((1, 0) : ℝ × Phase)} f : Q) : ℝ × Phase → ℝ) ⊆ tsupport (f :
      ℝ × Phase → ℝ) := by
  have he : (↑(∂_{((1, 0) : ℝ × Phase)} f : Q) : ℝ × Phase → ℝ) =
      fun z => fderiv ℝ f z (1, 0) :=
    funext fun z => SchwartzMap.lineDerivOp_apply_eq_fderiv (1, 0) f z
  rw [he]
  exact tsupport_fderiv_apply_subset ℝ (1, 0)

/-- The time derivative of a compactly supported test is compactly supported. -/
theorem compactSupport_timeLineDeriv {f : Q} (hf : HasCompactSupport f) :
    HasCompactSupport (↑(∂_{((1, 0) : ℝ × Phase)} f : Q) : ℝ × Phase → ℝ) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_timeLineDeriv_subset f)

/-! ### Time derivative of the lifted slices -/

/-- The difference quotients in time of a compact space–time test converge after lifting to the
regularized space. The difference quotients `(φ(s) - φ(t))/(s - t)` converge to `∂ₜφ(t)` in the
Schwartz topology and stay in a fixed ball, so `tendsto_weightedRieszLiftLinear_of_commonSupport`
applies. -/
theorem tendsto_weightedRieszLift_timeSlope {N M : ℕ} {p : A → ℝ}
    (hp : Antitone p) (f : Q) (hf : HasCompactSupport f) (t : ℝ) :
    Tendsto (fun s => weightedRieszLiftLinear (N := N) (M := M) hp
      (slope (compactSchwartzTimeSlice f hf) t s)) (𝓝[≠] t)
      (𝓝 (weightedRieszLiftLinear hp (compactSchwartzTimeSlice (∂_{((1, 0) : ℝ × Phase)} f)
        (compactSupport_timeLineDeriv hf) t))) := by
  let F := compactSchwartzTimeSlice f hf
  let d : Q := ∂_{((1, 0) : ℝ × Phase)} f
  let g := compactSchwartzTimeSlice d (compactSupport_timeLineDeriv hf) t
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_ball (0 : ℝ × Phase)
  have hF (s : ℝ) : tsupport (F s : Phase → ℝ) ⊆ ball 0 R :=
    tsupport_timeSlice_subset_ball hR s
  have hg : tsupport (g : Phase → ℝ) ⊆ ball 0 R :=
    tsupport_timeSlice_subset_ball ((tsupport_timeLineDeriv_subset f).trans hR) t
  have hSlope (s : ℝ) : tsupport (↑(slope F t s : S) : Phase → ℝ) ⊆ ball 0 R := by
    change tsupport (fun z : Phase => (s - t)⁻¹ •
      (((F s : Phase → ℝ) - (F t : Phase → ℝ)) z)) ⊆ ball 0 R
    exact (tsupport_smul_subset_right (fun _ : Phase => (s - t)⁻¹)
      ((F s : Phase → ℝ) - (F t : Phase → ℝ))).trans (tsupport_sub_of_common (hF s) (hF t))
  have he (s : ℝ) : compactCoreSchwartz (slope F t s) = slope (schwartzTimeSlice f) t s := by
    ext z
    rfl
  have hS : Tendsto (fun s => compactCoreSchwartz (slope F t s)) (𝓝[≠] t)
      (𝓝 (compactCoreSchwartz g)) := by
    simp only [he, g, compactCoreSchwartz_compactSchwartzTimeSlice]
    exact tendsto_slope_schwartzTimeSlice f t
  exact tendsto_weightedRieszLiftLinear_of_commonSupport (N := N) (M := M)
    (f := slope F t) (g := g) hp (Eventually.of_forall hSlope) hg hS

/-- The time derivative of a compact test commutes with the weighted Riesz lift, in the full
regularized test norm. -/
theorem hasDerivAt_weightedRieszLift_timeSlice {N M : ℕ} {p : A → ℝ}
    (hp : Antitone p) (f : Q) (hf : HasCompactSupport f) (t : ℝ) :
    HasDerivAt (fun s => weightedRieszLiftLinear (N := N) (M := M) hp
      (compactSchwartzTimeSlice f hf s))
      (weightedRieszLiftLinear hp (compactSchwartzTimeSlice (∂_{((1, 0) : ℝ × Phase)} f)
        (compactSupport_timeLineDeriv hf) t)) t := by
  let L := weightedRieszLiftLinear (N := N) (M := M) hp
  let F := compactSchwartzTimeSlice f hf
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (tendsto_weightedRieszLift_timeSlope (N := N) (M := M) hp f hf t).congr ?_
  intro s
  change L ((s - t)⁻¹ • (F s - F t)) = (s - t)⁻¹ • (L (F s) - L (F t))
  rw [map_smul, map_sub]

/-- The lifted time slices form a `C¹` curve in the regularized test space. -/
theorem contDiff_weightedRieszLift_timeSlice {N M : ℕ} {p : A → ℝ}
    (hp : Antitone p) (f : Q) (hf : HasCompactSupport f) :
    ContDiff ℝ 1 (fun t => weightedRieszLiftLinear (N := N) (M := M) hp
      (compactSchwartzTimeSlice f hf t)) := by
  let d : Q := ∂_{((1, 0) : ℝ × Phase)} f
  let hd := compactSupport_timeLineDeriv hf
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (hasDerivAt_weightedRieszLift_timeSlice (N := N) (M := M) hp f hf
    t).differentiableAt, ?_⟩
  have hC : Continuous (fun t => weightedRieszLiftLinear (N := N) (M := M) hp
      (compactSchwartzTimeSlice d hd t)) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_weightedRieszLift_timeSlice (N := N) (M := M) hp d hd t).continuousAt
  exact hC.congr fun t => (hasDerivAt_weightedRieszLift_timeSlice (N := N) (M := M) hp f hf
    t).deriv.symm

end KineticTheory.Boltzmann.AMUXY.JFA
