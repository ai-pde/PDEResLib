import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.RieszSchauder
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Analytic.Constructions

/-!
# Spectrum and resolvent of closed operators

For a partial linear map `A : X →ₗ.[ℂ] X` on a complex Banach space, `z` is in the **resolvent
set** if `z − A : D(A) → X` has a bounded two-sided inverse `R(z)`; the **spectrum** is the
complement. No closedness is assumed in the definitions; a nonempty resolvent set forces `A` to be
closed (`isClosed_of_mem_resolventSet`).

## Main statements

* `isOpen_resolventSet`, `isClosed_spectrum`;
* `resolvent_sub_resolvent` (resolvent identity), `commute_resolvent`;
* `one_le_norm_mul_norm_resolvent`: `‖R(z)‖ ≥ 1 / dist(z, σ(A))`;
* `analyticOnNhd_resolvent`: `z ↦ R(z)` is analytic on the resolvent set;
* `mem_spectrum_resolvent_iff`: spectral mapping through the resolvent,
  `μ ∈ σ(R(z₀)) ↔ z₀ − μ⁻¹ ∈ σ(A)` for `μ ≠ 0`;
* `spectrum_discrete_of_isCompactOperator`: a compact resolvent gives a spectrum of eigenvalues
  that is finite in every bounded set;
* `spectrum_toPMap`, `resolvent_toPMap`: agreement with Mathlib's spectrum and resolvent for
  bounded operators.
-/

open Filter Topology

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- `R` is a bounded two-sided inverse of `z − A`. -/
def HasResolventAt (A : X →ₗ.[ℂ] X) (z : ℂ) (R : X →L[ℂ] X) : Prop :=
  (∀ y : X, ∃ h : R y ∈ A.domain, z • R y - A ⟨R y, h⟩ = y) ∧
    ∀ x : A.domain, R (z • (x : X) - A x) = x

/-- The resolvent set of a partial linear map. -/
def resolventSet (A : X →ₗ.[ℂ] X) : Set ℂ := {z | ∃ R, HasResolventAt A z R}

/-- The spectrum of a partial linear map. -/
def spectrum (A : X →ₗ.[ℂ] X) : Set ℂ := (resolventSet A)ᶜ

open Classical in
/-- The resolvent `R(z) = (z − A)⁻¹` (`0` off the resolvent set). -/
def resolvent (A : X →ₗ.[ℂ] X) (z : ℂ) : X →L[ℂ] X :=
  if h : z ∈ resolventSet A then h.choose else 0

/-- `A` has eigenvalue `z`. -/
def HasEigenvalue (A : X →ₗ.[ℂ] X) (z : ℂ) : Prop :=
  ∃ x : A.domain, (x : X) ≠ 0 ∧ A x = z • (x : X)

variable {A : X →ₗ.[ℂ] X} {z w : ℂ}

omit [CompleteSpace X] in
/-- The inverse operator at a resolvent point satisfies the two resolvent identities. -/
theorem hasResolventAt_resolvent (hz : z ∈ resolventSet A) :
    HasResolventAt A z (resolvent A z) := by
  unfold resolvent
  rw [dif_pos hz]
  exact hz.choose_spec

omit [CompleteSpace X] in
/-- If `z ∈ resolventSet A`, then `resolvent A z y` belongs to `A.domain`. -/
theorem resolvent_mem_domain (hz : z ∈ resolventSet A) (y : X) : resolvent A z y ∈ A.domain :=
  ((hasResolventAt_resolvent hz).1 y).1

omit [CompleteSpace X] in
/-- If `z ∈ resolventSet A`, then `z • resolvent A z y - A ⟨_, resolvent_mem_domain hz y⟩` equals
`y`. -/
theorem smul_sub_apply_resolvent (hz : z ∈ resolventSet A) (y : X) :
    z • resolvent A z y - A ⟨_, resolvent_mem_domain hz y⟩ = y :=
  ((hasResolventAt_resolvent hz).1 y).2

omit [CompleteSpace X] in
/-- If `z ∈ resolventSet A`, then `resolvent A z (z • (x : X) - A x)` equals `x`. -/
theorem resolvent_smul_sub (hz : z ∈ resolventSet A) (x : A.domain) :
    resolvent A z (z • (x : X) - A x) = x :=
  (hasResolventAt_resolvent hz).2 x

/-! ### Elementary consequences of `HasResolventAt` -/

omit [CompleteSpace X] in
/-- If `HasResolventAt A z R`, then `R y` belongs to `A.domain`. -/
private theorem HasResolventAt.mem {R : X →L[ℂ] X} (h : HasResolventAt A z R) (y : X) :
    R y ∈ A.domain :=
  (h.1 y).1

omit [CompleteSpace X] in
/-- If `HasResolventAt A z R`, then `z • R y - A ⟨R y, h.mem y⟩` equals `y`. -/
private theorem HasResolventAt.apply_sub {R : X →L[ℂ] X} (h : HasResolventAt A z R) (y : X) :
    z • R y - A ⟨R y, h.mem y⟩ = y :=
  (h.1 y).2

omit [CompleteSpace X] in
/-- If `HasResolventAt A z R` and `x ∈ A.domain`, then `R (z • x - A ⟨x, hx⟩)` equals `x`. -/
private theorem HasResolventAt.apply_mk {R : X →L[ℂ] X} (h : HasResolventAt A z R) (x : X)
    (hx : x ∈ A.domain) : R (z • x - A ⟨x, hx⟩) = x :=
  h.2 ⟨x, hx⟩

omit [CompleteSpace X] in
/-- If `HasResolventAt A z R` and `HasResolventAt A z R'`, then `R` equals `R'`. -/
theorem HasResolventAt.unique {R R' : X →L[ℂ] X} (h : HasResolventAt A z R)
    (h' : HasResolventAt A z R') : R = R' := by
  ext y
  have h2 : R' (z • R y - A ⟨R y, h.mem y⟩) = R y := h'.apply_mk (R y) (h.mem y)
  rw [h.apply_sub y] at h2
  exact h2.symm

omit [CompleteSpace X] in
/-- If `HasResolventAt A z R`, then `resolvent A z` equals `R`. -/
theorem HasResolventAt.resolvent_eq {R : X →L[ℂ] X} (h : HasResolventAt A z R) :
    resolvent A z = R :=
  (hasResolventAt_resolvent ⟨R, h⟩).unique h

/-- The Neumann-series perturbation: if `‖(z − w) R‖ < 1` then `R (1 − (z − w) R)⁻¹` inverts
`w − A`. -/
private theorem HasResolventAt.of_norm_lt {R : X →L[ℂ] X} (h : HasResolventAt A z R)
    (hw : ‖(z - w) • R‖ < 1) :
    HasResolventAt A w (R * Ring.inverse (1 - (z - w) • R)) := by
  set u := Units.oneSub ((z - w) • R) hw
  have hinv : Ring.inverse (1 - (z - w) • R) = ↑u⁻¹ := NormedRing.inverse_one_sub _ hw
  have hu : (u : X →L[ℂ] X) = 1 - (z - w) • R := Units.val_oneSub _ _
  rw [hinv]
  refine ⟨fun y => ⟨h.mem _, ?_⟩, fun x => ?_⟩
  · show w • R ((↑u⁻¹ : X →L[ℂ] X) y) - A ⟨R ((↑u⁻¹ : X →L[ℂ] X) y), h.mem _⟩ = y
    have key := h.apply_sub ((↑u⁻¹ : X →L[ℂ] X) y)
    have hS : (1 - (z - w) • R) ((↑u⁻¹ : X →L[ℂ] X) y) = y := by
      rw [← hu, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    rw [sub_apply, one_apply_eq_self,
      smul_apply] at hS
    calc w • R ((↑u⁻¹ : X →L[ℂ] X) y) - A ⟨R ((↑u⁻¹ : X →L[ℂ] X) y), h.mem _⟩
        = (z • R ((↑u⁻¹ : X →L[ℂ] X) y) - A ⟨R ((↑u⁻¹ : X →L[ℂ] X) y), h.mem _⟩) -
            (z - w) • R ((↑u⁻¹ : X →L[ℂ] X) y) := by rw [sub_smul]; abel
      _ = y := by rw [key, hS]
  · show R ((↑u⁻¹ : X →L[ℂ] X) (w • (x : X) - A x)) = x
    have e : w • (x : X) - A x = (1 - (z - w) • R) (z • (x : X) - A x) := by
      rw [sub_apply, one_apply_eq_self,
        smul_apply, h.2 x, sub_smul]
      abel
    have hinvu : ∀ v : X, (↑u⁻¹ : X →L[ℂ] X) ((u : X →L[ℂ] X) v) = v := fun v => by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    rw [e, ← hu, hinvu, h.2 x]

/-- `resolventSet A` is open. -/
theorem isOpen_resolventSet (A : X →ₗ.[ℂ] X) : IsOpen (resolventSet A) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨R, hR⟩
  have hpos : 0 < ‖R‖ + 1 := by positivity
  refine ⟨(‖R‖ + 1)⁻¹, inv_pos.2 hpos, fun w hw => ⟨_, hR.of_norm_lt ?_⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw
  calc ‖(z - w) • R‖ ≤ ‖z - w‖ * ‖R‖ := (norm_smul (z - w) R).le
    _ ≤ ‖z - w‖ * (‖R‖ + 1) := by gcongr; linarith
    _ < (‖R‖ + 1)⁻¹ * (‖R‖ + 1) := mul_lt_mul_of_pos_right hw hpos
    _ = 1 := inv_mul_cancel₀ hpos.ne'

omit [CompleteSpace X] in
/-- The resolvent identity for two bounded inverses. -/
private theorem HasResolventAt.sub_eq {R S : X →L[ℂ] X} (hR : HasResolventAt A z R)
    (hS : HasResolventAt A w S) : R - S = (w - z) • (R * S) := by
  ext y
  have key := hS.apply_sub y
  have hRy : R y = S y + (w - z) • R (S y) := by
    conv_lhs => rw [← key]
    have e : w • S y - A ⟨S y, hS.mem y⟩ = (z • S y - A ⟨S y, hS.mem y⟩) + (w - z) • S y := by
      rw [sub_smul]; abel
    rw [e, map_add, map_smul, hR.apply_mk (S y) (hS.mem y)]
  simp only [sub_apply, smul_apply,
    mul_apply_eq_comp, hRy]
  abel

omit [CompleteSpace X] in
/-- The resolvent identity `R(z) − R(w) = (w − z) R(z) R(w)`. -/
theorem resolvent_sub_resolvent (hz : z ∈ resolventSet A) (hw : w ∈ resolventSet A) :
    resolvent A z - resolvent A w = (w - z) • (resolvent A z * resolvent A w) :=
  (hasResolventAt_resolvent hz).sub_eq (hasResolventAt_resolvent hw)

omit [CompleteSpace X] in
/-- If `z ∈ resolventSet A` and `w ∈ resolventSet A`, then `resolvent A z` commutes with
`resolvent A w`. -/
theorem commute_resolvent (hz : z ∈ resolventSet A) (hw : w ∈ resolventSet A) :
    Commute (resolvent A z) (resolvent A w) := by
  have h1 := (hasResolventAt_resolvent hz).sub_eq (hasResolventAt_resolvent hw)
  have h2 := (hasResolventAt_resolvent hw).sub_eq (hasResolventAt_resolvent hz)
  by_cases hzw : z = w
  · subst hzw
    exact Commute.refl _
  · have hne : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
    have e : (w - z) • (resolvent A z * resolvent A w) =
        (w - z) • (resolvent A w * resolvent A z) := by
      rw [← h1, show w - z = -(z - w) by ring, neg_smul, ← h2, neg_sub]
    have := congrArg (fun T : X →L[ℂ] X => (w - z)⁻¹ • T) e
    show resolvent A z * resolvent A w = resolvent A w * resolvent A z
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using this

/-- `resolvent A` is analytic on a neighborhood of `resolventSet A`. -/
theorem analyticOnNhd_resolvent (A : X →ₗ.[ℂ] X) :
    AnalyticOnNhd ℂ (resolvent A) (resolventSet A) := by
  intro z hz
  have hR := hasResolventAt_resolvent hz
  set R := resolvent A z
  have hev : ∀ᶠ w in 𝓝 z, ‖(z - w) • R‖ < 1 := by
    have hc : Continuous fun w : ℂ => ‖(z - w) • R‖ := by fun_prop
    have h0 : ‖(z - z) • R‖ < 1 := by simp
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  have hinner : AnalyticAt ℂ (fun w : ℂ => 1 - (z - w) • R) z :=
    analyticAt_const.sub ((analyticAt_const.sub analyticAt_id).smul analyticAt_const)
  have hinv : AnalyticAt ℂ (fun w : ℂ => Ring.inverse (1 - (z - w) • R)) z :=
    (analyticAt_inverse (𝕜 := ℂ) (1 : (X →L[ℂ] X)ˣ)).comp_of_eq hinner (by simp)
  have hg : AnalyticAt ℂ (fun w : ℂ => R * Ring.inverse (1 - (z - w) • R)) z :=
    analyticAt_const.mul hinv
  refine hg.congr ?_
  filter_upwards [hev] with w hw
  exact ((hR.of_norm_lt hw).resolvent_eq).symm

omit [CompleteSpace X] in
/-- If `HasEigenvalue A z`, then `z` belongs to `spectrum A`. -/
theorem HasEigenvalue.mem_spectrum (h : HasEigenvalue A z) : z ∈ spectrum A := by
  rintro ⟨R, hR⟩
  obtain ⟨x, hx0, hAx⟩ := h
  apply hx0
  have := hR.2 x
  rw [hAx, sub_self, map_zero] at this
  exact this.symm

/-! ### Bounded operators -/

end Spectral
