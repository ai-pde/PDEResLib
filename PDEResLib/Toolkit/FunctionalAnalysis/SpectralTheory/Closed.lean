import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.RieszSchauder
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.Normed.Algebra.Spectrum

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
  rw [dite_eq_left hz]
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

omit [CompleteSpace X] in
/-- An operator with nonempty resolvent set is closed. -/
theorem isClosed_of_mem_resolventSet (hz : z ∈ resolventSet A) : A.IsClosed := by
  obtain ⟨R, hR⟩ := hz
  have hset : (A.graph : Set (X × X)) = {p | p.1 = R (z • p.1 - p.2)} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl, rfl⟩
      exact (hR.2 u).symm
    · intro hx
      have hm : x ∈ A.domain := hx ▸ hR.mem _
      refine ⟨⟨x, hm⟩, rfl, ?_⟩
      have key := hR.apply_sub (z • x - y)
      have e : (⟨R (z • x - y), hR.mem _⟩ : A.domain) = ⟨x, hm⟩ := Subtype.ext hx.symm
      rw [e, ← hx] at key
      exact sub_right_injective key
  unfold LinearPMap.IsClosed
  rw [hset]
  exact isClosed_eq continuous_fst
    (R.continuous.comp ((continuous_const.smul continuous_fst).sub continuous_snd))

/-- The Neumann-series perturbation: if `‖(z − w) R‖ < 1` then `R (1 − (z − w) R)⁻¹` inverts
`w − A`. -/
private theorem HasResolventAt.of_norm_lt {R : X →L[ℂ] X} (h : HasResolventAt A z R)
    (hw : ‖(z - w) • R‖ < 1) :
    HasResolventAt A w (R * Ring.inverse (1 - (z - w) • R)) := by
  set u := Units.oneSub ((z - w) • R) hw
  have hinv : Ring.inverse (1 - (z - w) • R) = ↑u⁻¹ := NormedRing.inverse_one_sub _ hw
  have hu : (u : X →L[ℂ] X) = 1 - (z - w) • R := Units.val_oneSub _ _
  rw [hinv]
  refine ⟨fun y ↦ ⟨h.mem _, ?_⟩, fun x ↦ ?_⟩
  · change w • R ((↑u⁻¹ : X →L[ℂ] X) y) - A ⟨R ((↑u⁻¹ : X →L[ℂ] X) y), h.mem _⟩ = y
    have key := h.apply_sub ((↑u⁻¹ : X →L[ℂ] X) y)
    have hS : (1 - (z - w) • R) ((↑u⁻¹ : X →L[ℂ] X) y) = y := by
      rw [← hu, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    rw [sub_apply, one_apply_eq_self,
      smul_apply] at hS
    calc w • R ((↑u⁻¹ : X →L[ℂ] X) y) - A ⟨R ((↑u⁻¹ : X →L[ℂ] X) y), h.mem _⟩
        = (z • R ((↑u⁻¹ : X →L[ℂ] X) y) - A ⟨R ((↑u⁻¹ : X →L[ℂ] X) y), h.mem _⟩) -
            (z - w) • R ((↑u⁻¹ : X →L[ℂ] X) y) := by rw [sub_smul]; abel
      _ = y := by rw [key, hS]
  · change R ((↑u⁻¹ : X →L[ℂ] X) (w • (x : X) - A x)) = x
    have e : w • (x : X) - A x = (1 - (z - w) • R) (z • (x : X) - A x) := by
      rw [sub_apply, one_apply_eq_self,
        smul_apply, h.2 x, sub_smul]
      abel
    have hinvu : ∀ v : X, (↑u⁻¹ : X →L[ℂ] X) ((u : X →L[ℂ] X) v) = v := fun v ↦ by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    rw [e, ← hu, hinvu, h.2 x]

/-- `resolventSet A` is open. -/
theorem isOpen_resolventSet (A : X →ₗ.[ℂ] X) : IsOpen (resolventSet A) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨R, hR⟩
  have hpos : 0 < ‖R‖ + 1 := by positivity
  refine ⟨(‖R‖ + 1)⁻¹, inv_pos.2 hpos, fun w hw ↦ ⟨_, hR.of_norm_lt ?_⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw
  calc ‖(z - w) • R‖ ≤ ‖z - w‖ * ‖R‖ := (norm_smul (z - w) R).le
    _ ≤ ‖z - w‖ * (‖R‖ + 1) := by gcongr; linarith
    _ < (‖R‖ + 1)⁻¹ * (‖R‖ + 1) := mul_lt_mul_of_pos_right hw hpos
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- The spectrum of an operator is closed. -/
theorem isClosed_spectrum (A : X →ₗ.[ℂ] X) : IsClosed (spectrum A) :=
  (isOpen_resolventSet A).isClosed_compl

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
    have := congrArg (fun T : X →L[ℂ] X ↦ (w - z)⁻¹ • T) e
    change resolvent A z * resolvent A w = resolvent A w * resolvent A z
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using this

/-- `‖R(z)‖ ≥ 1 / dist(z, σ(A))`. -/
theorem one_le_norm_mul_norm_resolvent (hz : z ∈ resolventSet A) (hw : w ∈ spectrum A) :
    1 ≤ ‖z - w‖ * ‖resolvent A z‖ := by
  by_contra hlt
  exact hw ⟨_, (hasResolventAt_resolvent hz).of_norm_lt
    ((norm_smul (z - w) _).le.trans_lt (not_le.1 hlt))⟩

/-- `resolvent A` is analytic on a neighborhood of `resolventSet A`. -/
theorem analyticOnNhd_resolvent (A : X →ₗ.[ℂ] X) :
    AnalyticOnNhd ℂ (resolvent A) (resolventSet A) := by
  intro z hz
  have hR := hasResolventAt_resolvent hz
  set R := resolvent A z
  have hev : ∀ᶠ w in 𝓝 z, ‖(z - w) • R‖ < 1 := by
    have hc : Continuous fun w : ℂ ↦ ‖(z - w) • R‖ := by fun_prop
    have h0 : ‖(z - z) • R‖ < 1 := by simp
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  have hinner : AnalyticAt ℂ (fun w : ℂ ↦ 1 - (z - w) • R) z :=
    analyticAt_const.sub ((analyticAt_const.sub analyticAt_id).smul analyticAt_const)
  have hinv : AnalyticAt ℂ (fun w : ℂ ↦ Ring.inverse (1 - (z - w) • R)) z :=
    (analyticAt_inverse (𝕜 := ℂ) (1 : (X →L[ℂ] X)ˣ)).comp_of_eq hinner (by simp)
  have hg : AnalyticAt ℂ (fun w : ℂ ↦ R * Ring.inverse (1 - (z - w) • R)) z :=
    analyticAt_const.mul hinv
  refine hg.congr ?_
  filter_upwards [hev] with w hw
  exact ((hR.of_norm_lt hw).resolvent_eq).symm

omit [CompleteSpace X] in
/-- Spectral mapping through the resolvent: `μ ∈ σ(R(z₀)) ↔ z₀ − μ⁻¹ ∈ σ(A)` for `μ ≠ 0`. -/
theorem mem_spectrum_resolvent_iff {z₀ μ : ℂ} (hz₀ : z₀ ∈ resolventSet A) (hμ : μ ≠ 0) :
    μ ∈ _root_.spectrum ℂ (resolvent A z₀) ↔ z₀ - μ⁻¹ ∈ spectrum A := by
  have hR := hasResolventAt_resolvent hz₀
  set R := resolvent A z₀
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  change ¬IsUnit (μ • (1 : X →L[ℂ] X) - R) ↔ z₀ - μ⁻¹ ∉ resolventSet A
  rw [not_iff_not]
  constructor
  · intro hu
    obtain ⟨V, hV1, hV2⟩ := isUnit_iff_exists.1 hu
    refine ⟨R * (μ • V), fun y ↦ ⟨hR.mem _, ?_⟩, fun x ↦ ?_⟩
    · change (z₀ - μ⁻¹) • R ((μ • V) y) - A ⟨R ((μ • V) y), hR.mem _⟩ = y
      have key := hR.apply_sub ((μ • V) y)
      have hy : (μ • (1 : X →L[ℂ] X) - R) (V y) = y := by
        rw [← mul_apply_eq_comp, hV1, one_apply_eq_self]
      rw [sub_apply, smul_apply,
        one_apply_eq_self] at hy
      calc (z₀ - μ⁻¹) • R ((μ • V) y) - A ⟨R ((μ • V) y), hR.mem _⟩
          = (z₀ • R ((μ • V) y) - A ⟨R ((μ • V) y), hR.mem _⟩) - μ⁻¹ • R ((μ • V) y) := by
            rw [sub_smul]; abel
        _ = μ • V y - R (V y) := by
            rw [key, smul_apply, map_smul, inv_smul_smul₀ hμ]
        _ = y := hy
    · change R ((μ • V) ((z₀ - μ⁻¹) • (x : X) - A x)) = x
      have e : (z₀ - μ⁻¹) • (x : X) - A x =
          μ⁻¹ • ((μ • (1 : X →L[ℂ] X) - R) (z₀ • (x : X) - A x)) := by
        rw [sub_apply, smul_apply,
          one_apply_eq_self, hR.2 x, smul_sub, inv_smul_smul₀ hμ, sub_smul]
        abel
      have hV : ∀ v : X, (μ • V) (μ⁻¹ • v) = V v := fun v ↦ by
        rw [smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul]
      rw [e, hV, ← mul_apply_eq_comp V, hV2, one_apply_eq_self, hR.2 x]
  · rintro ⟨S, hS⟩
    have hRS := hR.sub_eq hS
    have hSR := hS.sub_eq hR
    have e1 : z₀ - μ⁻¹ - z₀ = -μ⁻¹ := by ring
    have e2 : z₀ - (z₀ - μ⁻¹) = μ⁻¹ := by ring
    rw [e1] at hRS
    rw [e2] at hSR
    refine isUnit_iff_exists.2 ⟨μ⁻¹ • (1 + μ⁻¹ • S), ?_, ?_⟩
    · ext y
      have k := congrArg (fun T : X →L[ℂ] X ↦ T y) hRS
      simp only [sub_apply, smul_apply, mul_apply_eq_comp] at k
      simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, add_apply, map_add,
        map_smul]
      linear_combination (norm := match_scalars) (-μ⁻¹) • k
      all_goals (field_simp; ring)
    · ext y
      have k := congrArg (fun T : X →L[ℂ] X ↦ T y) hSR
      simp only [sub_apply, smul_apply, mul_apply_eq_comp] at k
      simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, add_apply, map_sub,
        map_smul]
      linear_combination (norm := match_scalars) μ⁻¹ • k
      all_goals (field_simp; ring)

omit [CompleteSpace X] in
/-- If `HasEigenvalue A z`, then `z` belongs to `spectrum A`. -/
theorem HasEigenvalue.mem_spectrum (h : HasEigenvalue A z) : z ∈ spectrum A := by
  rintro ⟨R, hR⟩
  obtain ⟨x, hx0, hAx⟩ := h
  apply hx0
  have := hR.2 x
  rw [hAx, sub_self, map_zero] at this
  exact this.symm

/-- **Compact resolvent ⇒ discrete spectrum of eigenvalues.** -/
theorem spectrum_discrete_of_isCompactOperator {z₀ : ℂ} (hz₀ : z₀ ∈ resolventSet A)
    (hK : IsCompactOperator (resolvent A z₀)) :
    (∀ z ∈ spectrum A, HasEigenvalue A z) ∧
      ∀ r : ℝ, (spectrum A ∩ Metric.closedBall 0 r).Finite := by
  have hR := hasResolventAt_resolvent hz₀
  set R := resolvent A z₀
  have hne : ∀ z ∈ spectrum A, z₀ - z ≠ 0 := fun z hz h ↦ hz (sub_eq_zero.1 h ▸ hz₀)
  have hmem : ∀ z ∈ spectrum A, (z₀ - z)⁻¹ ∈ _root_.spectrum ℂ R := fun z hz ↦ by
    rw [mem_spectrum_resolvent_iff hz₀ (inv_ne_zero (hne z hz)), inv_inv, sub_sub_cancel]
    exact hz
  refine ⟨fun z hz ↦ ?_, fun r ↦ ?_⟩
  · have hμ := inv_ne_zero (hne z hz)
    obtain ⟨v, hv⟩ :=
      ((IsCompactOperator.hasEigenvalue_iff_mem_spectrum hK hμ).2 (hmem z hz)).exists_hasEigenvector
    have hRv : R v = (z₀ - z)⁻¹ • v := hv.apply_eq_smul
    have hvD : v ∈ A.domain := by
      have e : v = (z₀ - z) • R v := by rw [hRv, smul_smul, mul_inv_cancel₀ (hne z hz), one_smul]
      rw [e]
      exact A.domain.smul_mem _ (hR.mem v)
    refine ⟨⟨v, hvD⟩, hv.2, ?_⟩
    have key := hR.apply_sub v
    have e : (⟨R v, hR.mem v⟩ : A.domain) = (z₀ - z)⁻¹ • (⟨v, hvD⟩ : A.domain) :=
      Subtype.ext (by simp [hRv])
    rw [e, LinearPMap.map_smul, hRv] at key
    have hz0 : z₀ - z ≠ 0 := hne z hz
    change A ⟨v, hvD⟩ = z • v
    linear_combination (norm := match_scalars) (-(z₀ - z)) • key
    all_goals (field_simp; ring)
  · set ε : ℝ := (‖z₀‖ + |r| + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hsub : (fun z ↦ (z₀ - z)⁻¹) '' (spectrum A ∩ Metric.closedBall 0 r) ⊆
        {μ ∈ _root_.spectrum ℂ R | ε ≤ ‖μ‖} := by
      rintro _ ⟨z, ⟨hz, hzr⟩, rfl⟩
      refine ⟨hmem z hz, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hzr
      have hpos : 0 < ‖z₀ - z‖ := norm_pos_iff.2 (hne z hz)
      have hle : ‖z₀ - z‖ ≤ ‖z₀‖ + |r| + 1 := by
        have := norm_sub_le z₀ z
        have := le_abs_self r
        linarith
      rw [norm_inv]
      exact inv_anti₀ hpos hle
    refine Set.Finite.of_finite_image ((RieszSchauder.finite_spectrum_inter hK hε).subset hsub) ?_
    intro a _ b _ hab
    simpa using hab

/-! ### Bounded operators -/

omit [CompleteSpace X] in
/-- For a bounded operator, a resolvent in the sense of unbounded operators is a two-sided inverse
of `z - B`. -/
private theorem hasResolventAt_toPMap_iff (B R : X →L[ℂ] X) :
    HasResolventAt ((B : X →ₗ[ℂ] X).toPMap ⊤) z R ↔
      (z • (1 : X →L[ℂ] X) - B) * R = 1 ∧ R * (z • (1 : X →L[ℂ] X) - B) = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> ext y
    · obtain ⟨_, h⟩ := h1 y
      simpa [LinearMap.toPMap_apply] using h
    · simpa [LinearMap.toPMap_apply] using h2 ⟨y, Submodule.mem_top⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun y ↦ ⟨Submodule.mem_top, ?_⟩, fun x ↦ ?_⟩
    · have := congrArg (fun T : X →L[ℂ] X ↦ T y) h1
      simpa [LinearMap.toPMap_apply] using this
    · have := congrArg (fun T : X →L[ℂ] X ↦ T (x : X)) h2
      change R (z • (x : X) - B x) = x
      simpa using this

omit [CompleteSpace X] in
/-- For a bounded operator viewed as a partial linear map with full domain, the spectrum agrees
with Mathlib's. -/
theorem spectrum_toPMap (B : X →L[ℂ] X) :
    spectrum ((B : X →ₗ[ℂ] X).toPMap ⊤) = _root_.spectrum ℂ B := by
  ext z
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  change z ∉ resolventSet _ ↔ _
  rw [not_iff_not]
  constructor
  · rintro ⟨R, hR⟩
    exact isUnit_iff_exists.2 ⟨R, (hasResolventAt_toPMap_iff B R).1 hR⟩
  · intro hu
    obtain ⟨R, h1, h2⟩ := isUnit_iff_exists.1 hu
    exact ⟨R, (hasResolventAt_toPMap_iff B R).2 ⟨h1, h2⟩⟩

omit [CompleteSpace X] in
/-- For a bounded operator the resolvent agrees with the one of the Banach algebra of operators. -/
theorem resolvent_toPMap (B : X →L[ℂ] X) (hz : z ∈ resolventSet ((B : X →ₗ[ℂ] X).toPMap ⊤)) :
    resolvent ((B : X →ₗ[ℂ] X).toPMap ⊤) z = _root_.resolvent B z := by
  obtain ⟨R, hR⟩ := hz
  obtain ⟨h1, h2⟩ := (hasResolventAt_toPMap_iff B R).1 hR
  rw [hR.resolvent_eq]
  change R = Ring.inverse (algebraMap ℂ (X →L[ℂ] X) z - B)
  rw [Algebra.algebraMap_eq_smul_one]
  exact (Ring.inverse_unit (⟨_, R, h1, h2⟩ : (X →L[ℂ] X)ˣ)).symm

end Spectral
