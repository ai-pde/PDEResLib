import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.ClosedRiesz
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.CompactProjection
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Riesz projections of bounded operators

For a bounded operator `T` on a complex Banach space and a circle `C(c, r)` that avoids the
spectrum, the **Riesz projection**

  `P = (2πi)⁻¹ ∮_{C(c, r)} (z − T)⁻¹ dz`

is a bounded idempotent commuting with `T`. It splits the spectrum: on `ran P` the operator
`μ − T` is invertible for `μ` outside the closed disc, and on `ker P` for `μ` inside the open
disc. These facts are the case of a full domain of the theory in
`SpectralTheory.ClosedRiesz` (`rieszProj_eq_rieszProjClosed`).

## Main statements

* `rieszProj_mul_self`, `commute_rieszProj`, `commute_rieszProj_of_commute`;
* `rieszProj_eq_zero`, `rieszProj_eq_one`: no spectrum inside, all spectrum inside;
* `rieszProj_ne_zero`: spectrum inside the disc gives a nonzero projection;
* `existsUnique_range`, `existsUnique_ker`: the spectral splitting;
* `exists_norm_pow_mul_rieszProj_le`: `‖Tⁿ P‖ ≤ C rⁿ` for the circle `|z| = r`;
* `range_rieszProj_eq_ker_pow`: for a compact operator and an isolated `μ ≠ 0`, the range of the
  projection is the generalized eigenspace `ker (T − μ)ᵐ`, finite-dimensional.
-/

open Filter Topology Metric

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The Riesz projection `(2πi)⁻¹ ∮_{C(c, r)} (z − T)⁻¹ dz`. -/
def rieszProj (T : X →L[ℂ] X) (c : ℂ) (r : ℝ) : X →L[ℂ] X :=
  (2 * Real.pi * Complex.I)⁻¹ • circleIntegral (fun z ↦ _root_.resolvent T z) c r

variable {T : X →L[ℂ] X} {c : ℂ} {r : ℝ}

omit [CompleteSpace X] in
/-- A set that avoids the spectrum lies in the resolvent set of the partial linear map. -/
private theorem rp_subset {s : Set ℂ} (hs : Disjoint s (_root_.spectrum ℂ T)) :
    s ⊆ resolventSet ((T : X →ₗ[ℂ] X).toPMap ⊤) := fun _ hz ↦ by_contra fun h ↦
  hs.notMem_of_mem_left hz (spectrum_toPMap T ▸ h)

omit [CompleteSpace X] in
/-- The Riesz projection of a bounded operator is the one of the same operator viewed as a partial
linear map with full domain. -/
theorem rieszProj_eq_rieszProjClosed (hr : 0 ≤ r)
    (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T)) :
    rieszProj T c r = rieszProjClosed ((T : X →ₗ[ℂ] X).toPMap ⊤) c r :=
  congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ·) <| circleIntegral.integral_congr hr fun _ hz ↦
    (resolvent_toPMap T (rp_subset hS hz)).symm

/-- If `z` lies outside `_root_.spectrum ℂ T`, then `_root_.resolvent T` is differentiable at `z`.
-/
private theorem rp_differentiableAt {z : ℂ} (hz : z ∉ _root_.spectrum ℂ T) :
    DifferentiableAt ℂ (_root_.resolvent T) z :=
  (spectrum.hasDerivAt_resolvent_const_left
    (spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp hz))).differentiableAt

/-- If `s` is disjoint from `_root_.spectrum ℂ T`, then `_root_.resolvent T` is continuous on `s`.
-/
private theorem rp_continuousOn {s : Set ℂ} (hs : Disjoint s (_root_.spectrum ℂ T)) :
    ContinuousOn (_root_.resolvent T) s := fun _ hz ↦
  (rp_differentiableAt (hs.notMem_of_mem_left hz)).continuousAt.continuousWithinAt

/-- The Riesz projections of two circles agree if the closed annulus between them avoids the
spectrum. -/
theorem rieszProj_eq_of_annulus {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h1 : r₁ ≤ r₂)
    (hA : Disjoint (closedBall c r₂ \ ball c r₁) (_root_.spectrum ℂ T)) :
    rieszProj T c r₂ = rieszProj T c r₁ :=
  congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ·) <|
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable h0 h1 Set.countable_empty
      (rp_continuousOn hA) fun _ hz ↦ rp_differentiableAt (hA.notMem_of_mem_left
        ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩)

/-- If `0 < r` and `sphere c r` is disjoint from `_root_.spectrum ℂ T`, then `rieszProj T c r *
rieszProj T c r` equals `rieszProj T c r`. -/
theorem rieszProj_mul_self (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T)) :
    rieszProj T c r * rieszProj T c r = rieszProj T c r := by
  rw [rieszProj_eq_rieszProjClosed hr.le hS]
  exact rieszProjClosed_mul_self hr (rp_subset hS)

/-- An operator commuting with `T` commutes with every Riesz projection of `T`. -/
theorem commute_rieszProj_of_commute {B : X →L[ℂ] X} (hB : Commute B T) (hr : 0 ≤ r)
    (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T)) : Commute B (rieszProj T c r) := by
  refine (commute_circleIntegral hr (rp_continuousOn hS) fun z hz ↦ ?_).smul_right _
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.1 (hS.notMem_of_mem_left hz)
  have h : Commute B (u : X →L[ℂ] X) := hu ▸ (Algebra.commute_algebraMap_right z B).sub_right hB
  rw [_root_.resolvent, ← hu, Ring.inverse_unit]
  exact h.units_inv_right

/-- If `0 ≤ r` and `sphere c r` is disjoint from `_root_.spectrum ℂ T`, then `T` commutes with
`rieszProj T c r`. -/
theorem commute_rieszProj (hr : 0 ≤ r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T)) :
    Commute T (rieszProj T c r) :=
  commute_rieszProj_of_commute (Commute.refl T) hr hS

/-- If the closed disc does not meet the spectrum, the Riesz projection is zero. -/
theorem rieszProj_eq_zero (hr : 0 ≤ r) (h : Disjoint (closedBall c r) (_root_.spectrum ℂ T)) :
    rieszProj T c r = 0 := by
  unfold rieszProj
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr Set.countable_empty
    (rp_continuousOn h) fun z hz ↦
      rp_differentiableAt (h.notMem_of_mem_left (ball_subset_closedBall hz.1)), smul_zero]

/-- If `0 < r` and `_root_.spectrum ℂ T ⊆ ball c r`, then `rieszProj T c r` equals one. -/
theorem rieszProj_eq_one (hr : 0 < r) (h : _root_.spectrum ℂ T ⊆ ball c r) :
    rieszProj T c r = 1 := by
  have hS : Disjoint (sphere c r) (_root_.spectrum ℂ T) :=
    Set.disjoint_left.2 fun z hz hzσ ↦ (h hzσ).ne hz
  rw [rieszProj_eq_rieszProjClosed hr.le hS]
  refine rieszProjClosed_eq_one hr (spectrum_toPMap T ▸ h)
    ((resolvent_tendsto_cobounded (𝕜 := ℂ) T).congr' ?_)
  filter_upwards [Bornology.isBounded_def.1 (spectrum.isBounded (𝕜 := ℂ) T)] with z hz
  exact (resolvent_toPMap T (rp_subset disjoint_compl_left hz)).symm

/-- On `ran P`, `μ − T` is invertible for `μ` outside the closed disc. -/
theorem existsUnique_range (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T))
    {μ : ℂ} (hμ : μ ∉ closedBall c r) {y : X}
    (hy : y ∈ LinearMap.range (rieszProj T c r : X →ₗ[ℂ] X)) :
    ∃! x : X, x ∈ LinearMap.range (rieszProj T c r : X →ₗ[ℂ] X) ∧ μ • x - T x = y := by
  rw [rieszProj_eq_rieszProjClosed hr.le hS] at hy ⊢
  simpa [LinearMap.toPMap_apply] using existsUnique_range_closed hr (rp_subset hS) hμ hy

/-- On `ker P`, `μ − T` is invertible for `μ` inside the open disc. -/
theorem existsUnique_ker (hr : 0 ≤ r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T))
    {μ : ℂ} (hμ : μ ∈ ball c r) {y : X}
    (hy : y ∈ LinearMap.ker (rieszProj T c r : X →ₗ[ℂ] X)) :
    ∃! x : X, x ∈ LinearMap.ker (rieszProj T c r : X →ₗ[ℂ] X) ∧ μ • x - T x = y := by
  rw [rieszProj_eq_rieszProjClosed hr hS] at hy ⊢
  simpa [LinearMap.toPMap_apply] using
    existsUnique_ker_closed (pos_of_mem_ball hμ) (rp_subset hS) hμ hy

/-- If the spectrum meets the open disc, the Riesz projection is nonzero. -/
theorem rieszProj_ne_zero (hr : 0 < r) (hS : Disjoint (sphere c r) (_root_.spectrum ℂ T))
    (h : (_root_.spectrum ℂ T ∩ ball c r).Nonempty) : rieszProj T c r ≠ 0 := by
  rw [rieszProj_eq_rieszProjClosed hr.le hS]
  exact rieszProjClosed_ne_zero hr (rp_subset hS) (spectrum_toPMap T ▸ h)

/-- On the range of the Riesz projection of the circle `|z| = r` the powers of `T` grow at most
like `rⁿ`, because `Tⁿ P = (2πi)⁻¹ ∮ zⁿ (z − T)⁻¹ dz`. -/
theorem exists_norm_pow_mul_rieszProj_le (hr : 0 ≤ r)
    (hS : Disjoint (sphere 0 r) (_root_.spectrum ℂ T)) :
    ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n * rieszProj T 0 r‖ ≤ C * r ^ n := by
  have hR := rp_continuousOn hS
  have hc (n : ℕ) : ContinuousOn (fun z : ℂ ↦ z ^ n • _root_.resolvent T z) (sphere 0 r) :=
    (continuousOn_id.pow n).smul hR
  have h1 (n : ℕ) : ContinuousOn (fun z : ℂ ↦ z ^ n • (1 : X →L[ℂ] X)) (sphere 0 r) :=
    (continuousOn_id.pow n).smul continuousOn_const
  have hn (n : ℕ) : T ^ n * (∮ z in C(0, r), _root_.resolvent T z) =
      ∮ z in C(0, r), z ^ n • _root_.resolvent T z := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : (∮ z in C(0, r), z ^ n • (1 : X →L[ℂ] X)) = 0 :=
        AnalyticFredholmAux.circleIntegral_eq_zero_of_diffOn hr (lt_add_one r)
          ((differentiable_pow n).smul_const _).differentiableOn
      rw [pow_succ', mul_assoc, ih, ← sub_zero (∮ z in C(0, r), z ^ (n + 1) • _), ← h0,
        ← circleIntegral.integral_sub ((hc _).circleIntegrable hr) ((h1 _).circleIntegrable hr)]
      refine (AnalyticFredholmAux.circleIntegral_clm (ContinuousLinearMap.mul ℂ (X →L[ℂ] X) T)
        ((hc n).circleIntegrable hr)).symm.trans (circleIntegral.integral_congr hr fun z hz ↦ ?_)
      have h := Ring.mul_inverse_cancel _ (spectrum.notMem_iff.1 (hS.notMem_of_mem_left hz))
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_one_mul] at h
      change T * z ^ n • Ring.inverse _ = z ^ (n + 1) • Ring.inverse _ - _
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm]
      linear_combination (norm := module) (-z ^ n) • h
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hR
  refine ⟨r * M, fun n ↦ ?_⟩
  rw [rieszProj, mul_smul_comm, hn, mul_assoc r, mul_comm M]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr fun z hz ↦ ?_
  rw [norm_smul, norm_pow, mem_sphere_zero_iff_norm.1 hz]
  exact mul_le_mul_of_nonneg_left (hM z hz) (by positivity)

/-- An endomorphism `f` of a finite-dimensional space whose only eigenvalue is `μ` satisfies
`(f − μ)ⁿ = 0` with `n` the dimension of the space. -/
theorem genEigenspace_finrank_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V} {μ : ℂ} (h : ∀ ν, f.HasEigenvalue ν → ν = μ) :
    f.genEigenspace μ (Module.finrank ℂ V) = ⊤ := by
  rw [← Module.End.maxGenEigenspace_eq_genEigenspace_finrank, eq_top_iff]
  refine (Module.End.iSup_maxGenEigenspace_eq_top f).ge.trans (iSup_le fun ν ↦ ?_)
  by_cases hν : f.maxGenEigenspace ν = ⊥
  · exact hν.trans_le bot_le
  · rw [h ν (Module.End.HasUnifEigenvalue.lt one_pos hν)]

/-- For a compact operator and an isolated `μ ≠ 0` (the only spectrum in `closedBall μ r`), the
Riesz projection onto `μ` has range the generalized eigenspace `ker (T − μ)ᵐ`, which is
finite-dimensional. -/
theorem range_rieszProj_eq_ker_pow (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0)
    (hr : 0 < r) (hrμ : r < ‖μ‖) (hiso : _root_.spectrum ℂ T ∩ closedBall μ r ⊆ {μ}) :
    ∃ m : ℕ, LinearMap.range (rieszProj T μ r : X →ₗ[ℂ] X) =
        LinearMap.ker (RieszSchauder.powSub T μ m) ∧
      FiniteDimensional ℂ (LinearMap.range (rieszProj T μ r : X →ₗ[ℂ] X)) := by
  -- `μ ≠ 0` is implied by `0 < r < ‖μ‖`
  have _ := hμ
  set P := rieszProj T μ r with hPdef
  have hA {r' : ℝ} (h0 : 0 < r') : Disjoint (closedBall μ r \ ball μ r') (_root_.spectrum ℂ T) :=
    Set.disjoint_left.2 fun z hz hzσ ↦ hz.2 (hiso ⟨hzσ, hz.1⟩ ▸ mem_ball_self h0)
  have hsph {r' : ℝ} (h0 : 0 < r') (h1 : r' ≤ r) : Disjoint (sphere μ r') (_root_.spectrum ℂ T) :=
    Set.disjoint_left.2 fun z (hz : dist z μ = r') hzσ ↦ (hA h0).notMem_of_mem_left
      (show z ∈ closedBall μ r \ ball μ r' from ⟨hz.trans_le h1, hz.not_lt⟩) hzσ
  have hS := hsph hr le_rfl
  have hPP : ∀ x, P (P x) = P x := fun x ↦
    congrArg (fun G : X →L[ℂ] X ↦ G x) (rieszProj_mul_self hr hS)
  have hTP : ∀ x, T (P x) = P (T x) := fun x ↦
    congrArg (fun G : X →L[ℂ] X ↦ G x) (commute_rieszProj hr.le hS).eq
  -- `μ` is the only eigenvalue of `T` on `ran P`
  have hν (ν : ℂ) (x : X) (hx : P x = x) (hTx : T x = ν • x) (hx0 : x ≠ 0) : ν = μ := by
    by_contra hν
    have hd := dist_pos.2 hν
    set r' := min r (dist ν μ / 2)
    have h0 : 0 < r' := by positivity
    have h1 : r' ≤ r := min_le_left _ _
    have hP : rieszProj T μ r' = P := (rieszProj_eq_of_annulus h0 h1 (hA h0)).symm
    obtain ⟨_, -, hu⟩ := existsUnique_range h0 (hsph h0 h1) (μ := ν)
      (fun h ↦ absurd (mem_closedBall.1 h) (by linarith [min_le_right r (dist ν μ / 2)]))
      (Submodule.zero_mem _)
    exact hx0 ((hu x ⟨⟨x, by rw [hP]; exact hx⟩, by rw [hTx, sub_self]⟩).trans
      (hu 0 ⟨Submodule.zero_mem _, by simp⟩).symm)
  have hμ0 (x : X) (hx : P x = 0) (hTx : T x = μ • x) : x = 0 := by
    obtain ⟨_, -, hu⟩ := existsUnique_ker hr.le hS (mem_ball_self hr) (Submodule.zero_mem _)
    exact (hu x ⟨hx, by rw [hTx, sub_self]⟩).trans (hu 0 ⟨Submodule.zero_mem _, by simp⟩).symm
  -- `P = -T S` with `S` bounded, because `0` lies outside the disc; so `P` is compact
  obtain ⟨S, -, hTS, -⟩ := exists_inverse_on_range_rieszProjClosed hr (rp_subset hS) (μ := 0)
    (by rwa [mem_closedBall, dist_zero_left, not_le])
  have hPS : P = T * -S := by
    ext y
    obtain ⟨_, h⟩ := hTS y
    rw [← rieszProj_eq_rieszProjClosed hr.le hS, zero_smul, zero_sub] at h
    exact h.symm.trans (map_neg T (S y)).symm
  have hfin : FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X)) :=
    finiteDimensional_range_of_compact_idempotent (hPS ▸ hT.comp_clm (-S))
      (rieszProj_mul_self hr hS)
  set F := LinearMap.range (P : X →ₗ[ℂ] X)
  have hF {x : X} (hx : x ∈ F) : P x = x := by obtain ⟨y, rfl⟩ := hx; exact hPP y
  have hTF : ∀ x ∈ F, (T : X →ₗ[ℂ] X) x ∈ F := by rintro _ ⟨y, rfl⟩; exact ⟨T y, (hTP y).symm⟩
  let f : Module.End ℂ F := (T : X →ₗ[ℂ] X).restrict hTF
  have htop : f.genEigenspace μ (Module.finrank ℂ F) = ⊤ :=
    genEigenspace_finrank_eq_top fun ν h ↦ by
      obtain ⟨v, hv⟩ := h.exists_hasEigenvector
      exact hν ν v (hF v.property) (congrArg Subtype.val hv.apply_eq_smul) fun h ↦
        hv.2 (Subtype.ext h)
  refine ⟨Module.finrank ℂ F, le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ⟨x, ?_⟩, hfin⟩
  · have hmem : (⟨x, hx⟩ : F) ∈ f.genEigenspace μ (Module.finrank ℂ F) := htop ▸ trivial
    rw [Module.End.genEigenspace_restrict, Submodule.mem_comap, Module.End.genEigenspace_nat]
      at hmem
    rwa [RieszSchauder.powSub, ContinuousLinearMap.toLinearMap_pow]
  · -- `(T − μ)ᵏ x = 0` gives `P x = x`, because `T − μ` is injective on `ker P`
    have key (k : ℕ) : ∀ x, ((T - μ • 1) ^ k) x = 0 → P x = x := by
      induction k with
      | zero => exact fun x hx ↦ by rw [show x = 0 from hx, map_zero]
      | succ k ih =>
        intro x hx
        have h : P (T x - μ • x) = T x - μ • x := ih _ (by rwa [pow_succ] at hx)
        rw [map_sub, map_smul, ← hTP] at h
        refine sub_eq_zero.1 (hμ0 _ (by rw [map_sub, hPP, sub_self]) ?_)
        rw [map_sub]
        linear_combination (norm := module) h
    exact key _ x hx

end Spectral
