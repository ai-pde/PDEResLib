import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.RegularizedTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.TransportSkew
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.PhaseBilinearExtension

/-! # The adjoint transport form for Section 5

The weak formulation of the frozen linear equation of Section 5 in [AMUXY12] uses the transport
term in adjoint form: for a test `v` and a solution `u`, `(v · ∇_x u, v)_H` is rewritten as
`-σ(v, u)` with a bounded bilinear form `σ` defined on `V × H`. Since transport is skew up to the
commutator terms (`TransportSkew`), the symmetric part of the pairing is bounded in `H` alone, and
`σ` is obtained by subtracting it.

## Main definitions

* `regularizedTransport hp`: `v · ∇_x` from the regularized test space into the energy space.
* `frozenTransportBound N M`: the constant `#family · 3 min(N, M)` of the symmetric part.

## Main results

* `exists_regularizedTransportForm`: a bounded `σ : V → H → ℝ` with
  `-σ(v, u) = (v · ∇_x u, v)_H` on `V` and `|σ(v, v)| ≤ frozenTransportBound N M ‖v‖²_H`.
* `regularizedSpatialTransportForm_apply`: with spatial derivatives only,
  `σ(v, u) = (v · ∇_x v, u)_H` for all `u ∈ H`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "V" => RegularizedTestSpace
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ p)

/-- Physical transport from the regularized test domain to the energy space: `u ↦ v · ∇_x u`. -/
def regularizedTransport {N M : ℕ} {p : A → ℝ} (hp : IsTransportWeight p) :
    V N M p →L[ℝ] H N M p :=
  (spatialTransportCLM hp).comp (regularizedToTransport N M p)

/-- The two inclusions of the regularized test space into the energy space agree. -/
theorem transportToEnergy_regularizedToTransport {N M : ℕ} {p : A → ℝ}
    (u : V N M p) :
    transportToEnergy (regularizedToTransport N M p u) = regularizedToEnergy N M p u := by
  apply PhaseSobolevSpace.ext_ae
  exact ((transportToEnergy_representative _).trans
    (energyRestriction_representative _ _ u)).trans (regularizedToEnergy_representative u).symm

/-- Polarization: a diagonal bound `|⟨T v, i v⟩| ≤ C ‖i v‖²` gives
`|⟨T v, i w⟩ + ⟨T w, i v⟩| ≤ 2C ‖i v‖ ‖i w‖`. -/
private theorem abs_symmetricTransport_le {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {i T : X →L[ℝ] Y} (hi : Function.Injective i)
    {C : ℝ} (h : ∀ v, |⟪T v, i v⟫| ≤ C * ‖i v‖ ^ 2) (v w : X) :
    |⟪T v, i w⟫ + ⟪T w, i v⟫| ≤ 2 * C * ‖i v‖ * ‖i w‖ := by
  have hNonzero (u : X) (hu : u ≠ 0) : 0 < ‖i u‖ :=
    norm_pos_iff.mpr (fun hz => hu (hi (hz.trans (map_zero i).symm)))
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  let v' := ‖i v‖⁻¹ • v
  let w' := ‖i w‖⁻¹ • w
  have hv' : ‖i v'‖ = 1 := by
    simp [v', norm_smul, (hNonzero v hv).ne']
  have hw' : ‖i w'‖ = 1 := by
    simp [w', norm_smul, (hNonzero w hw).ne']
  have hP : ‖i (v' + w')‖ ^ 2 + ‖i (v' - w')‖ ^ 2 = 4 := by
    rw [map_add, map_sub, parallelogram_law_with_norm ℝ, hv', hw']
    norm_num
  have he : 2 * (⟪T v', i w'⟫ + ⟪T w', i v'⟫) =
      ⟪T (v' + w'), i (v' + w')⟫ - ⟪T (v' - w'), i (v' - w')⟫ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have hb : |⟪T v', i w'⟫ + ⟪T w', i v'⟫| ≤ 2 * C := by
    have h₂ := (abs_sub _ _).trans (add_le_add (h (v' + w')) (h (v' - w')))
    rw [← he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_add, hP] at h₂
    linarith
  have hU : ‖i v‖ • v' = v := by simp [v', smul_smul, (hNonzero v hv).ne']
  have hW : ‖i w‖ • w' = w := by simp [w', smul_smul, (hNonzero w hw).ne']
  conv_lhs => rw [← hU, ← hW]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [show ‖i w‖ * (‖i v‖ * ⟪T v', i w'⟫) + ‖i v‖ * (‖i w‖ * ⟪T w', i v'⟫) =
    (‖i v‖ * ‖i w‖) * (⟪T v', i w'⟫ + ⟪T w', i v'⟫) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖i v‖ * ‖i w‖)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

/-- A bound for the symmetric transport correction in the frozen energy. -/
def frozenTransportBound (N M : ℕ) : ℝ :=
  (Fintype.card (Ix (derivativeOrders N M)) : ℝ) * (3 * ((min N M : ℕ) : ℝ))

/-- The transport constant is nonnegative. -/
theorem frozenTransportBound_nonneg (N M : ℕ) : 0 ≤ frozenTransportBound N M := by
  unfold frozenTransportBound
  positivity

/-- The symmetric part of transport is bounded in the physical energy
variables. Subtracting it gives the negative adjoint required by the
Toolkit weak solution convention. -/
theorem exists_regularizedTransportForm {N M : ℕ} {p : A → ℝ}
    (hp : Antitone p) (ht : IsTransportWeight p) :
    ∃ σ : V N M p →L[ℝ] H N M p →L[ℝ] ℝ,
      (∀ v, |σ v (regularizedToEnergy N M p v)| ≤
        frozenTransportBound N M * ‖regularizedToEnergy N M p v‖ ^ 2) ∧
      ∀ v u, -σ v (regularizedToEnergy N M p u) =
        ⟪regularizedTransport ht u, regularizedToEnergy N M p v⟫ := by
  let i := regularizedToEnergy N M p
  let T := regularizedTransport (N := N) (M := M) ht
  let C := frozenTransportBound N M
  have hC : 0 ≤ C := frozenTransportBound_nonneg N M
  have hd (v : V N M p) : |⟪T v, i v⟫| ≤ C * ‖i v‖ ^ 2 := by
    change |⟪spatialTransport ht (regularizedToTransport N M p v), i v⟫| ≤ _
    rw [← transportToEnergy_regularizedToTransport v]
    exact abs_inner_spatialTransport_le_min ht (regularizedToTransport N M p v)
  let E := H N M p
  let S := V N M p
  let F : S →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp T
  let R : S →L[ℝ] S →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ S E ℝ).flip i).comp F
  let R₂ := R + R.flip
  have hR (v u : S) : R₂ v u = ⟪T v, i u⟫ + ⟪T u, i v⟫ := rfl
  obtain ⟨B, _, hB⟩ := exists_extend_phaseCoreBilinear i.toLinearMap i.toLinearMap
    (denseRange_regularizedToEnergy N M hp) (denseRange_regularizedToEnergy N M hp)
    (LinearMap.mk₂ ℝ (fun v u => R₂ v u)
      (fun _ _ _ => by simp only [map_add, add_apply])
      (fun _ _ _ => by simp only [map_smul, smul_apply])
      (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _))
    (show 0 ≤ 2 * C by positivity) (fun v u => by
      change ‖R₂ v u‖ ≤ _
      rw [hR, Real.norm_eq_abs]
      exact abs_symmetricTransport_le (regularizedToEnergy_injective N M p) hd v u)
  let σ := F - B.comp i
  have hσ (v u : S) : -σ v (i u) = ⟪T u, i v⟫ := by
    have hb : B (i v) (i u) = R₂ v u := hB v u
    change -(⟪T v, i u⟫ - B (i v) (i u)) = _
    rw [hb, hR]
    ring
  refine ⟨σ, fun v => ?_, hσ⟩
  have he : σ v (i v) = -⟪T v, i v⟫ := by linarith [hσ v v]
  rw [he, abs_neg]
  exact hd v

/-- The abstract skew form in the spatial-only energy is tested by physical
transport of the regularized test. -/
theorem regularizedSpatialTransportForm_apply {N : ℕ} {p : A → ℝ}
    (hp : Antitone p) (ht : IsTransportWeight p)
    (σ : V N 0 p →L[ℝ] H N 0 p →L[ℝ] ℝ)
    (hσ : ∀ v u, -σ v (regularizedToEnergy N 0 p u) =
      ⟪regularizedTransport ht u, regularizedToEnergy N 0 p v⟫)
    (v : V N 0 p) (u : H N 0 p) :
    σ v u = ⟪regularizedTransport ht v, u⟫ := by
  let i := regularizedToEnergy N 0 p
  let T := regularizedTransport (N := N) (M := 0) ht
  have hd (w : V N 0 p) : ⟪T w, i w⟫ = 0 := by
    change inner ℝ (spatialTransport ht (regularizedToTransport N 0 p w)) (i w) = 0
    rw [← transportToEnergy_regularizedToTransport w]
    exact inner_spatialTransport_spatial_eq_zero ht _
  have hC (w : V N 0 p) : |⟪T w, i w⟫| ≤ 0 * ‖i w‖ ^ 2 := by simp [hd]
  refine (denseRange_regularizedToEnergy N 0 hp).induction_on u
    (isClosed_eq (σ v).continuous (innerSL ℝ (T v)).continuous) ?_
  intro w
  have h := abs_symmetricTransport_le (regularizedToEnergy_injective N 0 p) hC v w
  have hz : ⟪T v, i w⟫ + ⟪T w, i v⟫ = 0 := by simpa using h
  linarith only [hz, hσ v w]

end KineticTheory.Boltzmann.AMUXY.JFA
