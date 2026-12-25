import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Absorption
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.LowerBound

/-!
# Microscopic coercivity beyond the Schwartz core

AMUXY JFA (2012), Theorem 1.1 and the weighted `L²` part of the lower bound in (2.2), for
measurable square-integrable inputs. The microscopic part is `g - macroProj 0 1 g`.

The absorption step uses the weighted coercivity of Mouhot–Strain (B2), which needs the
microscopic part in `L²` with weight `⟨v⟩^((γ + 2s)/2)`. In the soft range `γ + 2s ≤ 0` this
follows from `g ∈ L²`, and the estimates hold on the whole form domain. For `γ + 2s > 0` the
membership is a premise. The weighted Sobolev part of (2.2) is only available on the Schwartz
core (`exists_microscopic_nonIsotropicEnergy_and_weightedSobolev_bounds`).
-/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- In the soft range the weighted premise of B2 follows from square integrability. -/
private theorem memLp_bracket_rpow_mul_sub_macroProj_of_nonpos {d : ℕ} {g : Vel d → ℝ}
    (hg₂ : MemLp g 2 volume) {p : ℝ} (hp : p ≤ 0) :
    MemLp (fun v => bracket v ^ p * (g v - macroProj 0 1 g v)) 2 volume := by
  have hP : MemLp (macroProj 0 1 g) 2 volume := by
    unfold macroProj
    exact memLp_finsetSum _ fun i _ => (memLp_macroBasis (u := (0 : Vel d)) one_pos i).const_mul _
  have hf : MemLp (fun v => g v - macroProj 0 1 g v) 2 volume := hg₂.sub hP
  refine hf.of_le ((continuous_bracket_rpow p).measurable.aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) hp)

/-- The defect estimate and the upper bound turn a weighted bound of the microscopic part
into the two-sided comparison. -/
private theorem exists_microscopic_bounds_of_velocityEnergy_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ A B : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ 0 < B ∧ B ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      weightedVelocityEnergy (γ + 2 * s) (fun v => g v - macroProj 0 1 g v) ≤
        C * linearizedDirichletForm K g →
      nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ∧
      weightedVelocityEnergy (γ + 2 * s) (fun v => g v - macroProj 0 1 g v) ≤
        B * linearizedDirichletForm K g := by
  obtain ⟨D, hD, hdef⟩ := exists_nonIsotropicEnergy_le_dirichletForm_add_weightedVelocityEnergy
    K hs hs' hγ hb₀ hfwd hb hmass hk hasymp
  have hpos (E : ℝ≥0∞) : 0 < E + 1 := zero_lt_one.trans_le (le_add_left le_rfl)
  refine ⟨4 + D * C + 1, C + 1, hpos _, by finiteness, hpos C, by finiteness,
    fun g hg hW => ?_⟩
  let f (v : Vel 3) := g v - macroProj 0 1 g v
  have hf : Measurable f := hg.sub (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (continuous_macroBasis i).measurable)
  have hDf : linearizedDirichletForm K f = linearizedDirichletForm K g :=
    linearizedDirichletForm_sub_macroProj K g
  refine ⟨?_, ?_, hW.trans (mul_le_mul_left (le_self_add) _)⟩
  · have h := hdef f hf
    rw [hDf] at h
    exact (le_mul_of_le_mul_add_mul_of_le_mul h hW).trans (mul_le_mul_left le_self_add _)
  · have hup := linearizedDirichletForm_le_two_mul_nonIsotropicEnergy_of_kin_rpow hk hb hf
    rwa [hDf] at hup

/-- AMUXY JFA (2012), Theorem 1.1 and the weighted `L²_(s+γ/2)` part of the lower bound in
(2.2), for measurable `g ∈ L²` whose microscopic part `g - P g` lies in `L²` with weight
`⟨v⟩^((γ + 2s)/2)`. The dissipation `linearizedDirichletForm K g` is equivalent to the
non-isotropic energy of `g - P g` and controls its weighted velocity norm.

The weighted premise is the domain hypothesis of the weighted coercivity of Mouhot–Strain.
It follows from `g ∈ L²` when `γ + 2s ≤ 0`
(`exists_microscopic_nonIsotropicEnergy_and_velocityEnergy_bounds_of_nonpos`). For
`γ + 2s > 0` the paper states the theorem for "suitable" `g`, and the premise is not yet
derived from finite dissipation. No finiteness of the dissipation is assumed: when it is
infinite the first and third bounds are trivial. -/
theorem exists_microscopic_nonIsotropicEnergy_and_velocityEnergy_bounds_of_memLp
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ A B : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ 0 < B ∧ B ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      MemLp g 2 volume →
      MemLp (fun v => bracket v ^ ((γ + 2 * s) / 2) * (g v - macroProj 0 1 g v)) 2 volume →
      nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ∧
      weightedVelocityEnergy (γ + 2 * s) (fun v => g v - macroProj 0 1 g v) ≤
        B * linearizedDirichletForm K g := by
  obtain ⟨U, hU, a, ha, haπ, c, hc, hlow⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨C, hC, hweight⟩ := exists_weightedVelocityEnergy_sub_macroProj_le_dirichletForm
    hγ hs.le ha haπ hc hk (by simpa only [show (3 - 2 : ℕ) = 1 by decide, pow_one] using hlow)
  obtain ⟨A, B, hA, hA', hB, hB', hbounds⟩ := exists_microscopic_bounds_of_velocityEnergy_le
    K hs hs' hγ hb₀ hfwd hb hmass hk hasymp hC
  exact ⟨A, B, hA, hA', hB, hB', fun g hg hg₂ hgW => hbounds g hg (hweight hg hg₂ hgW)⟩

/-- AMUXY JFA (2012), Theorem 1.1 and the weighted `L²_(s+γ/2)` part of the lower bound in
(2.2) on the whole form domain, in the soft range `γ + 2s ≤ 0` of the paper's existence
theory: the bounds hold for every measurable `g ∈ L²`. -/
theorem exists_microscopic_nonIsotropicEnergy_and_velocityEnergy_bounds_of_nonpos
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hsoft : γ + 2 * s ≤ 0) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K)
    (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ A B : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ 0 < B ∧ B ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      MemLp g 2 volume →
      nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ∧
      weightedVelocityEnergy (γ + 2 * s) (fun v => g v - macroProj 0 1 g v) ≤
        B * linearizedDirichletForm K g := by
  obtain ⟨A, B, hA, hA', hB, hB', hbounds⟩ :=
    exists_microscopic_nonIsotropicEnergy_and_velocityEnergy_bounds_of_memLp
      K hs hs' hγ hb₀ hfwd hb hmass hk hasymp
  exact ⟨A, B, hA, hA', hB, hB', fun g hg hg₂ => hbounds g hg hg₂
    (memLp_bracket_rpow_mul_sub_macroProj_of_nonpos hg₂ (by linarith))⟩

end KineticTheory.Boltzmann.NonCutoff
