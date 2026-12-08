import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.TestLinearity

/-!
# The pure dissipation test domain in Proposition 4.3

Proposition 4.3 of the paper (p. 976) bounds, for `|α| ≤ N` and `N ≥ 3`, `|(∂^α_x Γ(f, g),
h)_{L²(ℝ⁶)}| ≲ (‖f‖_{H^N_x L²_v} ‖g‖_{X^N} + ‖f‖_{X^N} ‖g‖_{H^N_x L²_v}) ‖h‖_{X⁰}`. The test `h` is
measured only by its integrated non-isotropic norm `‖h‖_{X⁰}`. In the soft range this norm does not
control `‖h‖_{L²}`, so a test of finite `X⁰` norm need not lie in `L²(ℝ⁶)`.

`SpatialTrilinearDerivative` proves the estimate for tests in the ordinary `L²` graph. This file
extends the pairing to every test of finite `X⁰` norm: approximate the test by its velocity
truncations, which lie in `L²`, and show that the limit does not depend on the approximation.

## Main results

* `spatialCollisionDerivativePairingOnD`: the extended pairing, defined as a limit along expanding
  velocity truncations.
* `IsPowerLawNonCutoff.tendsto_spatialCollisionDerivativePairingOnD`: every approximating sequence
  converging in `X⁰` gives the same value.
* `IsPowerLawNonCutoff.exists_spatialCollisionDerivativePairingOnD_le`: Proposition 4.3 with the
  pure `X⁰` test norm.
* `IsPowerLawNonCutoff.spatialCollisionDerivativePairingOnD_eq`: agreement with the original pairing
  on the ordinary `L²` graph.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "W" => SpatialDissipationSpace
local notation "I" => PhaseDerivativeIndex
local notation "J(" K ", " h ")" => (sliceDissipation K h) ^ (1 / 2 : ℝ)

/-- The spatial derivative pairing on (X^0) is the limit of its ordinary
L² graph values along expanding velocity truncations of the test. -/
def AMUXY.JFA.spatialCollisionDerivativePairingOnD {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {N : ℕ} (f g : W K N) (a : I (derivativeOrders N 0)) (h : Phase → ℝ) : ℝ :=
  limUnder atTop (fun n => spatialCollisionDerivativePairing hK hγ f g a (velocityCutoff n * h))

/-- The quantity induced by the collision-vector norm obeys the triangle inequality. -/
theorem AMUXY.JFA.sliceRoot_sub_le {K : CollisionKernel 3} {f g r : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hr : Measurable r) :
    J(K, f - g) ≤ J(K, f - r) + J(K, g - r) := by
  rw [sliceDissipation_root_eq (hf.sub hg), sliceDissipation_root_eq (hf.sub hr),
    sliceDissipation_root_eq (hg.sub hr)]
  simp only [phaseCollisionVector_sub]
  rw [← sub_sub_sub_cancel_right (phaseCollisionVector f) (phaseCollisionVector g)
    (phaseCollisionVector r)]
  exact eLpNorm_sub_le ((measurable_phaseCollisionVector hf).sub
    (measurable_phaseCollisionVector hr)).aestronglyMeasurable
    ((measurable_phaseCollisionVector hg).sub
      (measurable_phaseCollisionVector hr)).aestronglyMeasurable (by norm_num)

/-- Convergence in collision energy implies convergence of the energy roots. -/
theorem AMUXY.JFA.tendsto_sliceRoot_of_tendsto_sub {K : CollisionKernel 3}
    {f : Phase → ℝ} (hf : Measurable f) (hfD : sliceDissipation K f ≠ ⊤)
    {F : ℕ → Phase → ℝ} (hF : ∀ n, Measurable (F n))
    (h : Tendsto (fun n => sliceDissipation K (F n - f)) atTop (𝓝 0)) :
    Tendsto (fun n => J(K, F n)) atTop (𝓝 J(K, f)) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  simp_rw [sliceDissipation_root_eq (hF _), sliceDissipation_root_eq hf]
  refine tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (measurable_phaseCollisionVector (hF n)).aestronglyMeasurable)
    ((memLp_phaseCollisionVector_iff K hf).2 hfD) ?_
  have ht := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto 0).comp h
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ)),
    sliceDissipation_root_eq ((hF _).sub hf), phaseCollisionVector_sub] using ht

/-- The difference estimate in the collision seminorm controls two sequences
approximating the same test field, including when the limit is outside ordinary L². -/
private theorem AMUXY.JFA.tendsto_spatialDerivative_test_dist {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (f g : W K N) (a : I (derivativeOrders N 0))
    {ι : Type*} {l : Filter ι} {F G : ι → Phase → ℝ} {h : Phase → ℝ} (hh : Measurable h)
    (hF : ∀ n, Measurable (F n) ∧ MemLp (F n) 2 volume ∧ sliceDissipation K (F n) ≠ ⊤)
    (hG : ∀ n, Measurable (G n) ∧ MemLp (G n) 2 volume ∧ sliceDissipation K (G n) ≠ ⊤)
    (hFt : Tendsto (fun n => sliceDissipation K (F n - h)) l (𝓝 0))
    (hGt : Tendsto (fun n => sliceDissipation K (G n - h)) l (𝓝 0)) :
    Tendsto (fun n => dist (spatialCollisionDerivativePairing hK hγ f g a (F n))
      (spatialCollisionDerivativePairing hK hγ f g a (G n))) l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hK.exists_spatialCollisionDerivativePairing_le hsoft hγ N hN
  let E := C * (‖f.toEnergy‖ₑ * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ) +
    phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ) * ‖g.toEnergy‖ₑ)
  have hfD := f.finite_dissipation
  have hgD := g.finite_dissipation
  have hE : E ≠ ⊤ := by unfold E; finiteness
  have h (n : ι) : ‖spatialCollisionDerivativePairing hK hγ f g a (F n) -
      spatialCollisionDerivativePairing hK hγ f g a (G n)‖ₑ ≤
        E * (J(K, F n - h) + J(K, G n - h)) := by
    obtain ⟨hFm, hF₂, hFD⟩ := hF n
    obtain ⟨hGm, hG₂, hGD⟩ := hG n
    rw [← hK.spatialCollisionDerivativePairing_sub_test hsoft hγ hN f g a hFm hGm hF₂ hG₂ hFD hGD]
    exact (hbound f g a (hFm.sub hGm) (hF₂.sub hG₂)
      (sliceDissipation_sub_ne_top hFm hGm hFD hGD)).trans
      (mul_le_mul_right (sliceRoot_sub_le hFm hGm hh) E)
  have hR := ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto 0
  have ht := ENNReal.Tendsto.const_mul ((hR.comp hFt).add (hR.comp hGt)) (a := E) (Or.inr hE)
  simp only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ)), zero_add, mul_zero] at ht
  have hZ := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) h
  exact (by
    simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_enorm, dist_eq_norm] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hZ))

/-- Every graph sequence converging in (X^0) gives the same value of the
extended pairing. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_spatialCollisionDerivativePairingOnD
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (f g : W K N) (a : I (derivativeOrders N 0))
    {F : ℕ → Phase → ℝ} {h : Phase → ℝ} (hh : Measurable h) (hhD : sliceDissipation K h ≠ ⊤)
    (hF : ∀ n, Measurable (F n) ∧ MemLp (F n) 2 volume ∧ sliceDissipation K (F n) ≠ ⊤)
    (hFt : Tendsto (fun n => sliceDissipation K (F n - h)) atTop (𝓝 0)) :
    Tendsto (fun n => spatialCollisionDerivativePairing hK hγ f g a (F n)) atTop
      (𝓝 (spatialCollisionDerivativePairingOnD hK hγ f g a h)) := by
  obtain ⟨hG, hGt⟩ := hK.velocityCutoff_approximation_pureDissipation hh hhD
  let G (n : ℕ) := velocityCutoff n * h
  have hc : CauchySeq (fun n => spatialCollisionDerivativePairing hK hγ f g a (G n)) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    rw [← prod_atTop_atTop_eq]
    exact tendsto_spatialDerivative_test_dist hK hsoft hγ hN f g a hh
      (fun n : ℕ × ℕ => hG n.1) (fun n => hG n.2)
      (hGt.comp tendsto_fst) (hGt.comp tendsto_snd)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have he := hL.limUnder_eq
  change spatialCollisionDerivativePairingOnD hK hγ f g a h = L at he
  rw [he]
  apply tendsto_iff_dist_tendsto_zero.2
  have ht := (tendsto_spatialDerivative_test_dist hK hsoft hγ hN f g a hh hF hG hFt hGt).add
    (tendsto_iff_dist_tendsto_zero.1 hL)
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _)

/-- Proposition 4.3 (p. 976) with the paper's pure `X⁰` test norm: for `N ≥ 3`, `|α| ≤ N` and
`γ > max{−3, −3/2 − 2s}`,
`|(∂^α_x Γ(f, g), h)| ≲ (‖f‖_{H^N_x L²_v} ‖g‖_{X^N} + ‖f‖_{X^N} ‖g‖_{H^N_x L²_v}) ‖h‖_{X⁰}` for
every measurable test `h` of finite integrated collision energy. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialCollisionDerivativePairingOnD_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (N : ℕ) (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : W K N, ∀ a : I (derivativeOrders N 0),
      ∀ {h : Phase → ℝ}, Measurable h → sliceDissipation K h ≠ ⊤ →
      ‖spatialCollisionDerivativePairingOnD hK hγ f g a h‖ₑ ≤ C *
        (‖f.toEnergy‖ₑ * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ) +
          phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ) * ‖g.toEnergy‖ₑ) * J(K, h) := by
  obtain ⟨C, hC, h⟩ := hK.exists_spatialCollisionDerivativePairing_le hsoft hγ N hN
  refine ⟨C, hC, fun f g a q hq hqD => ?_⟩
  obtain ⟨hF, hFt⟩ := hK.velocityCutoff_approximation_pureDissipation hq hqD
  have hP := hK.tendsto_spatialCollisionDerivativePairingOnD hsoft hγ hN f g a hq hqD hF hFt
  let E := C * (‖f.toEnergy‖ₑ * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ) +
    phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ) * ‖g.toEnergy‖ₑ)
  have hfD := f.finite_dissipation
  have hgD := g.finite_dissipation
  have hE : E ≠ ⊤ := by unfold E; finiteness
  have hR := ENNReal.Tendsto.const_mul
    (tendsto_sliceRoot_of_tendsto_sub hq hqD (fun n => (hF n).1) hFt) (a := E) (Or.inr hE)
  exact le_of_tendsto_of_tendsto hP.enorm hR (Eventually.of_forall fun n =>
    h f g a (hF n).1 (hF n).2.1 (hF n).2.2)

/-- The pure test extension agrees with the original continuous pairing on
the ordinary L² graph, in particular on the smooth compact core. -/
theorem NonCutoff.IsPowerLawNonCutoff.spatialCollisionDerivativePairingOnD_eq
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (f g : W K N) (a : I (derivativeOrders N 0))
    {h : Phase → ℝ} (hh : Measurable h) (hh₂ : MemLp h 2 volume)
    (hhD : sliceDissipation K h ≠ ⊤) :
    spatialCollisionDerivativePairingOnD hK hγ f g a h =
      spatialCollisionDerivativePairing hK hγ f g a h := by
  have ht : Tendsto (fun _ : ℕ => sliceDissipation K (h - h)) atTop (𝓝 0) := by
    simp [sliceDissipation, nonIsotropicEnergy]
  exact tendsto_nhds_unique (hK.tendsto_spatialCollisionDerivativePairingOnD hsoft hγ hN
    f g a hh hhD (fun _ => ⟨hh, hh₂, hhD⟩) ht) tendsto_const_nhds

end KineticTheory.Boltzmann
