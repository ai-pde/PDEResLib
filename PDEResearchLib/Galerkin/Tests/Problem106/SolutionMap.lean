import PDEResearchLib.Galerkin.Tests.Problem106.Difference

/-!
# Problem 106: the solution map of the linearized Navier–Stokes problem on `X_{T,R}`

For `g ∈ X_{T,R}` (Problem 105's fixed-point space `space105 = Kato.paths T B_R`) the drift
`v = Kato.lift (l2emb105 hs) hT g` is real,
divergence-free, strongly measurable and bounded by `R`; `problem106_linear` gives a solution `u`
with
a continuous representative `uc ∈ C([0,T]; Hˢ)` and `‖uc(t)‖² ≤ e^{2CRT}‖u₀‖² ≤ R²`. Then
`Φg = l2emb105 ∘ uc ∈ X_{T,R}` (no a.e.-to-everywhere argument is needed: `uc` is continuous in
`Hˢ`),
and `Φg = l2emb105 ∘ ι ∘ u` a.e.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace GalerkinTests

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- **The solution map** `Φ : X_{T,R} → X_{T,R}` of the linearized Navier–Stokes problem, under the
smallness condition `e^{2CRT} ‖u₀‖² ≤ R²`. -/
theorem exists_solutionMap106 (hd : 2 ≤ Fintype.card d) (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    {ν : ℝ} (hν : 0 < ν) {T R : ℝ} (hT : 0 < T) (u₀ : Solenoidal d s)
    (hu₀ : Real.exp (2 * (transportEnergyConst d hs * R) * T) * ‖u₀‖ ^ 2 ≤ R ^ 2)
    {g : C(Icc (0 : ℝ) T, VectorField d 0)} (hg : g ∈ space105 hs T R) :
    ∃ (Φg : C(Icc (0 : ℝ) T, VectorField d 0)) (u : ℝ → Solenoidal d (s + 1))
        (uc : ℝ → Solenoidal d s),
      Φg ∈ space105 hs T R ∧ IsSolution106 hs ν (Kato.lift (l2emb105 hs) hT.le g) u₀ T u ∧
      ContinuousOn uc (Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), uc t = TorusSobolev.Solenoidal.inclusion (by linarith)
          (u t)) ∧
      uc 0 = u₀ ∧ (∀ t ∈ Icc 0 T, ‖uc t‖ ≤ R) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖TorusSobolev.Solenoidal.inclusion (t := s) (by linarith)
          (u t)‖ ≤ R) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        l2emb105 hs (TorusSobolev.Solenoidal.inclusion (t := s) (by linarith) (u t)) = Φg
            (projIcc 0 T hT.le t) := by
  -- `B_R ≠ ∅`, so `0 ≤ R`
  have hR : 0 ≤ R := by
    obtain ⟨x, hx, -⟩ := hg ⟨0, left_mem_Icc.2 hT.le⟩
    exact (norm_nonneg x).trans (mem_closedBall_zero_iff.1 hx)
  obtain ⟨u, hu, uc, hc, hae, h0, hbd⟩ := problem106_linear hd hs hν hT
    (stronglyMeasurable_lift105 hs hT.le hg)
    (fun t => mem_closedBall_zero_iff.1 (Kato.lift_mem _ (l2emb105_injective hs) hT.le hg t)) u₀
  have hucR : ∀ t ∈ Icc 0 T, ‖uc t‖ ≤ R := fun t ht =>
    (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 ((hbd t ht).trans hu₀)
  refine ⟨⟨fun t => l2emb105 hs (uc t), (l2emb105 hs).continuous.comp hc.restrict⟩, u, uc,
    fun t => ⟨uc t, mem_closedBall_zero_iff.2 (hucR t t.2), rfl⟩, hu, hc, hae, h0, hucR, ?_, ?_⟩
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with t h ht
    exact h ▸ hucR t (Ioc_subset_Icc_self ht)
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with t h ht
    simp only [ContinuousMap.coe_mk, projIcc_of_mem _ (Ioc_subset_Icc_self ht), ← h]

end GalerkinTests
