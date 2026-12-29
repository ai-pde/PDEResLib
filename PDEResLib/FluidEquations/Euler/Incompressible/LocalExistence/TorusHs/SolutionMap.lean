import PDEResLib.FluidEquations.Euler.Incompressible.LocalExistence.TorusHs.Space

/-!
# Incompressible Euler: the solution map of the linearized problem on `X_{T,R}`

Copied from `Galerkin/Tests/Problem105/SolutionMap.lean`; declarations renamed.

For `g ∈ X_{T,R}` the drift `v = Kato.lift (l2emb hs) hT g` is real, divergence-free,
strongly measurable and bounded
by `R` in `Hˢ`, so the linearized Euler problem (`linEuler_existence`,
no forcing) gives a solution `u` of
`∂ₜu + ℙ((v·∇)u) = 0`, `u(0) = u₀`, with `‖u(t)‖²_{Hˢ} ≤ e^{(2CR+1)T} ‖u₀‖²` a.e.
(`C = transportEnergyConst d hs`). If this is `≤ R²`, then `u ∈ L^∞(0,T; Hˢ)` with bound `R`, and
its `L²`-valued continuous representative `t ↦ u₀ − ∫₀ᵗ ℙ((v·∇)u)` (continuous since the integrand
is integrable in `H^{s−1} ⊂ L²`) takes values in `B_R` for **every** `t ∈ [0,T]` (a.e. membership,
continuity,
and `B_R` closed: `Kato.mem_of_ae_mem`). This is `Φ g ∈ X_{T,R}` (`exists_solutionMap_euler`).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

namespace FluidEquations.IncompressibleTorus

open AbstractGalerkin PDEResLib PDEResLib.TorusSobolev.VectorField
open PDEResLib.TorusSobolev (VectorField Solenoidal conv conv_comm sobolevConst
  sobolevConst_nonneg normSq bracket bracket_pos)

variable {d : Type*} [Fintype d] [DecidableEq d] {s : ℝ}

/-- **The solution map** `Φ : X_{T,R} → X_{T,R}` of the linearized problem, under the smallness
condition `e^{(2CR+1)T} ‖u₀‖² ≤ R²`. -/
theorem exists_solutionMap_euler (hd : 2 ≤ Fintype.card d) (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    {T R : ℝ} (hT : 0 < T) (u₀ : Solenoidal d s)
    (hu₀ : Real.exp ((2 * (transportEnergyConst d hs * R) + 1) * T) * ‖u₀‖ ^ 2 ≤ R ^ 2)
    {g : C(Icc (0 : ℝ) T, VectorField d 0)} (hg : g ∈ eulerSpace hs T R) :
    ∃ (Φg : C(Icc (0 : ℝ) T, VectorField d 0)) (u : ℝ → Solenoidal d s), Φg ∈ eulerSpace hs T R ∧
      IsLinEulerSolution hs (Kato.lift (l2emb hs) hT.le g) 0 u₀ T u ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u t‖ ≤ R) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), l2emb hs (u t) = Φg (projIcc 0 T hT.le t) := by
  have h1 : (1 : ℝ) ≤ s := one_le_of_half_card_add_one_lt hs
  have h0 : (0 : ℝ) ≤ s - 1 := by linarith
  set v := Kato.lift (l2emb hs) hT.le g with hv_def
  -- `B_R ≠ ∅`, so `0 ≤ R`
  have hR : 0 ≤ R := by
    obtain ⟨x, hx, -⟩ := hg ⟨0, left_mem_Icc.2 hT.le⟩
    exact (norm_nonneg x).trans (mem_closedBall_zero_iff.1 hx)
  -- the linearized Euler problem with drift `v` and no forcing
  obtain ⟨u, hu, hbd⟩ := linEuler_existence hd hs hT (stronglyMeasurable_lift hs hT.le hg)
    (fun t ↦ mem_closedBall_zero_iff.1 (Kato.lift_mem _ (l2emb_injective hs) hT.le hg t))
    (f := 0) MemLp.zero u₀
  have huR : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u t‖ ≤ R := by
    filter_upwards [hbd] with t ht
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, intervalIntegral.integral_zero, add_zero] at ht
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 (ht.trans hu₀)
  -- the `L²`-valued continuous representative `W(t) = u₀ − ∫₀ᵗ ℙ((v·∇)u)` (as in `Energy.lean`)
  obtain ⟨hu2, hRi, hprim⟩ := hu
  set G : ℝ → VectorField d 0 := fun τ ↦ VectorField.inclusion (t := 0) h0 (linEulerRhs hs v 0 u τ)
      with hG
  have hGi : IntervalIntegrable G volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      ((VectorField.inclusion (d := d) h0).integrable_comp hRi)
  have hgi : IntervalIntegrable (linEulerRhs hs v 0 u) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hRi
  set W : ℝ → VectorField d 0 := fun t ↦ l2emb hs u₀ - ∫ τ in (0 : ℝ)..t, G τ with hW
  have hWc : ContinuousOn W (Icc 0 T) := by
    rw [← uIcc_of_le hT.le]
    exact continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval' hGi
        left_mem_uIcc)
  have hWw : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), l2emb hs (u t) = W t := by
    filter_upwards [hprim, ae_restrict_mem measurableSet_Ioc] with t ht htI
    have h := congrArg (VectorField.inclusion (t := 0) h0) ht
    have hgt : IntervalIntegrable (linEulerRhs hs v 0 u) volume 0 t := hgi.mono_set
      (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT.le]; exact Ioc_subset_Icc_self htI))
    rw [VectorField.inclusion_inclusion, map_sub, VectorField.inclusion_inclusion,
        ← ContinuousLinearMap.intervalIntegral_comp_comm _ hgt] at h
    exact h
  -- `W(t) ∈ B_R` for every `t ∈ [0,T]`: a.e. membership, continuity, `B_R` closed
  have hWB : ∀ t ∈ Icc 0 T, W t ∈ ballL2 hs R := by
    refine Kato.mem_of_ae_mem hT hWc (isClosed_ballL2 hs R) ?_
    filter_upwards [hWw, huR] with t ht htR
    exact ht ▸ ⟨u t, mem_closedBall_zero_iff.2 htR, rfl⟩
  refine ⟨⟨(Icc 0 T).domRestrict W, hWc.domRestrict⟩, u, fun t ↦ hWB t t.property,
    ⟨hu2, hRi, hprim⟩, huR, ?_⟩
  filter_upwards [hWw, ae_restrict_mem measurableSet_Ioc] with t ht htI
  simp only [ContinuousMap.coe_mk, domRestrict_apply,
    projIcc_of_mem hT.le (Ioc_subset_Icc_self htI)]
  exact ht

end FluidEquations.IncompressibleTorus
