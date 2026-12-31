import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Difference

/-!
# Quasilinear symmetric hyperbolic systems: the solution map on `X_{T,R}`

The `ℝⁿ` counterpart of `FluidEquations/…/Incompressible/LocalExistence/TorusHs/SolutionMap.lean`.

For `g ∈ X_{T,R}` the coefficient field `v = Kato.lift (l2emb n m hs) hT g` is real, strongly
measurable and bounded by `R` in `Hˢ`, so the linearized problem (`lin_existence`, no forcing)
gives a solution `u` of `∂ₜu + Σₖ Aₖ(v)∂ₖu = 0`, `u(0) = u₀`, with
`‖u(t)‖²_{Hˢ} ≤ e^{(2CR+1)T} ‖u₀‖²` a.e. (`C = quasiEnergyConst a hs`). If this is `≤ R²`, then
`u ∈ L^∞(0,T; Hˢ)` with bound `R`, and its `L²`-valued continuous representative
`t ↦ u₀ − ∫₀ᵗ Σₖ Aₖ(v)∂ₖu` takes values in `B_R` for **every** `t ∈ [0,T]`
(`Kato.mem_of_ae_mem`). This is `Φ g ∈ X_{T,R}` (`exists_solutionMap_quasi`).
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} (a : AffineCoeff n m) {s : ℝ}

/-- **The solution map** `Φ : X_{T,R} → X_{T,R}` of the linearized problem, under the smallness
condition `e^{(2CR+1)T} ‖u₀‖² ≤ R²`. -/
theorem exists_solutionMap_quasi (hn : 0 < n) (hm : 0 < m) (hs : (n : ℝ) / 2 + 1 < s)
    {T R : ℝ} (hT : 0 < T) (u₀ : 𝐇ᵣ[n, m] s)
    (hu₀ : Real.exp ((2 * (quasiEnergyConst a hs * R) + 1) * T) * ‖u₀‖ ^ 2 ≤ R ^ 2)
    {g : C(Icc (0 : ℝ) T, 𝐇[n, m] 0)} (hg : g ∈ Kato.paths T (ballL2 hs R)) :
    ∃ (Φg : C(Icc (0 : ℝ) T, 𝐇[n, m] 0)) (u : ℝ → 𝐇ᵣ[n, m] s),
      Φg ∈ Kato.paths T (ballL2 hs R) ∧
      IsLinSolution a hs (Kato.lift (l2emb n m hs) hT.le g) 0 u₀ T u ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u t‖ ≤ R) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), l2emb n m hs (u t) = Φg (projIcc 0 T hT.le t) := by
  have h1 : (1 : ℝ) ≤ s := (one_lt_of_half_add_one_lt hs).le
  have h0 : (0 : ℝ) ≤ s - 1 := by linarith
  set v := Kato.lift (l2emb n m hs) hT.le g with hv_def
  -- `B_R ≠ ∅`, so `0 ≤ R`
  have hR : 0 ≤ R := (norm_nonneg _).trans (norm_le_of_mem_ballL2 hT.le hg 0)
  -- the linearized problem with coefficient field `v` and no forcing
  obtain ⟨u, hu, hbd⟩ := lin_existence a hn hm hs hT (stronglyMeasurable_lift hs hT.le hg)
    (norm_le_of_mem_ballL2 hT.le hg) (f := 0) MemLp.zero u₀
  have huR : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u t‖ ≤ R := by
    filter_upwards [hbd] with t ht
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, intervalIntegral.integral_zero, add_zero] at ht
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 (ht.trans hu₀)
  -- the `L²`-valued continuous representative `W(t) = u₀ − ∫₀ᵗ Σₖ Aₖ(v)∂ₖu`
  obtain ⟨hu2, hRi, hprim⟩ := hu
  set G : ℝ → 𝐇[n, m] 0 := fun τ ↦ inclusion _ (s' := 0) h0 (linRhs a hs v 0 u τ) with hG
  have hGi : IntervalIntegrable G volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      ((inclusion (EuclideanSpace ℂ (Fin m)) (E := Sp n) h0).integrable_comp hRi)
  have hgi : IntervalIntegrable (linRhs a hs v 0 u) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hRi
  set W : ℝ → 𝐇[n, m] 0 := fun t ↦ l2emb n m hs u₀ - ∫ τ in (0 : ℝ)..t, G τ with hW
  have hWc : ContinuousOn W (Icc 0 T) := by
    rw [← uIcc_of_le hT.le]
    exact continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval' hGi
        left_mem_uIcc)
  have hWw : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), l2emb n m hs (u t) = W t := by
    filter_upwards [hprim, ae_restrict_mem measurableSet_Ioc] with t ht htI
    have h := congrArg (inclusion _ (s' := 0) h0) ht
    have hgt : IntervalIntegrable (linRhs a hs v 0 u) volume 0 t := hgi.mono_set
      (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT.le]; exact Ioc_subset_Icc_self htI))
    rw [BesselPotentialSpace.inclusion_inclusion, map_sub, BesselPotentialSpace.inclusion_inclusion,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ hgt]
      at h
    exact h
  -- `W(t) ∈ B_R` for every `t ∈ [0,T]`: a.e. membership, continuity, `B_R` closed
  have hWB : ∀ t ∈ Icc 0 T, W t ∈ ballL2 hs R := by
    refine Kato.mem_of_ae_mem hT hWc (isClosed_ballL2 hs R) ?_
    filter_upwards [hWw, huR] with t ht htR
    exact ht ▸ ⟨u t, mem_closedBall_zero_iff.2 htR, rfl⟩
  refine ⟨⟨(Icc 0 T).domRestrict W, hWc.domRestrict⟩, u, fun t ↦ hWB t t.property,
    ⟨hu2, hRi, hprim⟩, huR,
    ?_⟩
  filter_upwards [hWw, ae_restrict_mem measurableSet_Ioc] with t ht htI
  simp only [ContinuousMap.coe_mk, domRestrict_apply,
    projIcc_of_mem hT.le (Ioc_subset_Icc_self htI)]
  exact ht

end HyperbolicEquations.Quasilinear
