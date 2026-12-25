import PDE.Methods.Galerkin.Parabolic.LimitPassage

/-!
# Convergence of the Galerkin projections and Parseval in `L²(U)`

For a Galerkin basis `G` (`L²`-orthonormal, `H¹`-orthogonal, dense in `L²(U)` and `H¹₀(U)`,
`L²`-projections non-expansive in `H¹`):

* `galerkinProjCLM G m` — the `L²`-orthogonal projection `Pₘ` onto `span{w₀,…,w_{m−1}}` as a
  continuous linear map on `H¹₀(U)` (`galerkinProjCLM_apply : galerkinProjCLM G m v = galerkinProj G m v`);
* `galerkinProj_eq_self_of_mem_span` — `Pₘ s = s` for `m` large when `s ∈ span (range w)`;
* `tendsto_galerkinProj` — **`Pₘ v → v` in `H¹₀(U)`** for every `v` (density of the span and
  the `H¹`-bound `‖Pₘ v‖ ≤ ‖v‖`);
* `GalerkinBasis.hilbertBasisL2` — the `L²` shadows `ι wₖ` form a Hilbert basis of `L²(U)`;
  **Parseval** `GalerkinBasis.hasSum_inner_sq : ∑ₖ (x, ι wₖ)² = ‖x‖²` and its partial-sum form
  `GalerkinBasis.tendsto_sum_inner_sq`.

These are the two convergence facts behind the energy identity for Gelfand-triple weak
solutions (`GelfandTripleEnergyIdentity`): `Pₘ u(t) → u(t)` in `H¹₀` and
`‖ι Pₘ u(t)‖² → ‖ι u(t)‖²`.
-/

open MeasureTheory Filter Topology

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The `L²`-orthogonal projection onto `span{w₀,…,w_{m−1}}` as a continuous linear map on
`H¹₀(U)`: `Pₘ v = ∑ₖ (ι wₖ, ι v)_{L²} • wₖ`. -/
noncomputable def galerkinProjCLM (G : GalerkinBasis d U hU) (m : ℕ) :
    H1U0 d U hU →L[ℝ] H1U0 d U hU :=
  ∑ k : Fin m,
    ((innerSL ℝ (WkpU.toLp (G.w (k : ℕ)).val)).comp H1U0.toL2CLM).smulRight (G.w (k : ℕ))

lemma galerkinProjCLM_apply (G : GalerkinBasis d U hU) (m : ℕ) (v : H1U0 d U hU) :
    galerkinProjCLM G m v = galerkinProj G m v := by
  unfold galerkinProjCLM galerkinProj
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    H1U0.toL2CLM_apply]
  show inner ℝ (WkpU.toLp (G.w (k : ℕ)).val) (WkpU.toLp v.val) • G.w (k : ℕ) = _
  rw [real_inner_comm]

/-- `Pₘ` fixes every element of `span (range w)` once `m` is large enough. -/
lemma galerkinProj_eq_self_of_mem_span (G : GalerkinBasis d U hU) {s : H1U0 d U hU}
    (hs : s ∈ Submodule.span ℝ (Set.range G.w)) :
    ∃ N : ℕ, ∀ m, N ≤ m → galerkinProj G m s = s := by
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact ⟨k + 1, fun m hm => galerkinProj_basis G (⟨k, by omega⟩ : Fin m)⟩
  | zero => exact ⟨0, fun m _ => by rw [← galerkinProjCLM_apply, map_zero]⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨N₁, h₁⟩ := ihy
    obtain ⟨N₂, h₂⟩ := ihz
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    rw [← galerkinProjCLM_apply, map_add, galerkinProjCLM_apply, galerkinProjCLM_apply,
      h₁ m (le_of_max_le_left hm), h₂ m (le_of_max_le_right hm)]
  | smul a y _ ihy =>
    obtain ⟨N, h⟩ := ihy
    refine ⟨N, fun m hm => ?_⟩
    rw [← galerkinProjCLM_apply, map_smul, galerkinProjCLM_apply, h m hm]

/-- **Convergence of the Galerkin projections in `H¹₀(U)`**: `Pₘ v → v` for every `v`. -/
theorem tendsto_galerkinProj (G : GalerkinBasis d U hU) (v : H1U0 d U hU) :
    Tendsto (fun m => galerkinProj G m v) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : Dense ((Submodule.span ℝ (Set.range G.w) : Submodule ℝ (H1U0 d U hU)) :
      Set (H1U0 d U hU)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 G.dense_H1
  obtain ⟨s, hs, hvs⟩ := hdense.exists_dist_lt v (half_pos hε)
  obtain ⟨N, hN⟩ := galerkinProj_eq_self_of_mem_span G hs
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have hdecomp : galerkinProj G m v - v = galerkinProj G m (v - s) + (s - v) := by
    have h := (galerkinProjCLM G m).map_sub v s
    rw [galerkinProjCLM_apply, galerkinProjCLM_apply, galerkinProjCLM_apply, hN m hm] at h
    rw [h, sub_add_sub_cancel]
  rw [hdecomp]
  have h0 : ‖galerkinProj G m (v - s) + (s - v)‖ ≤ ‖galerkinProj G m (v - s)‖ + ‖s - v‖ :=
    norm_add_le _ _
  have h1 : ‖galerkinProj G m (v - s)‖ ≤ ‖v - s‖ := galerkinProj_H1_le G m _
  have h2 : ‖v - s‖ < ε / 2 := by rwa [dist_eq_norm] at hvs
  have h3 : ‖s - v‖ = ‖v - s‖ := norm_sub_rev s v
  linarith

/-- The `L²` shadows `ι wₖ` of a Galerkin basis form a Hilbert basis of `L²(U)`. -/
noncomputable def GalerkinBasis.hilbertBasisL2 (G : GalerkinBasis d U hU) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (μU d U)) :=
  HilbertBasis.mk G.orthonormal_L2 (le_of_eq G.dense_L2.symm)

@[simp] lemma GalerkinBasis.hilbertBasisL2_apply (G : GalerkinBasis d U hU) (k : ℕ) :
    G.hilbertBasisL2 k = WkpU.toLp (G.w k).val := by
  unfold GalerkinBasis.hilbertBasisL2
  rw [HilbertBasis.coe_mk]

/-- **Parseval** for the `L²` shadows of a Galerkin basis: `∑ₖ (x, ι wₖ)² = ‖x‖²`. -/
theorem GalerkinBasis.hasSum_inner_sq (G : GalerkinBasis d U hU) (x : Lp ℝ 2 (μU d U)) :
    HasSum (fun k => (inner ℝ x (WkpU.toLp (G.w k).val) : ℝ) ^ 2) (‖x‖ ^ 2) := by
  have h := G.hilbertBasisL2.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  simp only [GalerkinBasis.hilbertBasisL2_apply] at h
  have hfun : (fun k => (inner ℝ x (WkpU.toLp (G.w k).val) : ℝ) ^ 2)
      = fun k => (inner ℝ x (WkpU.toLp (G.w k).val) : ℝ) *
          inner ℝ (WkpU.toLp (G.w k).val) x := by
    funext k
    rw [sq, real_inner_comm x]
  rw [hfun]
  exact h

/-- Parseval in partial-sum form: `∑_{k<m} (x, ι wₖ)² → ‖x‖²`. -/
theorem GalerkinBasis.tendsto_sum_inner_sq (G : GalerkinBasis d U hU) (x : Lp ℝ 2 (μU d U)) :
    Tendsto (fun m => ∑ k : Fin m, (inner ℝ x (WkpU.toLp (G.w (k : ℕ)).val) : ℝ) ^ 2) atTop
      (𝓝 (‖x‖ ^ 2)) := by
  have h := (G.hasSum_inner_sq x).tendsto_sum_nat
  refine h.congr fun m => ?_
  exact (Fin.sum_univ_eq_sum_range (fun k => (inner ℝ x (WkpU.toLp (G.w k).val) : ℝ) ^ 2) m).symm
