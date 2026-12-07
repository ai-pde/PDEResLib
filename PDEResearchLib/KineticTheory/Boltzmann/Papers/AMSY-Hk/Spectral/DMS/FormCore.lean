import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.FormOperator

/-!
# The domain of `T†T` is a core for `T`

For a closed, densely defined operator `T : E →ₗ.[𝕜] F` between Hilbert spaces, every point
`(y, T y)` of the graph of `T` is a limit of points `(x, T x)` with `x ∈ D(T†T)` (Kato,
*Perturbation theory for linear operators*, Theorem V.3.24). The proof is the orthogonality
argument of von Neumann's theorem: a vector of `E × F` orthogonal to these points projects onto
the graph at a point `(u, T u)` with `⟪u, x + T†T x⟫ = 0` for all `x`, and `1 + T†T` is onto.

The consequence used for the spectral part of AMSY is a weak-convergence statement: if `xₖ → y`
in `E` and `‖T xₖ‖` stays bounded, then `⟪T xₖ, T z⟫ → ⟪T y, T z⟫` for every `z ∈ D(T)`. It is
the step that lets cutoff approximations `χₖ f` of a form-domain element reach the dissipation
identity of the mode operators.

## Main results

* `LinearPMap.exists_seq_adjointCompSelf_tendsto`: `D(T†T)` is a core for `T`;
* `LinearPMap.tendsto_inner_apply_of_tendsto`: bounded graph sequences converge weakly in the
  range.
-/

open RCLike WithLp Submodule Filter
open scoped InnerProductSpace Topology

noncomputable section

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →ₗ.[𝕜] F}

/-- Local notation for `inner 𝕜 x y`. -/
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- **`D(T†T)` is a core for `T`.** For closed densely defined `T`, every `(y, T y)` is a limit
of `(x, T x)` with `x ∈ D(T†T)`. -/
theorem exists_seq_adjointCompSelf_tendsto (hT : Dense (T.domain : Set E)) (hc : T.IsClosed)
    (y : T.domain) :
    ∃ x : ℕ → T.adjointCompSelf.domain,
      Tendsto (fun k => (x k : E)) atTop (𝓝 (y : E)) ∧
        Tendsto (fun k => T ⟨x k, T.adjointCompSelf_domain_le (x k).2⟩) atTop (𝓝 (T y)) := by
  let G : Submodule 𝕜 (WithLp 2 (E × F)) :=
    T.graph.comap (WithLp.linearEquiv 2 𝕜 (E × F)).toLinearMap
  have hG : _root_.IsClosed (G : Set (WithLp 2 (E × F))) :=
    hc.preimage (WithLp.prod_continuous_ofLp 2 E F)
  haveI : CompleteSpace G := hG.completeSpace_coe
  let ι : T.adjointCompSelf.domain →ₗ[𝕜] WithLp 2 (E × F) :=
    (WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap ∘ₗ
      (T.adjointCompSelf.domain.subtype.prod
        (T.toFun ∘ₗ Submodule.inclusion T.adjointCompSelf_domain_le))
  let N := LinearMap.range ι
  have hNG : N ≤ G := by
    rintro _ ⟨x, rfl⟩
    change ((x : E), T ⟨x, T.adjointCompSelf_domain_le x.2⟩) ∈ T.graph
    exact T.mem_graph ⟨x, T.adjointCompSelf_domain_le x.2⟩
  have hmem : toLp 2 ((y : E), T y) ∈ N.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨u, hu1, hu2⟩ := (T.mem_graph_iff).1 (G.starProjection_apply_mem w)
    change (u : E) = (ofLp (G.starProjection w)).1 at hu1
    change T u = (ofLp (G.starProjection w)).2 at hu2
    have hwp : w - G.starProjection w ∈ Gᗮ := G.sub_starProjection_mem_orthogonal w
    have hperp (z : WithLp 2 (E × F)) (hz : z ∈ N) : ⟪z, G.starProjection w⟫ = 0 := by
      have h1 : ⟪z, w⟫ = 0 := (Submodule.mem_orthogonal' N w).1 hw z hz |> fun h => by
        rw [← inner_conj_symm, h]; simp
      have h2 : ⟪z, w - G.starProjection w⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (hNG hz) hwp
      rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h2
      exact h2
    obtain ⟨x, hx⟩ := exists_add_adjointCompSelf_eq hT hc u
    have hux : ⟪(x : E) + T.adjointCompSelf x, (u : E)⟫ = 0 := by
      have h0 := hperp (ι x) ⟨x, rfl⟩
      rw [WithLp.prod_inner_apply] at h0
      change ⟪(x : E), (ofLp (G.starProjection w)).1⟫ +
        ⟪T ⟨x, T.adjointCompSelf_domain_le x.2⟩, (ofLp (G.starProjection w)).2⟫ = 0 at h0
      rw [← hu1, ← hu2] at h0
      rw [inner_add_left, inner_adjointCompSelf hT x u]
      exact h0
    rw [hx, inner_self_eq_zero] at hux
    have hu0 : u = 0 := Subtype.ext hux
    have hp : G.starProjection w = 0 := by
      refine (WithLp.ofLp_injective 2).eq_iff.1 ?_
      rw [Prod.ext_iff, ← hu1, ← hu2, hu0, map_zero]
      exact ⟨rfl, rfl⟩
    rw [hp, sub_zero] at hwp
    have hyG : toLp 2 ((y : E), T y) ∈ G := by
      change ((y : E), T y) ∈ T.graph
      exact T.mem_graph y
    exact Submodule.inner_right_of_mem_orthogonal hyG hwp |> fun h => by
      rw [← inner_conj_symm, h]; simp
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hmem
  obtain ⟨z, hz, hlim⟩ := hmem
  choose x hx using fun k => (hz k : z k ∈ N)
  refine ⟨x, ?_, ?_⟩
  · have := ((WithLp.prod_continuous_ofLp 2 E F).fst.tendsto _).comp hlim
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, ← hx k]
    rfl
  · have := ((WithLp.prod_continuous_ofLp 2 E F).snd.tendsto _).comp hlim
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, ← hx k]
    rfl

/-- **Weak convergence in the range.** If `xₖ → y` in `E` and `‖T xₖ‖ ≤ M`, then
`⟪T xₖ, T z⟫ → ⟪T y, T z⟫` for every `z ∈ D(T)`. The pairing with `T x`, `x ∈ D(T†T)`, is
`⟪xₖ, T†T x⟫`, and these `T x` approximate `T z` (`exists_seq_adjointCompSelf_tendsto`). -/
theorem tendsto_inner_apply_of_tendsto (hT : Dense (T.domain : Set E)) (hc : T.IsClosed)
    {x : ℕ → T.domain} {y : T.domain} (hx : Tendsto (fun k => (x k : E)) atTop (𝓝 (y : E)))
    {M : ℝ} (hM : ∀ k, ‖T (x k)‖ ≤ M) (z : T.domain) :
    Tendsto (fun k => ⟪T (x k), T z⟫) atTop (𝓝 ⟪T y, T z⟫) := by
  obtain ⟨g, -, hg⟩ := exists_seq_adjointCompSelf_tendsto hT hc z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set c := M + ‖T y‖ + 1 with hc_def
  have hc0 : 0 < c := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.1 hg) (ε / (2 * c)) (by positivity)
  have hj' : ‖T z - T ⟨g j, T.adjointCompSelf_domain_le (g j).2⟩‖ < ε / (2 * c) := by
    rw [← dist_eq_norm, dist_comm]
    exact hj j le_rfl
  set w : T.domain := ⟨g j, T.adjointCompSelf_domain_le (g j).2⟩
  -- the pairing with `T w` is the pairing with `T†T w`
  have hpair (v : T.domain) : ⟪T v, T w⟫ = ⟪(v : E), T.adjointCompSelf (g j)⟫ := by
    rw [← inner_conj_symm, ← inner_adjointCompSelf hT (g j) v, inner_conj_symm]
  have hconv : Tendsto (fun k => ⟪T (x k), T w⟫) atTop (𝓝 ⟪T y, T w⟫) := by
    simp only [hpair]
    exact hx.inner tendsto_const_nhds
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hconv) (ε / 2) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have hsplit : ⟪T (x k), T z⟫ - ⟪T y, T z⟫ =
      ⟪T (x k) - T y, T z - T w⟫ + (⟪T (x k), T w⟫ - ⟪T y, T w⟫) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have h1 : ‖⟪T (x k) - T y, T z - T w⟫‖ ≤ c * (ε / (2 * c)) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ hj'.le (norm_nonneg _) hc0.le)
    calc ‖T (x k) - T y‖ ≤ ‖T (x k)‖ + ‖T y‖ := norm_sub_le _ _
      _ ≤ c := by linarith [hM k]
  have h2 : ‖⟪T (x k), T w⟫ - ⟪T y, T w⟫‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hN k hk
  have h3 : c * (ε / (2 * c)) = ε / 2 := by field_simp
  rw [dist_eq_norm, hsplit]
  calc ‖⟪T (x k) - T y, T z - T w⟫ + (⟪T (x k), T w⟫ - ⟪T y, T w⟫)‖
      ≤ ‖⟪T (x k) - T y, T z - T w⟫‖ + ‖⟪T (x k), T w⟫ - ⟪T y, T w⟫‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

end LinearPMap
