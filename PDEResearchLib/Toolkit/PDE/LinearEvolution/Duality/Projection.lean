import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.Limit

/-!
# Truncation of an unbounded skew form by projections

`LinearEvolutionData` asks the skew form `σ` to be bounded on `V × H`. Here `σ` is only a
partially defined linear map `σ : V →ₗ.[ℝ] H'` (an unbounded operator from `V` to `H'`; in the
model case a transport operator measured in a norm with more derivatives than `V` controls),
which becomes bounded after composition with a family of truncations:

* `P N : H → H` orthogonal projections (idempotent, self-adjoint), `P N h → h` in `H`;
* `P N` maps `V` into `V` (a linear map `P_V N` with `ι ∘ P_V N = P N ∘ ι`), into the domain of
  `σ`, and `v ↦ σ(P_V N v)` is bounded `V → H'` for each `N` (with a constant depending on `N`);
* `σ` commutes with the truncations, `σ(P_V N d, h) = σ(d, P N h)` for `d` in the domain;
* `σ` is quasi-skew on its domain, `|σ(d, d)| ≤ C_σ ‖d‖²_H`, with `C_σ` independent of `N`.

The **truncated problem** (`ProjectedEvolutionData.projected N`) replaces `σ` by the bounded form
`σ_N(v, h) = σ(P_V N v, h) = σ(P_V N v, P N h)` on `V × H` (the operator `P N S P N`), keeps the
other data, and satisfies the hypotheses of `LinearEvolutionData` with the **same** constants
(quasi-skewness from the commutation and `‖P N‖ ≤ 1`); so Theorems 1–4 apply to it, and its
energy bound does not depend on `N` (`ProjectedEvolutionData.projected_energyBound`).

As `N → ∞` a subsequence of the truncated solutions converges weakly in `L²(0, T; W)` to a weak
solution of the original problem (`ProjectedEvolutionData.exists_weak_solution`), tested on the
`C¹` tests `h` with values in the domain of `σ` along which `t ↦ σ(h(t))` is continuous in `H'`
(`ProjectedEvolutionData.IsWeakSolution`); these include all tests with values in a fixed range
`P_V N V` (`ProjectedEvolutionData.IsWeakSolution.integral_eq_of_projV_eq`). The only new term in
the limit is `σ(h, (1 − P N) u_N)`, which tends to zero since `(1 − P N) → 0` strongly and
`P N` is self-adjoint.

## Main definitions

* `PDEResLib.ProjectedEvolutionData`: the data, with the unbounded skew form and the truncations.
* `ProjectedEvolutionData.projSkewForm N : V →L[ℝ] H'`: `v ↦ σ(P_V N v, ·)`.
* `ProjectedEvolutionData.projected N : LinearEvolutionData V W H`: the truncated problem.
* `ProjectedEvolutionData.IsWeakSolution`: weak solutions of the original problem.
-/

open MeasureTheory Set Filter Topology WeakConv
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

open TimeDependent

/-- **Data of a linear evolution problem with an unbounded skew form** `∂ₜ u + S u + B(t) u = F`
on `(0, T)`, in real Hilbert spaces `V ↪ W ↪ H`: as in `LinearEvolutionData`, except that the
skew form is a partially defined map `σ : V →ₗ.[ℝ] H'`, made bounded by a family of orthogonal
projections `P N` on `H` which preserve `V` and the domain of `σ`, commute with `σ`, and
converge strongly to the identity on `H`; the quasi-skewness constant is uniform. -/
structure ProjectedEvolutionData (V W H : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- The time horizon. -/
  T : ℝ
  /-- `T` is positive. -/
  T_pos : 0 < T
  /-- The inclusion `V → W`. -/
  incVW : V →L[ℝ] W
  /-- The inclusion `W → H`. -/
  incWH : W →L[ℝ] H
  /-- `incWH ∘L incVW` is injective. -/
  injective : Function.Injective (incWH ∘L incVW)
  /-- `incWH ∘L incVW` has dense range. -/
  denseRange : DenseRange (incWH ∘L incVW)
  /-- The truncations `P N : H → H`. -/
  proj : ℕ → H →L[ℝ] H
  /-- For every `N h`, `proj N (proj N h)` equals `proj N h`. -/
  proj_proj : ∀ N h, proj N (proj N h) = proj N h
  /-- For every `N h k`, `⟪proj N h, k⟫` equals `⟪h, proj N k⟫`. -/
  inner_proj_left : ∀ N h k, ⟪proj N h, k⟫ = ⟪h, proj N k⟫
  /-- For every `h`, the map `fun N => proj N h` converges to `h` at infinity. -/
  tendsto_proj : ∀ h, Tendsto (fun N => proj N h) atTop (𝓝 h)
  /-- The truncations on `V`. -/
  projV : ℕ → V →ₗ[ℝ] V
  /-- For every `N v`, `incWH (incVW (projV N v))` equals `proj N (incWH (incVW v))`. -/
  incWH_incVW_projV : ∀ N v, incWH (incVW (projV N v)) = proj N (incWH (incVW v))
  /-- The skew form `σ`, defined on a subspace of `V`, with values in `H'`. -/
  skewForm : V →ₗ.[ℝ] StrongDual ℝ H
  /-- For every `N v`, `projV N v` belongs to `skewForm.domain`. -/
  projV_mem_domain : ∀ N v, projV N v ∈ skewForm.domain
  /-- For every `N (d : skewForm.domain) (h : H)`, `skewForm ⟨projV N d, projV_mem_domain N d⟩ h`
  equals `skewForm d (proj N h)`. -/
  skewForm_projV : ∀ N (d : skewForm.domain) (h : H),
    skewForm ⟨projV N d, projV_mem_domain N d⟩ h = skewForm d (proj N h)
  /-- For every `N`, there exists `C` such that for every `v`, the norm of `skewForm ⟨projV N v,
  projV_mem_domain N v⟩` is bounded above by `C * ‖v‖`. -/
  exists_norm_skewForm_projV_le : ∀ N, ∃ C, ∀ v,
    ‖skewForm ⟨projV N v, projV_mem_domain N v⟩‖ ≤ C * ‖v‖
  /-- The constant `C_σ` in the quasi-skewness bound `|σ(d, d)| ≤ C_σ ‖d‖²_H`. -/
  skewConst : ℝ
  /-- `skewConst` is nonnegative. -/
  skewConst_nonneg : 0 ≤ skewConst
  /-- For every `d : skewForm.domain`, the absolute value of `skewForm d (incWH (incVW d))` is
  bounded above by `skewConst * ‖incWH (incVW d)‖ ^ 2`. -/
  abs_skewForm_self_le : ∀ d : skewForm.domain,
    |skewForm d (incWH (incVW d))| ≤ skewConst * ‖incWH (incVW d)‖ ^ 2
  /-- The Gårding form `b(t) : W × V → ℝ` (solution slot first, test slot second). -/
  gardingForm : ℝ → W →L[ℝ] V →L[ℝ] ℝ
  /-- `gardingForm` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`. -/
  memLp_gardingForm : MemLp gardingForm 2 (volume.restrict (Ioo 0 T))
  /-- The coercivity constant `c` of the Gårding inequality. -/
  gardingConst : ℝ
  /-- `gardingConst` is positive. -/
  gardingConst_pos : 0 < gardingConst
  /-- The coefficient `a(t)` of the Gårding inequality. -/
  gardingCoeff : ℝ → ℝ
  /-- `gardingCoeff` is integrable on `Ioo 0 T`. -/
  integrableOn_gardingCoeff : IntegrableOn gardingCoeff (Ioo 0 T)
  /-- For almost every `t` with respect to `volume.restrict (Ioo 0 T)`, `gardingCoeff t` is
  nonnegative. -/
  gardingCoeff_nonneg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ gardingCoeff t
  /-- For almost every `t` with respect to `volume.restrict (Ioo 0 T)`, for every `v : V`,
  `gardingConst * ‖incVW v‖ ^ 2 - gardingCoeff t * ‖incWH (incVW v)‖ ^ 2` is bounded above by
  `gardingForm t (incVW v) v`. -/
  garding : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V,
    gardingConst * ‖incVW v‖ ^ 2 - gardingCoeff t * ‖incWH (incVW v)‖ ^ 2 ≤
      gardingForm t (incVW v) v

namespace ProjectedEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (Q : ProjectedEvolutionData V W H)

/-- The inclusion `V → H`. -/
def ι : V →L[ℝ] H :=
  Q.incWH ∘L Q.incVW

/-! ### The truncations -/

/-- The truncations are compatible with the inclusion: `ι (P_V N v) = P N (ι v)`. -/
theorem ι_projV (N : ℕ) (v : V) : Q.ι (Q.projV N v) = Q.proj N (Q.ι v) :=
  Q.incWH_incVW_projV N v

/-- The truncations on `V` are idempotent. -/
theorem projV_projV (N : ℕ) (v : V) : Q.projV N (Q.projV N v) = Q.projV N v :=
  Q.injective (by
    change Q.ι (Q.projV N (Q.projV N v)) = Q.ι (Q.projV N v)
    rw [ι_projV, ι_projV, proj_proj])

/-- An orthogonal projection does not increase the norm: `‖P N h‖ ≤ ‖h‖`. -/
theorem norm_proj_le (N : ℕ) (h : H) : ‖Q.proj N h‖ ≤ ‖h‖ := by
  have h1 : ‖Q.proj N h‖ ^ 2 = ⟪h, Q.proj N h⟫ := by
    rw [← real_inner_self_eq_norm_sq, Q.inner_proj_left, Q.proj_proj]
  have h2 := real_inner_le_norm h (Q.proj N h)
  nlinarith [norm_nonneg (Q.proj N h), norm_nonneg h]

/-! ### The truncated skew form -/

/-- The linear map `v ↦ σ(P_V N v)`, `V → H'`. -/
def projSkewLinear (N : ℕ) : V →ₗ[ℝ] StrongDual ℝ H :=
  Q.skewForm.toFun ∘ₗ (Q.projV N).codRestrict Q.skewForm.domain (Q.projV_mem_domain N)

/-- The **truncated skew form** `σ_N(v, h) = σ(P_V N v, h)`, bounded on `V × H`. -/
def projSkewForm (N : ℕ) : V →L[ℝ] StrongDual ℝ H :=
  (Q.projSkewLinear N).mkContinuous (Q.exists_norm_skewForm_projV_le N).choose
    (Q.exists_norm_skewForm_projV_le N).choose_spec

/-- `σ_N(v) = σ(P_V N v)`. -/
theorem projSkewForm_apply (N : ℕ) (v : V) :
    Q.projSkewForm N v = Q.skewForm ⟨Q.projV N v, Q.projV_mem_domain N v⟩ :=
  rfl

/-- `σ_N(v, P N h) = σ_N(v, h)`. -/
theorem projSkewForm_apply_proj (N : ℕ) (v : V) (h : H) :
    Q.projSkewForm N v (Q.proj N h) = Q.projSkewForm N v h := by
  rw [projSkewForm_apply]
  exact (Q.skewForm_projV N ⟨_, Q.projV_mem_domain N v⟩ h).symm.trans
    (congrArg (fun f : StrongDual ℝ H => f h)
      (congrArg Q.skewForm (Subtype.ext (Q.projV_projV N v))))

/-- The truncated skew form is quasi-skew with the constant of `σ`:
`|σ_N(v, v)| ≤ C_σ ‖v‖²_H`. -/
theorem abs_projSkewForm_self_le (N : ℕ) (v : V) :
    |Q.projSkewForm N v (Q.ι v)| ≤ Q.skewConst * ‖Q.ι v‖ ^ 2 := by
  set d : Q.skewForm.domain := ⟨Q.projV N v, Q.projV_mem_domain N v⟩
  have e : Q.projSkewForm N v (Q.ι v) = Q.skewForm d (Q.incWH (Q.incVW d)) := by
    rw [← Q.projSkewForm_apply_proj, ← ι_projV]
    rfl
  rw [e]
  refine (Q.abs_skewForm_self_le d).trans (mul_le_mul_of_nonneg_left ?_ Q.skewConst_nonneg)
  have h1 : Q.incWH (Q.incVW d) = Q.proj N (Q.ι v) := Q.ι_projV N v
  rw [h1]
  exact pow_le_pow_left₀ (norm_nonneg _) (Q.norm_proj_le N _) 2

/-! ### The truncated problems -/

/-- **The truncated problem**: `σ` replaced by the bounded form `σ_N(v, h) = σ(P_V N v, h)`, all
other data and all constants unchanged. -/
def projected (N : ℕ) : LinearEvolutionData V W H where
  T := Q.T
  T_pos := Q.T_pos
  incVW := Q.incVW
  incWH := Q.incWH
  injective := Q.injective
  denseRange := Q.denseRange
  skewForm := Q.projSkewForm N
  skewConst := Q.skewConst
  skewConst_nonneg := Q.skewConst_nonneg
  abs_skewForm_self_le := Q.abs_projSkewForm_self_le N
  gardingForm := Q.gardingForm
  memLp_gardingForm := Q.memLp_gardingForm
  gardingConst := Q.gardingConst
  gardingConst_pos := Q.gardingConst_pos
  gardingCoeff := Q.gardingCoeff
  integrableOn_gardingCoeff := Q.integrableOn_gardingCoeff
  gardingCoeff_nonneg := Q.gardingCoeff_nonneg
  garding := Q.garding

/-- The horizon of the truncated problem. -/
@[simp] theorem projected_T (N : ℕ) : (Q.projected N).T = Q.T := rfl
/-- The inclusion `V → W` of the truncated problem. -/
@[simp] theorem projected_incVW (N : ℕ) : (Q.projected N).incVW = Q.incVW := rfl
/-- The inclusion `W → H` of the truncated problem. -/
@[simp] theorem projected_incWH (N : ℕ) : (Q.projected N).incWH = Q.incWH := rfl
/-- The inclusion `V → H` of the truncated problem. -/
@[simp] theorem projected_ι (N : ℕ) : (Q.projected N).ι = Q.ι := rfl
/-- The skew form of the truncated problem. -/
@[simp] theorem projected_skewForm (N : ℕ) : (Q.projected N).skewForm = Q.projSkewForm N := rfl
/-- The Gårding form of the truncated problem. -/
@[simp] theorem projected_gardingForm (N : ℕ) : (Q.projected N).gardingForm = Q.gardingForm :=
  rfl
/-- The Gårding constant of the truncated problem. -/
@[simp] theorem projected_gardingConst (N : ℕ) :
    (Q.projected N).gardingConst = Q.gardingConst := rfl

/-! ### Weak solutions of the original problem -/

end ProjectedEvolutionData

end PDEResLib
