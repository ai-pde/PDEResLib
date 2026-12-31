import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.Limit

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
  /-- The time horizon is positive. -/
  T_pos : 0 < T
  /-- The inclusion `V → W`. -/
  incVW : V →L[ℝ] W
  /-- The inclusion `W → H`. -/
  incWH : W →L[ℝ] H
  /-- The inclusion `V → H` is injective. -/
  injective : Function.Injective (incWH ∘L incVW)
  /-- The inclusion `V → H` has dense range. -/
  denseRange : DenseRange (incWH ∘L incVW)
  /-- The truncations `P N : H → H`. -/
  proj : ℕ → H →L[ℝ] H
  /-- The truncations are idempotent. -/
  proj_proj : ∀ N h, proj N (proj N h) = proj N h
  /-- The truncations are symmetric. -/
  inner_proj_left : ∀ N h k, ⟪proj N h, k⟫ = ⟪h, proj N k⟫
  /-- The truncations converge strongly to the identity. -/
  tendsto_proj : ∀ h, Tendsto (fun N ↦ proj N h) atTop (𝓝 h)
  /-- The truncations on `V`. -/
  projV : ℕ → V →ₗ[ℝ] V
  /-- The truncations on `V` and on `H` agree under the inclusion. -/
  incWH_incVW_projV : ∀ N v, incWH (incVW (projV N v)) = proj N (incWH (incVW v))
  /-- The skew form `σ`, defined on a subspace of `V`, with values in `H'`. -/
  skewForm : V →ₗ.[ℝ] StrongDual ℝ H
  /-- The truncations map `V` into the domain of the skew form. -/
  projV_mem_domain : ∀ N v, projV N v ∈ skewForm.domain
  /-- The truncations commute with the skew form. -/
  skewForm_projV : ∀ N (d : skewForm.domain) (h : H),
    skewForm ⟨projV N d, projV_mem_domain N d⟩ h = skewForm d (proj N h)
  /-- The skew form is bounded on the range of each truncation. -/
  exists_norm_skewForm_projV_le : ∀ N, ∃ C, ∀ v,
    ‖skewForm ⟨projV N v, projV_mem_domain N v⟩‖ ≤ C * ‖v‖
  /-- The constant `C_σ` in the quasi-skewness bound `|σ(d, d)| ≤ C_σ ‖d‖²_H`. -/
  skewConst : ℝ
  /-- The quasi-skewness constant is nonnegative. -/
  skewConst_nonneg : 0 ≤ skewConst
  /-- The skew form is quasi-skew. -/
  abs_skewForm_self_le : ∀ d : skewForm.domain,
    |skewForm d (incWH (incVW d))| ≤ skewConst * ‖incWH (incVW d)‖ ^ 2
  /-- The Gårding form `b(t) : W × V → ℝ` (solution slot first, test slot second). -/
  gardingForm : ℝ → W →L[ℝ] V →L[ℝ] ℝ
  /-- The Gårding form is square integrable in time. -/
  memLp_gardingForm : MemLp gardingForm 2 (volume.restrict (Ioo 0 T))
  /-- The coercivity constant `c` of the Gårding inequality. -/
  gardingConst : ℝ
  /-- The coercivity constant is positive. -/
  gardingConst_pos : 0 < gardingConst
  /-- The coefficient `a(t)` of the Gårding inequality. -/
  gardingCoeff : ℝ → ℝ
  /-- The coefficient `a` is integrable in time. -/
  integrableOn_gardingCoeff : IntegrableOn gardingCoeff (Ioo 0 T)
  /-- The coefficient `a` is nonnegative. -/
  gardingCoeff_nonneg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ gardingCoeff t
  /-- The Gårding inequality `b(t; v, v) ≥ c ‖v‖²_W − a(t) ‖v‖²_H`. -/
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

/-- `ι = incWH ∘ incVW`. -/
theorem ι_apply (v : V) : Q.ι v = Q.incWH (Q.incVW v) :=
  rfl

/-- The time measure `dt` on `(0, T)`. -/
abbrev μ : Measure ℝ :=
  volume.restrict (Ioo 0 Q.T)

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

/-- For `ℓ ∈ H'` with Riesz representative `y`, `‖ℓ ∘ (1 − P N)‖ ≤ ‖y − P N y‖`. -/
theorem norm_comp_id_sub_proj_le (N : ℕ) (ℓ : StrongDual ℝ H) :
    ‖ℓ.comp (ContinuousLinearMap.id ℝ H - Q.proj N)‖ ≤
      ‖(InnerProductSpace.toDual ℝ H).symm ℓ -
        Q.proj N ((InnerProductSpace.toDual ℝ H).symm ℓ)‖ := by
  set y := (InnerProductSpace.toDual ℝ H).symm ℓ
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have e : ℓ.comp (ContinuousLinearMap.id ℝ H - Q.proj N) x = ⟪y - Q.proj N y, x⟫ := by
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, inner_sub_left, Q.inner_proj_left]
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  rw [e, Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

/-- `‖ℓ ∘ (1 − P N)‖ ≤ 2 ‖ℓ‖`. -/
theorem norm_comp_id_sub_proj_le_two_mul (N : ℕ) (ℓ : StrongDual ℝ H) :
    ‖ℓ.comp (ContinuousLinearMap.id ℝ H - Q.proj N)‖ ≤ 2 * ‖ℓ‖ := by
  refine (Q.norm_comp_id_sub_proj_le N ℓ).trans ?_
  set y := (InnerProductSpace.toDual ℝ H).symm ℓ
  have hy : ‖y‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ _
  linarith [norm_sub_le y (Q.proj N y), Q.norm_proj_le N y]

/-- `ℓ ∘ (1 − P N) → 0` in `H'` for every `ℓ ∈ H'`. -/
theorem tendsto_norm_comp_id_sub_proj (ℓ : StrongDual ℝ H) :
    Tendsto (fun N ↦ ‖ℓ.comp (ContinuousLinearMap.id ℝ H - Q.proj N)‖) atTop (𝓝 0) := by
  set y := (InnerProductSpace.toDual ℝ H).symm ℓ
  have h : Tendsto (fun N ↦ ‖y - Q.proj N y‖) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := y)).sub (Q.tendsto_proj y)).norm
    simpa using this
  exact squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ Q.norm_comp_id_sub_proj_le N ℓ) h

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

/-- On the domain of `σ`, `σ_N(d, h) = σ(d, P N h)`. -/
theorem projSkewForm_apply_of_mem (N : ℕ) {v : V} (hv : v ∈ Q.skewForm.domain) (h : H) :
    Q.projSkewForm N v h = Q.skewForm ⟨v, hv⟩ (Q.proj N h) :=
  Q.skewForm_projV N ⟨v, hv⟩ h

/-- On the range of `P_V N`, `σ_N = σ`. -/
theorem projSkewForm_apply_of_projV_eq (N : ℕ) {v : V} (hv : Q.projV N v = v) :
    Q.projSkewForm N v = Q.skewForm ⟨v, hv ▸ Q.projV_mem_domain N v⟩ := by
  rw [projSkewForm_apply]
  exact congrArg Q.skewForm (Subtype.ext hv)

/-- `σ_N(v, P N h) = σ_N(v, h)`. -/
theorem projSkewForm_apply_proj (N : ℕ) (v : V) (h : H) :
    Q.projSkewForm N v (Q.proj N h) = Q.projSkewForm N v h := by
  rw [projSkewForm_apply]
  exact (Q.skewForm_projV N ⟨_, Q.projV_mem_domain N v⟩ h).symm.trans
    (congrArg (fun f : StrongDual ℝ H ↦ f h)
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

/-- The energy bound `E = (‖u₀‖²_H + c⁻¹ ∫₀ᵀ ‖F‖²_{W'}) e^{2B₀}`, `B₀ = ∫₀ᵀ a + C_σ T`. -/
def energyBound (u₀ : H) (F : ℝ → StrongDual ℝ W) : ℝ :=
  (‖u₀‖ ^ 2 + (∫ s in Ioo 0 Q.T, ‖F s‖ ^ 2) / Q.gardingConst) *
    Real.exp (2 * ((∫ t in Ioo 0 Q.T, Q.gardingCoeff t) + Q.skewConst * Q.T))

/-- **The energy bound is uniform in the truncation**: the truncated problems all have the energy
bound of the original problem. -/
theorem projected_energyBound (N : ℕ) (u₀ : H) (F : ℝ → StrongDual ℝ W) :
    (Q.projected N).energyBound u₀ F = Q.energyBound u₀ F := by
  simp only [LinearEvolutionData.energyBound, LinearEvolutionData.backwardRate, energyBound,
    mul_zero, add_zero]
  rfl

/-- **The truncated problems** have weak solutions in `L²(0, T; W)` with the energy bounds of the
original problem, uniformly in `N` (Theorem 4 applied to `projected N`). -/
theorem exists_projected_solution (N : ℕ) (u₀ : H) {F : ℝ → StrongDual ℝ W}
    (hF : MemLp F 2 Q.μ) :
    ∃ u : Lp W 2 Q.μ, (Q.projected N).IsWeakSolution u₀ F u ∧
      (∀ᵐ t ∂Q.μ, ‖Q.incWH (u t)‖ ^ 2 ≤ Q.energyBound u₀ F) ∧
      Q.gardingConst * (∫ t in Ioo 0 Q.T, ‖u t‖ ^ 2) ≤ Q.energyBound u₀ F := by
  have h := (Q.projected N).exists_weak_solution u₀ hF
  rw [projected_energyBound] at h
  exact h

/-! ### Weak solutions of the original problem -/

/-- **Weak solution** of `∂ₜ u + S u + B(t) u = F`, `u(0) = u₀`, with the unbounded skew form:
for every backward test `h` with values in the domain of `σ` such that `t ↦ σ(h(t)) ∈ H'` is
continuous,
`∫₀ᵀ (−⟪u, ∂ₜ h⟫_H − σ(h, u) + b(t; u, h)) = ⟪u₀, h(0)⟫_H + ∫₀ᵀ ⟨F, h⟩`. -/
def IsWeakSolution (u₀ : H) (F : ℝ → StrongDual ℝ W) (u : ℝ → W) : Prop :=
  ∀ h ∈ backwardTests V Q.T, ∀ hd : ∀ t, h t ∈ Q.skewForm.domain,
    Continuous (fun t ↦ Q.skewForm ⟨h t, hd t⟩) →
      ∫ t in Ioo 0 Q.T, (-⟪Q.incWH (u t), Q.ι (deriv h t)⟫ -
        Q.skewForm ⟨h t, hd t⟩ (Q.incWH (u t)) + Q.gardingForm t (u t) (h t)) =
      ⟪u₀, Q.ι (h 0)⟫ + ∫ t in Ioo 0 Q.T, F t (Q.incVW (h t))

/-- **Tests in a range**: a weak solution satisfies the weak form of the truncated problem
`projected N` for every backward test with values in the range of `P_V N`. -/
theorem IsWeakSolution.integral_eq_of_projV_eq {u₀ : H} {F : ℝ → StrongDual ℝ W} {u : ℝ → W}
    (hu : Q.IsWeakSolution u₀ F u) {h : ℝ → V} (hh : h ∈ backwardTests V Q.T) {N : ℕ}
    (hN : ∀ t, Q.projV N (h t) = h t) :
    ∫ t in Ioo 0 Q.T, (-⟪Q.incWH (u t), Q.ι (deriv h t)⟫ -
        Q.projSkewForm N (h t) (Q.incWH (u t)) + Q.gardingForm t (u t) (h t)) =
      ⟪u₀, Q.ι (h 0)⟫ + ∫ t in Ioo 0 Q.T, F t (Q.incVW (h t)) := by
  have hd : ∀ t, h t ∈ Q.skewForm.domain := fun t ↦ hN t ▸ Q.projV_mem_domain N (h t)
  have he : ∀ t, Q.skewForm ⟨h t, hd t⟩ = Q.projSkewForm N (h t) := fun t ↦
    (Q.projSkewForm_apply_of_projV_eq N (hN t)).symm
  have hc : Continuous (fun t ↦ Q.skewForm ⟨h t, hd t⟩) := by
    simp only [he]
    exact (Q.projSkewForm N).continuous.comp (differentiable_of_mem_backwardTests hh).continuous
  rw [← hu h hh hd hc]
  simp only [he]

/-- The adjoint image `A(t) = −⟪·, ∂ₜ h(t)⟫_H − g(t) + b(t; ·, h(t))` of a backward test `h`,
for a continuous `g : ℝ → H'` (in the weak form, `g(t) = σ(h(t))`), is in `L²(0, T; W')`. -/
theorem memLp_adjointDual_of_continuous {h : ℝ → V} (hh : h ∈ backwardTests V Q.T)
    {g : ℝ → StrongDual ℝ H} (hg : Continuous g) :
    MemLp (fun t ↦ -((innerSL ℝ (Q.ι (deriv h t))).comp Q.incWH) - (g t).comp Q.incWH +
      (Q.gardingForm t).flip (h t)) 2 Q.μ := by
  have hc : Continuous h := (differentiable_of_mem_backwardTests hh).continuous
  have hdc := continuous_deriv_of_mem_backwardTests hh
  have h1 : MemLp (fun t ↦ (innerSL ℝ (Q.ι (deriv h t))).comp Q.incWH) 2 Q.μ :=
    memLp_of_continuousOn_Icc (((innerSL ℝ).continuous.comp (Q.ι.continuous.comp hdc)).clm_comp
      continuous_const).continuousOn
  have h2 : MemLp (fun t ↦ (g t).comp Q.incWH) 2 Q.μ :=
    memLp_of_continuousOn_Icc (hg.clm_comp continuous_const).continuousOn
  exact MemLp.add (ε := StrongDual ℝ W) (MemLp.sub (E := StrongDual ℝ W)
    (MemLp.neg (E := StrongDual ℝ W) h1) h2) ((Q.projected 0).memLp_gardingForm_flip hc)

/-- The truncation error `σ(h, (1 − P N) ·)` tends to zero in `L²(0, T; W')`. -/
private theorem tendsto_integral_norm_sq_error {g : ℝ → StrongDual ℝ H} (hg : Continuous g) :
    Tendsto (fun N : ℕ ↦ ∫ t in Ioo 0 Q.T,
      ‖((g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)).comp Q.incWH‖ ^ 2) atTop
      (𝓝 0) := by
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 Q.T))
  set K := ‖Q.incWH‖
  have hK : 0 ≤ K := norm_nonneg _
  have hle : ∀ N t, ‖((g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)).comp Q.incWH‖ ≤
      ‖(g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)‖ * K := fun N t ↦
    ContinuousLinearMap.opNorm_comp_le _ _
  set e : ℕ → ℝ → ℝ := fun N t ↦
    ‖((g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)).comp Q.incWH‖ ^ 2 with he
  have hmeas : ∀ N, AEStronglyMeasurable (e N) Q.μ := fun N ↦
    (((hg.clm_comp continuous_const).clm_comp continuous_const).norm.pow 2).aestronglyMeasurable
  have hbound : ∀ N, ∀ᵐ t ∂Q.μ, ‖e N t‖ ≤ (2 * S * K) ^ 2 := fun N ↦
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      have h1 := hle N t
      have h2 := Q.norm_comp_id_sub_proj_le_two_mul N (g t)
      have h3 := hS t (Ioo_subset_Icc_self ht)
      have h4 := norm_nonneg (((g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)).comp Q.incWH)
      have h5 : ‖((g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)).comp Q.incWH‖ ≤
          2 * S * K := h1.trans (by nlinarith [norm_nonneg (g t)])
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h4 h5 2
  have hpt : ∀ᵐ t ∂Q.μ, Tendsto (fun N ↦ e N t) atTop (𝓝 0) := Eventually.of_forall fun t ↦ by
    have h1 : Tendsto (fun N ↦ ‖(g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)‖ * K)
        atTop (𝓝 0) := by
      simpa using (Q.tendsto_norm_comp_id_sub_proj (g t)).mul_const K
    have h2 := (squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ hle N t) h1).pow 2
    rw [zero_pow two_ne_zero] at h2
    exact h2
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * S * K) ^ 2) hmeas
    (integrable_const _) hbound hpt
  rw [integral_zero] at hlim
  exact hlim

/-- **Existence of weak solutions with an unbounded skew form.** For `u₀ ∈ H` and
`F ∈ L²(0, T; W')` there is a weak solution `u ∈ L²(0, T; W)` of `∂ₜ u + S u + B(t) u = F`,
`u(0) = u₀` (`IsWeakSolution`), with `‖u(t)‖²_H ≤ E` for a.e. `t ∈ (0, T)` and
`c ∫₀ᵀ ‖u‖²_W ≤ E`, `E = energyBound u₀ F = (‖u₀‖²_H + c⁻¹ ∫₀ᵀ ‖F‖²_{W'}) e^{2B₀}`,
`B₀ = ∫₀ᵀ a + C_σ T`: a weak limit of solutions of the truncated problems. -/
theorem exists_weak_solution (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 Q.μ) :
    ∃ u : Lp W 2 Q.μ, Q.IsWeakSolution u₀ F u ∧
      (∀ᵐ t ∂Q.μ, ‖Q.incWH (u t)‖ ^ 2 ≤ Q.energyBound u₀ F) ∧
      Q.gardingConst * (∫ t in Ioo 0 Q.T, ‖u t‖ ^ 2) ≤ Q.energyBound u₀ F := by
  choose U hU hH hX using fun N ↦ Q.exists_projected_solution N u₀ hF
  set E := Q.energyBound u₀ F
  have hc0 := Q.gardingConst_pos
  have hE0 : 0 ≤ E := (mul_nonneg hc0.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    by positivity)).trans (hX 0)
  have hUn : ∀ N, ‖U N‖ ≤ √(E / Q.gardingConst) := fun N ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (U N))]
    exact Real.sqrt_le_sqrt (by
      rw [norm_sq_eq_integral_norm_sq, le_div_iff₀ hc0]; linarith [hX N])
  obtain ⟨s, u, hs, hconv⟩ := exists_weakTendsto_subseq_of_norm_le hUn
  have hs' : Tendsto s atTop atTop := hs.tendsto_atTop
  refine ⟨u, fun h hh hd hg ↦ ?_, ?_, ?_⟩
  · -- the weak form
    set g : ℝ → StrongDual ℝ H := fun t ↦ Q.skewForm ⟨h t, hd t⟩
    have hA := Q.memLp_adjointDual_of_continuous hh hg
    set A := l2Rep Q.μ (fun t ↦ -((innerSL ℝ (Q.ι (deriv h t))).comp Q.incWH) -
      (g t).comp Q.incWH + (Q.gardingForm t).flip (h t))
    have hDc : ∀ N, Continuous (fun t ↦
        ((g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)).comp Q.incWH) := fun N ↦
      (hg.clm_comp continuous_const).clm_comp continuous_const
    have hD : ∀ N, MemLp (fun t ↦
        ((g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)).comp Q.incWH) 2 Q.μ := fun N ↦
      memLp_of_continuousOn_Icc (hDc N).continuousOn
    set D : ℕ → Lp W 2 Q.μ := fun N ↦ l2Rep Q.μ (fun t ↦
      ((g t).comp (ContinuousLinearMap.id ℝ H - Q.proj N)).comp Q.incWH)
    -- the weak form of the truncated problems in `L²` pairings
    have hid : ∀ N, ⟪U N, A⟫ + ⟪U N, D N⟫ =
        ⟪u₀, Q.ι (h 0)⟫ + ∫ t in Ioo 0 Q.T, F t (Q.incVW (h t)) := fun N ↦ by
      have e := hU N h hh
      rw [inner_l2Rep hA, inner_l2Rep (hD N),
        ← integral_add (integrable_apply_of_memLp hA _) (integrable_apply_of_memLp (hD N) _)]
      refine Eq.trans ?_ e
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [projected_incWH, projected_ι, projected_skewForm, projected_gardingForm,
        Q.projSkewForm_apply_of_mem N (hd t), add_apply,
        sub_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
        ContinuousLinearMap.flip_apply, map_sub, g]
      rw [real_inner_comm]
      ring
    -- `‖D N‖ → 0`
    have hDn : Tendsto (fun N ↦ ‖D N‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ ‖D N‖ ^ 2) atTop (𝓝 0) :=
        (Q.tendsto_integral_norm_sq_error hg).congr fun N ↦ (norm_l2Rep_sq (hD N)).symm
      have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1)
      simp only [Function.comp_def, Real.sqrt_zero] at h2
      exact h2.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)
    have T1 : Tendsto (fun k ↦ ⟪U (s k), A⟫) atTop (𝓝 ⟪u, A⟫) := hconv.tendsto_inner A
    have T2 : Tendsto (fun k ↦ ⟪U (s k), D (s k)⟫) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa using (hDn.comp hs').const_mul √(E / Q.gardingConst))
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hUn (s k)) (norm_nonneg _))
    have hlim := T1.add T2
    rw [add_zero] at hlim
    have heq : ⟪u, A⟫ = ⟪u₀, Q.ι (h 0)⟫ + ∫ t in Ioo 0 Q.T, F t (Q.incVW (h t)) :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hid (s k)).symm)
    rw [← heq, inner_l2Rep hA]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [add_apply, sub_apply,
      neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.flip_apply, g]
    rw [real_inner_comm]
  · -- the a.e. bound in `H`
    have hmap := hconv.map (Q.incWH.compLpL 2 Q.μ)
    have hb := ae_norm_le_of_weakTendsto hmap (C := √E) fun k ↦ by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := Q.μ) Q.incWH (U (s k)),
        hH (s k)] with t h1 h3
      rw [h1]
      exact Real.le_sqrt_of_sq_le h3
    filter_upwards [hb, ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := Q.μ) Q.incWH u]
      with t h1 h2
    rw [h2] at h1
    calc ‖Q.incWH (u t)‖ ^ 2 ≤ √E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = E := Real.sq_sqrt hE0
  · -- the `L²(W)` bound
    have h1 := hconv.norm_le_of_frequently (Frequently.of_forall fun k ↦ hUn (s k))
    rw [← norm_sq_eq_integral_norm_sq]
    have h2 : ‖u‖ ^ 2 ≤ E / Q.gardingConst := by
      calc ‖u‖ ^ 2 ≤ √(E / Q.gardingConst) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = E / Q.gardingConst := Real.sq_sqrt (div_nonneg hE0 hc0.le)
    rw [le_div_iff₀ hc0] at h2
    linarith

end ProjectedEvolutionData

end PDEResLib
