import PDEResearchLib.Toolkit.FunctionalAnalysis.Hypocoercivity.Semigroup
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Constructions.Exponential

/-!
# Example: the Cattaneo model mode by mode

[DMS15] §1.4 illustrates the method on the Cattaneo (two-velocity) model
`∂ₜ u + ∂ₓ v = 0`, `∂ₜ v + ∂ₓ u = -v` on the torus. In the real variables `(u, w) = (u_k, -i v_k)`
its `k`-th Fourier mode reads `u' = k w`, `w' = -k u - w`, i.e. `f' = (L - T) f` on `ℝ²` with

  `L (u, w) = (0, -w)`,   `T (u, w) = (-k w, k u)`,   `P (u, w) = (u, 0)`.

This file checks the hypotheses (H1)–(H4) for these operators with `λm = 1`, `λM = 1` (for
`|k| ≥ 1`) and `C_M = ½`, and that the abstract compensator of `T P` is
`A (u, w) = (k w/(1 + k²), 0)`, so that the abstract modified entropy is the one of [DMS15] §1.4:

  `H_k = ½ (u² + w²) + ε k/(1 + k²) u w`.

## Main results

* `Cattaneo.compensator_apply`: the compensator;
* `Cattaneo.re_inner_modifiedEntropyOperator`: the modified entropy `H_k`;
* `Cattaneo.skew_transport`, `Cattaneo.microscopic_coercivity` (H1),
  `Cattaneo.macroscopic_coercivity` (H2), `Cattaneo.starProjection_transport` (H3),
  `Cattaneo.auxiliary_bound` (H4), `Cattaneo.starProjection_collision` (`P L = 0`);
* `Cattaneo.norm_semigroup_apply_le`: end to end, the semigroup `e^{t (L - T)}` (matrix
  exponential, `C0Semigroup.ofBounded`) satisfies `‖e^{t (L - T)} f‖ ≤ √(3/2) e^{-t/24} ‖f‖` for
  `|k| ≥ 1`, from [DMS15] Theorem 2
  (`C0Semigroup.norm_apply_le_of_hypocoercive_compensator_of_parity`).

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828, §1.4.
-/

open scoped InnerProductSpace

namespace Cattaneo

/-- The phase space `ℝ²` of one Fourier mode. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The inner product of `ℝ²` in coordinates. -/
private theorem inner_eq (x y : E) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The squared norm of `ℝ²` in coordinates. -/
private theorem norm_sq_eq (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The vector `(a, b)`. -/
private noncomputable def vec (a b : ℝ) : E := WithLp.toLp 2 ![a, b]

/-- First coordinate of `(a, b)`. -/
@[simp] private theorem vec_zero (a b : ℝ) : vec a b 0 = a := rfl
/-- Second coordinate of `(a, b)`. -/
@[simp] private theorem vec_one (a b : ℝ) : vec a b 1 = b := rfl

/-- The transport of the `k`-th mode as a linear map. -/
private noncomputable def transportMap (k : ℝ) : E →ₗ[ℝ] E where
  toFun x := vec (-(k * x 1)) (k * x 0)
  map_add' x y := by ext i; fin_cases i <;> simp [vec] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [vec] <;> ring

/-- The transport of the `k`-th mode, `T (u, w) = (-k w, k u)`. -/
noncomputable def transport (k : ℝ) : E →ₗ.[ℝ] E :=
  (transportMap k).toPMap ⊤

/-- The collision operator `L (u, w) = (0, -w)`. -/
noncomputable def collision : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => vec 0 (-x 1)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [vec]; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [vec] }

/-- The macroscopic subspace `{(u, 0)}`. -/
noncomputable def macroscopic : Submodule ℝ E := ℝ ∙ vec 1 0

/-- `T (u, w) = (-k w, k u)`. -/
@[simp] private theorem transport_apply (k : ℝ) (x : (transport k).domain) :
    transport k x = vec (-(k * (x : E) 1)) (k * (x : E) 0) :=
  rfl

/-- `L (u, w) = (0, -w)`. -/
@[simp] private theorem collision_apply (x : E) : collision x = vec 0 (-x 1) := rfl

/-- The transport is everywhere defined. -/
private theorem mem_transport_domain (k : ℝ) (x : E) : x ∈ (transport k).domain :=
  Submodule.mem_top

/-- `P (u, w) = (u, 0)`. -/
theorem starProjection_macroscopic (x : E) : macroscopic.starProjection x = vec (x 0) 0 := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy => ?_
  · refine Submodule.mem_span_singleton.2 ⟨x 0, ?_⟩
    ext i; fin_cases i <;> simp [vec]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [inner_eq]
    simp [vec]

/-- `‖(1 - P) (u, w)‖² = w²`. -/
private theorem norm_sq_sub_starProjection (x : E) :
    ‖x - macroscopic.starProjection x‖ ^ 2 = x 1 ^ 2 := by
  rw [starProjection_macroscopic, norm_sq_eq]
  simp [vec]

/-- The transport is closed. -/
theorem isClosed_transport (k : ℝ) : (transport k).IsClosed := by
  have hc : Continuous fun x : E => vec (-(k * x 1)) (k * x 0) :=
    (transportMap k).continuous_of_finiteDimensional
  have : ((transport k).graph : Set (E × E)) = {p | p.2 = vec (-(k * p.1 1)) (k * p.1 0)} := by
    ext p
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, h1, h2⟩
      rw [← h2, ← h1, transport_apply]
    · intro h
      exact ⟨⟨p.1, mem_transport_domain k _⟩, rfl, by rw [transport_apply, h]⟩
  change IsClosed ((transport k).graph : Set (E × E))
  rw [this]
  exact isClosed_eq continuous_snd (hc.comp continuous_fst)

/-- The transport is skew. -/
theorem skew_transport (k : ℝ) (u v : (transport k).domain) :
    ⟪transport k u, (v : E)⟫_ℝ = -⟪(u : E), transport k v⟫_ℝ := by
  rw [inner_eq, inner_eq]
  simp
  ring

/-- (H1) with `λm = 1` (an equality). -/
theorem microscopic_coercivity (x : E) :
    1 * ‖x - macroscopic.starProjection x‖ ^ 2 ≤ -RCLike.re ⟪collision x, x⟫_ℝ := by
  rw [norm_sq_sub_starProjection, RCLike.re_to_real, inner_eq]
  simp [sq]

/-- `P L = 0`. -/
theorem starProjection_collision (x : E) : macroscopic.starProjection (collision x) = 0 := by
  rw [starProjection_macroscopic]
  ext i; fin_cases i <;> simp [vec]

/-- (H2) with `λM = 1` for `|k| ≥ 1`. -/
theorem macroscopic_coercivity {k : ℝ} (hk : 1 ≤ |k|) (u : (transport k).domain)
    (hu : (u : E) ∈ macroscopic) : 1 * ‖(u : E)‖ ^ 2 ≤ ‖transport k u‖ ^ 2 := by
  have h1 : (u : E) 1 = 0 := by
    have := starProjection_macroscopic u
    rw [Submodule.starProjection_eq_self_iff.2 hu] at this
    rw [this]; rfl
  rw [norm_sq_eq, norm_sq_eq, transport_apply, h1]
  simp only [vec_zero, vec_one, mul_zero, neg_zero]
  have : 1 ≤ k ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
  nlinarith [sq_nonneg ((u : E) 0)]

/-- (H3): `P T P = 0`. -/
theorem starProjection_transport (k : ℝ) (u : (transport k).domain)
    (hu : (u : E) ∈ macroscopic) : macroscopic.starProjection (transport k u) = 0 := by
  have h1 : (u : E) 1 = 0 := by
    have := starProjection_macroscopic u
    rw [Submodule.starProjection_eq_self_iff.2 hu] at this
    rw [this]; rfl
  rw [starProjection_macroscopic, transport_apply, h1]
  ext i; fin_cases i <;> simp [vec]

/-- **The compensator** of the macroscopic transport: `A (u, w) = (k w/(1 + k²), 0)`. -/
theorem compensator_apply (k : ℝ) (x : E) :
    ((transport k).compStarProjection macroscopic).compensator x =
      vec (k * x 1 / (1 + k ^ 2)) 0 := by
  have hS := LinearPMap.isClosed_compStarProjection (U := macroscopic) (isClosed_transport k)
  have hmem : ∀ y : E, y ∈ ((transport k).compStarProjection macroscopic).domain :=
    fun y => mem_transport_domain k _
  have hk : (1 + k ^ 2) ≠ 0 := by positivity
  refine (LinearPMap.eq_compensator_apply hS ⟨_, hmem _⟩ fun φ => ?_).symm
  simp only [LinearPMap.compStarProjection_apply, transport_apply, starProjection_macroscopic,
    vec_zero, vec_one, inner_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- **The modified entropy** of the `k`-th mode: `H_k = ½ (u² + w²) + ε k/(1 + k²) u w`. -/
theorem re_inner_modifiedEntropyOperator (k ε : ℝ) (x : E) :
    RCLike.re ⟪((transport k).macroscopicCompensator macroscopic).modifiedEntropyOperator 0 ε x,
        x⟫_ℝ =
      1 / 2 * (x 0 ^ 2 + x 1 ^ 2) + ε * (k / (1 + k ^ 2)) * (x 0 * x 1) := by
  rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator,
    LinearPMap.macroscopicCompensator_eq_of_parity (starProjection_transport k), compensator_apply,
    norm_sq_eq, RCLike.re_to_real, inner_eq]
  simp only [vec_zero, vec_one, zero_mul, add_zero, zero_apply, inner_zero_left,
    RCLike.re_to_real]
  ring

/-- (H4) with `C_M = ½`: `A T (1 - P) = 0` and `‖A L x‖ ≤ ½ ‖(1 - P) x‖`. -/
theorem auxiliary_bound (k : ℝ) (x : (transport k).domain)
    (hx : macroscopic.starProjection x ∈ (transport k).domain) :
    ‖((transport k).compStarProjection macroscopic).compensator
        (transport k x - transport k ⟨macroscopic.starProjection x, hx⟩)‖ +
      ‖((transport k).compStarProjection macroscopic).compensator (collision x)‖ ≤
      1 / 2 * ‖(x : E) - macroscopic.starProjection x‖ := by
  rw [compensator_apply, compensator_apply]
  have h0 : (transport k x - transport k ⟨macroscopic.starProjection x, hx⟩) 1 = 0 := by
    simp [starProjection_macroscopic]
  rw [h0]
  have e1 : ‖vec (k * 0 / (1 + k ^ 2)) 0‖ = 0 := by
    rw [mul_zero, zero_div]
    exact norm_eq_zero.2 (by ext i; fin_cases i <;> rfl)
  rw [e1, zero_add]
  have hp : 0 < 1 + k ^ 2 := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, norm_sq_sub_starProjection, norm_sq_eq]
  simp only [vec_zero, vec_one, collision_apply]
  rw [zero_pow two_ne_zero, add_zero, div_pow, div_le_iff₀ (by positivity)]
  have : (k * -(x : E) 1) ^ 2 * 4 ≤ (1 + k ^ 2) ^ 2 * ((x : E) 1) ^ 2 := by
    nlinarith [sq_nonneg ((k - 1) * (k + 1) * (x : E) 1), sq_nonneg ((x : E) 1)]
  nlinarith

/-! ### The semigroup, end to end -/

/-- The collision operator as a `LinearPMap` with full domain. -/
noncomputable def collisionPMap : E →ₗ.[ℝ] E := (collision : E →ₗ[ℝ] E).toPMap ⊤

/-- The generator `L - T` of the `k`-th mode as a bounded operator. -/
noncomputable def generatorCLM (k : ℝ) : E →L[ℝ] E :=
  collision - LinearMap.toContinuousLinearMap (transportMap k)

/-- The semigroup `e^{t (L - T)}` of the `k`-th mode. -/
noncomputable def semigroup (k : ℝ) : C0Semigroup ℝ E := C0Semigroup.ofBounded (generatorCLM k)

/-- **Exponential decay of the `k`-th Cattaneo mode** for `|k| ≥ 1`, from [DMS15] Theorem 2 with
`λm = λM = 1`, `C_M = ½`, `ε = 1/5`, `δ = 1/3`, `κ = 1/20`:
`‖e^{t (L - T)} f‖ ≤ √(3/2) e^{-t/24} ‖f‖`. -/
theorem norm_semigroup_apply_le {k : ℝ} (hk : 1 ≤ |k|) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    ‖semigroup k t f‖ ≤ √(3 / 2) * Real.exp (-(1 / 24) * t) * ‖f‖ := by
  have h := C0Semigroup.norm_apply_le_of_hypocoercive_compensator_of_parity (semigroup k)
    (C0Semigroup.generator_hasCore_domain _) (L := collisionPMap) (isClosed_transport k)
    (skew_transport k) (fun _ _ => Submodule.mem_top) (fun _ _ => mem_transport_domain k _)
    (fun _ _ => mem_transport_domain k _)
    (fun x _ _ _ => by unfold semigroup at x ⊢; rw [C0Semigroup.ofBounded_generator_apply]; rfl)
    (fun x => starProjection_collision x) (lm := 1) (lM := 1) (CM := 1 / 2) (ε := 1 / 5)
    (δ := 1 / 3) (κ := 1 / 20) (fun x => microscopic_coercivity x) zero_le_one
    (macroscopic_coercivity hk) (starProjection_transport k) (by norm_num)
    (fun x hT hP => auxiliary_bound k ⟨x, hT⟩ hP) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ht f
  convert h using 3 <;> norm_num

end Cattaneo
