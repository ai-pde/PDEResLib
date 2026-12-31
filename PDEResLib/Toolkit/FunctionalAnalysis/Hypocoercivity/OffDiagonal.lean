import PDEResLib.Toolkit.FunctionalAnalysis.Hypocoercivity.Dissipation

/-!
# The off-diagonal macroscopic transport `(1 - P) T P` and its compensator

When the macroscopic subspace `U` carries several conservation laws, the parity condition
`P T P = 0` of [DMS15] fails (for linearized Boltzmann, `P (v · ∇ₓ) P` is the linear acoustic
system). The macroscopic transport then splits into the off-diagonal part `B = (1 - P) T P`, which
moves macroscopic states into the microscopic subspace, and the diagonal part `P T P`, a
macroscopic hyperbolic system. This file builds the compensator of `B`,

  `A = (1 + B* B)⁻¹ B*`,

which satisfies `A = P A (1 - P)` without any parity condition. `B` is `T' P` with
`T' = P_{U^⊥} T`, and `T'` satisfies `P T' P = 0`, so the [DMS15] estimates of
`Hypocoercivity.MacroscopicTransport` apply to `A` verbatim.

## Main definitions

* `LinearPMap.starProjectionComp T V`: the operator `P_V T` on `D(T)`;
* `LinearPMap.macroscopicCompensator T U`: the compensator of `B = (1 - P) T P`.

## Main results

* `LinearPMap.isClosed_offDiagonal`: `B` is closed when `T` is closed and `P T P` extends to a
  bounded operator; `LinearPMap.isClosed_offDiagonal_of_parity`: when `P T P = 0`;
* `LinearPMap.macroscopicCompensator_mem`, `LinearPMap.macroscopicCompensator_starProjection`:
  `A = P A` and `A P = 0`;
* `LinearPMap.norm_macroscopicCompensator_le`,
  `LinearPMap.norm_sub_starProjection_apply_macroscopicCompensator_le`: [DMS15] Lemma 1 without
  parity, `‖A f‖ ≤ ½ ‖(1 - P) f‖` and `‖(1 - P) T A f‖ ≤ ‖(1 - P) f‖`;
* `LinearPMap.mul_norm_sq_le_re_inner_macroscopicCompensator`: if `‖(1 - P) T u‖² ≥ λ ‖u‖²` on
  `U`, then `λ/(1 + λ) ‖u‖² ≤ re ⟪A T u, u⟫`;
* `LinearPMap.norm_sq_le_mul_re_inner_macroscopicCompensator`: if `‖(1 - P) T u‖ ≤ β ‖u‖` on
  `U`, then `‖(1 - P) T u‖² ≤ (1 + β²) re ⟪A T u, u⟫`;
* `LinearPMap.macroscopicCompensator_eq_of_parity`: under `P T P = 0`, `A` is the [DMS15]
  compensator of `T P`;
* `LinearPMap.isHypocoerciveCompensator_macroscopicCompensator`,
  `LinearPMap.isHypocoerciveCompensator_of_parity`: the [DMS15] compensator is a hypocoercive
  compensator (`LinearPMap.IsHypocoerciveCompensator`), with and without parity.

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828, §1.3.
* S. Kawashima, *The Boltzmann equation and thirteen moments*, Japan J. Appl. Math. 7 (1990)
  301–320 (compensating functions for the macroscopic hyperbolic part).
-/

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The operator `P_V T` on `D(T)`, `P_V` the orthogonal projection onto `V`. -/
noncomputable def starProjectionComp (T : H →ₗ.[𝕜] H) (V : Submodule 𝕜 H)
    [V.HasOrthogonalProjection] : H →ₗ.[𝕜] H :=
  (V.starProjection : H →ₗ[𝕜] H).compPMap T

/-- `(P_V T) x = P_V (T x)`. -/
theorem starProjectionComp_apply (T : H →ₗ.[𝕜] H) (V : Submodule 𝕜 H)
    [V.HasOrthogonalProjection] (x : (T.starProjectionComp V).domain) :
    T.starProjectionComp V x = V.starProjection (T ⟨x, x.property⟩) :=
  rfl

variable {T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H} [U.HasOrthogonalProjection]

/-- The part of `T` orthogonal to `U` satisfies the parity condition: `P (P_{U^⊥} T x) = 0`. -/
theorem starProjection_starProjectionComp_orthogonal (x : (T.starProjectionComp Uᗮ).domain) :
    U.starProjection (T.starProjectionComp Uᗮ x) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff U).2 (Uᗮ.starProjection_apply_mem _)

/-- `(1 - P) T P` is `T P` under the parity condition `P T P = 0`. -/
theorem offDiagonal_eq_of_parity
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0) :
    (T.starProjectionComp Uᗮ).compStarProjection U = T.compStarProjection U := by
  refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
  rw [compStarProjection_apply, compStarProjection_apply, starProjectionComp_apply,
    Submodule.starProjection_orthogonal_val, hpar _ (U.starProjection_apply_mem _), sub_zero]

/-- Under the parity condition, `(1 - P) T P` is closed when `T` is. -/
theorem isClosed_offDiagonal_of_parity (hT : T.IsClosed)
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0) :
    ((T.starProjectionComp Uᗮ).compStarProjection U).IsClosed := by
  rw [offDiagonal_eq_of_parity hpar]
  exact isClosed_compStarProjection hT

/-- `(1 - P) T P` is closed when `T` is closed and `P T P` is the restriction of a bounded
operator `N`. -/
theorem isClosed_offDiagonal (hT : T.IsClosed) (N : H →L[𝕜] H)
    (hN : ∀ x : (T.compStarProjection U).domain,
      N x = U.starProjection (T.compStarProjection U x)) :
    ((T.starProjectionComp Uᗮ).compStarProjection U).IsClosed := by
  set B := (T.starProjectionComp Uᗮ).compStarProjection U
  have hc : Continuous fun p : H × H ↦ (p.1, p.2 + N p.1) :=
    continuous_fst.prodMk (continuous_snd.add (N.continuous.comp continuous_fst))
  have hgraph : (B.graph : Set (H × H)) =
      (fun p : H × H ↦ (p.1, p.2 + N p.1)) ⁻¹' ((T.compStarProjection U).graph : Set (H × H)) ∩
        {p | U.starProjection p.2 = 0} := by
    ext ⟨f, h⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe,
      mem_graph_iff]
    constructor
    · rintro ⟨y, rfl, rfl⟩
      refine ⟨⟨⟨y, y.property⟩, rfl, ?_⟩,
      starProjection_starProjectionComp_orthogonal ⟨_, y.property⟩⟩
      rw [hN ⟨y, y.property⟩]
      change _ = Uᗮ.starProjection (T.compStarProjection U ⟨y, y.property⟩) + _
      rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
    · rintro ⟨⟨y, hy, hTy⟩, hPh⟩
      refine ⟨⟨y, y.property⟩, hy, ?_⟩
      have hNy : N f ∈ U := by rw [← hy, hN y]; exact U.starProjection_apply_mem _
      change Uᗮ.starProjection (T.compStarProjection U y) = h
      rw [Submodule.starProjection_orthogonal_val, hTy, _root_.map_add, hPh, zero_add,
        Submodule.starProjection_eq_self_iff.2 hNy, add_sub_cancel_right]
  change _root_.IsClosed (B.graph : Set (H × H))
  rw [hgraph]
  exact ((isClosed_compStarProjection (U := U) hT).preimage hc).inter
    (isClosed_eq (U.starProjection.continuous.comp continuous_snd) continuous_const)

/-! ### The compensator of `(1 - P) T P` -/

variable [CompleteSpace H]

variable (T U) in
/-- The **macroscopic compensator** `A = (1 + B* B)⁻¹ B*` of the off-diagonal macroscopic
transport `B = (1 - P) T P`. -/
noncomputable def macroscopicCompensator : H →L[𝕜] H :=
  ((T.starProjectionComp Uᗮ).compStarProjection U).compensator

omit [CompleteSpace H] in
/-- The parity condition for `P_{U^⊥} T`. -/
private theorem parity_starProjectionComp_orthogonal :
    ∀ u : (T.starProjectionComp Uᗮ).domain, (u : H) ∈ U →
      U.starProjection (T.starProjectionComp Uᗮ u) = 0 :=
  fun u _ ↦ starProjection_starProjectionComp_orthogonal u

variable (hB : ((T.starProjectionComp Uᗮ).compStarProjection U).IsClosed)
include hB

/-- `A` takes values in `U`. -/
theorem macroscopicCompensator_mem (f : H) : T.macroscopicCompensator U f ∈ U :=
  compensator_compStarProjection_mem hB f

/-- `A` vanishes on `U`: `A P = 0`. -/
theorem macroscopicCompensator_starProjection (f : H) :
    T.macroscopicCompensator U (U.starProjection f) = 0 :=
  compensator_compStarProjection_starProjection hB parity_starProjectionComp_orthogonal f

/-- `A` takes values in `D(T)`. -/
theorem macroscopicCompensator_mem_domain (f : H) : T.macroscopicCompensator U f ∈ T.domain :=
  compensator_compStarProjection_mem_domain hB f

/-- **[DMS15] Lemma 1 without parity, first bound**: `‖A f‖ ≤ ½ ‖(1 - P) f‖`. -/
theorem norm_macroscopicCompensator_le (f : H) :
    ‖T.macroscopicCompensator U f‖ ≤ 1 / 2 * ‖f - U.starProjection f‖ :=
  norm_compensator_compStarProjection_le hB parity_starProjectionComp_orthogonal f

/-- **[DMS15] Lemma 1 without parity, second bound**: `‖(1 - P) T A f‖ ≤ ‖(1 - P) f‖`. -/
theorem norm_sub_starProjection_apply_macroscopicCompensator_le (f : H) :
    ‖T ⟨_, macroscopicCompensator_mem_domain hB f⟩ -
        U.starProjection (T ⟨_, macroscopicCompensator_mem_domain hB f⟩)‖ ≤
      ‖f - U.starProjection f‖ := by
  have h := norm_compCompensator_compStarProjection_le hB parity_starProjectionComp_orthogonal f
  rwa [← apply_compensator_compStarProjection hB, starProjectionComp_apply,
    Submodule.starProjection_orthogonal_val] at h

omit hB [CompleteSpace H] in
/-- `x ∈ U ∩ D(T)` lies in `D((1 - P) T P)`. -/
private theorem mem_offDiagonal_domain (u : T.domain) (hu : (u : H) ∈ U) :
    (u : H) ∈ ((T.starProjectionComp Uᗮ).compStarProjection U).domain := by
  change U.starProjection (u : H) ∈ T.domain
  rw [Submodule.starProjection_eq_self_iff.2 hu]
  exact u.property

omit hB [CompleteSpace H] in
/-- `(1 - P) T P u = (1 - P) T u` for `u ∈ U ∩ D(T)`. -/
private theorem offDiagonal_apply_of_mem (u : T.domain) (hu : (u : H) ∈ U) :
    (T.starProjectionComp Uᗮ).compStarProjection U ⟨u, mem_offDiagonal_domain u hu⟩ =
      T u - U.starProjection (T u) := by
  have h : ∀ x : ((T.starProjectionComp Uᗮ).compStarProjection U).domain, (x : H) = u →
      T ⟨U.starProjection x, x.property⟩ = T u := fun x hx ↦ congrArg T (Subtype.ext (by
    change U.starProjection (x : H) = u
    rw [hx]; exact Submodule.starProjection_eq_self_iff.2 hu))
  rw [compStarProjection_apply, starProjectionComp_apply, Submodule.starProjection_orthogonal_val,
    h _ rfl]

/-- `A ((1 - P) T u) = A (T u)`. -/
private theorem macroscopicCompensator_apply_offDiagonal (u : T.domain) (hu : (u : H) ∈ U) :
    T.macroscopicCompensator U
        ((T.starProjectionComp Uᗮ).compStarProjection U ⟨u, mem_offDiagonal_domain u hu⟩) =
      T.macroscopicCompensator U (T u) := by
  rw [offDiagonal_apply_of_mem u hu, _root_.map_sub, macroscopicCompensator_starProjection hB,
    sub_zero]

/-- **Macroscopic coercivity, unbounded form** ([DMS15] §1.3): if
`‖(1 - P) T v‖² ≥ λ ‖v‖²` on `U ∩ D(T)`, then `λ/(1 + λ) ‖u‖² ≤ re ⟪A T u, u⟫` there. -/
theorem mul_norm_sq_le_re_inner_macroscopicCompensator {lM : ℝ} (hlM : 0 ≤ lM)
    (hmacro : ∀ v : T.domain, (v : H) ∈ U →
      lM * ‖(v : H)‖ ^ 2 ≤ ‖T v - U.starProjection (T v)‖ ^ 2)
    (u : T.domain) (hu : (u : H) ∈ U) :
    lM / (1 + lM) * ‖(u : H)‖ ^ 2 ≤
      RCLike.re ⟪T.macroscopicCompensator U (T u), (u : H)⟫_𝕜 := by
  have h := mul_norm_sq_le_re_inner_compensator hB hlM (fun v hv ↦ by
    rw [starProjectionComp_apply, Submodule.starProjection_orthogonal_val]
    exact hmacro ⟨v, v.property⟩ hv) ⟨u, mem_offDiagonal_domain u hu⟩
  change lM / (1 + lM) * ‖U.starProjection (u : H)‖ ^ 2 ≤ RCLike.re ⟪T.macroscopicCompensator U
    ((T.starProjectionComp Uᗮ).compStarProjection U ⟨u, mem_offDiagonal_domain u hu⟩),
      (u : H)⟫_𝕜 at h
  rwa [Submodule.starProjection_eq_self_iff.2 hu, macroscopicCompensator_apply_offDiagonal hB u hu]
    at h

/-- **Macroscopic coercivity, bounded form**: if `‖(1 - P) T v‖ ≤ β ‖v‖` on `U ∩ D(T)`, then
`‖(1 - P) T u‖² ≤ (1 + β²) re ⟪A T u, u⟫` there. -/
theorem norm_sq_le_mul_re_inner_macroscopicCompensator {β : ℝ}
    (hβ : ∀ v : T.domain, (v : H) ∈ U → ‖T v - U.starProjection (T v)‖ ≤ β * ‖(v : H)‖)
    (u : T.domain) (hu : (u : H) ∈ U) :
    ‖T u - U.starProjection (T u)‖ ^ 2 ≤
      (1 + β ^ 2) * RCLike.re ⟪T.macroscopicCompensator U (T u), (u : H)⟫_𝕜 := by
  set S := (T.starProjectionComp Uᗮ).compStarProjection U
  set y : S.domain := ⟨u, mem_offDiagonal_domain u hu⟩
  rw [← macroscopicCompensator_apply_offDiagonal hB u hu, ← offDiagonal_apply_of_mem u hu]
  change ‖S y‖ ^ 2 ≤ (1 + β ^ 2) * RCLike.re ⟪S.compensator (S y), (y : H)⟫_𝕜
  set f := S y
  set w := S.compensator f
  set z := S.compCompensator f
  -- the weak equation at `φ = y` and the energy identity
  have h1 := congrArg RCLike.re (inner_compensator_add_inner_eq f y)
  have h2 := norm_sq_compensator_add_norm_sq_eq hB f
  rw [AddMonoidHom.map_add RCLike.re, inner_self_eq_norm_sq] at h1
  have hre : RCLike.re ⟪z, f⟫_𝕜 = RCLike.re ⟪f, z⟫_𝕜 := inner_re_symm _ _
  -- `‖z‖ ≤ β ‖w‖`, since `z = (1 - P) T w` and `w ∈ U`
  have hz : ‖z‖ ≤ β * ‖w‖ := by
    have hw := hβ ⟨w, macroscopicCompensator_mem_domain hB f⟩ (macroscopicCompensator_mem hB f)
    have e : T ⟨w, macroscopicCompensator_mem_domain hB f⟩ -
        U.starProjection (T ⟨w, macroscopicCompensator_mem_domain hB f⟩) = z := by
      rw [show z = T.starProjectionComp Uᗮ ⟨w, macroscopicCompensator_mem_domain hB f⟩ from
        (apply_compensator_compStarProjection hB f).symm, starProjectionComp_apply,
        Submodule.starProjection_orthogonal_val]
    rwa [e] at hw
  have hz2 : ‖z‖ ^ 2 ≤ β ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hcs : RCLike.re ⟪f, z⟫_𝕜 ≤ ‖f‖ * ‖z‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  set s := ‖w‖ ^ 2 + ‖z‖ ^ 2
  -- `(1 + β²) s ≤ β² ‖f‖²`
  have hs : (1 + β ^ 2) * s ≤ β ^ 2 * ‖f‖ ^ 2 := by
    have hzs : (1 + β ^ 2) * ‖z‖ ^ 2 ≤ β ^ 2 * s := by nlinarith
    have hs0 : 0 ≤ s := by positivity
    have hsf : s ≤ ‖f‖ * ‖z‖ := h2 ▸ hcs
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; positivity
    · have h3 : (1 + β ^ 2) * s * s ≤ (1 + β ^ 2) * s * (‖f‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left hsf (by positivity)
      have h4 : (1 + β ^ 2) * (‖f‖ * ‖z‖) ^ 2 ≤ ‖f‖ ^ 2 * (β ^ 2 * s) := by
        rw [mul_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left hzs (sq_nonneg _)
      have h5 : ((1 + β ^ 2) * s) ^ 2 ≤ ((1 + β ^ 2) * s) * (β ^ 2 * ‖f‖ ^ 2) := by
        have h6 : ((1 + β ^ 2) * s) ^ 2 ≤ (1 + β ^ 2) ^ 2 * (‖f‖ * ‖z‖) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsf 2) (sq_nonneg _)
        nlinarith
      exact le_of_mul_le_mul_left (by nlinarith) (by positivity : 0 < (1 + β ^ 2) * s)
  have hwy : RCLike.re ⟪w, (y : H)⟫_𝕜 = ‖f‖ ^ 2 - s := by
    have : RCLike.re ⟪z, S y⟫_𝕜 = RCLike.re ⟪f, z⟫_𝕜 := hre
    simp only [s]
    linarith
  rw [hwy]
  nlinarith

omit hB in
/-- Under the parity condition `P T P = 0`, `A` is the [DMS15] compensator of `T P`. -/
theorem macroscopicCompensator_eq_of_parity
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0) :
    T.macroscopicCompensator U = (T.compStarProjection U).compensator := by
  rw [macroscopicCompensator, offDiagonal_eq_of_parity hpar]

omit [CompleteSpace H] hB in
/-- `‖x‖² = ‖P x‖² + ‖(1 - P) x‖²`. -/
private theorem norm_sq_eq_add (x : H) :
    ‖x‖ ^ 2 = ‖U.starProjection x‖ ^ 2 + ‖x - U.starProjection x‖ ^ 2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection x U
  rwa [Submodule.starProjection_orthogonal_val] at h

omit [CompleteSpace H] hB in
/-- `⟪v, x⟫ = ⟪(1 - P) v, (1 - P) x⟫ + ⟪P v, P x⟫`. -/
private theorem inner_eq_inner_sub_add_inner_starProjection (v x : H) :
    ⟪v, x⟫_𝕜 = ⟪v - U.starProjection v, x - U.starProjection x⟫_𝕜 +
      ⟪U.starProjection v, U.starProjection x⟫_𝕜 := by
  have h1 : ⟪U.starProjection v, x⟫_𝕜 = ⟪v, U.starProjection x⟫_𝕜 :=
    U.inner_starProjection_left_eq_right v x
  have h2 : ⟪U.starProjection v, U.starProjection x⟫_𝕜 = ⟪v, U.starProjection x⟫_𝕜 := by
    rw [U.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2]
  ring

/-- **The [DMS15] compensator is a hypocoercive compensator**, without parity: for a closed
off-diagonal transport `(1 - P) T P`, `‖P T u‖ ≤ ν ‖u‖` on `U ∩ D(T)`, any `K = P K P` and the
macroscopic coercivity (H2) of `(A, K)`, the pair `(A, K)` with `A = T.macroscopicCompensator U`
satisfies the hypotheses of the hypocoercivity theorem with `m f = ‖f - P f‖`, `k = ¼ + ‖K‖`,
`β = 1`, `γ = ν/2`. -/
theorem isHypocoerciveCompensator_macroscopicCompensator {K : H →L[𝕜] H}
    (hKP : ∀ f, K (U.starProjection f) = K f) (hKU : ∀ f, K f ∈ U) {ν lM : ℝ} (hν0 : 0 ≤ ν)
    (hν : ∀ u : T.domain, (u : H) ∈ U → ‖U.starProjection (T u)‖ ≤ ν * ‖(u : H)‖)
    (hmacro : ∀ u : T.domain, (u : H) ∈ U → lM * ‖(u : H)‖ ^ 2 ≤
      RCLike.re ⟪T.macroscopicCompensator U (T u), (u : H)⟫_𝕜 +
        RCLike.re ⟪K (T u), (u : H)⟫_𝕜 + RCLike.re ⟪K u, T u⟫_𝕜) :
    T.IsHypocoerciveCompensator U U.orthogonalSeminorm (T.macroscopicCompensator U) K
      (1 / 4 + ‖K‖) 1 (ν / 2) lM where
  mem := macroscopicCompensator_mem hB
  mem_domain := macroscopicCompensator_mem_domain hB
  abs_re_inner_add_le f := by
    set p := ‖U.starProjection f‖
    set q := ‖f - U.starProjection f‖
    have hA : ‖T.macroscopicCompensator U f‖ ≤ 1 / 2 * q := norm_macroscopicCompensator_le hB f
    have h1 : |RCLike.re ⟪T.macroscopicCompensator U f, f⟫_𝕜| ≤ 1 / 2 * q * p := by
      rw [← U.inner_starProjection_eq_of_mem_left (macroscopicCompensator_mem hB f)]
      exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
    have h2 : |RCLike.re ⟪K f, f⟫_𝕜| ≤ ‖K‖ * p ^ 2 := by
      rw [← U.inner_starProjection_eq_of_mem_left (hKU f), ← hKP f]
      refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      calc ‖K (U.starProjection f)‖ * p ≤ ‖K‖ * p * p :=
            mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
        _ = ‖K‖ * p ^ 2 := by ring
    have hf := norm_sq_eq_add (U := U) f
    have hpq : q * p ≤ 1 / 2 * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg (p - q)]
    have hp : ‖K‖ * p ^ 2 ≤ ‖K‖ * ‖f‖ ^ 2 := by
      rw [hf]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg q]) (norm_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [hf] at hp ⊢
    nlinarith
  re_inner_apply_le f := by
    rw [Submodule.orthogonalSeminorm_apply]
    set v := T ⟨_, macroscopicCompensator_mem_domain hB f⟩
    have hv1 : ‖v - U.starProjection v‖ ≤ ‖f - U.starProjection f‖ :=
      norm_sub_starProjection_apply_macroscopicCompensator_le hB f
    have hv2 : ‖U.starProjection v‖ ≤ ν * (1 / 2 * ‖f - U.starProjection f‖) :=
      (hν _ (macroscopicCompensator_mem hB f)).trans (mul_le_mul_of_nonneg_left
        (norm_macroscopicCompensator_le hB f) hν0)
    rw [inner_eq_inner_sub_add_inner_starProjection (U := U), AddMonoidHom.map_add]
    have hre : ∀ w z : H, RCLike.re ⟪w, z⟫_𝕜 ≤ ‖w‖ * ‖z‖ := fun w z ↦
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have f1 := (hre (v - U.starProjection v) (f - U.starProjection f)).trans
      (mul_le_mul_of_nonneg_right hv1 (norm_nonneg _))
    have f2 := (hre (U.starProjection v) (U.starProjection f)).trans
      (mul_le_mul_of_nonneg_right hv2 (norm_nonneg _))
    nlinarith
  macro_apply_starProjection := hKP
  macro_mem := hKU
  coercive := hmacro

omit hB in
/-- **The parity case** ([DMS15]): if `T` is closed, `P T P = 0` and `‖T u‖² ≥ λ ‖u‖²` on
`U ∩ D(T)`, the compensator of `T P` with `K = 0` is a hypocoercive compensator with
`m f = ‖f - P f‖`, `k = ¼`, `β = 1`, `γ = 0`, `λM = λ/(1 + λ)`. -/
theorem isHypocoerciveCompensator_of_parity (hT : T.IsClosed)
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0) {lM : ℝ} (hlM : 0 ≤ lM)
    (hmacro : ∀ u : T.domain, (u : H) ∈ U → lM * ‖(u : H)‖ ^ 2 ≤ ‖T u‖ ^ 2) :
    T.IsHypocoerciveCompensator U U.orthogonalSeminorm (T.compStarProjection U).compensator 0
      (1 / 4) 1 0 (lM / (1 + lM)) := by
  have hB := isClosed_offDiagonal_of_parity hT hpar
  rw [← macroscopicCompensator_eq_of_parity hpar]
  refine (isHypocoerciveCompensator_macroscopicCompensator hB (K := 0) (fun _ ↦ rfl)
    (fun _ ↦ U.zero_mem) le_rfl (fun u hu ↦ by rw [hpar u hu, norm_zero, zero_mul])
    (fun u hu ↦ ?_)).mono (by rw [norm_zero, add_zero]) le_rfl (by norm_num) le_rfl
  simp only [_root_.zero_apply, inner_zero_left, _root_.map_zero, add_zero]
  refine mul_norm_sq_le_re_inner_macroscopicCompensator hB hlM (fun v hv ↦ ?_) u hu
  rw [hpar v hv, sub_zero]
  exact hmacro v hv

end LinearPMap
