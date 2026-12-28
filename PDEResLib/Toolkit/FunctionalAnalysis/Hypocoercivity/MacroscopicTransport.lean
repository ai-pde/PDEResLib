import PDEResLib.Toolkit.FunctionalAnalysis.Hypocoercivity.Compensator

/-!
# The compensator of the macroscopic transport `T P`

Let `T : H →ₗ.[𝕜] H` be a closed operator (the transport) and `P` the orthogonal projection onto a
closed subspace `U` (the macroscopic states, the null space of the collision operator). The
macroscopic transport `T P` has domain `{f | P f ∈ D(T)}`; its compensator
`A = (1 + (TP)* (TP))⁻¹ (TP)*` is the operator of the Dolbeault–Mouhot–Schmeiser modified entropy.

## Main definitions

* `LinearPMap.compStarProjection T U`: the operator `T P`.

## Main results

* `LinearPMap.isClosed_compStarProjection`: `T P` is closed when `T` is;
* `LinearPMap.compensator_compStarProjection_mem`: `A f ∈ U`, i.e. `A = P A`;
* under the parity condition `P T P = 0` ((H3) of [DMS15]):
  `LinearPMap.norm_compensator_compStarProjection_le`,
  `LinearPMap.norm_compCompensator_compStarProjection_le` (Lemma 1 of [DMS15]:
  `‖A f‖ ≤ ½ ‖(1 - P) f‖`, `‖T A f‖ ≤ ‖(1 - P) f‖`) and
  `LinearPMap.two_mul_norm_sq_compensator_add_le` (the inequality of [DMS09] §3);
* `LinearPMap.mul_norm_sq_le_re_inner_compensator`: under macroscopic coercivity
  `‖T u‖² ≥ λM ‖u‖²` on `U` ((H2) of [DMS15]), `λM / (1 + λM) ‖P f‖² ≤ re ⟪A T P f, f⟫`.

## Implementation notes

The estimates take the closedness of `T P` (not of `T`) as hypothesis, so that they also apply to
`T' P` with `T' = P_{U^⊥} T`, whose closedness does not follow from that of `T`
(`Hypocoercivity.OffDiagonal`).

[DMS15] obtains `‖A f‖ ≤ ½ ‖(1 - P) f‖` from the equation `‖g‖² + ‖TPg‖² = ⟪(1 - P) f, TPg⟫`;
here the same bound follows from `A (P f) = 0` (`compensator_compStarProjection_starProjection`)
and the general bound `‖A f‖ ≤ ½ ‖f‖`. The macroscopic lower bound is proved without functional
calculus: `w = P f - A T P f` solves `(1 + (TP)* (TP)) w = P f` weakly, and (H2) bounds `w`.

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828, §1.3, Lemma 1.
* [DMS09] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for kinetic equations with
  linear relaxation terms*, C. R. Math. Acad. Sci. Paris 347 (2009) 511–516, §3.
-/

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Definition

variable (T : H →ₗ.[𝕜] H) (U : Submodule 𝕜 H) [U.HasOrthogonalProjection]

/-- The **macroscopic transport** `T P`, with domain `{f | P f ∈ D(T)}`. -/
noncomputable def compStarProjection : H →ₗ.[𝕜] H where
  domain := T.domain.comap (U.starProjection : H →ₗ[𝕜] H)
  toFun := T.toFun.comp ((U.starProjection : H →ₗ[𝕜] H).restrict fun _ hx ↦ hx)

/-- `(T P) x = T (P x)`. -/
theorem compStarProjection_apply (x : (T.compStarProjection U).domain) :
    T.compStarProjection U x = T ⟨U.starProjection x, x.property⟩ :=
  rfl

/-- `x ∈ D(T P)` iff `P x ∈ D(T)`. -/
theorem mem_domain_compStarProjection {x : H} :
    x ∈ (T.compStarProjection U).domain ↔ U.starProjection x ∈ T.domain :=
  Iff.rfl

end Definition

variable {T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H} [U.HasOrthogonalProjection]

omit [U.HasOrthogonalProjection] in
/-- `P` is idempotent. -/
private theorem starProjection_starProjection (U : Submodule 𝕜 H) [U.HasOrthogonalProjection]
    (x : H) : U.starProjection (U.starProjection x) = U.starProjection x :=
  Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)

/-- `(x, y)` is on the graph of `T P` iff `(P x, y)` is on the graph of `T`. -/
theorem mem_graph_compStarProjection_iff {p : H × H} :
    p ∈ (T.compStarProjection U).graph ↔ (U.starProjection p.1, p.2) ∈ T.graph := by
  rw [mem_graph_iff, mem_graph_iff]
  constructor
  · rintro ⟨z, hz, hTz⟩
    exact ⟨⟨U.starProjection z, z.property⟩, by simp [hz], hTz⟩
  · rintro ⟨w, hw, hTw⟩
    have hw' : (w : H) = U.starProjection p.1 := hw
    have hx : U.starProjection p.1 ∈ T.domain := hw' ▸ w.property
    refine ⟨⟨p.1, hx⟩, rfl, ?_⟩
    rw [compStarProjection_apply, ← hTw]
    exact congrArg T (Subtype.ext hw.symm)

/-- `T P` is closed when `T` is. -/
theorem isClosed_compStarProjection (hT : T.IsClosed) : (T.compStarProjection U).IsClosed := by
  have hc : Continuous fun p : H × H ↦ (U.starProjection p.1, p.2) :=
    (U.starProjection.continuous.comp continuous_fst).prodMk continuous_snd
  have : ((T.compStarProjection U).graph : Set (H × H)) =
      (fun p : H × H ↦ (U.starProjection p.1, p.2)) ⁻¹' (T.graph : Set (H × H)) := by
    ext p
    exact mem_graph_compStarProjection_iff
  change _root_.IsClosed ((T.compStarProjection U).graph : Set (H × H))
  rw [this]
  exact hT.preimage hc

/-- `T P` vanishes on `ker P`. -/
theorem compStarProjection_eq_zero (x : (T.compStarProjection U).domain)
    (hx : U.starProjection x = 0) : T.compStarProjection U x = 0 := by
  rw [compStarProjection_apply]
  have : (⟨U.starProjection x, x.property⟩ : T.domain) = 0 := Subtype.ext hx
  rw [this, map_zero]

variable [CompleteSpace H]

/-- The compensator takes values in `U`: `A = P A`. -/
theorem compensator_compStarProjection_mem (hTP : (T.compStarProjection U).IsClosed) (f : H) :
    (T.compStarProjection U).compensator f ∈ U := by
  set S := T.compStarProjection U
  set g := S.compensator f
  have hg := compensator_mem_domain hTP f
  have h0 : U.starProjection (g - U.starProjection g) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff U).2 (U.sub_starProjection_mem_orthogonal g)
  have hφ : g - U.starProjection g ∈ S.domain := by
    change U.starProjection (g - U.starProjection g) ∈ T.domain
    rw [h0]
    exact T.domain.zero_mem
  have hSφ : S ⟨g - U.starProjection g, hφ⟩ = 0 :=
    compStarProjection_eq_zero _ h0
  have h := inner_compensator_add_inner_eq (S := S) f ⟨g - U.starProjection g, hφ⟩
  rw [hSφ, inner_zero_right, inner_zero_right, add_zero] at h
  have h1 : ⟪U.starProjection g, g - U.starProjection g⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal (U.starProjection_apply_mem g)
      (U.sub_starProjection_mem_orthogonal g)
  have hn : ⟪g - U.starProjection g, g - U.starProjection g⟫_𝕜 = 0 := by
    rw [inner_sub_left, h, h1, sub_zero]
  have : g - U.starProjection g = 0 := inner_self_eq_zero.1 hn
  rw [sub_eq_zero] at this
  rw [this]
  exact U.starProjection_apply_mem g

omit [CompleteSpace H] in
/-- Under the parity condition `P T P = 0`, `P (T P g) = 0` for every `g`. -/
private theorem starProjection_compStarProjection_eq_zero
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0)
    (x : (T.compStarProjection U).domain) :
    U.starProjection (T.compStarProjection U x) = 0 :=
  hpar ⟨U.starProjection x, x.property⟩ (U.starProjection_apply_mem _)

/-- Under the parity condition, the compensator vanishes on macroscopic states: `A P = 0`. -/
theorem compensator_compStarProjection_starProjection (hTP : (T.compStarProjection U).IsClosed)
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0) (f : H) :
    (T.compStarProjection U).compensator (U.starProjection f) = 0 := by
  have h := eq_compensator_apply hTP (f := U.starProjection f) 0 fun φ ↦ by
    rw [Submodule.coe_zero, inner_zero_left, map_zero, inner_zero_left, zero_add,
      U.inner_starProjection_left_eq_right, starProjection_compStarProjection_eq_zero hpar,
      inner_zero_right]
  exact h.symm

/-- Under the parity condition, `A f = A ((1 - P) f)`. -/
theorem compensator_compStarProjection_eq (hTP : (T.compStarProjection U).IsClosed)
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0) (f : H) :
    (T.compStarProjection U).compensator f =
      (T.compStarProjection U).compensator (f - U.starProjection f) := by
  rw [ContinuousLinearMap.map_sub, compensator_compStarProjection_starProjection hTP hpar,
    sub_zero]

/-- **[DMS15] Lemma 1, first bound**: `‖A f‖ ≤ ½ ‖(1 - P) f‖`. -/
theorem norm_compensator_compStarProjection_le (hTP : (T.compStarProjection U).IsClosed)
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0) (f : H) :
    ‖(T.compStarProjection U).compensator f‖ ≤ 1 / 2 * ‖f - U.starProjection f‖ := by
  rw [compensator_compStarProjection_eq hTP hpar]
  exact norm_compensator_apply_le hTP _

/-- **[DMS15] Lemma 1, second bound**: `‖T P A f‖ ≤ ‖(1 - P) f‖`. -/
theorem norm_compCompensator_compStarProjection_le (hTP : (T.compStarProjection U).IsClosed)
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0) (f : H) :
    ‖(T.compStarProjection U).compCompensator f‖ ≤ ‖f - U.starProjection f‖ := by
  have he : (T.compStarProjection U).compCompensator f =
      (T.compStarProjection U).compCompensator (f - U.starProjection f) := by
    rw [ContinuousLinearMap.map_sub,
      ← apply_compensator_eq_compCompensator hTP (U.starProjection f)]
    have h0 := compensator_compStarProjection_starProjection hTP hpar f
    have : (⟨_, compensator_mem_domain hTP (U.starProjection f)⟩ :
        (T.compStarProjection U).domain) = 0 := Subtype.ext h0
    rw [this, map_zero, sub_zero]
  rw [he]
  exact norm_compCompensator_apply_le hTP _

/-- **The [DMS09] inequality** `2 ‖A f‖² + ‖T P A f‖² ≤ ‖(1 - P) f‖²`. -/
theorem two_mul_norm_sq_compensator_add_le (hTP : (T.compStarProjection U).IsClosed)
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0) (f : H) :
    2 * ‖(T.compStarProjection U).compensator f‖ ^ 2 +
      ‖(T.compStarProjection U).compCompensator f‖ ^ 2 ≤ ‖f - U.starProjection f‖ ^ 2 := by
  set S := T.compStarProjection U
  set f' := f - U.starProjection f
  have he : S.compensator f = S.compensator f' := compensator_compStarProjection_eq hTP hpar f
  have he' : S.compCompensator f = S.compCompensator f' := by
    rw [← apply_compensator_eq_compCompensator hTP, ← apply_compensator_eq_compCompensator hTP]
    exact congrArg S (Subtype.ext he)
  have h := norm_sq_compensator_add_norm_sq_eq hTP f'
  rw [he, he']
  set y := S.compCompensator f'
  have hcs : RCLike.re ⟪f', y⟫_𝕜 ≤ ‖f'‖ * ‖y‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm f' y)
  nlinarith [sq_nonneg (‖f'‖ - ‖y‖)]

/-- The compensator takes values in the domain of the transport. -/
theorem compensator_compStarProjection_mem_domain (hTP : (T.compStarProjection U).IsClosed)
    (f : H) :
    (T.compStarProjection U).compensator f ∈ T.domain := by
  have h := compensator_mem_domain hTP f
  rwa [mem_domain_compStarProjection,
    Submodule.starProjection_eq_self_iff.2 (compensator_compStarProjection_mem hTP f)] at h

/-- `T (A f) = (T P A) f`. -/
theorem apply_compensator_compStarProjection (hTP : (T.compStarProjection U).IsClosed) (f : H) :
    T ⟨(T.compStarProjection U).compensator f, compensator_compStarProjection_mem_domain hTP f⟩ =
      (T.compStarProjection U).compCompensator f := by
  rw [← apply_compensator_eq_compCompensator hTP, compStarProjection_apply]
  exact congrArg T (Subtype.ext
    (Submodule.starProjection_eq_self_iff.2 (compensator_compStarProjection_mem hTP f)).symm)

/-- **Macroscopic coercivity of the compensator** ([DMS15] §1.3): if `‖T u‖² ≥ λM ‖u‖²` for
`u ∈ U ∩ D(T)`, then `λM / (1 + λM) ‖P x‖² ≤ re ⟪A (T P x), x⟫` for `x` with `P x ∈ D(T)`. -/
theorem mul_norm_sq_le_re_inner_compensator (hTP : (T.compStarProjection U).IsClosed) {lM : ℝ}
    (hlM : 0 ≤ lM)
    (hmacro : ∀ u : T.domain, (u : H) ∈ U → lM * ‖(u : H)‖ ^ 2 ≤ ‖T u‖ ^ 2)
    (x : (T.compStarProjection U).domain) :
    lM / (1 + lM) * ‖U.starProjection x‖ ^ 2 ≤
      RCLike.re ⟪(T.compStarProjection U).compensator (T.compStarProjection U x), (x : H)⟫_𝕜 := by
  obtain ⟨x, hx⟩ := x
  set S := T.compStarProjection U
  set y : S.domain := ⟨x, hx⟩
  -- `u = P x` as an element of `D(S)`
  have hu : U.starProjection (x : H) ∈ S.domain := by
    rw [mem_domain_compStarProjection, starProjection_starProjection U]; exact hx
  set u : S.domain := ⟨U.starProjection x, hu⟩
  have hSu : S u = S y := by
    rw [compStarProjection_apply, compStarProjection_apply]
    exact congrArg T (Subtype.ext (starProjection_starProjection U _))
  set g : S.domain := ⟨S.compensator (S y), compensator_mem_domain hTP _⟩
  have hgU : (g : H) ∈ U := compensator_compStarProjection_mem hTP _
  set w : S.domain := u - g
  -- the weak equation of `w`
  have hw : ∀ φ : S.domain, ⟪(w : H), (φ : H)⟫_𝕜 + ⟪S w, S φ⟫_𝕜 = ⟪(u : H), (φ : H)⟫_𝕜 := by
    intro φ
    have h1 := inner_compensator_add_inner_eq (S y) φ
    have hSg : S g = S.compCompensator (S y) := apply_compensator_eq_compCompensator hTP _
    rw [Submodule.coe_sub, map_sub, inner_sub_left, inner_sub_left, hSu, hSg]
    linear_combination -h1
  have hwU : (w : H) ∈ U := U.sub_mem (U.starProjection_apply_mem _) hgU
  -- the energy identity `‖w‖² + ‖S w‖² = re ⟪u, w⟫`
  have hE : ‖(w : H)‖ ^ 2 + ‖S w‖ ^ 2 = RCLike.re ⟪(u : H), (w : H)⟫_𝕜 := by
    have h := congrArg RCLike.re (hw w)
    rw [AddMonoidHom.map_add RCLike.re, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    exact h
  -- macroscopic coercivity on `w`
  have hcoer : lM * ‖(w : H)‖ ^ 2 ≤ ‖S w‖ ^ 2 := by
    have hPw : U.starProjection (w : H) = w := Submodule.starProjection_eq_self_iff.2 hwU
    have hwT : (w : H) ∈ T.domain := by
      have h := w.property
      change U.starProjection (w : H) ∈ T.domain at h
      rwa [hPw] at h
    have hSw : S w = T ⟨w, hwT⟩ := by
      rw [compStarProjection_apply]
      exact congrArg T (Subtype.ext hPw)
    rw [hSw]
    exact hmacro ⟨w, hwT⟩ hwU
  set R := RCLike.re ⟪(u : H), (w : H)⟫_𝕜
  set a := ‖(u : H)‖
  set b := ‖(w : H)‖
  have hcs : R ≤ a * b := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h1 : (1 + lM) * b ^ 2 ≤ R := by nlinarith
  have hRb : (1 + lM) * R ≤ a ^ 2 := by
    rcases (norm_nonneg (w : H)).eq_or_lt with hb | hb
    · have hb0 : b = 0 := hb.symm
      have : R ≤ 0 := by rw [hb0, mul_zero] at hcs; exact hcs
      nlinarith [sq_nonneg a]
    · have hcb : (1 + lM) * b ≤ a := by nlinarith
      nlinarith [norm_nonneg (u : H)]
  -- `re ⟪g, x⟫ = ‖u‖² - R`
  have hgx : RCLike.re ⟪(g : H), (x : H)⟫_𝕜 = a ^ 2 - R := by
    have hPg : U.starProjection (g : H) = g := Submodule.starProjection_eq_self_iff.2 hgU
    have e1 : ⟪(g : H), (x : H)⟫_𝕜 = ⟪(g : H), (u : H)⟫_𝕜 := by
      calc ⟪(g : H), (x : H)⟫_𝕜 = ⟪U.starProjection (g : H), (x : H)⟫_𝕜 := by rw [hPg]
        _ = ⟪(g : H), U.starProjection (x : H)⟫_𝕜 := U.inner_starProjection_left_eq_right _ _
    have e2 : (g : H) = (u : H) - (w : H) := by
      simp only [w, Submodule.coe_sub, sub_sub_cancel]
    rw [e1, e2, inner_sub_left, AddMonoidHom.map_sub (@RCLike.re 𝕜 _), inner_self_eq_norm_sq,
      inner_re_symm]
  change lM / (1 + lM) * a ^ 2 ≤ RCLike.re ⟪(g : H), (x : H)⟫_𝕜
  rw [hgx]
  have h1 : 0 < 1 + lM := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h1]
  nlinarith

end LinearPMap
