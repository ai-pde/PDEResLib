import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.HilleYosida
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Lumer–Phillips theorem in Hilbert space

On a Hilbert space `X` over `𝕜`, an operator `A` is **`ω`-dissipative** if
`re ⟪A x, x⟫ ≤ ω ‖x‖²` on `D(A)`. If moreover `λ₀ − A` is onto for one `λ₀ > ω`, then `A` generates
a `C₀`-semigroup with `‖T t‖ ≤ e^{ωt}`. Density of `D(A)` is not assumed: in a Hilbert space it
follows from dissipativity and the range condition.

## Main statements

* `C0Semigroup.exists_generator_eq_of_re_inner_le`: the generation theorem;
* `C0Semigroup.re_inner_generator_le`: conversely, the generator of a semigroup with
  `‖T t‖ ≤ e^{ωt}` is `ω`-dissipative.
-/

open Filter Topology Set RCLike

open scoped InnerProductSpace

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-! ### Consequences of dissipativity -/

section Dissipative

variable {A : X →ₗ.[𝕜] X} {ω : ℝ}

omit [CompleteSpace X] in
/-- `re ⟪r • v, x⟫_𝕜` equals `r * re ⟪v, x⟫_𝕜`. -/
private theorem lp_re_inner_real_smul (r : ℝ) (v x : X) :
    re ⟪r • v, x⟫_𝕜 = r * re ⟪v, x⟫_𝕜 := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul]

omit [CompleteSpace X] in
/-- `(λ − ω) ‖x‖² ≤ re ⟪λ x − A x, x⟫`. -/
private theorem lp_key (hdiss : ∀ x : A.domain, re ⟪A x, (x : X)⟫_𝕜 ≤ ω * ‖(x : X)‖ ^ 2)
    (lam : ℝ) (x : A.domain) :
    (lam - ω) * ‖(x : X)‖ ^ 2 ≤ re ⟪lam • (x : X) - A x, (x : X)⟫_𝕜 := by
  rw [inner_sub_left, map_sub, lp_re_inner_real_smul, inner_self_eq_norm_sq]
  nlinarith [hdiss x]

omit [CompleteSpace X] in
/-- The lower bound `(λ − ω) ‖x‖ ≤ ‖λ x − A x‖`. -/
private theorem lp_lower (hdiss : ∀ x : A.domain, re ⟪A x, (x : X)⟫_𝕜 ≤ ω * ‖(x : X)‖ ^ 2)
    (lam : ℝ) (x : A.domain) : (lam - ω) * ‖(x : X)‖ ≤ ‖lam • (x : X) - A x‖ := by
  have hk := lp_key hdiss lam x
  have hcs := re_inner_le_norm (𝕜 := 𝕜) (lam • (x : X) - A x) (x : X)
  rcases (norm_nonneg (x : X)).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact norm_nonneg _
  · nlinarith

/-- One continuation step: if `λ₁ − A` is onto, so is `λ − A` for `|λ − λ₁| < λ₁ − ω`. -/
private theorem lp_step (hdiss : ∀ x : A.domain, re ⟪A x, (x : X)⟫_𝕜 ≤ ω * ‖(x : X)‖ ^ 2)
    {lam₁ : ℝ} (h₁ : ω < lam₁) (hr₁ : ∀ y : X, ∃ x : A.domain, lam₁ • (x : X) - A x = y)
    {lam : ℝ} (hlam : |lam - lam₁| < lam₁ - ω) :
    ∀ y : X, ∃ x : A.domain, lam • (x : X) - A x = y := by
  choose R hR using hr₁
  have hd : 0 < lam₁ - ω := sub_pos.2 h₁
  have hRlip : ∀ z z' : X, ‖(R z : X) - R z'‖ ≤ ‖z - z'‖ / (lam₁ - ω) := fun z z' ↦ by
    have h := lp_lower hdiss lam₁ (R z - R z')
    have heq : lam₁ • ((R z - R z' : A.domain) : X) - A (R z - R z') = z - z' := by
      calc lam₁ • ((R z - R z' : A.domain) : X) - A (R z - R z')
          = (lam₁ • (R z : X) - A (R z)) - (lam₁ • (R z' : X) - A (R z')) := by
            rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub]; abel
        _ = z - z' := by rw [hR, hR]
    rw [heq, Submodule.coe_sub] at h
    rw [le_div_iff₀ hd]; linarith
  intro y
  set c := lam - lam₁
  set K : ℝ := |c| / (lam₁ - ω)
  have hK0 : 0 ≤ K := div_nonneg (abs_nonneg _) hd.le
  have hK1 : K < 1 := (div_lt_one hd).2 hlam
  let f : X → X := fun z ↦ y - c • (R z : X)
  have hf : ContractingWith ⟨K, hK0⟩ f := by
    refine ⟨by exact_mod_cast hK1, LipschitzWith.of_dist_le_mul fun z z' ↦ ?_⟩
    simp only [dist_eq_norm, f]
    calc ‖y - c • (R z : X) - (y - c • (R z' : X))‖ = |c| * ‖(R z : X) - R z'‖ := by
          rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
      _ ≤ |c| * (‖z - z'‖ / (lam₁ - ω)) := mul_le_mul_of_nonneg_left (hRlip z z') (abs_nonneg _)
      _ = K * ‖z - z'‖ := by simp only [K]; ring
  set z := ContractingWith.fixedPoint f hf
  have hz : f z = z := ContractingWith.fixedPoint_isFixedPt (f := f) hf
  refine ⟨R z, ?_⟩
  have hsplit : lam • (R z : X) - A (R z) = (lam₁ • (R z : X) - A (R z)) + c • (R z : X) := by
    simp only [c, sub_smul]; abel
  rw [hsplit, hR z]
  calc z + c • (R z : X) = (y - c • (R z : X)) + c • (R z : X) := by
        rw [show y - c • (R z : X) = z from hz]
    _ = y := sub_add_cancel _ _

/-- Doubling: if `λ − A` is onto on `(ω, b)`, it is onto on `(ω, 2b − ω)`. -/
private theorem lp_double (hdiss : ∀ x : A.domain, re ⟪A x, (x : X)⟫_𝕜 ≤ ω * ‖(x : X)‖ ^ 2)
    {b : ℝ} (h : ∀ lam, ω < lam → lam < b → ∀ y : X, ∃ x : A.domain, lam • (x : X) - A x = y) :
    ∀ lam, ω < lam → lam < 2 * b - ω → ∀ y : X, ∃ x : A.domain, lam • (x : X) - A x = y := by
  intro lam hlam hlam2
  have h₁ : ω < ((lam + ω) / 2 + b) / 2 := by linarith
  exact lp_step hdiss h₁ (h _ h₁ (by linarith)) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)

/-- Surjectivity of `λ − A` for every `λ > ω`, from one `λ₀ > ω`. -/
private theorem lp_surj (hdiss : ∀ x : A.domain, re ⟪A x, (x : X)⟫_𝕜 ≤ ω * ‖(x : X)‖ ^ 2)
    {lam₀ : ℝ} (hlam₀ : ω < lam₀) (hrange : ∀ y : X, ∃ x : A.domain, lam₀ • (x : X) - A x = y)
    (lam : ℝ) (hlam : ω < lam) : ∀ y : X, ∃ x : A.domain, lam • (x : X) - A x = y := by
  set d := lam₀ - ω
  have hd : 0 < d := sub_pos.2 hlam₀
  have hP : ∀ n : ℕ, ∀ mu, ω < mu → mu < ω + 2 ^ (n + 1) * d →
      ∀ y : X, ∃ x : A.domain, mu • (x : X) - A x = y := by
    intro n
    induction n with
    | zero =>
      intro mu hmu hmu2
      simp only [zero_add, pow_one, d] at hmu2
      exact lp_step hdiss hlam₀ hrange (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
    | succ n ih =>
      intro mu hmu hmu2
      refine lp_double hdiss ih mu hmu ?_
      rw [pow_succ] at hmu2; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((lam - ω) / d) (by norm_num : (1 : ℝ) < 2)
  refine hP n lam hlam ?_
  have h1 : lam - ω < 2 ^ n * d := by rwa [div_lt_iff₀ hd] at hn
  have h2 : (2 : ℝ) ^ n * d ≤ 2 ^ (n + 1) * d := by
    rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  linarith

/-- In a Hilbert space the domain of a dissipative operator with the range condition is dense. -/
private theorem lp_dense (hdiss : ∀ x : A.domain, re ⟪A x, (x : X)⟫_𝕜 ≤ ω * ‖(x : X)‖ ^ 2)
    {lam₀ : ℝ} (hlam₀ : ω < lam₀) (hrange : ∀ y : X, ∃ x : A.domain, lam₀ • (x : X) - A x = y) :
    Dense (A.domain : Set X) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, hx⟩ := hrange y
  have horth : ⟪(x : X), y⟫_𝕜 = 0 := (Submodule.mem_orthogonal _ _).1 hy _ x.2
  have hk := lp_key hdiss lam₀ x
  rw [hx, ← inner_conj_symm, horth, _root_.map_zero, _root_.map_zero] at hk
  have hsq : ‖(x : X)‖ ^ 2 ≤ 0 := by nlinarith
  have hx0 : x = 0 := by
    rw [← Submodule.coe_eq_zero, ← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  rw [← hx, hx0, LinearPMap.map_zero, Submodule.coe_zero, smul_zero, sub_zero]

end Dissipative

/-- **Lumer–Phillips.** An `ω`-dissipative operator with `λ₀ − A` onto for some `λ₀ > ω` generates
a `C₀`-semigroup with `‖T t‖ ≤ e^{ωt}`. -/
theorem exists_generator_eq_of_re_inner_le (A : X →ₗ.[𝕜] X) (ω : ℝ)
    (hdiss : ∀ x : A.domain, re ⟪A x, (x : X)⟫_𝕜 ≤ ω * ‖(x : X)‖ ^ 2) {lam₀ : ℝ}
    (hlam₀ : ω < lam₀) (hrange : ∀ y : X, ∃ x : A.domain, lam₀ • (x : X) - A x = y) :
    ∃ T : C0Semigroup 𝕜 X, T.generator = A ∧ T.IsBound 1 ω :=
  exists_of_resolvent ⟨lp_dense hdiss hlam₀ hrange, fun lam _ x ↦ lp_lower hdiss lam x,
    fun lam hlam ↦ lp_surj hdiss hlam₀ hrange lam hlam⟩

omit [CompleteSpace X] in
/-- The generator of a semigroup with `‖T t‖ ≤ e^{ωt}` is `ω`-dissipative. -/
theorem re_inner_generator_le (T : C0Semigroup 𝕜 X) {ω : ℝ} (hT : T.IsBound 1 ω)
    (x : T.generator.domain) : re ⟪T.generator x, (x : X)⟫_𝕜 ≤ ω * ‖(x : X)‖ ^ 2 := by
  have h1 : Tendsto (fun h : ℝ ↦ re ⟪h⁻¹ • (T h x - x), (x : X)⟫_𝕜) (𝓝[>] 0)
      (𝓝 (re ⟪T.generator x, (x : X)⟫_𝕜)) :=
    (RCLike.continuous_re.tendsto _).comp ((T.hasGenAt_generator x).inner tendsto_const_nhds)
  have hd : HasDerivAt (fun h : ℝ ↦ Real.exp (ω * h)) ω 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ω).exp
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have h2 : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (ω * h) - 1) * ‖(x : X)‖ ^ 2) (𝓝[>] 0)
      (𝓝 (ω * ‖(x : X)‖ ^ 2)) := by
    refine ((hd.mono_left (nhdsWithin_mono _
      (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hh ↦ hh.ne'))).mul_const _).congr
      fun h ↦ ?_
    simp [slope, smul_eq_mul]
  refine le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
  show re ⟪h⁻¹ • (T h x - x), (x : X)⟫_𝕜 ≤ h⁻¹ * (Real.exp (ω * h) - 1) * ‖(x : X)‖ ^ 2
  rw [lp_re_inner_real_smul, inner_sub_left, map_sub, inner_self_eq_norm_sq]
  have hle : re ⟪T h x, (x : X)⟫_𝕜 ≤ Real.exp (ω * h) * ‖(x : X)‖ ^ 2 := by
    refine (re_inner_le_norm _ _).trans ?_
    have := hT.norm_apply_le hh.le (x : X)
    rw [one_mul] at this
    nlinarith [norm_nonneg (x : X)]
  have hinv : 0 ≤ h⁻¹ := inv_nonneg.2 hh.le
  nlinarith

end C0Semigroup
