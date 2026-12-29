import PDEResLib.HyperbolicEquations.SymmetricSystems.Linear.L2.Friedrichs
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.LumerPhillips

/-!
# Generation in `L²`

For a regular symmetric hyperbolic system, the closure of `L` (defined on test functions) generates
a `C₀`-semigroup on `L²(ℝⁿ; ℂᵐ)` with `‖e^{tL}‖ ≤ e^{(n/2 + 1) C t}`.

Proof: Lumer–Phillips (`C0Semigroup.exists_generator_eq_of_re_inner_le`). Dissipativity of the
closure comes from
`re_inner_preOp_le`. For the range condition, a vector orthogonal to `ran(λ − L̄)` is a weak
solution of `(λ − L') V = 0`; Friedrichs' lemma (for the adjoint system) makes it a strong one,
and dissipativity of `L'` forces `V = 0` for `λ` large.
-/

open MeasureTheory

open scoped InnerProductSpace

noncomputable section

namespace HyperbolicEquations.SymmetricSystem

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- Green's formula in `L²`, for test functions. -/
theorem inner_testToLp_op {U V : Sp n → St m} (hU : IsTest U) (hV : IsTest V) :
    ⟪testToLp (IsTest.op S hU), testToLp hV⟫_ℂ =
      ⟪testToLp hU, testToLp (IsTest.op S.adjoint hV)⟫_ℂ := by
  rw [inner_testToLp, inner_testToLp, integral_inner_op S hU hV]

/-- Every element of the test domain is a test function, and `preOp` acts as `L`. -/
theorem exists_test_of_domain (f : S.preOp.domain) :
    ∃ (U : Sp n → St m) (hU : IsTest U), (f : L2 n m) = testToLp hU ∧
      S.preOp f = testToLp (IsTest.op S hU) := by
  obtain ⟨U, hU, hf⟩ := f.property
  refine ⟨U, hU, hf.symm, ?_⟩
  have : f = ⟨testToLp hU, ⟨U, hU, rfl⟩⟩ := Subtype.ext hf.symm
  rw [this, preOp_apply]

/-- Green's formula for `preOp` against a test function. -/
theorem inner_preOp_testToLp (f : S.preOp.domain) {φ : Sp n → St m} (hφ : IsTest φ) :
    ⟪S.preOp f, testToLp hφ⟫_ℂ = ⟪(f : L2 n m), testToLp (IsTest.op S.adjoint hφ)⟫_ℂ := by
  obtain ⟨U, hU, h1, h2⟩ := S.exists_test_of_domain f
  rw [h1, h2, inner_testToLp_op]

/-- A vector orthogonal to all test functions vanishes. -/
theorem eq_zero_of_inner_testToLp {v : L2 n m}
    (h : ∀ (ψ : Sp n → St m) (hψ : IsTest ψ), ⟪testToLp hψ, v⟫_ℂ = 0) : v = 0 := by
  have htop : (testDomain n m).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_testDomain n m)
  rw [Submodule.topologicalClosure_eq_top_iff] at htop
  have hv : v ∈ (testDomain n m)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro u ⟨ψ, hψ, rfl⟩
    exact h ψ hψ
  rw [htop] at hv
  exact (Submodule.mem_bot ℂ).mp hv

/-- The formal adjoint of the formal adjoint acts as `L` on test functions. -/
theorem testToLp_op_adjoint_adjoint {φ : Sp n → St m} (hφ : IsTest φ) :
    testToLp (IsTest.op S.adjoint.adjoint hφ) = testToLp (IsTest.op S hφ) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_testToLp fun ψ hψ ↦ ?_
  rw [inner_sub_right, sub_eq_zero,
    ← inner_conj_symm (testToLp hψ) (testToLp (IsTest.op S hφ)), inner_testToLp_op S hφ hψ,
    inner_conj_symm, inner_testToLp_op S.adjoint hψ hφ]

/-- The pairs satisfying the weak form of `L U = F`. -/
def weakGraph : Set (L2 n m × L2 n m) :=
  {p | ∀ (φ : Sp n → St m) (hφ : IsTest φ),
    ⟪p.2, testToLp hφ⟫_ℂ = ⟪p.1, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ}

/-- `S.weakGraph` is closed. -/
theorem isClosed_weakGraph : IsClosed S.weakGraph := by
  simp only [weakGraph, Set.ofPred_forall]
  exact isClosed_iInter fun φ ↦ isClosed_iInter fun hφ ↦
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)

/-- `(S.preOp.graph.topologicalClosure : Set (L2 n m × L2 n m))` is contained in `S.weakGraph`. -/
theorem topologicalClosure_graph_subset :
    (S.preOp.graph.topologicalClosure : Set (L2 n m × L2 n m)) ⊆ S.weakGraph := by
  rw [Submodule.topologicalClosure_coe]
  refine closure_minimal (fun p hp φ hφ ↦ ?_) S.isClosed_weakGraph
  obtain ⟨f, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp hp
  rw [← h1, ← h2]
  exact S.inner_preOp_testToLp f hφ

/-- `L` on test functions is closable. -/
theorem isClosable_preOp : S.preOp.IsClosable := by
  refine ⟨S.preOp.graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq _ fun x hx hx0 ↦ ?_).symm⟩
  refine eq_zero_of_inner_testToLp fun ψ hψ ↦ ?_
  have h := S.topologicalClosure_graph_subset hx ψ hψ
  rw [hx0, inner_zero_left] at h
  rw [← inner_conj_symm, h, map_zero]

/-- An upper bound for `re ⟪A g, g⟫` passes to the closure of the operator. -/
private theorem re_inner_le_of_mem_graph_closure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : E →ₗ.[ℂ] E) {ω : ℝ}
    (hA : ∀ g : A.domain, RCLike.re ⟪A g, (g : E)⟫_ℂ ≤ ω * ‖(g : E)‖ ^ 2)
    (hcA : A.IsClosable) (g : A.closure.domain) :
    RCLike.re ⟪A.closure g, (g : E)⟫_ℂ ≤ ω * ‖(g : E)‖ ^ 2 := by
  have hp : ((g : E), A.closure g) ∈ A.graph.topologicalClosure := by
    rw [hcA.graph_closure_eq_closure_graph]
    exact A.closure.mem_graph g
  let lhs (p : E × E) := RCLike.re ⟪p.2, p.1⟫_ℂ
  let rhs (p : E × E) := ω * ‖p.1‖ ^ 2
  have hl : Continuous lhs := RCLike.continuous_re.comp (continuous_snd.inner continuous_fst)
  have hr : Continuous rhs := continuous_const.mul (continuous_fst.norm.pow 2)
  have hc : IsClosed {p | lhs p ≤ rhs p} := isClosed_le hl hr
  have hg : (A.graph : Set (E × E)) ⊆ {p | lhs p ≤ rhs p} := by
    intro q hq
    obtain ⟨g, h₁, h₂⟩ := (LinearPMap.mem_graph_iff _).mp hq
    change RCLike.re ⟪q.2, q.1⟫_ℂ ≤ ω * ‖q.1‖ ^ 2
    rw [← h₁, ← h₂]
    exact hA g
  exact closure_minimal hg hc (by simpa only [SetLike.mem_coe, ← Submodule.topologicalClosure_coe]
    using hp)

/-- The closure of `L` is dissipative with rate `rate n C`. -/
theorem re_inner_closure_le {C : ℝ} (hS : S.Regular C) (f : S.preOp.closure.domain) :
    RCLike.re (inner ℂ (S.preOp.closure f) (f : L2 n m)) ≤ rate n C * ‖(f : L2 n m)‖ ^ 2 := by
  exact re_inner_le_of_mem_graph_closure S.preOp (S.re_inner_preOp_le hS) S.isClosable_preOp f

/-- A closed operator `A` with `d ‖x‖ ≤ ‖c x - A x‖` (`d > 0`) has `c - A` of closed range. -/
theorem isClosed_range_sub_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →ₗ.[ℂ] E) (hA : A.IsClosed) (c : ℂ) {d : ℝ} (hd : 0 < d)
    (hlow : ∀ x : A.domain, d * ‖(x : E)‖ ≤ ‖c • (x : E) - A x‖) :
    IsClosed (Set.range fun x : A.domain ↦ c • (x : E) - A x) := by
  set G := A.graph
  have : CompleteSpace G := hA.completeSpace_coe
  let Ψ : G →L[ℂ] E :=
    (c • ContinuousLinearMap.fst ℂ E E - ContinuousLinearMap.snd ℂ E E).comp G.subtypeL
  have hΨ : ∀ p : G, Ψ p = c • (p : E × E).1 - (p : E × E).2 := fun p ↦ rfl
  clear_value Ψ
  have hrange : Set.range Ψ = Set.range fun x : A.domain ↦ c • (x : E) - A x := by
    ext y
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp hp
      exact ⟨x, by rw [hΨ, ← h1, ← h2]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, A.mem_graph x⟩, hΨ _⟩
  set K : ℝ := ‖c‖ / d + 1 + 1 / d
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ p : G, ‖p‖ ≤ (⟨K, hK⟩ : NNReal) * ‖Ψ p‖ := by
    rintro ⟨⟨a, b⟩, hp⟩
    obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp hp
    simp only at h1 h2
    subst h1 h2
    rw [hΨ, ← Submodule.norm_coe, Prod.norm_def]
    change max ‖(x : E)‖ ‖A x‖ ≤ K * _
    set y := c • (x : E) - A x
    have hx : ‖(x : E)‖ ≤ ‖y‖ / d := by
      rw [le_div_iff₀ hd, mul_comm]; exact hlow x
    have hAx : ‖A x‖ ≤ ‖c‖ * ‖(x : E)‖ + ‖y‖ := by
      have he : A x = c • (x : E) - y := by simp [y]
      rw [he, ← norm_smul]
      exact norm_sub_le _ _
    have hK' : K * ‖y‖ = ‖c‖ * (‖y‖ / d) + ‖y‖ + ‖y‖ / d := by
      simp only [K]; ring
    have h4 : 0 ≤ ‖c‖ * (‖y‖ / d) := by positivity
    have h5 : ‖c‖ * ‖(x : E)‖ ≤ ‖c‖ * (‖y‖ / d) := mul_le_mul_of_nonneg_left hx (norm_nonneg c)
    have h6 : 0 ≤ ‖y‖ / d := by positivity
    exact max_le (by linarith [norm_nonneg y]) (by linarith [norm_nonneg y])
  rw [← hrange]
  exact (Ψ.antilipschitz_of_bound hbound).isClosed_range Ψ.uniformContinuous

/-- The lower bound `(λ - ω) ‖x‖ ≤ ‖λ x - L̄ x‖`, from dissipativity. -/
theorem le_norm_smul_sub_closure {C : ℝ} (hS : S.Regular C) (lam : ℝ)
    (x : S.preOp.closure.domain) :
    (lam - rate n C) * ‖(x : L2 n m)‖ ≤ ‖(lam : ℂ) • (x : L2 n m) - S.preOp.closure x‖ := by
  have h1 : RCLike.re ⟪(lam : ℂ) • (x : L2 n m) - S.preOp.closure x, (x : L2 n m)⟫_ℂ =
      lam * ‖(x : L2 n m)‖ ^ 2 - RCLike.re ⟪S.preOp.closure x, (x : L2 n m)⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, map_sub]
    simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
    norm_cast
  have h2 := re_inner_le_norm (𝕜 := ℂ) ((lam : ℂ) • (x : L2 n m) - S.preOp.closure x)
    (x : L2 n m)
  have h3 := S.re_inner_closure_le hS x
  rcases (norm_nonneg (x : L2 n m)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ hpos
    nlinarith

/-- For `λ > rate n ((n + 1) C)`, the range of `λ - L̄` is dense: a vector orthogonal to it is a
weak, hence (Friedrichs) strong, solution of `(λ - L') V = 0`, and `L'` is dissipative. -/
theorem orthogonal_range_smul_sub_closure {C : ℝ} (hS : S.Regular C) {lam : ℝ}
    (hlam : rate n ((n + 1) * C) < lam) :
    (LinearMap.range ((lam : ℂ) • S.preOp.closure.domain.subtype -
      S.preOp.closure.toFun))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro V hV
  have key : ∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪V, testToLp (IsTest.op S.adjoint.adjoint hφ)⟫_ℂ = ⟪(lam : ℂ) • V, testToLp hφ⟫_ℂ := by
    intro φ hφ
    rw [S.testToLp_op_adjoint_adjoint hφ]
    have hx : testToLp hφ ∈ S.preOp.closure.domain :=
      LinearPMap.le_closure S.preOp |>.1 ⟨φ, hφ, rfl⟩
    have hval : S.preOp.closure ⟨testToLp hφ, hx⟩ = testToLp (IsTest.op S hφ) := by
      rw [← S.preOp_apply hφ]
      exact ((LinearPMap.le_closure S.preOp).2 rfl).symm
    have h0 := (Submodule.mem_orthogonal _ _).mp hV _ (LinearMap.mem_range_self _ ⟨_, hx⟩)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Submodule.subtype_apply,
      LinearPMap.toFun_eq_coe, hval] at h0
    rw [inner_sub_left, sub_eq_zero, inner_smul_left] at h0
    rw [inner_smul_left, ← inner_conj_symm, ← h0, map_mul, inner_conj_symm, Complex.conj_conj,
      Complex.conj_ofReal]
  obtain ⟨hVd, hVL⟩ :=
    mem_closure_of_weak S.adjoint hS.adjoint (U := V) (F := (lam : ℂ) • V) key
  have h1 := S.adjoint.re_inner_closure_le hS.adjoint ⟨V, hVd⟩
  change RCLike.re ⟪S.adjoint.preOp.closure ⟨V, hVd⟩, V⟫_ℂ ≤
    rate n ((n + 1) * C) * ‖V‖ ^ 2 at h1
  rw [hVL] at h1
  have h2 : RCLike.re ⟪(lam : ℂ) • V, V⟫_ℂ = lam * ‖V‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
    norm_cast
  rw [h2] at h1
  have h4 : (lam - rate n ((n + 1) * C)) * ‖V‖ ^ 2 ≤ 0 := by linarith
  have h5 : ‖V‖ ^ 2 ≤ 0 := by
    by_contra h
    linarith [mul_pos (sub_pos.mpr hlam) (lt_of_not_ge h)]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h5 (by positivity)))

/-- **Generation in `L²`.** -/
theorem exists_c0Semigroup {C : ℝ} (hS : S.Regular C) :
    ∃ T : C0Semigroup ℂ (L2 n m), T.generator = S.preOp.closure ∧ T.IsBound 1 (rate n C) := by
  have hC := hS.nonneg
  set lam : ℝ := rate n ((n + 1) * C) + 1 with hlam_def
  have hom : rate n C ≤ lam - 1 := by
    simp only [lam, rate, add_sub_cancel_right]
    have : (0 : ℝ) ≤ (n : ℝ) / 2 + 1 := by positivity
    nlinarith [mul_nonneg this (mul_nonneg (Nat.cast_nonneg n) hC)]
  have hlam : rate n C < lam := by linarith
  set T := (lam : ℂ) • S.preOp.closure.domain.subtype - S.preOp.closure.toFun
  have hT : ∀ x, T x = (lam : ℂ) • (x : L2 n m) - S.preOp.closure x := fun x ↦ rfl
  have hcl : IsClosed (LinearMap.range T : Set (L2 n m)) := by
    rw [LinearMap.coe_range]
    have := isClosed_range_sub_of_le S.preOp.closure S.isClosable_preOp.closure_isClosed
      (lam : ℂ) (sub_pos.mpr hlam) (S.le_norm_smul_sub_closure hS lam)
    convert this using 2
    exact funext hT
  have htop : LinearMap.range T = ⊤ := by
    rw [← hcl.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff]
    exact S.orthogonal_range_smul_sub_closure hS (by linarith)
  refine C0Semigroup.exists_generator_eq_of_re_inner_le _ (rate n C) (S.re_inner_closure_le hS) hlam
      fun y ↦ ?_
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.range T)
  exact ⟨x, by rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← hx, hT]; rfl⟩

end HyperbolicEquations.SymmetricSystem
