import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Compact
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.K5Bridge
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Radialize.Commute
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Radialize.Norm
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Resolvent

/-!
# The range condition for `L_E` in `X^{2k}_{ℂ,η}` (inputs of `range_closure_LE`)

* `isClosable_of_re_inner_le`, `exists_closure_smul_sub_eq` (abstract): a densely defined
  quasi-dissipative operator `A` (`Re⟨Ax, x⟩ ≤ ω‖x‖²`) on a Hilbert space is closable, and if
  `(λ − A)(D(A))` is dense for some `λ > ω` then `λ − Ā` is onto (`‖(λ − A)x‖ ≥ (λ − ω)‖x‖`, so
  approximate solutions converge and the limit lies in the graph of `Ā`).
* `xNormSq_le_hkNormSq`: on test fields, `‖W‖²_{X^{2k}_η} ≲ ‖W‖²_{H^{2k}_{⟨X⟩^{η+4k}}}` (the K5
  space at level `2k` with the weight `⟨X⟩^{η+4k}` (`ContinuousWeight.bracketRpow`) embeds in
  `X^{2k}_η`; `φ₁ ≲ ⟨X⟩`).
* `exists_test_resolvent_approx`: approximate solutions of `(λ − L_E)U = V` by test functions in
  `H^{2k}_{⟨X⟩^{η+4k}}` (K5 generation: `R(λ)V` lies in the closure of `L_E` on test functions);
* `exists_radial_resolvent_approx`: the same with radial `W`, by the rotation average
  (`Radialize/`: Haar measure on `O(3)`, commutation with `L_E`, boundedness in `Hᵏ_w`).
* `denseRange_smul_sub_LE`: density of `(λ − L_E)(radial test fields)` in `X^{2k}_{ℂ,η}`, from the
  previous two.
-/

open Real Set MeasureTheory Filter Topology TopologicalSpace Distributions
open PDEResLib (bracket bracket_pos continuous_bracket_rpow one_le_bracket ContinuousWeight
  WeightedWkpSpace)
open PDEResLib.WeightedWkpSpace (ofTestFunction testFunctionToWeightedWkpSpace)
open HyperbolicEquations (hkNormSq)
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

/-! ### Abstract: closability and the range of `λ − Ā` -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A densely defined quasi-dissipative operator is closable. -/
theorem isClosable_of_re_inner_le (A : E →ₗ.[ℂ] E) (hdense : Dense (A.domain : Set E)) {om : ℝ}
    (hd : ∀ x : A.domain, RCLike.re ⟪A x, (x : E)⟫_ℂ ≤ om * ‖(x : E)‖ ^ 2) : A.IsClosable := by
  set g := A.graph.topologicalClosure
  have hg : ∀ (q : E × E) (_hq : q ∈ g) (_hq' : q.fst = 0), q.snd = 0 := by
    intro q hq hq1
    -- `Re⟨q.2, z⟩ ≤ 0` for `z ∈ D(A)`
    have key : ∀ z : A.domain, RCLike.re ⟪q.2, (z : E)⟫_ℂ ≤ 0 := by
      intro z
      have hstep : ∀ t : ℝ, 0 < t → t * RCLike.re ⟪q.2, (z : E)⟫_ℂ ≤
          om * ‖(z : E)‖ ^ 2 - RCLike.re ⟪A z, (z : E)⟫_ℂ := by
        intro t ht
        have hS : IsClosed {p : E × E | RCLike.re ⟪A z + (t : ℂ) • p.2, (z : E) + (t : ℂ) • p.1⟫_ℂ
            ≤ om * ‖(z : E) + (t : ℂ) • p.1‖ ^ 2} :=
          isClosed_le (RCLike.continuous_re.comp ((continuous_const.add
            (continuous_const.smul continuous_snd)).inner (continuous_const.add
              (continuous_const.smul continuous_fst))))
            (continuous_const.mul ((continuous_const.add
              (continuous_const.smul continuous_fst)).norm.pow 2))
        have hsub : (A.graph : Set (E × E)) ⊆ {p : E × E | RCLike.re ⟪A z + (t : ℂ) • p.2,
            (z : E) + (t : ℂ) • p.1⟫_ℂ ≤ om * ‖(z : E) + (t : ℂ) • p.1‖ ^ 2} := by
          intro p hp
          obtain ⟨y, hy1, hy2⟩ := (A.mem_graph_iff).1 hp
          have := hd (z + (t : ℂ) • y)
          rw [LinearPMap.map_add, LinearPMap.map_smul] at this
          simp only [Set.mem_setOf_eq]
          rw [← hy1, ← hy2]
          simpa using this
        have hq' : q ∈ closure (A.graph : Set (E × E)) := by
          rw [← Submodule.topologicalClosure_coe]; exact hq
        have h1 := closure_minimal hsub hS hq'
        simp only [Set.mem_setOf_eq, hq1, smul_zero, add_zero] at h1
        rw [inner_add_left, map_add, inner_smul_left, Complex.conj_ofReal] at h1
        simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h1 ⊢
        linarith
      by_contra hpos
      push Not at hpos
      set c := om * ‖(z : E)‖ ^ 2 - RCLike.re ⟪A z, (z : E)⟫_ℂ
      have := hstep ((|c| + 1) / RCLike.re ⟪q.2, (z : E)⟫_ℂ) (by positivity)
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith [le_abs_self c]
    have hall : ∀ z : E, RCLike.re ⟪q.2, z⟫_ℂ ≤ 0 := fun z =>
      hdense.induction (P := fun z => RCLike.re ⟪q.2, z⟫_ℂ ≤ 0) (fun z hz => key ⟨z, hz⟩)
        (isClosed_le (RCLike.continuous_re.comp (continuous_const.inner continuous_id))
          continuous_const) z
    have := hall q.2
    rw [inner_self_eq_norm_sq] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm this (sq_nonneg _)))
  exact ⟨g.toLinearPMap, (Submodule.toLinearPMap_graph_eq g hg).symm⟩

omit [CompleteSpace E] in
/-- If `∀ x : A.domain, RCLike.re ⟪A x, (x : E)⟫_ℂ ≤ om * ‖(x : E)‖ ^ 2` and `om < lam`, then the
norm of `(x : E)` is bounded above by `(lam - om)⁻¹ * ‖lam • (x : E) - A x‖`. -/
theorem norm_le_of_re_inner_le (A : E →ₗ.[ℂ] E) {om : ℝ}
    (hd : ∀ x : A.domain, RCLike.re ⟪A x, (x : E)⟫_ℂ ≤ om * ‖(x : E)‖ ^ 2) {lam : ℝ}
    (hlam : om < lam) (x : A.domain) :
    ‖(x : E)‖ ≤ (lam - om)⁻¹ * ‖lam • (x : E) - A x‖ := by
  have h1 : (lam - om) * ‖(x : E)‖ ^ 2 ≤ ‖lam • (x : E) - A x‖ * ‖(x : E)‖ := by
    have h2 : RCLike.re ⟪lam • (x : E) - A x, (x : E)⟫_ℂ =
        lam * ‖(x : E)‖ ^ 2 - RCLike.re ⟪A x, (x : E)⟫_ℂ := by
      rw [inner_sub_left, map_sub, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
      simp only [RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    have h3 := (RCLike.re_le_norm (⟪lam • (x : E) - A x, (x : E)⟫_ℂ)).trans
      (norm_inner_le_norm _ _)
    nlinarith [hd x]
  rw [le_inv_mul_iff₀ (by linarith)]
  rcases (norm_nonneg (x : E)).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · nlinarith

/-- **Range of `λ − Ā`**: dense range of `λ − A` on `D(A)` gives `λ − Ā` onto. -/
theorem exists_closure_smul_sub_eq (A : E →ₗ.[ℂ] E) (hdense : Dense (A.domain : Set E))
    {om : ℝ} (hd : ∀ x : A.domain, RCLike.re ⟪A x, (x : E)⟫_ℂ ≤ om * ‖(x : E)‖ ^ 2) {lam : ℝ}
    (hlam : om < lam) (hran : DenseRange fun x : A.domain => lam • (x : E) - A x) (y : E) :
    ∃ x : A.closure.domain, lam • (x : E) - A.closure x = y := by
  have hcl := isClosable_of_re_inner_le A hdense hd
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hran y)
  choose z hz using hu
  set f : ℕ → E := fun n => (z n : E)
  have hlin : ∀ n m, lam • (f n - f m) - A (z n - z m) =
      (lam • (z n : E) - A (z n)) - (lam • (z m : E) - A (z m)) := by
    intro n m; rw [LinearPMap.map_sub]; simp only [f, smul_sub]; abel
  have hbd : ∀ n m, ‖f n - f m‖ ≤ (lam - om)⁻¹ *
      ‖(lam • (z n : E) - A (z n)) - (lam • (z m : E) - A (z m))‖ := by
    intro n m
    have := norm_le_of_re_inner_le A hd hlam (z n - z m)
    simp only [Submodule.coe_sub] at this
    rwa [← hlin]
  have hconv : Tendsto (fun n => lam • (z n : E) - A (z n)) atTop (𝓝 y) := by
    have : (fun n => lam • (z n : E) - A (z n)) = fun n => u n := funext fun n => hz n
    rw [this]; exact hlim
  have hpos : 0 < lam - om := by linarith
  have hcf : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hconv.cauchySeq (ε * (lam - om)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hN m hm n hn
    rw [dist_eq_norm] at h1
    calc ‖f m - f n‖ ≤ (lam - om)⁻¹ * ‖(lam • (z m : E) - A (z m)) -
          (lam • (z n : E) - A (z n))‖ := hbd m n
      _ < (lam - om)⁻¹ * (ε * (lam - om)) := mul_lt_mul_of_pos_left h1 (inv_pos.2 hpos)
      _ = ε := by field_simp
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcf
  have hAz : Tendsto (fun n => A (z n)) atTop (𝓝 (lam • x - y)) := by
    have : (fun n => A (z n)) = fun n => lam • f n - (lam • (z n : E) - A (z n)) := by
      funext n; simp [f]
    rw [this]
    exact (hx.const_smul lam).sub hconv
  have hmem : (x, lam • x - y) ∈ A.graph.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto (hx.prodMk_nhds hAz)
      (Eventually.of_forall fun n => (A.mem_graph_iff).2 ⟨z n, rfl, rfl⟩)
  rw [hcl.graph_closure_eq_closure_graph] at hmem
  obtain ⟨x', hx1, hx2⟩ := (A.closure.mem_graph_iff).1 hmem
  refine ⟨x', ?_⟩
  rw [hx2, hx1]
  simp

/-- **Approximate resolvent solutions** (abstract): if the closure of `A` generates a
`C₀`-semigroup of growth bound `ω < λ`, then `(λ − A)(D(A))` is dense: every `y` is within `ε` of
some `λx − Ax`, `x ∈ D(A)`. (`u = R(λ)y` lies in the domain of the closure, so `(u, Āu)` is a limit
of `(x, Ax)`.) -/
theorem exists_norm_smul_sub_apply_sub_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {T : C0Semigroup ℂ X} {A : X →ₗ.[ℂ] X} (hgen : T.generator = A.closure)
    {M om : ℝ} (hT : T.IsBound M om) {lam : ℝ} (hlam : om < lam) (y : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : A.domain, ‖(lam : ℂ) • (x : X) - A x - y‖ < ε := by
  set u := T.resolvent lam y
  have hu : u ∈ T.generator.domain := C0Semigroup.resolvent_mem_domain hT hlam y
  have hres : lam • u - T.generator ⟨u, hu⟩ = y :=
    C0Semigroup.smul_sub_generator_resolvent hT hlam y
  have hmem : (u, T.generator ⟨u, hu⟩) ∈ closure (A.graph : Set (X × X)) := by
    have hG : T.generator.graph = A.closure.graph := by rw [hgen]
    have hg : (u, T.generator ⟨u, hu⟩) ∈ A.closure.graph := hG ▸ T.generator.mem_graph ⟨u, hu⟩
    by_cases hcl : A.IsClosable
    · rw [← hcl.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
        Submodule.topologicalClosure_coe] at hg
      exact hg
    · rw [LinearPMap.closure_def' hcl] at hg
      exact subset_closure hg
  set ε' := ε / (|lam| + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.1 hmem ε' hε'
  obtain ⟨x, hx1, hx2⟩ := (A.mem_graph_iff).1 hp
  refine ⟨x, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, ← hx1, ← hx2, dist_eq_norm, dist_eq_norm] at hdist
  have e : (lam : ℂ) • (x : X) - A x - y =
      (lam : ℂ) • ((x : X) - u) - (A x - T.generator ⟨u, hu⟩) := by
    rw [← hres, smul_sub]
    simp only [Complex.coe_smul]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (x : X),
    norm_sub_rev (A x)]
  have h1 := mul_le_mul_of_nonneg_left hdist.1.le (abs_nonneg lam)
  calc |lam| * ‖u - (x : X)‖ + ‖T.generator ⟨u, hu⟩ - A x‖ < |lam| * ε' + ε' :=
        add_lt_add_of_le_of_lt h1 hdist.2
    _ = ε := by simp only [ε']; field_simp

end Abstract

/-! ### The embedding `H^{2k}_{⟨X⟩^{η+4k}} ⊂ X^{2k}_η` -/

section Embedding

/-- The tuple `(e_{d 0}, …, e_{d (j-1)})` of coordinate vectors of `ℝ³`. -/
local notation "𝐞[" d "]" => fun l => EuclideanSpace.single ((d : Fin _ → Fin 3) l) (1 : ℝ)

variable (P : ImplodingProfile)

/-- On test fields, `‖W‖²_{X^{2k}_η} ≤ C ‖W‖²_{H^{2k}_{⟨X⟩^{η+4k}}}`. -/
theorem exists_xNormSq_le_hkNormSq {χ : R3 → ℝ} (w : Phi1Weight P χ) (η ϖ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : R3 → St5, IsTestField W →
      xNormSq w.field η ϖ (2 * k) W ≤
        C * hkNormSq (2 * k) (ContinuousWeight.bracketRpow R3 (η + 4 * k)) W := by
  obtain ⟨ι, hι, d, hd⟩ := exists_lapIter_eq_sum k
  obtain ⟨c, K, hc, hcK⟩ := w.comparable
  have hK : 0 ≤ K := by
    have h := (hcK 0).2
    have := w.field_pos 0
    have := bracket_pos (0 : R3)
    by_contra hneg
    push Not at hneg
    nlinarith
  set N : ℝ := (Fintype.card ι : ℝ)
  set w' := ContinuousWeight.bracketRpow R3 (η + 4 * k)
  have hw' : ∀ X, w' X = bracket X ^ (η + 4 * k) := fun X => rfl
  refine ⟨3 / 2 * K ^ (4 * k) * N * N + 3 / 2 * |ϖ|, by positivity, fun W hW => ?_⟩
  have hH := HyperbolicEquations.SymmetricSystem.hkNormSq_nonneg' (2 * k) w' W
  have hint : ∀ {r : ℕ} (i : Fin r → Fin 3),
      Integrable fun X => w' X * ‖iteratedFDeriv ℝ r W X 𝐞[i]‖ ^ 2 := fun {r} i =>
    HyperbolicEquations.SymmetricSystem.integrable_weight_mul_norm_sq w'
      (HyperbolicEquations.continuous_iteratedFDeriv_apply (contDiff_infty.1 hW.1 r) 𝐞[i])
      (HyperbolicEquations.hasCompactSupport_iteratedFDeriv_apply hW.2 r 𝐞[i])
  rw [xNormSq, re_xInner_two_mul _ _ _ hk, re_topInner_even, re_l2Inner_self]
  -- the top-order part
  have hi : ∀ i, Integrable fun X => w' X * ‖iteratedFDeriv ℝ (2 * k) W X 𝐞[d i]‖ ^ 2 :=
    fun i => hint (d i)
  have hl := contDiff_lapIter k hW.1
  have hlc := hasCompactSupport_lapIter k hW.2
  have hT : ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ η * wNormSq (lapIter k W X) ≤
      3 / 2 * K ^ (4 * k) * N * N * hkNormSq (2 * k) w' W := by
    calc ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ η * wNormSq (lapIter k W X)
        ≤ ∫ X, 3 / 2 * K ^ (4 * k) * N * ∑ i, w' X * ‖iteratedFDeriv ℝ (2 * k) W X 𝐞[d i]‖ ^ 2 := by
          refine integral_mono (integrable_of_test (((w.contDiff_field'.continuous.pow _).mul
            (continuous_bracket_rpow _)).mul
              (LinearStability.continuous_wNormSq' hl.continuous)) hlc
              fun X h0 => by simp [h0, wNormSq])
            ((integrable_finsetSum _ fun i _ => hi i).const_mul _) fun X => ?_
          have hj := bracket_pos X
          have h1 : w.field X ^ (2 * (2 * k)) ≤ K ^ (4 * k) * bracket X ^ (4 * k) := by
            rw [show 2 * (2 * k) = 4 * k by ring, ← mul_pow]
            exact pow_le_pow_left₀ (w.field_pos X).le (hcK X).2 _
          have h2 : wNormSq (lapIter k W X) ≤
              3 / 2 * (N * ∑ i, ‖iteratedFDeriv ℝ (2 * k) W X 𝐞[d i]‖ ^ 2) := by
            refine (wNormSq_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            rw [hd W (contDiff_infty.1 hW.1 (2 * k)) X]
            refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
            have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
              (f := fun i => ‖iteratedFDeriv ℝ (2 * k) W X 𝐞[d i]‖)
            simpa [N] using this
          have h3 : bracket X ^ (4 * k) * bracket X ^ η = w' X := by
            rw [hw', Real.rpow_add hj, ← Real.rpow_natCast]; push_cast; ring
          have hS : 0 ≤ ∑ i, ‖iteratedFDeriv ℝ (2 * k) W X 𝐞[d i]‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hp : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos hj _).le
          calc w.field X ^ (2 * (2 * k)) * bracket X ^ η * wNormSq (lapIter k W X)
              ≤ (K ^ (4 * k) * bracket X ^ (4 * k)) * bracket X ^ η *
                  (3 / 2 * (N * ∑ i, ‖iteratedFDeriv ℝ (2 * k) W X 𝐞[d i]‖ ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 hp) h2 (wNormSq_nonneg _)
                  (by positivity)
            _ = 3 / 2 * K ^ (4 * k) * N * ((bracket X ^ (4 * k) * bracket X ^ η) *
                  ∑ i, ‖iteratedFDeriv ℝ (2 * k) W X 𝐞[d i]‖ ^ 2) := by ring
            _ = _ := by rw [h3, Finset.mul_sum]
      _ = 3 / 2 * K ^ (4 * k) * N * ∑ i, ∫ X, w' X * ‖iteratedFDeriv ℝ (2 * k) W X 𝐞[d i]‖ ^ 2 := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
      _ ≤ 3 / 2 * K ^ (4 * k) * N * ∑ _i : ι, hkNormSq (2 * k) w' W := by
          gcongr with i
          exact HyperbolicEquations.SymmetricSystem.integral_le_hkNormSq le_rfl w' (d i) W
      _ = _ := by simp [N]; ring
  -- the `L²` part
  have hL : ∫ X, bracket X ^ η * wNormSq (W X) ≤ 3 / 2 * hkNormSq (2 * k) w' W := by
    have h0 := HyperbolicEquations.SymmetricSystem.integral_le_hkNormSq (Nat.zero_le (2 * k)) w'
      (Fin.elim0 : Fin 0 → Fin 3) W
    refine (integral_mono (integrable_of_test ((continuous_bracket_rpow _).mul
      (LinearStability.continuous_wNormSq' hW.1.continuous)) hW.2 fun X h0 => by simp [h0, wNormSq])
      ((hint (Fin.elim0 : Fin 0 → Fin 3)).const_mul (3 / 2)) fun X => ?_).trans ?_
    · simp only [iteratedFDeriv_zero_apply]
      show bracket X ^ η * wNormSq (W X) ≤ 3 / 2 * (w' X * ‖W X‖ ^ 2)
      have hj := bracket_pos X
      have h1 : bracket X ^ η ≤ w' X := by
        rw [hw']
        exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by
          have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
      have h2 := wNormSq_le (W X)
      have h3 := (Real.rpow_pos_of_pos hj η).le
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3 / 2 * ‖W X‖ ^ 2)
      nlinarith
    · rw [integral_const_mul]
      linarith
  have hL0 : 0 ≤ ∫ X, bracket X ^ η * wNormSq (W X) := l2_density_nonneg η W
  have : ϖ * ∫ X, bracket X ^ η * wNormSq (W X) ≤ |ϖ| * (3 / 2 * hkNormSq (2 * k) w' W) :=
    (mul_le_mul_of_nonneg_right (le_abs_self ϖ) hL0).trans
      (mul_le_mul_of_nonneg_left hL (abs_nonneg _))
  nlinarith

end Embedding

/-! ### Density of `(λ − L_E)(radial test fields)` -/

section Density

variable (P : ImplodingProfile)

/-- **Approximate resolvent solutions by test functions** (abstract form): if a `C₀`-semigroup on
`Hᵐ_w` is generated by the closure of `L_E` on test functions, then for `λ` above its growth bound
every test function `V` is approximated by `(λ − L_E)U` with `U` a test function. (`u = R(λ)V`
lies in the domain of the closure, so `(u, L̄_E u)` is a limit of `(U, L_E U)`.) -/
theorem exists_test_resolvent_approx_of {m : ℕ} {w : ContinuousWeight (⊤ : Opens R3)} {M om : ℝ}
    (T : C0Semigroup ℂ (WeightedWkpSpace (volume : Measure R3) w 2 m St5))
    (hgen : T.generator = ((LEsys P).preOpHk m w).closure) (hT : T.IsBound M om) {lam : ℝ}
    (hlam' : om < lam) (V : 𝓓((⊤ : Opens R3), St5)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : 𝓓((⊤ : Opens R3), St5), hkNormSq m w
      (fun X => (lam : ℂ) • (U : R3 → St5) X - LE P U X - (V : R3 → St5) X) ≤ δ := by
  set ι := testFunctionToWeightedWkpSpace ℂ (volume : Measure R3) w 2 m St5
  obtain ⟨x, hx⟩ := exists_norm_smul_sub_apply_sub_lt hgen hT hlam' (ι V) (Real.sqrt_pos.2 hδ)
  obtain ⟨U, hU⟩ := x.2
  have hxU : (x : WeightedWkpSpace (volume : Measure R3) w 2 m St5) = ι U := hU.symm
  have hAx : (LEsys P).preOpHk m w x = ι ((LEsys P).opTest U) := by
    have : x = ⟨ofTestFunction U, ⟨U, rfl⟩⟩ := Subtype.ext hxU
    rw [this]
    exact HyperbolicEquations.SymmetricSystem.preOpHk_apply _ _ _ U
  refine ⟨U, ?_⟩
  set F : 𝓓((⊤ : Opens R3), St5) := (lam : ℂ) • U - (LEsys P).opTest U - V
  have hF : (F : R3 → St5) = fun X => (lam : ℂ) • (U : R3 → St5) X - LE P U X -
      (V : R3 → St5) X := by
    funext X
    simp [F, HyperbolicEquations.SymmetricSystem.opTest, LEsys_op]
  have hFn : ι F = (lam : ℂ) • (x : WeightedWkpSpace (volume : Measure R3) w 2 m St5) -
      (LEsys P).preOpHk m w x - ι V := by
    rw [hAx, hxU]
    simp only [F, map_sub, map_smul]
  rw [← hF, ← HyperbolicEquations.norm_sq_ofTestFunction_eq_hkNormSq w m F]
  calc ‖(ofTestFunction F : WeightedWkpSpace (volume : Measure R3) w 2 m St5)‖ ^ 2
      ≤ (Real.sqrt δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by
        change ‖ι F‖ ≤ _
        rw [hFn]; exact hx.le) 2
    _ = δ := Real.sq_sqrt hδ.le

/-- **Approximate resolvent solutions by test functions** (K5 generation of `L_E` in
`H^{2k}_{⟨X⟩^{η+4k}}`, all fields). -/
theorem exists_test_resolvent_approx (η : ℝ) (k : ℕ) :
    ∃ Λ : ℝ, ∀ lam : ℝ, Λ ≤ lam → ∀ (V : 𝓓((⊤ : Opens R3), St5)) (δ : ℝ), 0 < δ →
      ∃ U : 𝓓((⊤ : Opens R3), St5), hkNormSq (2 * k) (ContinuousWeight.bracketRpow R3 (η + 4 * k))
        (fun X => (lam : ℂ) • (U : R3 → St5) X - LE P U X - (V : R3 → St5) X) ≤ δ := by
  obtain ⟨T, M, om, hgen, hT⟩ := exists_c0Semigroup_LE_hkw P (2 * k) (η + 4 * k)
  exact ⟨om + 1, fun lam hlam V δ hδ =>
    exists_test_resolvent_approx_of P T hgen hT (by linarith) V hδ⟩

/-- **Radial resolvent approximation in K5's space.** For large `λ`, every radial test field `V`
is approximated in `H^{2k}_{⟨X⟩^{η+4k}}(ℝ³; ℂ⁵)` by `(λ − L_E)W` with `W` a radial test field.

Proof: `exists_test_resolvent_approx` gives a test function `U` with `(λ − L_E)U ≈ V`; the rotation
average `Π` (`Radialize/`: Haar measure on `O(3)`) maps it to the radial test field `W = ΠU`, and
`(λ − L_E)ΠU − V = Π((λ − L_E)U − V)` (`L_E` commutes with `Π`, `LE_avgR`; `Π` fixes `V`,
`avgR_of_radial`), whose norm is `≤ 625 · 9^{2k}` times that of `(λ − L_E)U − V`
(`hkNormSq_avgR_le`; the weight `⟨X⟩^{η+4k}` is radial). -/
theorem exists_radial_resolvent_approx (η : ℝ) (k : ℕ) :
    ∃ Λ : ℝ, ∀ lam : ℝ, Λ ≤ lam → ∀ (V : radialTest) (ε : ℝ), 0 < ε → ∃ W : radialTest,
      hkNormSq (2 * k) (ContinuousWeight.bracketRpow R3 (η + 4 * k))
        (fun X => (lam : ℂ) • (W : R3 → St5) X - LE P W X - (V : R3 → St5) X) ≤ ε := by
  obtain ⟨Λ, hΛ⟩ := exists_test_resolvent_approx P η k
  refine ⟨Λ, fun lam hlam V ε hε => ?_⟩
  set w := ContinuousWeight.bracketRpow R3 (η + 4 * k)
  have hw : ∀ X Y : R3, ‖X‖ = ‖Y‖ → w X = w Y := fun X Y h => by
    change bracket X ^ (η + 4 * k) = bracket Y ^ (η + 4 * k)
    simp only [bracket, h]
  set C : ℝ := 625 * 9 ^ (2 * k)
  have hC : 0 < C := by positivity
  set V' : 𝓓((⊤ : Opens R3), St5) := ⟨V, V.2.1, V.2.2.1, by simp⟩
  obtain ⟨U, hU⟩ := hΛ lam hlam V' (ε / C) (div_pos hε hC)
  refine ⟨radialize U, ?_⟩
  set F : 𝓓((⊤ : Opens R3), St5) := (lam : ℂ) • U - (LEsys P).opTest U - V'
  have hF : (F : R3 → St5) = fun X => (lam : ℂ) • (U : R3 → St5) X - LE P U X -
      (V : R3 → St5) X := by
    funext X
    simp [F, V', HyperbolicEquations.SymmetricSystem.opTest, LEsys_op]
  have hR : (radialize F : R3 → St5) = fun X => (lam : ℂ) • (radialize U : R3 → St5) X -
      LE P (radialize U) X - (V : R3 → St5) X := by
    have hop : (radialize ((LEsys P).opTest U) : R3 → St5) = LE P (radialize U) := by
      rw [radialize_apply, radialize_apply]
      change avgR ((LEsys P).op (U : R3 → St5)) = _
      rw [LEsys_op, LE_avgR P U.contDiff]
    have hV : (radialize V' : R3 → St5) = V := by
      rw [radialize_apply]; exact avgR_of_radial V.2.2.2
    funext X
    simp only [F, map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply,
      Pi.smul_apply, hop, hV]
  rw [← hR, radialize_apply]
  calc hkNormSq (2 * k) w (avgR (F : R3 → St5)) ≤ C * hkNormSq (2 * k) w (F : R3 → St5) :=
        hkNormSq_avgR_le (2 * k) w hw F.contDiff F.hasCompactSupport
    _ ≤ C * (ε / C) := by rw [hF]; exact mul_le_mul_of_nonneg_left hU hC.le
    _ = ε := by field_simp

/-- **Density of `(λ − L_E)(radial test fields)`** in `X^{2k}_{ℂ,η}` for all large `λ`. -/
theorem denseRange_smul_sub_LE {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) {ϖ : ℝ}
    (hϖ : 0 < ϖ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Λ : ℝ, ∀ lam : ℝ, Λ ≤ lam →
      DenseRange fun x : (preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)).domain =>
        lam • (x : XC (w.par η ϖ hϖ) (2 * k)) - preOpX (w.par η ϖ hϖ) (2 * k) (LERad P) x := by
  obtain ⟨Λ, hΛ⟩ := exists_radial_resolvent_approx P η k
  obtain ⟨C, hC0, hC⟩ := exists_xNormSq_le_hkNormSq P w η ϖ hk
  refine ⟨Λ, fun lam hlam => ?_⟩
  rw [Metric.denseRange_iff]
  intro y r hr
  obtain ⟨V, hV⟩ := Metric.denseRange_iff.1 (denseRange_ofRad (w.par η ϖ hϖ) (2 * k)) y (r / 2)
    (half_pos hr)
  set ε := (r / 2) ^ 2 / (C + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨W, hW⟩ := hΛ lam hlam V ε hε
  set U : radialTest := (lam : ℂ) • W - LERad P W - V
  have hU : IsTestField (U : R3 → St5) := ⟨U.2.1, U.2.2.1⟩
  have hUf : (U : R3 → St5) =
      fun X => (lam : ℂ) • (W : R3 → St5) X - LE P W X - (V : R3 → St5) X := rfl
  refine ⟨⟨ofRadL (w.par η ϖ hϖ) (2 * k) W, ⟨W, rfl⟩⟩, ?_⟩
  have e : lam • (ofRadL (w.par η ϖ hϖ) (2 * k) W : XC (w.par η ϖ hϖ) (2 * k)) -
      preOpX (w.par η ϖ hϖ) (2 * k) (LERad P) ⟨ofRadL (w.par η ϖ hϖ) (2 * k) W, ⟨W, rfl⟩⟩ -
        ofRad V = ofRad U := by
    rw [show preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)
      ⟨ofRadL (w.par η ϖ hϖ) (2 * k) W, ⟨W, rfl⟩⟩ = ofRad (LERad P W) from
        preOpX_apply _ _ (LERad P) W]
    change lam • ofRadL (w.par η ϖ hϖ) (2 * k) W - ofRadL (w.par η ϖ hϖ) (2 * k) (LERad P W) -
      ofRadL (w.par η ϖ hϖ) (2 * k) V = ofRadL (w.par η ϖ hϖ) (2 * k) U
    simp only [U, map_sub, map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hn : ‖(ofRad U : XC (w.par η ϖ hϖ) (2 * k))‖ < r / 2 := by
    have h1 : ‖(ofRad U : XC (w.par η ϖ hϖ) (2 * k))‖ ^ 2 ≤ C * ε := by
      rw [norm_ofRad_sq]
      refine (hC U hU).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      rw [hUf]; exact hW
    have h2 : C * ε < (r / 2) ^ 2 := by
      simp only [ε]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r / 2), sq_pos_of_pos (half_pos hr)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (h1.trans_lt h2)
  calc dist y (lam • (ofRadL (w.par η ϖ hϖ) (2 * k) W : XC (w.par η ϖ hϖ) (2 * k)) -
        preOpX (w.par η ϖ hϖ) (2 * k) (LERad P) ⟨ofRadL (w.par η ϖ hϖ) (2 * k) W, ⟨W, rfl⟩⟩)
      ≤ dist y (ofRad V) + dist (ofRad V) (lam • (ofRadL (w.par η ϖ hϖ) (2 * k) W :
          XC (w.par η ϖ hϖ) (2 * k)) - preOpX (w.par η ϖ hϖ) (2 * k) (LERad P)
            ⟨ofRadL (w.par η ϖ hϖ) (2 * k) W, ⟨W, rfl⟩⟩) := dist_triangle _ _ _
    _ < r / 2 + r / 2 := by
        refine add_lt_add hV ?_
        rw [dist_comm, dist_eq_norm, e]
        exact hn
    _ = r := by ring

end Density

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
