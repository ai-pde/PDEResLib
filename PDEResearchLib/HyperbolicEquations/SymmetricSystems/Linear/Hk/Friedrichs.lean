import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Mollifier
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Energy
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.L2.Friedrichs
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Rellich

/-!
# Friedrichs' lemma in `Hᵏ`: weak solutions in `Hᵏ` are strong in `Hᵏ`

If `U, F ∈ Hᵏ` (unweighted) satisfy `L U = F` weakly — `⟨U, L' φ⟩ = ⟨F, φ⟩` in `L²` for every test
`φ` (`L'` the formal adjoint) — then `U` lies in the domain of the `Hᵏ`-closure of `L` on test
functions and the closure maps `U` to `F` (`mem_closure_preOpHk`).

Proof: `ψ = ρ_ε ⋆ (χ_R U)` are test functions with `ψ → U` in `Hᵏ` as `ε → 0`, `R → ∞`, and
`‖L ψ‖_{Hᵏ}` bounded uniformly; as in `L2/Friedrichs.lean`, boundedness suffices
(`exists_closure_eq_of_approx_inj`: `L ψ ⇀ F` weakly, tested through the injection `Hᵏ → L²`).

* **Cutoff.** `W = χ_R U` solves `L W = Y := χ_R F − E_R U` weakly, `E_R = Σₗ (∂ₗχ_R) Aₗ`; the
  derivatives of `E_R` up to order `k` are bounded uniformly in `R ≥ 1` (`Aₗ` grows linearly,
  `‖Dʲ ∂χ_R‖ ≲ R⁻¹` on `‖x‖ ≤ 3R`), so multiplication by `E_R` is bounded on `Hᵏ` uniformly
  (`exists_mulHk_bound`, via the Leibniz commutator bound `norm_commut_sq_le`).
* **Derivatives.** For `|i| ≤ k`, `∂ᵢW ∈ L²` solves `L(∂ᵢW) = ∂ᵢY − Γᵢ W` weakly, where
  `Γᵢ = ∂ᵢL − L∂ᵢ` extends from test functions to a bounded map `Hᵏ → L²` (commutator estimate
  `exists_integral_commut_le`); the identity is checked on test functions (Green's formula and
  iterated integration by parts) and extended by density.
* **Mollification.** `∂ᵢψ = ρ_ε ⋆ ∂ᵢW` (derivatives of the convolution fall on the kernel and are
  moved back by the weak-derivative identity), so the `L²` Friedrichs bound
  (`enorm_op_convolution_sub_le`) gives `‖L ∂ᵢψ‖ ≤ ‖∂ᵢY − Γᵢ W‖ + B ‖∂ᵢW‖`, and
  `∂ᵢ L ψ = L ∂ᵢ ψ + Γᵢ ψ`.

Reused: the `L²` Friedrichs machinery (`L2/Friedrichs.lean`), the commutator estimates
(`Hk/Energy.lean`, `Toolkit/FunctionSpaces/Sobolev/Weighted/Commutator.lean`), the mollifier and
cutoff on `Hᵏ` (`Hk/Mollifier.lean`), extension by continuity from test functions
(`WeightedWkpSpace.extendOfTestFunction`).
-/

open MeasureTheory Filter Topology TopologicalSpace Distributions PDEResLib
  PDEResLib.WeightedWkpSpace
open ContinuousLinearMap (lsmul)
open PDEResLib (bumpOfRadius)
open scoped InnerProductSpace ContDiff Convolution

noncomputable section

namespace HyperbolicEquations

/-- The tuple `(e_{i 0}, …, e_{i (r-1)})` of coordinate vectors. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single (i l) (1 : ℝ)

namespace SymmetricSystem

section AbstractHk

variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- If `T : H → K` is injective, `d` has dense range, `P` satisfies `⟪T P x, d e⟫ = ⟪T x, d' e⟫`,
the pair `(U, F)` satisfies the same relation, and `U` is approximated by `x ∈ D(P)` with `‖P x‖`
bounded, then `U ∈ D(P̄)` and `P̄ U = F`. -/
theorem exists_closure_eq_of_approx_inj (T : H →L[ℂ] K) (hT : Function.Injective T)
    (d d' : ι → K) (hd : DenseRange d) {P : H →ₗ.[ℂ] H}
    (hP : ∀ (x : P.domain) (e : ι), ⟪T (P x), d e⟫_ℂ = ⟪T x, d' e⟫_ℂ) {U F : H}
    (hUF : ∀ e, ⟪T F, d e⟫_ℂ = ⟪T U, d' e⟫_ℂ) {M : ℝ}
    (happrox : ∀ η > 0, ∃ x : P.domain, ‖(x : H) - U‖ ≤ η ∧ ‖P x‖ ≤ M) :
    ∃ hU : U ∈ P.closure.domain, P.closure ⟨U, hU⟩ = F := by
  set T' := ContinuousLinearMap.adjoint T
  -- vectors orthogonal to the range of `d` vanish
  have hzero : ∀ v : K, (∀ e, ⟪v, d e⟫_ℂ = 0) → v = 0 := by
    intro v hv
    have hc : IsClosed {w : K | ⟪v, w⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have : ⟪v, v⟫_ℂ = 0 := hd.induction_on (p := fun w => ⟪v, w⟫_ℂ = 0) v hc hv
    exact inner_self_eq_zero.mp this
  -- the weak graph is closed and is a graph
  set G : Submodule ℂ (H × H) :=
    { carrier := {p | ∀ e, ⟪T p.2, d e⟫_ℂ = ⟪T p.1, d' e⟫_ℂ}
      add_mem' := fun {p q} hp hq e => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_left, hp e, hq e]
      zero_mem' := fun e => by simp
      smul_mem' := fun c p hp e => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, inner_smul_left, hp e] }
  have hGc : IsClosed (G : Set (H × H)) := by
    change IsClosed {p : H × H | ∀ e, ⟪T p.2, d e⟫_ℂ = ⟪T p.1, d' e⟫_ℂ}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun e => isClosed_eq
      ((T.continuous.comp continuous_snd).inner continuous_const)
      ((T.continuous.comp continuous_fst).inner continuous_const)
  have hPG : (P.graph.topologicalClosure : Set (H × H)) ⊆ G := by
    rw [Submodule.topologicalClosure_coe]
    refine closure_minimal (fun p hp e => ?_) hGc
    obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp hp
    rw [← h1, ← h2]
    exact hP x e
  have hcl : P.IsClosable := by
    refine ⟨P.graph.topologicalClosure.toLinearPMap,
      (Submodule.toLinearPMap_graph_eq _ fun x hx hx0 => ?_).symm⟩
    have h := hPG hx
    refine hT ?_
    rw [map_zero]
    refine hzero _ fun e => ?_
    rw [h e, hx0, map_zero, inner_zero_left]
  -- `T'(d e)` is dense in `H`
  have hdense : ∀ b : H, ∀ δ > 0, ∃ e, ‖b - T' (d e)‖ < δ := by
    intro b δ hδ
    have hr : (LinearMap.range (T' : K →ₗ[ℂ] H)).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
        ContinuousLinearMap.adjoint_adjoint]
      exact LinearMap.ker_eq_bot.mpr hT
    have hb : b ∈ closure (Set.range T') := by
      have : b ∈ (LinearMap.range (T' : K →ₗ[ℂ] H)).topologicalClosure := hr ▸ trivial
      rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at this
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hb (δ / 2) (by positivity)
    have hT'0 : 0 < ‖T'‖ + 1 := by positivity
    obtain ⟨e, he⟩ := hd.exists_dist_lt w (show 0 < δ / 2 / (‖T'‖ + 1) by positivity)
    refine ⟨e, ?_⟩
    have h1 : ‖T' w - T' (d e)‖ ≤ ‖T'‖ * (δ / 2 / (‖T'‖ + 1)) := by
      rw [← map_sub]
      refine (T'.le_opNorm _).trans ?_
      gcongr
      rw [← dist_eq_norm]; exact he.le
    have h2 : ‖T'‖ * (δ / 2 / (‖T'‖ + 1)) < δ / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hT'0]
      nlinarith [norm_nonneg T']
    calc ‖b - T' (d e)‖ ≤ ‖b - T' w‖ + ‖T' w - T' (d e)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ / 2 + δ / 2 := by
          rw [← dist_eq_norm]
          exact add_lt_add_of_lt_of_le hw (h1.trans h2.le)
      _ = δ := by ring
  have key : ∀ a b : H, (∀ x : P.domain, ⟪(x : H), a⟫_ℂ + ⟪P x, b⟫_ℂ = 0) →
      ⟪U, a⟫_ℂ + ⟪F, b⟫_ℂ = 0 := by
    intro a b hab
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun θ hθ => ?_)
    rw [zero_add]
    set M' := ‖F‖ + |M| + 1 with hM'
    have hM'0 : 0 < M' := by positivity
    obtain ⟨e, he⟩ := hdense b (θ / (2 * M')) (by positivity)
    set c := T' (d' e)
    set N := ‖a‖ + ‖c‖ + 1 with hN
    have hN0 : 0 < N := by positivity
    obtain ⟨x, hxU, hPx⟩ := happrox (θ / (2 * N)) (by positivity)
    have h1 := hab x
    have h2 : ⟪P x, T' (d e)⟫_ℂ = ⟪(x : H), c⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, hP]
    have h3 : ⟪F, T' (d e)⟫_ℂ = ⟪U, c⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, hUF]
    have hq : ⟪U, a⟫_ℂ + ⟪F, b⟫_ℂ =
        ⟪U - x, a⟫_ℂ + ⟪F - P x, b - T' (d e)⟫_ℂ + ⟪U - x, c⟫_ℂ := by
      simp only [inner_sub_left, inner_sub_right]
      linear_combination h1 + h3 - h2
    rw [hq]
    have hUx : ‖U - (x : H)‖ ≤ θ / (2 * N) := by rwa [norm_sub_rev]
    have hbd' : ‖b - T' (d e)‖ ≤ θ / (2 * M') := he.le
    have hFP : ‖F - P x‖ ≤ ‖F‖ + |M| :=
      (norm_sub_le _ _).trans (by gcongr; exact hPx.trans (le_abs_self M))
    calc ‖⟪U - x, a⟫_ℂ + ⟪F - P x, b - T' (d e)⟫_ℂ + ⟪U - x, c⟫_ℂ‖
        ≤ ‖U - x‖ * ‖a‖ + ‖F - P x‖ * ‖b - T' (d e)‖ + ‖U - x‖ * ‖c‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
            (norm_inner_le_norm _ _))
      _ ≤ (θ / (2 * N)) * N + M' * (θ / (2 * M')) := by
          have := norm_nonneg (U - (x : H))
          nlinarith [norm_nonneg a, norm_nonneg c, norm_nonneg (b - T' (d e)),
            mul_le_mul hUx (le_refl N) (by positivity) (by positivity),
            mul_le_mul (hFP.trans (by linarith : ‖F‖ + |M| ≤ M')) hbd' (norm_nonneg _)
              hM'0.le]
      _ = θ := by field_simp; ring
  -- `(U, F)` lies in `Kᗮᗮ`, `K` the graph in `WithLp 2 (H × H)`
  set Kg : Submodule ℂ (WithLp 2 (H × H)) :=
    P.graph.comap (WithLp.linearEquiv 2 ℂ (H × H) : WithLp 2 (H × H) →ₗ[ℂ] H × H)
  have hK : WithLp.toLp 2 (U, F) ∈ Kgᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    rw [inner_eq_zero_symm, WithLp.prod_inner_apply]
    refine key _ _ fun x => ?_
    have := hw (WithLp.toLp 2 ((x : H), P x)) (by
      simp [Kg, LinearPMap.mem_graph_iff])
    rwa [WithLp.prod_inner_apply] at this
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hK
  have hmem : (U, F) ∈ P.graph.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hK ⊢
    simpa using map_mem_closure (f := WithLp.ofLp) (t := (P.graph : Set (H × H)))
      (WithLp.prod_continuous_ofLp 2 H H) hK fun w hw => hw
  rw [hcl.graph_closure_eq_closure_graph, LinearPMap.mem_graph_iff] at hmem
  obtain ⟨⟨y, hyd⟩, hy1, hy2⟩ := hmem
  simp only at hy1 hy2
  subst hy1
  exact ⟨hyd, hy2⟩

end AbstractHk


/-! ### Test functions, `Hᵏ` and `L²` -/

section TestOps

variable {n m : ℕ}

/-- The `L²` class, as a linear map on test functions. -/
private def toLpT : 𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] L2 n m where
  toFun U := testToLp (isTest_testFunction U)
  map_add' U V := testToLp_add (isTest_testFunction U) (isTest_testFunction V)
  map_smul' c U := testToLp_const_smul (isTest_testFunction U) c

/-- `toLpT U` equals `testToLp (isTest_testFunction U)`. -/
@[simp] private theorem toLpT_apply (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    toLpT U = testToLp (isTest_testFunction U) := rfl

/-- `⟪toLpT U, toLpT V⟫_ℂ` is the integral `∫ x, ⟪(U : Sp n → St m) x, (V : Sp n → St m) x⟫_ℂ`. -/
private theorem inner_toLpT (U V : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ⟪toLpT U, toLpT V⟫_ℂ = ∫ x, ⟪(U : Sp n → St m) x, (V : Sp n → St m) x⟫_ℂ :=
  SymmetricSystem.inner_testToLp (isTest_testFunction U) (isTest_testFunction V)

/-- `∂ᵢ` on test functions. -/
private def derivT {r : ℕ} (i : Fin r → Fin n) :
    𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m) where
  toFun U := ⟨fun x => iteratedFDeriv ℝ r (U : Sp n → St m) x 𝐞[i],
    contDiff_iteratedFDeriv_apply U.contDiff r _,
    hasCompactSupport_iteratedFDeriv_apply U.hasCompactSupport r _, by simp⟩
  map_add' U V := TestFunction.ext fun x => by
    change iteratedFDeriv ℝ r ((U : Sp n → St m) + (V : Sp n → St m)) x 𝐞[i] =
      iteratedFDeriv ℝ r (U : Sp n → St m) x 𝐞[i] + iteratedFDeriv ℝ r (V : Sp n → St m) x 𝐞[i]
    rw [iteratedFDeriv_add_apply (contDiff_infty.1 U.contDiff r).contDiffAt
      (contDiff_infty.1 V.contDiff r).contDiffAt]
    rfl
  map_smul' c U := TestFunction.ext fun x => by
    change iteratedFDeriv ℝ r (c • (U : Sp n → St m)) x 𝐞[i] =
      c • iteratedFDeriv ℝ r (U : Sp n → St m) x 𝐞[i]
    rw [iteratedFDeriv_const_smul_apply (contDiff_infty.1 U.contDiff r).contDiffAt]
    rfl

/-- `((derivT i U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m)` is given pointwise by `fun x =>
iteratedFDeriv ℝ r (U : Sp n → St m) x 𝐞[i]`. -/
@[simp] private theorem coe_derivT {r : ℕ} (i : Fin r → Fin n)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ((derivT i U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m) =
      fun x => iteratedFDeriv ℝ r (U : Sp n → St m) x 𝐞[i] := rfl

/-- If `f` is a smooth compactly supported test function, then the squared norm of `testToLp hf`
is the integral `∫ x, ‖f x‖ ^ 2`. -/
private theorem norm_testToLp_sq {f : Sp n → St m} (hf : IsTest f) :
    ‖testToLp hf‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [testToLp, norm_toLp_two_eq_sqrt_integral, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- The squared Sobolev norm of a test function is the sum of the squared $L^2$ norms of its
coordinate derivatives through order `k`. -/
private theorem norm_ofTest_sq_eq (k : ℕ) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ‖(ofTestFunction U : Hk n m k)‖ ^ 2 = ∑ r ∈ Finset.range (k + 1), ∑ i : Fin r → Fin n,
      ‖toLpT (derivT i U)‖ ^ 2 := by
  rw [HkMollAux.norm_ofTest_sq_eq]
  simp only [toLpT_apply, norm_testToLp_sq, coe_derivT]

/-- If `r ≤ k`, then the norm of `toLpT (derivT i U)` is bounded above by the norm of
`(ofTestFunction U : Hk n m k)`. -/
private theorem norm_toLpT_derivT_le {k r : ℕ} (hr : r ≤ k) (i : Fin r → Fin n)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ‖toLpT (derivT i U)‖ ≤ ‖(ofTestFunction U : Hk n m k)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [toLpT_apply, norm_testToLp_sq]
  exact HkMollAux.integral_sq_le_norm_sq hr i U

/-- Extension of a linear map on test functions, bounded in the `Hᵏ` norm. -/
private theorem exists_ext {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (k : ℕ) (f : 𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] X) {C : ℝ}
    (hf : ∀ U, ‖f U‖ ≤ C * ‖(ofTestFunction U : Hk n m k)‖) :
    ∃ G : Hk n m k →L[ℂ] X, (∀ U, G (ofTestFunction U) = f U) ∧ ∀ u, ‖G u‖ ≤ C * ‖u‖ :=
  ⟨extendOfTestFunction ℂ f, extendOfTestFunction_ofTestFunction ENNReal.ofNat_ne_top ⟨C, hf⟩,
    norm_extendOfTestFunction_apply_le ENNReal.ofNat_ne_top hf⟩

/-- The derivative `∂ᵢ : Hᵏ → L²`, `|i| ≤ k`. -/
private def dL2 {k r : ℕ} (hr : r ≤ k) (i : Fin r → Fin n) : Hk n m k →L[ℂ] L2 n m :=
  (exists_ext k (toLpT ∘ₗ derivT i) (C := 1) fun U => by
    rw [one_mul]; exact norm_toLpT_derivT_le hr i U).choose

/-- If `r ≤ k`, then `dL2 hr i (ofTestFunction U : Hk n m k)` equals `toLpT (derivT i U)`. -/
private theorem dL2_ofTest {k r : ℕ} (hr : r ≤ k) (i : Fin r → Fin n)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    dL2 hr i (ofTestFunction U : Hk n m k) = toLpT (derivT i U) :=
  (exists_ext k (toLpT ∘ₗ derivT i) (C := 1) fun U => by
    rw [one_mul]; exact norm_toLpT_derivT_le hr i U).choose_spec.1 U

/-- If `r ≤ k`, then the norm of `dL2 hr i u` is bounded above by the norm of `u`. -/
private theorem norm_dL2_le {k r : ℕ} (hr : r ≤ k) (i : Fin r → Fin n) (u : Hk n m k) :
    ‖dL2 hr i u‖ ≤ ‖u‖ := by
  have := (exists_ext k (toLpT ∘ₗ derivT i) (C := 1) fun U => by
    rw [one_mul]; exact norm_toLpT_derivT_le hr i U).choose_spec.2 u
  rwa [one_mul] at this

/-! ### Integration by parts -/

/-- Assume `f` is a smooth compactly supported test function and `g` is a smooth compactly
supported test function. Then `fun x => ⟪f x, g x⟫_ℂ` is integrable. -/
private theorem integrable_inner_tt {f g : Sp n → St m} (hf : IsTest f) (hg : IsTest g) :
    Integrable (fun x => ⟪f x, g x⟫_ℂ) :=
  SymmetricSystem.integrable_inner_of_isTest_right hf.1.continuous hg

/-- Assume `f` is a smooth compactly supported test function and `g` is a smooth compactly
supported test function. Then `∫ x, ⟪pd a f x, g x⟫_ℂ` equals `-∫ x, ⟪f x, pd a g x⟫_ℂ`. -/
private theorem integral_inner_pd {f g : Sp n → St m} (hf : IsTest f) (hg : IsTest g) (a : Fin n) :
    ∫ x, ⟪pd a f x, g x⟫_ℂ = -∫ x, ⟪f x, pd a g x⟫_ℂ := by
  have hfd : Differentiable ℝ f := hf.1.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.1.differentiable (by simp)
  have hφ : ContDiff ℝ ∞ fun y => ⟪f y, g y⟫_ℂ := hf.1.inner ℂ hg.1
  have hφc : HasCompactSupport fun y => ⟪f y, g y⟫_ℂ :=
    hg.2.mono fun x hx h0 => hx (by simp [h0])
  have h0 := SymmetricSystem.integral_fderiv_apply_eq_zero_of_isTestScalar hφ hφc
    (EuclideanSpace.single a 1)
  simp only [fun x => fderiv_inner_apply ℂ (hfd x) (hgd x)] at h0
  have i1 := integrable_inner_tt ⟨hf.contDiff_pd a, hf.2.fderiv_apply (𝕜 := ℝ) _⟩ hg
  have i2 := integrable_inner_tt hf ⟨hg.contDiff_pd a, hg.2.fderiv_apply (𝕜 := ℝ) _⟩
  simp only [pd] at i1 i2 ⊢
  rw [integral_add i2 i1] at h0
  linear_combination h0

/-- Iterated integration by parts. -/
private theorem integral_inner_iteratedFDeriv {f g : Sp n → St m} (hf : IsTest f) (hg : IsTest g)
    {r : ℕ} (i : Fin r → Fin n) :
    ∫ x, ⟪iteratedFDeriv ℝ r f x 𝐞[i], g x⟫_ℂ =
      (-1 : ℂ) ^ r * ∫ x, ⟪f x, iteratedFDeriv ℝ r g x 𝐞[i]⟫_ℂ := by
  induction r generalizing g with
  | zero => simp
  | succ r ih =>
    obtain ⟨a, t, rfl⟩ : ∃ a t, i = Fin.cons a t := ⟨i 0, Fin.tail i, (Fin.cons_self_tail i).symm⟩
    have hft : IsTest (fun y => iteratedFDeriv ℝ r f y 𝐞[t]) :=
      ⟨contDiff_iteratedFDeriv_apply hf.1 r _, hasCompactSupport_iteratedFDeriv_apply hf.2 r _⟩
    have hga : IsTest (pd a g) := ⟨hg.contDiff_pd a, hg.2.fderiv_apply (𝕜 := ℝ) _⟩
    have e1 : ∀ x, iteratedFDeriv ℝ (r + 1) f x 𝐞[(Fin.cons a t : Fin (r + 1) → Fin n)] =
        pd a (fun y => iteratedFDeriv ℝ r f y 𝐞[t]) x := fun x =>
      iteratedFDeriv_cons_apply
        ((hf.1.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x) a t
    have e2 : ∀ x, iteratedFDeriv ℝ r (pd a g) x 𝐞[t] =
        iteratedFDeriv ℝ (r + 1) g x 𝐞[(Fin.cons a t : Fin (r + 1) → Fin n)] := fun x =>
      SymmetricSystem.iteratedFDeriv_pd_apply (contDiff_infty.1 hg.1 (r + 1)).contDiffAt a t
    simp_rw [e1]
    rw [integral_inner_pd hft hg, ih hga t]
    simp_rw [e2]
    rw [pow_succ]
    ring

/-- The weak-derivative identity on `Hᵏ`: `⟪∂ᵢu, φ⟫ = (−1)^{|i|} ⟪u, ∂ᵢφ⟫`. -/
private theorem inner_dL2_test {k r : ℕ} (hr : r ≤ k) (i : Fin r → Fin n) (u : Hk n m k)
    (φ : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ⟪dL2 hr i u, toLpT φ⟫_ℂ = (-1 : ℂ) ^ r * ⟪toL2one k u, toLpT (derivT i φ)⟫_ℂ := by
  refine (denseRange_ofTestFunction_hk k).induction_on
    (p := fun u => ⟪dL2 hr i u, toLpT φ⟫_ℂ = (-1 : ℂ) ^ r * ⟪toL2one k u, toLpT (derivT i φ)⟫_ℂ)
    u (isClosed_eq (by fun_prop) (by fun_prop)) fun U => ?_
  rw [dL2_ofTest, toL2one_ofTestFunction, ← toLpT_apply, inner_toLpT, inner_toLpT]
  exact integral_inner_iteratedFDeriv (isTest_testFunction U) (isTest_testFunction φ) i

end TestOps

/-! ### Derivatives of weak solutions -/

section Commutators

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- The commutator `∂ᵢ L − L ∂ᵢ` on test functions. -/
private def gammaT {r : ℕ} (i : Fin r → Fin n) :
    𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m) :=
  derivT i ∘ₗ S.opTest - S.opTest ∘ₗ derivT i

/-- `(gammaT S i U : Sp n → St m) x` equals `-(∑ l, commut (S.A l) i (pd l (U : Sp n → St m)) x +
commut S.B i (U : Sp n → St m) x)`. -/
private theorem coe_gammaT {r : ℕ} (i : Fin r → Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m))
    (x : Sp n) :
    (gammaT S i U : Sp n → St m) x =
      -(∑ l, commut (S.A l) i (pd l (U : Sp n → St m)) x + commut S.B i (U : Sp n → St m) x) := by
  change iteratedFDeriv ℝ r (S.op (U : Sp n → St m)) x 𝐞[i] -
    S.op (fun y => iteratedFDeriv ℝ r (U : Sp n → St m) y 𝐞[i]) x = _
  rw [S.iteratedFDeriv_op_apply (by exact_mod_cast contDiff_infty.1 U.contDiff (r + 1)) i x]
  abel

/-- Assume `f` belongs to $L^2$ with respect to `volume`, `0 ≤ c`, `0 ≤ N`, and `∫ x, ‖f x‖ ^ 2 ≤
c * N ^ 2`. Then the $L^2$ seminorm of `f` for `volume` is bounded above by the nonnegative
extended-real value of `√c * N`. -/
private theorem eLpNorm_le_of_integral_sq_le {f : Sp n → St m} (hf : MemLp f 2 volume) {c N : ℝ}
    (hc : 0 ≤ c) (hN : 0 ≤ N) (h : ∫ x, ‖f x‖ ^ 2 ≤ c * N ^ 2) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (√c * N) := by
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
    L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hf]
  refine ENNReal.ofReal_le_ofReal ?_
  calc √(∫ x, ‖f x‖ ^ 2) ≤ √(c * N ^ 2) := Real.sqrt_le_sqrt h
    _ = √c * N := by rw [Real.sqrt_mul hc, Real.sqrt_sq hN]

/-- If `f` is continuous and `f` has compact support, then `f` belongs to $L^2$ with respect to
`volume`. -/
private theorem memLp_of_continuous {f : Sp n → St m} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    MemLp f 2 volume :=
  hf.memLp_of_hasCompactSupport hc

/-- `∂ᵢ L − L ∂ᵢ` is bounded from `Hᵏ` to `L²` for `|i| ≤ k`. -/
private theorem exists_norm_gammaT_le {C : ℝ} {k : ℕ} (hA : ∀ j, CoeffBound (S.A j) k C)
    (hB : CoeffBound S.B k C) {r : ℕ} (hr : r ≤ k) :
    ∃ CΓ, 0 ≤ CΓ ∧ ∀ (i : Fin r → Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m)),
      ‖toLpT (gammaT S i U)‖ ≤ CΓ * ‖(ofTestFunction U : Hk n m k)‖ := by
  set w := ContinuousWeight.one (⊤ : Opens (Sp n))
  have hGA : ∀ l : Fin n, 1 ≤ r → ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      hkNormSq (r - 1) w (pdT l U : Sp n → St m) ≤ hkNormSq k w (U : Sp n → St m) :=
    fun l hj U => by
      have h := hkNormSq_pd_le (r - 1)
        (by exact_mod_cast contDiff_infty.1 U.contDiff (r - 1 + 1)) w l
      rw [Nat.sub_add_cancel hj] at h
      exact h.trans (hkNormSq_mono hr _ _)
  choose CA hCA0 hCA using fun l => exists_integral_commut_le (hA l) w hr (pdT l) (hGA l)
  obtain ⟨CB, hCB0, hCB⟩ := exists_integral_commut_le hB w hr id
    (fun _ U => hkNormSq_mono (by omega) _ _)
  refine ⟨∑ l, √(CA l) + √CB, by positivity, fun i U => ?_⟩
  have hU : ContDiff ℝ r (U : Sp n → St m) := contDiff_infty.1 U.contDiff r
  have hUc := U.hasCompactSupport
  set N := ‖(ofTestFunction U : Hk n m k)‖
  have hN : N ^ 2 = hkNormSq k w (U : Sp n → St m) := norm_sq_ofTestFunction_eq_hkNormSq _ k U
  have cA : ∀ l, Continuous (commut (S.A l) i (pd l (U : Sp n → St m))) := fun l =>
    continuous_commut (contDiff_infty.1 (S.contDiff_A l) r)
      (contDiff_infty.1 (contDiff_pd_of_contDiff U.contDiff l) r) i
  have sA : ∀ l, HasCompactSupport (commut (S.A l) i (pd l (U : Sp n → St m))) := fun l =>
    hasCompactSupport_commut _ (hUc.fderiv_apply (𝕜 := ℝ) _) i
  have cB : Continuous (commut S.B i (U : Sp n → St m)) :=
    continuous_commut (contDiff_infty.1 S.contDiff_B r) hU i
  have sB : HasCompactSupport (commut S.B i (U : Sp n → St m)) := hasCompactSupport_commut _ hUc i
  have eA : ∀ l, eLpNorm (commut (S.A l) i (pd l (U : Sp n → St m))) 2 volume ≤
      ENNReal.ofReal (√(CA l) * N) := fun l => by
    refine eLpNorm_le_of_integral_sq_le (memLp_of_continuous (cA l) (sA l)) (hCA0 l)
      (norm_nonneg _) ?_
    rw [hN]
    simpa [w] using hCA l i U
  have eB : eLpNorm (commut S.B i (U : Sp n → St m)) 2 volume ≤ ENNReal.ofReal (√CB * N) := by
    refine eLpNorm_le_of_integral_sq_le (memLp_of_continuous cB sB) hCB0 (norm_nonneg _) ?_
    rw [hN]
    simpa [w] using hCB i U
  rw [toLpT_apply]
  refine norm_testToLp_le (isTest_testFunction _) (by positivity) ?_
  have hfun : (gammaT S i U : Sp n → St m) =
      -((∑ l, commut (S.A l) i (pd l (U : Sp n → St m))) + commut S.B i (U : Sp n → St m)) := by
    funext x
    rw [coe_gammaT]
    simp [Finset.sum_apply]
  rw [hfun, eLpNorm_neg]
  refine (eLpNorm_add_le (Finset.aestronglyMeasurable_sum _ fun l _ =>
    (cA l).aestronglyMeasurable) cB.aestronglyMeasurable one_le_two).trans ?_
  refine (add_le_add (eLpNorm_sum_le (fun l _ => (cA l).aestronglyMeasurable) one_le_two)
    eB).trans ?_
  calc ∑ l, eLpNorm (commut (S.A l) i (pd l (U : Sp n → St m))) 2 volume +
        ENNReal.ofReal (√CB * N)
      ≤ ∑ l, ENNReal.ofReal (√(CA l) * N) + ENNReal.ofReal (√CB * N) := by
        gcongr with l; exact eA l
    _ = ENNReal.ofReal ((∑ l, √(CA l) + √CB) * N) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity),
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun l _ => by positivity) (by positivity),
          add_mul, Finset.sum_mul]

/-- `∂ᵢ L − L ∂ᵢ`, extended to a bounded map `Hᵏ → L²`. -/
private theorem exists_gamma {C : ℝ} {k : ℕ} (hA : ∀ j, CoeffBound (S.A j) k C)
    (hB : CoeffBound S.B k C) {r : ℕ} (hr : r ≤ k) :
    ∃ CΓ, 0 ≤ CΓ ∧ ∀ i : Fin r → Fin n, ∃ Γ : Hk n m k →L[ℂ] L2 n m,
      (∀ U, Γ (ofTestFunction U) = toLpT (gammaT S i U)) ∧ ∀ u, ‖Γ u‖ ≤ CΓ * ‖u‖ := by
  obtain ⟨CΓ, hCΓ0, hCΓ⟩ := S.exists_norm_gammaT_le hA hB hr
  exact ⟨CΓ, hCΓ0, fun i => exists_ext k (toLpT ∘ₗ gammaT S i) (hCΓ i)⟩

/-- `⟪toLpT (S.opTest U), toLpT V⟫_ℂ` equals `⟪toLpT U, toLpT (S.adjoint.opTest V)⟫_ℂ`. -/
private theorem inner_toLpT_op (U V : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ⟪toLpT (S.opTest U), toLpT V⟫_ℂ = ⟪toLpT U, toLpT (S.adjoint.opTest V)⟫_ℂ :=
  S.inner_testToLp_op (isTest_testFunction U) (isTest_testFunction V)

/-- The weak form of `∂ᵢ(L u) = L(∂ᵢu) + Γᵢ u` on `Hᵏ`. -/
private theorem inner_dL2_adjoint {k r : ℕ} (hr : r ≤ k) (i : Fin r → Fin n)
    (Γ : Hk n m k →L[ℂ] L2 n m) (hΓ : ∀ U, Γ (ofTestFunction U) = toLpT (gammaT S i U))
    (u : Hk n m k) (φ : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ⟪dL2 hr i u, toLpT (S.adjoint.opTest φ)⟫_ℂ =
      (-1 : ℂ) ^ r * ⟪toL2one k u, toLpT (S.adjoint.opTest (derivT i φ))⟫_ℂ -
        ⟪Γ u, toLpT φ⟫_ℂ := by
  refine (denseRange_ofTestFunction_hk k).induction_on
    (p := fun u => ⟪dL2 hr i u, toLpT (S.adjoint.opTest φ)⟫_ℂ =
      (-1 : ℂ) ^ r * ⟪toL2one k u, toLpT (S.adjoint.opTest (derivT i φ))⟫_ℂ -
        ⟪Γ u, toLpT φ⟫_ℂ)
    u (isClosed_eq (by fun_prop) (by fun_prop)) fun U => ?_
  rw [dL2_ofTest, toL2one_ofTestFunction, ← toLpT_apply, hΓ, ← inner_toLpT_op,
    ← inner_toLpT_op, gammaT, LinearMap.sub_apply, map_sub, inner_sub_left,
    LinearMap.comp_apply, LinearMap.comp_apply, inner_toLpT, inner_toLpT (derivT i (S.opTest U))]
  have h := integral_inner_iteratedFDeriv (isTest_testFunction (S.opTest U))
    (isTest_testFunction φ) i
  rw [inner_toLpT]
  simp only [coe_derivT] at h ⊢
  rw [h]
  ring

/-- Derivatives of weak solutions are weak solutions with a bounded right-hand side. -/
private theorem inner_dL2_weak {k r : ℕ} (hr : r ≤ k) (i : Fin r → Fin n)
    (Γ : Hk n m k →L[ℂ] L2 n m) (hΓ : ∀ U, Γ (ofTestFunction U) = toLpT (gammaT S i U))
    {W Y : Hk n m k}
    (hWY : ∀ φ : 𝓓((⊤ : Opens (Sp n)), St m), ⟪toL2one k W, toLpT (S.adjoint.opTest φ)⟫_ℂ =
      ⟪toL2one k Y, toLpT φ⟫_ℂ) (φ : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ⟪dL2 hr i W, toLpT (S.adjoint.opTest φ)⟫_ℂ = ⟪dL2 hr i Y - Γ W, toLpT φ⟫_ℂ := by
  rw [S.inner_dL2_adjoint hr i Γ hΓ, hWY, inner_sub_left, inner_dL2_test]

end Commutators

/-! ### Multiplication by matrix functions -/

section Mult

variable {n m : ℕ}

/-- Multiplication by a bounded continuous matrix function on `L²`. -/
private theorem exists_mulL2 {a : Sp n → (St m →L[ℂ] St m)} (ha : Continuous a) {c : ℝ}
    (hc : ∀ x, ‖a x‖ ≤ c) :
    ∃ M : L2 n m →L[ℂ] L2 n m, ∀ g, (M g : Sp n → St m) =ᵐ[volume] fun x => a x (g x) := by
  have hm : ∀ g : L2 n m, AEStronglyMeasurable (fun x => a x (g x)) volume := fun g =>
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable g))
  have hb : ∀ (g : L2 n m) x, ‖a x (g x)‖ ≤ c * ‖g x‖ := fun g x =>
    ((a x).le_opNorm _).trans (by gcongr; exact hc x)
  have hL : ∀ g : L2 n m, MemLp (fun x => a x (g x)) 2 volume := fun g =>
    (Lp.memLp g).of_le_mul (hm g) (ae_of_all _ (hb g))
  let f : L2 n m →ₗ[ℂ] L2 n m :=
    { toFun := fun g => (hL g).toLp _
      map_add' := fun g h => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add g h] with x hx
        simp only [Pi.add_apply]
        rw [hx, Pi.add_apply, map_add]
      map_smul' := fun z g => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul z g] with x hx
        simp only [Pi.smul_apply]
        rw [hx, Pi.smul_apply, map_smul]
        rfl }
  refine ⟨f.mkContinuous c fun g => ?_, fun g => (hL g).coeFn_toLp⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hL g).coeFn_toLp] with x hx
  change ‖((hL g).toLp _ : Sp n → St m) x‖ ≤ _
  rw [hx]
  exact hb g x

/-- If `∀ g, (M g : Sp n → St m) =ᵐ[volume] fun x => a x (g x)`, then `⟪M g, h⟫_ℂ` is the integral
`∫ x, ⟪a x (g x), h x⟫_ℂ`. -/
private theorem inner_mulL2_left {a : Sp n → (St m →L[ℂ] St m)} {M : L2 n m →L[ℂ] L2 n m}
    (hM : ∀ g, (M g : Sp n → St m) =ᵐ[volume] fun x => a x (g x)) (g h : L2 n m) :
    ⟪M g, h⟫_ℂ = ∫ x, ⟪a x (g x), h x⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hM g] with x hx
  rw [hx]

/-- Multiplication by a pointwise self-adjoint matrix function is symmetric. -/
private theorem inner_mulL2_symm {a : Sp n → (St m →L[ℂ] St m)} (hsa : ∀ x, IsSelfAdjoint (a x))
    {M : L2 n m →L[ℂ] L2 n m}
    (hM : ∀ g, (M g : Sp n → St m) =ᵐ[volume] fun x => a x (g x)) (g h : L2 n m) :
    ⟪M g, h⟫_ℂ = ⟪g, M h⟫_ℂ := by
  rw [inner_mulL2_left hM, ← inner_conj_symm, inner_mulL2_left hM, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪a x (g x), h x⟫_ℂ = (starRingEnd ℂ) ⟪a x (h x), g x⟫_ℂ
  rw [inner_conj_symm]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hsa x) _ _

/-- Multiplication by a smooth matrix function on test functions. -/
private def mulT {a : Sp n → (St m →L[ℂ] St m)} (ha : ContDiff ℝ ∞ a) :
    𝓓((⊤ : Opens (Sp n)), St m) →ₗ[ℂ] 𝓓((⊤ : Opens (Sp n)), St m) where
  toFun U := ⟨fun x => a x ((U : Sp n → St m) x), contDiff_clm_apply_complex ha U.contDiff,
    U.hasCompactSupport.mono fun x hx h0 => hx (by simp [h0]), by simp⟩
  map_add' U V := TestFunction.ext fun x => by simp
  map_smul' c U := TestFunction.ext fun x => by simp

/-- If `a` is smooth, then `((mulT ha U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m)` is given
pointwise by `fun x => a x ((U : Sp n → St m) x)`. -/
@[simp] private theorem coe_mulT {a : Sp n → (St m →L[ℂ] St m)} (ha : ContDiff ℝ ∞ a)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ((mulT ha U : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m) =
      fun x => a x ((U : Sp n → St m) x) := rfl

/-- If `a` is smooth and `∀ g, (M g : Sp n → St m) =ᵐ[volume] fun x => a x (g x)`, then `toLpT
(mulT ha U)` equals `M (toLpT U)`. -/
private theorem toLpT_mulT {a : Sp n → (St m →L[ℂ] St m)} (ha : ContDiff ℝ ∞ a)
    {M : L2 n m →L[ℂ] L2 n m}
    (hM : ∀ g, (M g : Sp n → St m) =ᵐ[volume] fun x => a x (g x))
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    toLpT (mulT ha U) = M (toLpT U) := by
  refine Lp.ext ?_
  have h1 := (isTest_testFunction (mulT ha U)).memLp.coeFn_toLp
  have h2 := (isTest_testFunction U).memLp.coeFn_toLp
  filter_upwards [h1, h2, hM (toLpT U)] with x hx1 hx2 hx3
  rw [toLpT_apply, testToLp, hx1, hx3, toLpT_apply, testToLp, hx2, coe_mulT]

/-- `‖∂ᵢ(a U)‖_{L²}² ≤ K ‖U‖²_{Hᵏ}` with `K` depending only on the bounds of `a`. -/
private theorem integral_iteratedFDeriv_mul_le {k : ℕ} {C : ℝ} {a : Sp n → (St m →L[ℂ] St m)}
    (ha : ContDiff ℝ ∞ a) (hab : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ C) {r : ℕ}
    (hr : r ≤ k) (i : Fin r → Fin n) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ∫ x, ‖iteratedFDeriv ℝ r (fun y => a y ((U : Sp n → St m) y)) x 𝐞[i]‖ ^ 2 ≤
      (2 * C ^ 2 + 2 * commCst n r C) *
        hkNormSq k (ContinuousWeight.one (⊤ : Opens (Sp n))) (U : Sp n → St m) := by
  have hU := U.contDiff
  have hUc := U.hasCompactSupport
  set u : Sp n → St m := (U : Sp n → St m)
  set w := ContinuousWeight.one (⊤ : Opens (Sp n))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hab 0 (Nat.zero_le _) 0)
  have hcb : CoeffBound a k C := ⟨contDiff_infty.1 ha k, fun j _ hjk x => hab j hjk x⟩
  have hax : ∀ x, ‖a x‖ ≤ C := fun x => by simpa using hab 0 (Nat.zero_le _) x
  set K := commCst n r C
  have hK : 0 ≤ K := commCst_nonneg n r C
  have hsq : ∀ (s : ℕ) (i' : Fin s → Fin n), Integrable fun x =>
      ‖iteratedFDeriv ℝ s u x 𝐞[i']‖ ^ 2 :=
    fun s i' => integrable_norm_sq_of_hasCompactSupport
      (continuous_iteratedFDeriv_apply (contDiff_infty.1 hU s) _)
      (hasCompactSupport_iteratedFDeriv_apply hUc s _)
  have hpt : ∀ x, ‖iteratedFDeriv ℝ r (fun y => a y (u y)) x 𝐞[i]‖ ^ 2 ≤
      2 * C ^ 2 * ‖iteratedFDeriv ℝ r u x 𝐞[i]‖ ^ 2 + 2 * K *
        ∑ s ∈ Finset.range r, ∑ i' : Fin s → Fin n, ‖iteratedFDeriv ℝ s u x 𝐞[i']‖ ^ 2 := by
    intro x
    have h1 : ‖iteratedFDeriv ℝ r (fun y => a y (u y)) x 𝐞[i] -
        a x (iteratedFDeriv ℝ r u x 𝐞[i])‖ ^ 2 ≤
        K * ∑ s ∈ Finset.range r, ∑ i' : Fin s → Fin n, ‖iteratedFDeriv ℝ s u x 𝐞[i']‖ ^ 2 :=
      norm_commut_sq_le hcb (contDiff_infty.1 hU r) hr i x
    have h2 : ‖a x (iteratedFDeriv ℝ r u x 𝐞[i])‖ ≤ C * ‖iteratedFDeriv ℝ r u x 𝐞[i]‖ :=
      ((a x).le_opNorm _).trans (by gcongr; exact hax x)
    have h3 : ‖iteratedFDeriv ℝ r (fun y => a y (u y)) x 𝐞[i]‖ ≤
        ‖a x (iteratedFDeriv ℝ r u x 𝐞[i])‖ + ‖iteratedFDeriv ℝ r (fun y => a y (u y)) x 𝐞[i] -
          a x (iteratedFDeriv ℝ r u x 𝐞[i])‖ :=
      norm_le_insert' _ _
    have h4 := norm_nonneg (a x (iteratedFDeriv ℝ r u x 𝐞[i]))
    have h5 := norm_nonneg (iteratedFDeriv ℝ r (fun y => a y (u y)) x 𝐞[i] -
      a x (iteratedFDeriv ℝ r u x 𝐞[i]))
    have h6 : ‖a x (iteratedFDeriv ℝ r u x 𝐞[i])‖ ^ 2 ≤
        C ^ 2 * ‖iteratedFDeriv ℝ r u x 𝐞[i]‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h4 h2 2
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (‖a x (iteratedFDeriv ℝ r u x 𝐞[i])‖ -
      ‖iteratedFDeriv ℝ r (fun y => a y (u y)) x 𝐞[i] - a x (iteratedFDeriv ℝ r u x 𝐞[i])‖)]
  have hI2 : Integrable fun x => ∑ s ∈ Finset.range r, ∑ i' : Fin s → Fin n,
      ‖iteratedFDeriv ℝ s u x 𝐞[i']‖ ^ 2 :=
    integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun i' _ => hsq s i'
  have hint : Integrable fun x => 2 * C ^ 2 * ‖iteratedFDeriv ℝ r u x 𝐞[i]‖ ^ 2 + 2 * K *
      ∑ s ∈ Finset.range r, ∑ i' : Fin s → Fin n, ‖iteratedFDeriv ℝ s u x 𝐞[i']‖ ^ 2 :=
    ((hsq r i).const_mul _).add (hI2.const_mul _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint
    (ae_of_all _ hpt)).trans ?_
  rw [integral_add ((hsq r i).const_mul _) (hI2.const_mul _), integral_const_mul,
    integral_const_mul,
    integral_finsetSum _ fun s _ => integrable_finsetSum _ fun i' _ => hsq s i']
  simp_rw [integral_finsetSum _ fun i' _ => hsq _ i']
  have hN := hkNormSq_nonneg' k w u
  have e1 : ∫ x, ‖iteratedFDeriv ℝ r u x 𝐞[i]‖ ^ 2 ≤ hkNormSq k w u := by
    simpa [w] using integral_le_hkNormSq hr w i u
  have e2 : ∑ s ∈ Finset.range r, ∑ i' : Fin s → Fin n, ∫ x, ‖iteratedFDeriv ℝ s u x 𝐞[i']‖ ^ 2 ≤
      hkNormSq k w u := by
    rw [hkNormSq]
    simp only [w, ContinuousWeight.one_apply, one_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun s _ _ => Finset.sum_nonneg fun i' _ => integral_nonneg fun x => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 * C ^ 2),
    mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * K)]

/-- Multiplication by a smooth matrix function with bounded derivatives (orders `0, …, k`) is
bounded on `Hᵏ`, with a bound depending only on the derivative bounds. -/
private theorem exists_mulHk_bound (k : ℕ) (C : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (a : Sp n → (St m →L[ℂ] St m)) (ha : ContDiff ℝ ∞ a),
      (∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ C) →
      ∃ Ma : Hk n m k →L[ℂ] Hk n m k,
        (∀ U, Ma (ofTestFunction U) = ofTestFunction (mulT ha U)) ∧ ∀ u, ‖Ma u‖ ≤ K * ‖u‖ := by
  set Kr : ℕ → ℝ := fun r => 2 * C ^ 2 + 2 * commCst n r C
  have hKr : ∀ r, 0 ≤ Kr r := fun r => by
    have := commCst_nonneg n r C
    positivity
  set Km := ∑ r ∈ Finset.range (k + 1), Kr r
  have hKm : ∀ r ∈ Finset.range (k + 1), Kr r ≤ Km := fun r hr =>
    Finset.single_le_sum (fun s _ => hKr s) hr
  set Kt := ∑ r ∈ Finset.range (k + 1), ∑ _i : Fin r → Fin n, Km
  have hKt : 0 ≤ Kt := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun s _ => hKr s
  refine ⟨√Kt, Real.sqrt_nonneg _, fun a ha hab => ?_⟩
  refine exists_ext k (testFunctionToWeightedWkpSpace ℂ volume
    (ContinuousWeight.one (⊤ : Opens (Sp n))) 2 k (St m) ∘ₗ mulT ha) fun U => ?_
  change ‖(ofTestFunction (mulT ha U) : Hk n m k)‖ ≤ _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hKt, norm_ofTest_sq_eq, norm_sq_ofTestFunction_eq_hkNormSq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [toLpT_apply, norm_testToLp_sq]
  have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  refine (integral_iteratedFDeriv_mul_le ha hab hrk i U).trans ?_
  gcongr
  · exact hkNormSq_nonneg' _ _ _
  · exact hKm r hr

end Mult

/-! ### The cutoff and its commutator with `L` -/

section Cutoff

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- `χ_R` as a matrix function. -/
private def chiM (R : ℝ) (x : Sp n) : St m →L[ℂ] St m :=
  (cutoffFn R x : ℂ) • ContinuousLinearMap.id ℂ (St m)

/-- `chiM (n := n) (m := m) R` is smooth. -/
private theorem contDiff_chiM (R : ℝ) : ContDiff ℝ ∞ (chiM (n := n) (m := m) R) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFn R)).smul contDiff_const

/-- The norm of `chiM (m := m) R x` is bounded above by `1`. -/
private theorem norm_chiM_le (R : ℝ) (x : Sp n) : ‖chiM (m := m) R x‖ ≤ 1 := by
  rw [chiM, norm_smul, Complex.norm_real, cutoffFn, Real.norm_of_nonneg
    (EuclideanBallCutoff.cutoff_nonneg _ _ _)]
  exact mul_le_one₀ (EuclideanBallCutoff.cutoff_le_one _ _ _) (norm_nonneg _)
    ContinuousLinearMap.norm_id_le

/-- `chiM (m := m) R x` is self-adjoint. -/
private theorem isSelfAdjoint_chiM (R : ℝ) (x : Sp n) : IsSelfAdjoint (chiM (m := m) R x) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v => ?_
  change ⟪chiM R x u, v⟫_ℂ = ⟪u, chiM R x v⟫_ℂ
  simp only [chiM, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]

/-- `smulTest (cutoffFn R) (contDiff_cutoffFn R) U` equals `mulT (contDiff_chiM R) U`. -/
private theorem smulTest_eq_mulT (R : ℝ) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    smulTest (cutoffFn R) (contDiff_cutoffFn R) U = mulT (contDiff_chiM R) U :=
  TestFunction.ext fun x => by simp [chiM, Complex.coe_smul]

/-- `T (M_a u) = a · T u`, from the identity on test functions. -/
private theorem toL2one_comm {k : ℕ} {a : Sp n → (St m →L[ℂ] St m)} (ha : ContDiff ℝ ∞ a)
    {M : L2 n m →L[ℂ] L2 n m}
    (hM : ∀ g, (M g : Sp n → St m) =ᵐ[volume] fun x => a x (g x))
    {Ma : Hk n m k →L[ℂ] Hk n m k}
    (hMa : ∀ U, Ma (ofTestFunction U) = ofTestFunction (mulT ha U))
    (u : Hk n m k) : toL2one k (Ma u) = M (toL2one k u) := by
  refine (denseRange_ofTestFunction_hk k).induction_on
    (p := fun u => toL2one k (Ma u) = M (toL2one k u)) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun U => ?_
  rw [hMa, toL2one_ofTestFunction, toL2one_ofTestFunction, ← toLpT_apply, ← toLpT_apply,
    toLpT_mulT ha hM]

/-- If `0 < R` and `∀ g, (M g : Sp n → St m) =ᵐ[volume] fun x => chiM R x (g x)`, then `toL2one k
(cutMul k R u)` equals `M (toL2one k u)`. -/
private theorem toL2one_cutMul {k : ℕ} {R : ℝ} (hR : 0 < R) {M : L2 n m →L[ℂ] L2 n m}
    (hM : ∀ g, (M g : Sp n → St m) =ᵐ[volume] fun x => chiM R x (g x)) (u : Hk n m k) :
    toL2one k (cutMul k R u) = M (toL2one k u) :=
  toL2one_comm (contDiff_chiM R) hM (fun U => by rw [cutMul_ofTest k hR, smulTest_eq_mulT]) u

/-- The commutator `[L, χ_R] = −Σₗ (∂ₗχ_R) Aₗ`, up to sign. -/
private def errFn (R : ℝ) (x : Sp n) : St m →L[ℂ] St m :=
  ∑ l, fderiv ℝ (cutoffFn R) x (EuclideanSpace.single l 1) • S.A l x

/-- The map `fun x => fderiv ℝ (cutoffFn (n := n) R) x (EuclideanSpace.single l 1)` is smooth. -/
private theorem contDiff_pd_cutoffFn (R : ℝ) (l : Fin n) :
    ContDiff ℝ ∞ fun x => fderiv ℝ (cutoffFn (n := n) R) x (EuclideanSpace.single l 1) :=
  ((contDiff_cutoffFn R).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- `S.errFn R` is smooth. -/
private theorem contDiff_errFn (R : ℝ) : ContDiff ℝ ∞ (S.errFn R) :=
  ContDiff.sum fun l _ => (contDiff_pd_cutoffFn R l).smul (S.contDiff_A l)

/-- `S.errFn R x v` expands as the sum `∑ l, fderiv ℝ (cutoffFn R) x (EuclideanSpace.single l 1) •
S.A l x v`. -/
private theorem errFn_apply (R : ℝ) (x : Sp n) (v : St m) :
    S.errFn R x v = ∑ l, fderiv ℝ (cutoffFn R) x (EuclideanSpace.single l 1) • S.A l x v := by
  simp [errFn]

/-- `S.errFn R x` is self-adjoint. -/
private theorem isSelfAdjoint_errFn (R : ℝ) (x : Sp n) : IsSelfAdjoint (S.errFn R x) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v => ?_
  change ⟪S.errFn R x u, v⟫_ℂ = ⟪u, S.errFn R x v⟫_ℂ
  rw [errFn_apply, errFn_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, S.inner_A_left]

/-- Derivatives of `∂ₗχ_R` vanish outside `‖x‖ ≤ 3R`. -/
private theorem iteratedFDeriv_pd_cutoffFn_eq_zero {R : ℝ} (hR : 0 < R) (l : Fin n) (p : ℕ)
    {x : Sp n} (hx : 3 * R < ‖x‖) :
    iteratedFDeriv ℝ p (fun y => fderiv ℝ (cutoffFn (n := n) R) y (EuclideanSpace.single l 1))
      x = 0 := by
  have h1 : cutoffFn (n := n) R =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact cutoffFn_eq_zero hR hy.le
  have h2 : (fun y => fderiv ℝ (cutoffFn (n := n) R) y (EuclideanSpace.single l 1)) =ᶠ[𝓝 x]
      fun _ => 0 := by
    filter_upwards [h1.fderiv (𝕜 := ℝ)] with y hy
    simp [hy]
  rw [(h2.iteratedFDeriv ℝ p).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

/-- `‖Dʲ(Σₗ (∂ₗχ_R) Aₗ)‖ ≤ C_E` for `j ≤ k` and `R ≥ 1` (`Aₗ` grows linearly, `∂χ_R = O(1/R)`
is supported in `‖x‖ ≤ 3R`). -/
private theorem exists_norm_iteratedFDeriv_errFn_le {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) :
    ∃ CE, ∀ R : ℝ, 1 ≤ R → ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (S.errFn R) x‖ ≤ CE := by
  obtain ⟨Cχ, hCχ⟩ := exists_norm_iteratedFDeriv_cutoffFn_le (n := n)
  have hC := hS.nonneg
  set Cm := ∑ p ∈ Finset.range (k + 2), |Cχ p|
  have hCm : 0 ≤ Cm := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Q : Fin n → ℝ := fun l => 2 ^ k * Cm * (‖S.A l 0‖ + 4 * C)
  have hQ : ∀ l, 0 ≤ Q l := fun l =>
    mul_nonneg (mul_nonneg (by positivity) hCm) (by have := norm_nonneg (S.A l 0); linarith)
  refine ⟨∑ l, (k + 1) * Q l, fun R hR j hj x => ?_⟩
  have hR0 : 0 < R := by linarith
  -- bounds for the factors
  have hf : ∀ (l : Fin n) (p : ℕ), p ≤ k →
      ‖iteratedFDeriv ℝ p (fun y => fderiv ℝ (cutoffFn (n := n) R) y
        (EuclideanSpace.single l 1)) x‖ ≤ Cm / R := by
    intro l p hp
    refine (norm_iteratedFDeriv_clm_apply_const (((contDiff_cutoffFn R).fderiv_right (m := ∞)
      le_rfl).contDiffAt) (mod_cast le_top)).trans ?_
    have hs : ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := by simp
    rw [hs, one_mul, norm_iteratedFDeriv_fderiv]
    refine (hCχ (p + 1) R hR x).trans ?_
    have h1 : Cχ (p + 1) ≤ Cm :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |Cχ p|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
    have h2 : R ≤ R ^ (p + 1) := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ (p + 1) := pow_le_pow_right₀ hR (by omega)
    calc Cχ (p + 1) / R ^ (p + 1) ≤ Cm / R ^ (p + 1) := by gcongr
      _ ≤ Cm / R := by gcongr
  have hAq : ∀ (l : Fin n) (q : ℕ), q ≤ k →
      ‖iteratedFDeriv ℝ q (S.A l) x‖ ≤ ‖S.A l 0‖ + C + C * ‖x‖ := by
    intro l q hq
    rcases Nat.eq_zero_or_pos q with rfl | hq1
    · rw [norm_iteratedFDeriv_zero]
      have := S.norm_A_sub_le hS l x 0
      rw [sub_zero] at this
      calc ‖S.A l x‖ ≤ ‖S.A l 0‖ + ‖S.A l x - S.A l 0‖ := norm_le_norm_add_norm_sub' _ _
        _ ≤ _ := by linarith
    · have := (hA l).deriv_le q hq1 hq x
      have := norm_nonneg (S.A l 0)
      have := norm_nonneg x
      nlinarith
  have hsum : iteratedFDeriv ℝ j (S.errFn R) x = ∑ l, iteratedFDeriv ℝ j
      (fun y => fderiv ℝ (cutoffFn R) y (EuclideanSpace.single l 1) • S.A l y) x := by
    rw [show S.errFn R = fun y => ∑ l, fderiv ℝ (cutoffFn R) y (EuclideanSpace.single l 1) •
      S.A l y from rfl]
    exact iteratedFDeriv_fun_sum_apply fun l _ =>
      ((contDiff_pd_cutoffFn R l).smul (S.contDiff_A l)).contDiffAt.of_le (mod_cast le_top)
  rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  refine (norm_iteratedFDeriv_smul_le (contDiff_pd_cutoffFn R l) (S.contDiff_A l) x
    (mod_cast le_top)).trans ?_
  by_cases hx : ‖x‖ ≤ 3 * R
  · have hterm : ∀ p ∈ Finset.range (j + 1), (j.choose p : ℝ) *
        ‖iteratedFDeriv ℝ p (fun y => fderiv ℝ (cutoffFn (n := n) R) y
          (EuclideanSpace.single l 1)) x‖ * ‖iteratedFDeriv ℝ (j - p) (S.A l) x‖ ≤ Q l := by
      intro p hp
      have hp' : p ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
      have h1 : (j.choose p : ℝ) ≤ 2 ^ k :=
        (Nat.cast_le.2 (Nat.choose_le_two_pow j p)).trans (by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj)
      have h2 := hf l p (hp'.trans hj)
      have h3 := hAq l (j - p) (by omega)
      have h4 : (‖S.A l 0‖ + C + C * ‖x‖) / R ≤ ‖S.A l 0‖ + 4 * C := by
        rw [div_le_iff₀ hR0]
        have := norm_nonneg (S.A l 0)
        nlinarith
      calc (j.choose p : ℝ) * ‖iteratedFDeriv ℝ p (fun y => fderiv ℝ (cutoffFn (n := n) R) y
            (EuclideanSpace.single l 1)) x‖ * ‖iteratedFDeriv ℝ (j - p) (S.A l) x‖
          ≤ 2 ^ k * (Cm / R) * (‖S.A l 0‖ + C + C * ‖x‖) :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
              (by positivity)
        _ = 2 ^ k * Cm * ((‖S.A l 0‖ + C + C * ‖x‖) / R) := by ring
        _ ≤ Q l := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by positivity) hCm)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj) (hQ l)
  · push Not at hx
    simp only [iteratedFDeriv_pd_cutoffFn_eq_zero hR0 l _ hx, norm_zero, mul_zero, zero_mul,
      Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (hQ l)

end Cutoff

section CutoffWeak

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- `chiM R x v` equals `cutoffFn R x • v`. -/
private theorem chiM_apply (R : ℝ) (x : Sp n) (v : St m) : chiM R x v = cutoffFn R x • v := by
  simp [chiM, Complex.coe_smul]

/-- `χ L' φ = L'(χ φ) − E φ`, with `E = Σₗ (∂ₗχ) Aₗ`. -/
private theorem mulT_chiM_adjoint (R : ℝ) (φ : 𝓓((⊤ : Opens (Sp n)), St m)) :
    mulT (contDiff_chiM R) (S.adjoint.opTest φ) =
      S.adjoint.opTest (mulT (contDiff_chiM R) φ) - mulT (S.contDiff_errFn R) φ := by
  refine TestFunction.ext fun x => ?_
  have e : ((mulT (contDiff_chiM R) φ : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m) =
      fun y => cutoffFn R y • (φ : Sp n → St m) y := funext fun y => chiM_apply R y _
  change chiM R x (S.adjoint.op (φ : Sp n → St m) x) =
    S.adjoint.op ((mulT (contDiff_chiM R) φ : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m) x -
      S.errFn R x ((φ : Sp n → St m) x)
  rw [e, S.adjoint.op_smul (contDiff_cutoffFn R) φ.contDiff x, chiM_apply, errFn_apply]
  simp [adjoint, smul_neg, Finset.sum_neg_distrib]

/-- **The cutoff weak equation**: `L(χ U) = χ F − E U` weakly. -/
private theorem inner_cutoff_weak {k : ℕ} {U F : Hk n m k}
    (h : ∀ φ : 𝓓((⊤ : Opens (Sp n)), St m),
      ⟪toL2one k U, toLpT (S.adjoint.opTest φ)⟫_ℂ = ⟪toL2one k F, toLpT φ⟫_ℂ)
    (R : ℝ) {Mχ : L2 n m →L[ℂ] L2 n m}
    (hMχ : ∀ g, (Mχ g : Sp n → St m) =ᵐ[volume] fun x => chiM R x (g x))
    {ME : L2 n m →L[ℂ] L2 n m}
    (hME : ∀ g, (ME g : Sp n → St m) =ᵐ[volume] fun x => S.errFn R x (g x))
    (φ : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ⟪Mχ (toL2one k U), toLpT (S.adjoint.opTest φ)⟫_ℂ =
      ⟪Mχ (toL2one k F) - ME (toL2one k U), toLpT φ⟫_ℂ := by
  rw [inner_mulL2_symm (isSelfAdjoint_chiM R) hMχ, ← toLpT_mulT (contDiff_chiM R) hMχ,
    mulT_chiM_adjoint, map_sub, inner_sub_right, h, toLpT_mulT _ hMχ, toLpT_mulT _ hME,
    ← inner_mulL2_symm (isSelfAdjoint_chiM R) hMχ, ← inner_mulL2_symm (S.isSelfAdjoint_errFn R) hME,
    inner_sub_left]

end CutoffWeak

/-! ### Derivatives of convolutions -/

section Convolution

variable {n m : ℕ}

/-- `∂_{(a, i)} κ = ∂_a ∂_i κ` for a smooth real function `κ`. -/
private theorem iteratedFDeriv_cons_apply_real {r : ℕ} (a : Fin n) (i : Fin r → Fin n)
    {κ : Sp n → ℝ} (hκ : ContDiff ℝ ∞ κ) (z : Sp n) :
    iteratedFDeriv ℝ (r + 1) κ z 𝐞[(Fin.cons a i : Fin (r + 1) → Fin n)] =
      fderiv ℝ (fun y => iteratedFDeriv ℝ r κ y 𝐞[i]) z (EuclideanSpace.single a 1) := by
  rw [single_comp_cons, iteratedFDeriv_succ_apply_cons
    ((hκ.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) z)]

/-- Derivatives of `κ ⋆ g` fall on the kernel. -/
private theorem iteratedFDeriv_convolution_left {κ : Sp n → ℝ} (hκc : HasCompactSupport κ)
    (hκ : ContDiff ℝ ∞ κ) {g : Sp n → St m} (hg : LocallyIntegrable g volume) {r : ℕ}
    (i : Fin r → Fin n) :
    (fun x => iteratedFDeriv ℝ r (κ ⋆[lsmul ℝ ℝ, volume] g) x 𝐞[i]) =
      (fun z => iteratedFDeriv ℝ r κ z 𝐞[i]) ⋆[lsmul ℝ ℝ, volume] g := by
  induction r with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_apply]
  | succ r ih =>
    obtain ⟨a, t, rfl⟩ : ∃ a t, i = Fin.cons a t := ⟨i 0, Fin.tail i, (Fin.cons_self_tail i).symm⟩
    have hcv : ContDiff ℝ ∞ (κ ⋆[lsmul ℝ ℝ, volume] g) :=
      hκc.contDiff_convolution_left _ (n := ⊤) hκ hg
    funext x
    rw [iteratedFDeriv_cons_apply ((hcv.differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _)) x), ih t, pd,
      PDEResLib.fderiv_convolution_lsmul_apply_of_hasCompactSupport
        ((contDiff_iteratedFDeriv_apply hκ r _).of_le (by simp))
        (hasCompactSupport_iteratedFDeriv_apply hκc r _) hg]
    congr 1
    funext z
    rw [iteratedFDeriv_cons_apply_real a t hκ]

/-- Derivatives of the reflected kernel `y ↦ κ(x − y) e`. -/
private theorem iteratedFDeriv_kernel {κ : Sp n → ℝ} (hκ : ContDiff ℝ ∞ κ) (x : Sp n) (e : St m)
    {r : ℕ} (i : Fin r → Fin n) :
    (fun y => iteratedFDeriv ℝ r (fun y => κ (x - y) • e) y 𝐞[i]) =
      fun y => ((-1 : ℝ) ^ r * iteratedFDeriv ℝ r κ (x - y) 𝐞[i]) • e := by
  induction r with
  | zero =>
    funext y
    simp
  | succ r ih =>
    obtain ⟨a, t, rfl⟩ : ∃ a t, i = Fin.cons a t := ⟨i 0, Fin.tail i, (Fin.cons_self_tail i).symm⟩
    have hφ : ContDiff ℝ ∞ (fun y => κ (x - y) • e) :=
      (hκ.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
    have hκ₁ : ContDiff ℝ ∞ (fun z => (-1 : ℝ) ^ r * iteratedFDeriv ℝ r κ z 𝐞[t]) :=
      contDiff_const.mul (contDiff_iteratedFDeriv_apply hκ r _)
    funext y
    rw [iteratedFDeriv_cons_apply ((hφ.differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _)) y), ih t, pd_kernel hκ₁ x e a y,
      fderiv_const_mul ((contDiff_iteratedFDeriv_apply hκ r _).differentiable (by simp) _),
      smul_apply, ← iteratedFDeriv_cons_apply_real a t hκ, smul_eq_mul, ← neg_smul, pow_succ]
    ring_nf

end Convolution

/-! ### Mollified `Hᵏ` elements -/

section Moll

variable {n m : ℕ}

/-- `(g : Sp n → St m)` is locally integrable with respect to `volume`. -/
private theorem locallyIntegrable_L2 (g : L2 n m) : LocallyIntegrable (g : Sp n → St m) volume :=
  (Lp.memLp g).locallyIntegrable one_le_two

/-- `∂ᵢ(ρ_ε ⋆ u) = ρ_ε ⋆ ∂ᵢu` for `u ∈ Hᵏ`, `|i| ≤ k`. -/
private theorem iteratedFDeriv_convolution_toL2one {k r : ℕ} (hr : r ≤ k) (i : Fin r → Fin n)
    (u : Hk n m k) {ε : ℝ} (_hε : 0 < ε) :
    (fun x => iteratedFDeriv ℝ r ((bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume]
        (toL2one k u : Sp n → St m)) x 𝐞[i]) =
      (bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (dL2 hr i u : Sp n → St m) := by
  set ρ := (bumpOfRadius (Sp n) ε).normed volume
  have hρc : HasCompactSupport ρ := (bumpOfRadius (Sp n) ε).hasCompactSupport_normed
  have hρ : ContDiff ℝ ∞ ρ := (bumpOfRadius (Sp n) ε).contDiff_normed (n := ⊤)
  have hg := locallyIntegrable_L2 (toL2one k u)
  rw [iteratedFDeriv_convolution_left hρc hρ hg i]
  funext x
  refine ext_inner_left ℂ fun e => ?_
  have hφ := isTest_kernel hρc hρ x e
  set φT : 𝓓((⊤ : Opens (Sp n)), St m) := hφ.toTestFunction
  have hφT : ((derivT i φT : 𝓓((⊤ : Opens (Sp n)), St m)) : Sp n → St m) =
      fun y => ((-1 : ℝ) ^ r * iteratedFDeriv ℝ r ρ (x - y) 𝐞[i]) • e :=
    iteratedFDeriv_kernel hρ x e i
  have hsgn : ((-1 : ℂ) ^ r) * ((-1 : ℂ) ^ r) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [((hasCompactSupport_iteratedFDeriv_apply hρc r _).convolutionExists_left _
      (continuous_iteratedFDeriv_apply (contDiff_infty.1 hρ r) _) hg
      x).inner_convolution_lsmul_eq_integral_comp_sub,
    (hρc.convolutionExists_left _ hρ.continuous (locallyIntegrable_L2 _)
      x).inner_convolution_lsmul_eq_integral_comp_sub,
    ← inner_testToLp_left hφ, ← inner_conj_symm]
  change _ = (starRingEnd ℂ) ⟪dL2 hr i u, toLpT φT⟫_ℂ
  rw [inner_dL2_test, map_mul, inner_conj_symm, toLpT_apply, inner_testToLp_left]
  simp only [hφT, map_pow, map_neg, map_one]
  have hpt : ∀ y, ⟪((-1 : ℝ) ^ r * iteratedFDeriv ℝ r ρ (x - y) 𝐞[i]) • e,
      (toL2one k u : Sp n → St m) y⟫_ℂ =
      (-1 : ℂ) ^ r * ⟪iteratedFDeriv ℝ r ρ (x - y) 𝐞[i] • e, (toL2one k u : Sp n → St m) y⟫_ℂ :=
    fun y => by
      rw [mul_smul, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
      push_cast
      ring
  simp_rw [hpt]
  rw [integral_const_mul, ← mul_assoc, hsgn, one_mul]

/-- `ρ_ε ⋆ (χ_R u)` is a test function. -/
private theorem isTest_convolution_of_ae {g : Sp n → St m} (hg : LocallyIntegrable g volume)
    {R : ℝ} (hgR : ∀ᵐ y ∂volume, R < ‖y‖ → g y = 0) {ε : ℝ} (hε : 0 < ε) :
    IsTest ((bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] g) := by
  refine ⟨(bumpOfRadius (Sp n) ε).hasCompactSupport_normed.contDiff_convolution_left _ (n := ⊤)
      ((bumpOfRadius (Sp n) ε).contDiff_normed (n := ⊤)) hg,
    HasCompactSupport.intro (isCompact_closedBall (0 : Sp n) (R + ε)) fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [convolution_lsmul_swap]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hgR] with y hy
  by_cases hyR : R < ‖y‖
  · simp [hy hyR]
  · push Not at hyR
    have : ε < ‖x - y‖ := by
      have := norm_sub_norm_le x y
      linarith
    have h0 : (bumpOfRadius (Sp n) ε).normed volume (x - y) = 0 :=
      Function.notMem_support.mp fun h => by
        have := PDEResLib.support_bumpOfRadius_normed_subset hε h
        rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith
    simp [h0]

end Moll

/-! ### The `L²` Friedrichs bound -/

section FriedrichsL2

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- `‖L(ρ_ε ⋆ V)‖_{L²} ≤ ‖G‖ + B ‖V‖` for a weak solution of `L V = G`. -/
theorem exists_eLpNorm_op_convolution_le {C : ℝ} (hS : S.Regular C) :
    ∃ B, 0 ≤ B ∧ ∀ V G : L2 n m, (∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪V, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ = ⟪G, testToLp hφ⟫_ℂ) →
      ∀ ε : ℝ, 0 < ε → eLpNorm (S.op ((bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume]
        (V : Sp n → St m))) 2 volume ≤ ENNReal.ofReal (‖G‖ + B * ‖V‖) := by
  obtain ⟨M₀, hM₀', hM₀⟩ := exists_bumpOfRadius_normed_bound n
  obtain ⟨M₁, hM₁', hM₁⟩ := exists_fderiv_bumpOfRadius_normed_bound n
  have hC := hS.nonneg
  set K' := C * (n * M₁ + (n + 2) * M₀)
  have hK'0 : 0 ≤ K' := by positivity
  set B := (ENNReal.ofReal K' * volume (Metric.ball (0 : Sp n) 1)).toReal
  have hBe : ENNReal.ofReal K' * volume (Metric.ball (0 : Sp n) 1) = ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne)).symm
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨B, hB0, fun V G h ε hε => ?_⟩
  set ρ := (bumpOfRadius (Sp n) ε).normed volume
  have hρc : HasCompactSupport ρ := (bumpOfRadius (Sp n) ε).hasCompactSupport_normed
  set v := ρ ⋆[lsmul ℝ ℝ, volume] (V : Sp n → St m)
  have hv : ContDiff ℝ ∞ v := hρc.contDiff_convolution_left _ (n := ⊤)
    ((bumpOfRadius (Sp n) ε).contDiff_normed (n := ⊤)) (locallyIntegrable_L2 V)
  have hcG := hρc.continuous_convolution_left (lsmul ℝ ℝ)
    (bumpOfRadius (Sp n) ε).continuous_normed (locallyIntegrable_L2 G)
  have hsplit : S.op v = ρ ⋆[lsmul ℝ ℝ, volume] (G : Sp n → St m) +
      fun x => S.op v x - (ρ ⋆[lsmul ℝ ℝ, volume] (G : Sp n → St m)) x := by
    funext x; simp
  have hVe : eLpNorm (V : Sp n → St m) 2 volume = ENNReal.ofReal ‖V‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top V)]
  have hGe : eLpNorm (G : Sp n → St m) 2 volume = ENNReal.ofReal ‖G‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G)]
  rw [hsplit]
  refine (eLpNorm_add_le hcG.aestronglyMeasurable
    ((S.continuous_op hv).sub hcG).aestronglyMeasurable one_le_two).trans ?_
  have h1 : eLpNorm (ρ ⋆[lsmul ℝ ℝ, volume] (G : Sp n → St m)) 2 volume ≤ ENNReal.ofReal ‖G‖ :=
    (PDEResLib.eLpNorm_normed_convolution_le _ one_le_two
      (Lp.aestronglyMeasurable G)).trans hGe.le
  have h2 : eLpNorm (fun x => S.op v x - (ρ ⋆[lsmul ℝ ℝ, volume] (G : Sp n → St m)) x) 2
      volume ≤ ENNReal.ofReal (B * ‖V‖) := by
    refine (PDEResLib.eLpNorm_le_of_enorm_le_boxKernel one_le_two hK'0 hε
      (Lp.aestronglyMeasurable V) (Filter.Eventually.of_forall
        (S.enorm_op_convolution_sub_le h hS hε hM₀' hM₁' (hM₀ ε hε) (hM₁ ε hε)))).trans
      (le_of_eq ?_)
    rw [hBe, hVe, ← ENNReal.ofReal_mul hB0]
  calc _ ≤ ENNReal.ofReal ‖G‖ + ENNReal.ofReal (B * ‖V‖) := add_le_add h1 h2
    _ = _ := (ENNReal.ofReal_add (norm_nonneg _) (by positivity)).symm

end FriedrichsL2


/-! ### Assembly -/

section Main

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- The bound on the derivatives of `L ψ`, `ψ = ρ_ε ⋆ W` for a weak solution `L W = Y`:
`‖∂ᵢ L ψ‖_{L²} ≤ ‖Y‖ + Cᵢ ‖W‖ + B ‖W‖ + Cᵢ ‖W‖`. -/
private theorem norm_toLpT_derivT_opTest_le {k : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hBf : ∀ V G : L2 n m, (∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪V, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ = ⟪G, testToLp hφ⟫_ℂ) →
      ∀ ε : ℝ, 0 < ε → eLpNorm (S.op ((bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume]
        (V : Sp n → St m))) 2 volume ≤ ENNReal.ofReal (‖G‖ + B * ‖V‖))
    {r : ℕ} (hrk : r ≤ k) (i : Fin r → Fin n) {CΓ : ℝ} (hCΓ0 : 0 ≤ CΓ)
    (hΓ : ∃ Γ : Hk n m k →L[ℂ] L2 n m,
      (∀ U, Γ (ofTestFunction U) = toLpT (gammaT S i U)) ∧ ∀ u, ‖Γ u‖ ≤ CΓ * ‖u‖)
    {W Y : Hk n m k}
    (hWY : ∀ φ : 𝓓((⊤ : Opens (Sp n)), St m),
      ⟪toL2one k W, toLpT (S.adjoint.opTest φ)⟫_ℂ = ⟪toL2one k Y, toLpT φ⟫_ℂ)
    {ε : ℝ} (hε : 0 < ε) (ψ : 𝓓((⊤ : Opens (Sp n)), St m))
    (hψ : (ψ : Sp n → St m) =
      (bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (toL2one k W : Sp n → St m))
    (hψn : ‖(ofTestFunction ψ : Hk n m k)‖ ≤ ‖W‖) :
    ‖toLpT (derivT i (S.opTest ψ))‖ ≤ ‖Y‖ + CΓ * ‖W‖ + B * ‖W‖ + CΓ * ‖W‖ := by
  obtain ⟨Γ, hΓ1, hΓ2⟩ := hΓ
  set V := dL2 hrk i W
  set G := dL2 hrk i Y - Γ W
  have hVG : ∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪V, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ = ⟪G, testToLp hφ⟫_ℂ := fun φ hφ =>
    S.inner_dL2_weak hrk i Γ hΓ1 hWY hφ.toTestFunction
  have hiψ : (fun x => iteratedFDeriv ℝ r (ψ : Sp n → St m) x 𝐞[i]) =
      (bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (V : Sp n → St m) := by
    rw [hψ]
    exact iteratedFDeriv_convolution_toL2one hrk i W hε
  -- `∂ᵢ L ψ = L ∂ᵢ ψ + Γᵢ ψ`
  have hsplit : derivT i (S.opTest ψ) = S.opTest (derivT i ψ) + gammaT S i ψ := by
    simp [gammaT]
  rw [hsplit, map_add]
  have h1 : ‖toLpT (S.opTest (derivT i ψ))‖ ≤ ‖G‖ + B * ‖V‖ := by
    rw [toLpT_apply]
    refine norm_testToLp_le (isTest_testFunction _)
      (add_nonneg (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))) ?_
    change eLpNorm (S.op (fun x => iteratedFDeriv ℝ r (ψ : Sp n → St m) x 𝐞[i])) 2 volume ≤ _
    rw [hiψ]
    exact hBf V G hVG ε hε
  have h2 : ‖toLpT (gammaT S i ψ)‖ ≤ CΓ * ‖W‖ := by
    rw [← hΓ1]
    exact (hΓ2 _).trans (mul_le_mul_of_nonneg_left hψn hCΓ0)
  have hV : ‖V‖ ≤ ‖W‖ := norm_dL2_le hrk i W
  have hG : ‖G‖ ≤ ‖Y‖ + CΓ * ‖W‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_dL2_le hrk i Y) (hΓ2 W))
  have e2 := mul_le_mul_of_nonneg_left hV hB0
  calc ‖toLpT (S.opTest (derivT i ψ)) + toLpT (gammaT S i ψ)‖
      ≤ ‖G‖ + B * ‖V‖ + CΓ * ‖W‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ _ := by linarith

/-- **The approximating test functions** `ψ = ρ_ε ⋆ (χ_R U)`: `ψ → U` in `Hᵏ` and `‖L ψ‖_{Hᵏ}`
is bounded. -/
private theorem exists_test_approx_hk {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C) {U F : Hk n m k}
    (h : ∀ φ : 𝓓((⊤ : Opens (Sp n)), St m),
      ⟪toL2one k U, toLpT (S.adjoint.opTest φ)⟫_ℂ = ⟪toL2one k F, toLpT φ⟫_ℂ) :
    ∃ M, ∀ η > 0, ∃ ψ : 𝓓((⊤ : Opens (Sp n)), St m), ‖(ofTestFunction ψ : Hk n m k) - U‖ ≤ η ∧
      ‖(ofTestFunction (S.opTest ψ) : Hk n m k)‖ ≤ M := by
  -- constants
  obtain ⟨Cχ, hCχ⟩ := exists_norm_cutMul_le (n := n) (m := m) k
  obtain ⟨CE, hCE⟩ := S.exists_norm_iteratedFDeriv_errFn_le hS hA
  obtain ⟨KE, hKE0, hKE⟩ := exists_mulHk_bound (n := n) (m := m) k CE
  obtain ⟨B, hB0, hBf⟩ := S.exists_eLpNorm_op_convolution_le hS
  have hΓ : ∀ r, ∃ CΓ : ℝ, 0 ≤ CΓ ∧ (r ≤ k → ∀ i : Fin r → Fin n,
      ∃ Γ : Hk n m k →L[ℂ] L2 n m,
        (∀ U, Γ (ofTestFunction U) = toLpT (gammaT S i U)) ∧ ∀ u, ‖Γ u‖ ≤ CΓ * ‖u‖) := by
    intro r
    by_cases hr : r ≤ k
    · obtain ⟨CΓ, h0, h1⟩ := S.exists_gamma hA hB hr
      exact ⟨CΓ, h0, fun _ => h1⟩
    · exact ⟨0, le_rfl, fun h => absurd h hr⟩
  choose CΓ hCΓ0 hΓ using hΓ
  have hCχ0 : 0 ≤ Cχ := (ContinuousLinearMap.opNorm_nonneg _).trans (hCχ 1 le_rfl)
  set Mr : ℕ → ℝ := fun r => Cχ * ‖F‖ + KE * ‖U‖ + 2 * CΓ r * (Cχ * ‖U‖) + B * (Cχ * ‖U‖)
  refine ⟨√(∑ r ∈ Finset.range (k + 1), ∑ _i : Fin r → Fin n, Mr r ^ 2), fun η hη => ?_⟩
  -- the parameters `R` and `ε`
  obtain ⟨R, hR1, hRU⟩ : ∃ R : ℝ, 1 ≤ R ∧ ‖cutMul k R U - U‖ < η / 2 := by
    obtain ⟨R, h1, h2⟩ := (((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_cutMul k U)).eventually
      (gt_mem_nhds (half_pos hη))).and (eventually_ge_atTop 1)).exists
    exact ⟨R, h2, h1⟩
  obtain ⟨ε, hε, hεU⟩ : ∃ ε : ℝ, 0 < ε ∧ ‖moll k ε U - U‖ < η / 2 := by
    obtain ⟨ε, h1, h2⟩ := (((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_moll k U)).eventually
      (gt_mem_nhds (half_pos hη))).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  have hR0 : 0 < R := by linarith
  -- multiplication operators
  obtain ⟨Mχ, hMχ⟩ :=
    exists_mulL2 (contDiff_chiM (n := n) (m := m) R).continuous (norm_chiM_le R)
  have hEb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (S.errFn R) x‖ ≤ CE := hCE R hR1
  obtain ⟨ME, hME⟩ := exists_mulL2 (S.contDiff_errFn R).continuous (c := CE)
    (fun x => by simpa using hEb 0 (Nat.zero_le _) x)
  obtain ⟨Ea, hEa, hEab⟩ := hKE (S.errFn R) (S.contDiff_errFn R) hEb
  -- the cut-off solution `L W = Y`
  set W := cutMul k R U
  set Y := cutMul k R F - Ea U
  have hTW : toL2one k W = Mχ (toL2one k U) := toL2one_cutMul hR0 hMχ U
  have hTY : toL2one k Y = Mχ (toL2one k F) - ME (toL2one k U) :=
    (map_sub (toL2one k) (cutMul k R F) (Ea U)).trans (congrArg₂ (· - ·)
      (toL2one_cutMul hR0 hMχ F) (toL2one_comm (S.contDiff_errFn R) hME hEa U))
  have hWY : ∀ φ : 𝓓((⊤ : Opens (Sp n)), St m),
      ⟪toL2one k W, toLpT (S.adjoint.opTest φ)⟫_ℂ =
      ⟪toL2one k Y, toLpT φ⟫_ℂ := fun φ =>
    (congrArg (fun z => ⟪z, toLpT (S.adjoint.opTest φ)⟫_ℂ) hTW).trans
      ((S.inner_cutoff_weak h R hMχ hME φ).trans
        (congrArg (fun z => ⟪z, toLpT φ⟫_ℂ) hTY).symm)
  have hW : ‖W‖ ≤ Cχ * ‖U‖ :=
    ((cutMul k R).le_opNorm U).trans (mul_le_mul_of_nonneg_right (hCχ R hR1) (norm_nonneg U))
  have hY : ‖Y‖ ≤ Cχ * ‖F‖ + KE * ‖U‖ :=
    (norm_sub_le _ _).trans (add_le_add (((cutMul k R).le_opNorm F).trans
      (mul_le_mul_of_nonneg_right (hCχ R hR1) (norm_nonneg F))) (hEab U))
  -- the test function `ψ = ρ_ε ⋆ W`
  have hsupp : ∀ᵐ y ∂volume, 3 * R < ‖y‖ → (toL2one k W : Sp n → St m) y = 0 := by
    filter_upwards [hMχ (toL2one k U)] with y hy hyR
    refine (congrArg (fun f : L2 n m => (f : Sp n → St m) y) hTW).trans ?_
    rw [hy, chiM_apply, cutoffFn_eq_zero hR0 hyR.le, zero_smul]
  have hψ := isTest_convolution_of_ae (locallyIntegrable_L2 (toL2one k W)) hsupp hε
  set ψ : 𝓓((⊤ : Opens (Sp n)), St m) := hψ.toTestFunction
  have hψW : (ofTestFunction ψ : Hk n m k) = moll k ε W := by
    refine toL2one_injective k ?_
    rw [toL2one_ofTestFunction]
    refine Lp.ext ?_
    filter_upwards [(isTest_testFunction ψ).memLp.coeFn_toLp, toL2one_moll k hε W] with x h1 h2
    rw [testToLp, h1, h2]
    rfl
  have hmoll : ∀ v : Hk n m k, ‖moll k ε v‖ ≤ ‖v‖ := fun v =>
    ((moll k ε).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_moll_le k hε))
  have hψn : ‖(ofTestFunction ψ : Hk n m k)‖ ≤ ‖W‖ := (congrArg norm hψW).trans_le (hmoll W)
  refine ⟨ψ, ?_, ?_⟩
  · have e : (ofTestFunction ψ : Hk n m k) - U = moll k ε (W - U) + (moll k ε U - U) :=
      (congrArg (· - U) hψW).trans (by rw [map_sub, sub_add_sub_cancel])
    have h1 := norm_add_le (moll k ε (W - U)) (moll k ε U - U)
    have h2 := hmoll (W - U)
    rw [e]
    linarith
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      norm_ofTest_sq_eq]
    refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun i _ => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (S.norm_toLpT_derivT_opTest_le hB0 hBf hrk i (hCΓ0 r) (hΓ r hrk i) hWY hε ψ rfl
      hψn).trans ?_
    have e1 := mul_le_mul_of_nonneg_left hW (hCΓ0 r)
    have e2 := mul_le_mul_of_nonneg_left hW hB0
    simp only [Mr]
    linarith

end Main

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- **Friedrichs' lemma in `Hᵏ`.** -/
theorem mem_closure_preOpHk {C : ℝ} (hS : S.Regular C) {k : ℕ} (hA : ∀ j, CoeffBound (S.A j) k C)
    (hB : CoeffBound S.B k C) {U F : Hk n m k}
    (h : ∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪toL2one k U, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ = ⟪toL2one k F, testToLp hφ⟫_ℂ) :
    ∃ hU : U ∈ (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure.domain,
      (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure ⟨U, hU⟩ = F := by
  have h' : ∀ φ : 𝓓((⊤ : Opens (Sp n)), St m), ⟪toL2one k U, toLpT (S.adjoint.opTest φ)⟫_ℂ =
      ⟪toL2one k F, toLpT φ⟫_ℂ := fun φ => h φ (isTest_testFunction φ)
  obtain ⟨M, hM⟩ := S.exists_test_approx_hk hS hA hB h'
  have hd : DenseRange (fun φ : 𝓓((⊤ : Opens (Sp n)), St m) => toLpT φ) :=
    (dense_testDomain n m).mono (by rintro _ ⟨u, hu, rfl⟩; exact ⟨hu.toTestFunction, rfl⟩)
  refine exists_closure_eq_of_approx_inj (toL2one k) (toL2one_injective k)
    (fun φ => toLpT φ) (fun φ => toLpT (S.adjoint.opTest φ)) hd ?_ (fun φ => (h' φ).symm)
    (M := M) ?_
  · rintro ⟨_, u, rfl⟩ φ
    have e := S.preOpHk_apply k (ContinuousWeight.one (⊤ : Opens (Sp n))) u
    change ⟪toL2one k (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))
      ⟨ofTestFunction u, ⟨u, rfl⟩⟩), toLpT φ⟫_ℂ =
      ⟪toL2one k (ofTestFunction u), toLpT (S.adjoint.opTest φ)⟫_ℂ
    rw [e, toL2one_ofTestFunction, toL2one_ofTestFunction, ← toLpT_apply, ← toLpT_apply,
      inner_toLpT_op]
  · intro η hη
    obtain ⟨ψ, h1, h2⟩ := hM η hη
    refine ⟨⟨ofTestFunction ψ, ψ, rfl⟩, h1, ?_⟩
    rw [preOpHk_apply]
    exact h2

end SymmetricSystem

end HyperbolicEquations

end
