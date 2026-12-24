import PDEResLib.HyperbolicEquations.SymmetricSystems.Linear.L2.EnergyIdentity
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import PDEResLib.Toolkit.Calculus.Cutoffs.EuclideanBallSmoothCutoff
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Friedrichs

/-!
# Friedrichs' lemma: weak solutions are strong

If `U, F ∈ L²` satisfy `L U = F` weakly, i.e. `⟪U, L' φ⟫ = ⟪F, φ⟫` for every test function `φ`
(`L'` the formal adjoint), then `U` lies in the domain of the closure of `L` and `L̄ U = F`.

The proof mollifies: `U_ε = J_ε U` is smooth, and **Friedrichs' commutator estimate**
`‖[J_ε, Aₖ ∂ₖ] U‖ ≤ C ‖U‖` with `[J_ε, Aₖ ∂ₖ] U → 0` in `L²` (which needs only `∇Aₖ` bounded,
so linearly growing `Aₖ` are allowed) gives `L U_ε → F`; a cutoff makes `U_ε` compactly supported.

## Implementation

The formalized route needs only the *uniform bound* in the commutator estimate, not its decay:

* `exists_closure_eq_of_approx` (abstract Hilbert space): if `P'` is a densely defined formal
  adjoint of `P`, `F = P'† U`, and `U` is the `L²` limit of `x ∈ D(P)` with `‖P x‖` bounded,
  then `U ∈ D(P̄)` and `P̄ U = F` (`P x ⇀ F` weakly, and the graph closure is `(graphᗮ)ᗮ`);
* `enorm_op_convolution_sub_le`: testing the weak equation against `y ↦ ρ_ε(x − y) e` gives
  `|L(ρ_ε ⋆ U)(x) − (ρ_ε ⋆ F)(x)| ≤ (K_ε ⋆ |U|)(x)` with a box kernel `K_ε` of `ε`-independent
  mass (`|Aₖ(x) − Aₖ(y)| ≤ C |x − y|` absorbs the derivative of `ρ_ε`);
* `exists_test_approx`: `u = χ_R (ρ_ε ⋆ U)` with `χ_R` a cutoff (`|∇χ_R| ≤ C/R` absorbs the
  linear growth of `Aₖ` on `B_{2R}`), Young's inequality, and `ρ_ε ⋆ g → g` for continuous
  compactly supported `g`.

Mollification is Mathlib's convolution `ρ_ε ⋆[lsmul ℝ ℝ, volume] U` with the mollifier
`ρ_ε = (PDEResLib.bumpOfRadius (Sp n) ε).normed volume` of radius `ε > 0`.

Reused: the mollification framework (`Toolkit/FunctionSpaces/Sobolev/Calculus/Mollification`:
the derivative of a convolution, Young's inequality, `Lᵖ` convergence, the pairing with a vector,
the explicit mollifier bounds and the box kernel `PDEResLib.boxKernel`); Mathlib's convolution
calculus; pde_ai's Euclidean ball cutoffs (`EuclideanBallCutoff.cutoff`); Mathlib's `LinearPMap`
adjoints.
-/

open MeasureTheory
open ContinuousLinearMap (lsmul)
open PDEResLib (bumpOfRadius boxKernel)

open scoped ContDiff InnerProductSpace ENNReal Convolution

noncomputable section

namespace HyperbolicEquations.SymmetricSystem

/-! ### An abstract graph-closure criterion -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `P'` is a densely defined formal adjoint of `P`, `F = P'† U`, and `U` is approximated by
`x ∈ D(P)` with `‖P x‖` bounded, then `U ∈ D(P̄)` and `P̄ U = F`. -/
theorem exists_closure_eq_of_approx {P P' : H →ₗ.[ℂ] H} (hadj : P'.IsFormalAdjoint P)
    (hd : Dense (P'.domain : Set H)) {U F : H}
    (hUF : ∀ y : P'.domain, ⟪F, (y : H)⟫_ℂ = ⟪U, P' y⟫_ℂ) {M : ℝ}
    (happrox : ∀ η > 0, ∃ x : P.domain, ‖(x : H) - U‖ ≤ η ∧ ‖P x‖ ≤ M) :
    ∃ hU : U ∈ P.closure.domain, P.closure ⟨U, hU⟩ = F := by
  have hcl : P.IsClosable :=
    (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable (hadj.le_adjoint hd)
  have key : ∀ a b : H, (∀ x : P.domain, ⟪(x : H), a⟫_ℂ + ⟪P x, b⟫_ℂ = 0) →
      ⟪U, a⟫_ℂ + ⟪F, b⟫_ℂ = 0 := by
    intro a b hab
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun θ hθ => ?_)
    rw [zero_add]
    set M' := ‖F‖ + |M| + 1 with hM'
    have hM'0 : 0 < M' := by positivity
    obtain ⟨d, hd', hbd⟩ := hd.exists_dist_lt b (show 0 < θ / (2 * M') by positivity)
    set D : P'.domain := ⟨d, hd'⟩
    set N := ‖a‖ + ‖P' D‖ + 1 with hN
    have hN0 : 0 < N := by positivity
    obtain ⟨x, hxU, hPx⟩ := happrox (θ / (2 * N)) (by positivity)
    have h1 := hab x
    have h2 : ⟪(x : H), P' D⟫_ℂ = ⟪P x, d⟫_ℂ := by
      rw [← inner_conj_symm, hadj D x, inner_conj_symm]
    have h3 := hUF D
    have hq : ⟪U, a⟫_ℂ + ⟪F, b⟫_ℂ =
        ⟪U - x, a⟫_ℂ + ⟪F - P x, b - d⟫_ℂ + ⟪U - x, P' D⟫_ℂ := by
      simp only [inner_sub_left, inner_sub_right]
      linear_combination h1 + h3 + h2
    rw [hq]
    have hUx : ‖U - (x : H)‖ ≤ θ / (2 * N) := by rwa [norm_sub_rev]
    have hbd' : ‖b - d‖ ≤ θ / (2 * M') := (dist_eq_norm b d ▸ hbd).le
    have hFP : ‖F - P x‖ ≤ ‖F‖ + |M| :=
      (norm_sub_le _ _).trans (by gcongr; exact hPx.trans (le_abs_self M))
    calc ‖⟪U - x, a⟫_ℂ + ⟪F - P x, b - d⟫_ℂ + ⟪U - x, P' D⟫_ℂ‖
        ≤ ‖U - x‖ * ‖a‖ + ‖F - P x‖ * ‖b - d‖ + ‖U - x‖ * ‖P' D‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
            (norm_inner_le_norm _ _))
      _ ≤ (θ / (2 * N)) * N + M' * (θ / (2 * M')) := by
          have := norm_nonneg (U - (x : H))
          nlinarith [norm_nonneg a, norm_nonneg (P' D), norm_nonneg (b - d),
            mul_le_mul hUx (le_refl N) (by positivity) (by positivity),
            mul_le_mul (hFP.trans (by linarith : ‖F‖ + |M| ≤ M')) hbd' (norm_nonneg _)
              hM'0.le]
      _ = θ := by field_simp; ring
  -- `(U, F)` lies in `Kᗮᗮ`, `K` the graph in `WithLp 2 (H × H)`
  set K : Submodule ℂ (WithLp 2 (H × H)) :=
    P.graph.comap (WithLp.linearEquiv 2 ℂ (H × H) : WithLp 2 (H × H) →ₗ[ℂ] H × H)
  have hK : WithLp.toLp 2 (U, F) ∈ Kᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    rw [inner_eq_zero_symm, WithLp.prod_inner_apply]
    refine key _ _ fun x => ?_
    have := hw (WithLp.toLp 2 ((x : H), P x)) (by
      simp [K, LinearPMap.mem_graph_iff])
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

end Abstract

/-! ### `L²` pairings with test functions -/

section Glue

variable {n m : ℕ}

/-- If `ψ` is a smooth compactly supported test function, then `⟪testToLp hψ, f⟫_ℂ` is the
integral `∫ y, ⟪ψ y, f y⟫_ℂ`. -/
theorem inner_testToLp_left {ψ : Sp n → St m} (hψ : IsTest ψ) (f : L2 n m) :
    ⟪testToLp hψ, f⟫_ℂ = ∫ y, ⟪ψ y, f y⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.memLp.coeFn_toLp] with y hy
  rw [testToLp, hy]

/-- If `ψ` is a smooth compactly supported test function, then `fun y => ⟪ψ y, f y⟫_ℂ` is
integrable. -/
theorem integrable_inner_test {ψ : Sp n → St m} (hψ : IsTest ψ) (f : L2 n m) :
    Integrable (fun y => ⟪ψ y, f y⟫_ℂ) := by
  refine (L2.integrable_inner (testToLp hψ) f).congr ?_
  filter_upwards [hψ.memLp.coeFn_toLp] with y hy
  rw [testToLp, hy]

/-- Assume `u` is a smooth compactly supported test function, `0 ≤ η`, and `eLpNorm (u - ⇑U) 2
volume ≤ ENNReal.ofReal η`. Then the norm of `testToLp hu - U` is bounded above by `η`. -/
theorem norm_testToLp_sub_le {u : Sp n → St m} (hu : IsTest u) (U : L2 n m) {η : ℝ}
    (hη : 0 ≤ η) (h : eLpNorm (u - ⇑U) 2 volume ≤ ENNReal.ofReal η) :
    ‖testToLp hu - U‖ ≤ η := by
  have e : testToLp hu - U = (hu.memLp.sub (Lp.memLp U)).toLp (u - ⇑U) := by
    rw [MemLp.toLp_sub hu.memLp (Lp.memLp U), Lp.toLp_coeFn]; rfl
  rw [e, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hη h

/-- Assume `u` is a smooth compactly supported test function, `0 ≤ M`, and `eLpNorm u 2 volume ≤
ENNReal.ofReal M`. Then the norm of `testToLp hu` is bounded above by `M`. -/
theorem norm_testToLp_le {u : Sp n → St m} (hu : IsTest u) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm u 2 volume ≤ ENNReal.ofReal M) : ‖testToLp hu‖ ≤ M := by
  rw [testToLp, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hM h

end Glue

/-! ### Friedrichs' commutator estimate -/

section Commutator

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- If `S.Regular C`, then the norm of `S.A k x - S.A k y` is bounded above by `C * ‖x - y‖`. -/
theorem norm_A_sub_le {C : ℝ} (hS : S.Regular C) (k : Fin n) (x y : Sp n) :
    ‖S.A k x - S.A k y‖ ≤ C * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((S.contDiff_A k).differentiable (by simp)).differentiableAt)
    (fun z _ => hS.fderiv_A_le k z) trivial trivial

/-- If `κ` has compact support and `κ` is smooth, then the map `fun y => κ (x - y) • e` is a
smooth compactly supported test function. -/
theorem isTest_kernel {κ : Sp n → ℝ} (hκc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    (x : Sp n) (e : St m) : IsTest (fun y => κ (x - y) • e) :=
  ⟨(hκ.comp (contDiff_const.sub contDiff_id)).smul contDiff_const,
    (hκc.comp_homeomorph (Homeomorph.subLeft x)).smul_right⟩

/-- If `κ` is smooth, then `pd k (fun y => κ (x - y) • e) y` equals `-(fderiv ℝ κ (x - y)
(EuclideanSpace.single k 1) • e)`. -/
theorem pd_kernel {κ : Sp n → ℝ} (hκ : ContDiff ℝ ∞ κ) (x : Sp n) (e : St m) (k : Fin n)
    (y : Sp n) :
    pd k (fun y => κ (x - y) • e) y = -(fderiv ℝ κ (x - y) (EuclideanSpace.single k 1) • e) := by
  have hd : Differentiable ℝ κ := hκ.differentiable (by simp)
  have h : HasFDerivAt (fun y => κ (x - y) • e)
      (((fderiv ℝ κ (x - y)).comp (-ContinuousLinearMap.id ℝ (Sp n))).smulRight e) y :=
    ((hd (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)).smul_const e
  rw [pd, h.fderiv]
  simp

/-- If `κ` is smooth, then `S.adjoint.op (fun y => κ (x - y) • e) y` equals `-(∑ k, fderiv ℝ κ (x
- y) (EuclideanSpace.single k 1) • S.A k y e + κ (x - y) • (ContinuousLinearMap.adjoint (S.B y) -
S.divA y) e)`. -/
theorem adjoint_op_kernel {κ : Sp n → ℝ} (hκ : ContDiff ℝ ∞ κ) (x : Sp n) (e : St m)
    (y : Sp n) :
    S.adjoint.op (fun y => κ (x - y) • e) y =
      -(∑ k, fderiv ℝ κ (x - y) (EuclideanSpace.single k 1) • S.A k y e +
        κ (x - y) • (ContinuousLinearMap.adjoint (S.B y) - S.divA y) e) := by
  simp only [op, pd_kernel hκ]
  simp [adjoint, smul_sub]

/-- The integrand of the commutator `L (ρ ⋆ U) − ρ ⋆ F`, tested against `e`. -/
def commInt (κ : Sp n → ℝ) (x : Sp n) (e : St m) (y : Sp n) : St m :=
  -(∑ k, fderiv ℝ κ (x - y) (EuclideanSpace.single k 1) • (S.A k x - S.A k y) e) -
    κ (x - y) • (ContinuousLinearMap.adjoint (S.B x) - ContinuousLinearMap.adjoint (S.B y) +
      S.divA y) e

/-- If `κ` has compact support, then the map `fun z => fderiv ℝ κ z v` has compact support. -/
theorem hasCompactSupport_fderiv_apply {κ : Sp n → ℝ} (hκc : HasCompactSupport κ)
    (v : Sp n) : HasCompactSupport (fun z => fderiv ℝ κ z v) :=
  (hκc.fderiv ℝ).mono fun z hz h0 => hz (by simp [h0])

/-- **The commutator identity**, from the weak equation tested against `y ↦ κ(x − y) e`. -/
theorem inner_op_convolution_sub {U F : L2 n m}
    (h : ∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪U, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ = ⟪F, testToLp hφ⟫_ℂ)
    {κ : Sp n → ℝ} (hκc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ) (x : Sp n) (e : St m) :
    ⟪e, S.op (κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) x -
        (κ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x⟫_ℂ =
      ∫ y, ⟪S.commInt κ x e y, U y⟫_ℂ := by
  have hUl : LocallyIntegrable (U : Sp n → St m) volume :=
    (Lp.memLp U).locallyIntegrable (by norm_num)
  have hFl : LocallyIntegrable (F : Sp n → St m) volume :=
    (Lp.memLp F).locallyIntegrable (by norm_num)
  set κ' : Fin n → Sp n → ℝ := fun k z => fderiv ℝ κ z (EuclideanSpace.single k 1)
  have hκ'c : ∀ k, HasCompactSupport (κ' k) := fun k => hasCompactSupport_fderiv_apply hκc _
  have hκ' : ∀ k, Continuous (κ' k) := fun k =>
    (hκ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ := isTest_kernel hκc hκ x e
  have hcU : ∀ k, ConvolutionExistsAt (κ' k) (U : Sp n → St m) x (lsmul ℝ ℝ) volume := fun k =>
    (hκ'c k).convolutionExists_left _ (hκ' k) hUl x
  have hcU₀ : ConvolutionExistsAt κ (U : Sp n → St m) x (lsmul ℝ ℝ) volume :=
    hκc.convolutionExists_left _ hκ.continuous hUl x
  -- the two halves
  have hL : ⟪e, S.op (κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) x⟫_ℂ =
      -((∑ k, ∫ y, ⟪κ' k (x - y) • S.A k x e, U y⟫_ℂ) +
        ∫ y, ⟪κ (x - y) • ContinuousLinearMap.adjoint (S.B x) e, U y⟫_ℂ) := by
    have h1 : ∀ k, ⟪e, S.A k x (pd k (κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) x)⟫_ℂ =
        ∫ y, ⟪κ' k (x - y) • S.A k x e, U y⟫_ℂ := fun k => by
      rw [← ContinuousLinearMap.adjoint_inner_left, (S.isSelfAdjoint_A k x).adjoint_eq, pd,
        PDEResLib.fderiv_convolution_lsmul_apply_of_hasCompactSupport (hκ.of_le (by simp)) hκc
          hUl, (hcU k).inner_convolution_lsmul_eq_integral_comp_sub]
    have h2 : ⟪e, S.B x ((κ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) x)⟫_ℂ =
        ∫ y, ⟪κ (x - y) • ContinuousLinearMap.adjoint (S.B x) e, U y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left,
        hcU₀.inner_convolution_lsmul_eq_integral_comp_sub]
    simp only [op, inner_neg_right, inner_add_right, inner_sum, h1, h2]
  have hR : ⟪e, (κ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x⟫_ℂ =
      ∫ y, ⟪S.adjoint.op (fun y => κ (x - y) • e) y, U y⟫_ℂ := by
    rw [(hκc.convolutionExists_left _ hκ.continuous hFl
      x).inner_convolution_lsmul_eq_integral_comp_sub, ← inner_testToLp_left hφ F,
      ← inner_testToLp_left (IsTest.op S.adjoint hφ) U, ← inner_conj_symm, ← h _ hφ,
      inner_conj_symm]
  have hpt : ∀ y, ⟪S.commInt κ x e y, U y⟫_ℂ =
      -((∑ k, ⟪κ' k (x - y) • S.A k x e, U y⟫_ℂ) +
        ⟪κ (x - y) • ContinuousLinearMap.adjoint (S.B x) e, U y⟫_ℂ) -
        ⟪S.adjoint.op (fun y => κ (x - y) • e) y, U y⟫_ℂ := by
    intro y
    rw [adjoint_op_kernel S hκ, ← sum_inner, ← inner_add_left, ← inner_neg_left,
      ← inner_sub_left]
    congr 1
    simp only [commInt, κ', sub_apply, add_apply,
      smul_sub, smul_add, Finset.sum_sub_distrib]
    abel
  have hi : ∀ k, Integrable (fun y => ⟪κ' k (x - y) • S.A k x e, U y⟫_ℂ) := fun k =>
    (hcU k).integrable_inner_smul_comp_sub _
  have hiB :=
    hcU₀.integrable_inner_smul_comp_sub (𝕜 := ℂ) (ContinuousLinearMap.adjoint (S.B x) e)
  have hsum : Integrable (fun y => ∑ k, ⟪κ' k (x - y) • S.A k x e, U y⟫_ℂ) :=
    integrable_finsetSum _ fun k _ => hi k
  have hA : Integrable (fun y => -((∑ k, ⟪κ' k (x - y) • S.A k x e, U y⟫_ℂ) +
      ⟪κ (x - y) • ContinuousLinearMap.adjoint (S.B x) e, U y⟫_ℂ)) := (hsum.add hiB).neg
  rw [inner_sub_right, hL, hR, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub hA (integrable_inner_test (IsTest.op S.adjoint hφ) U),
    integral_neg, integral_add hsum hiB, integral_finsetSum _ fun k _ => hi k]

/-- The extended norm of `⟪a, b⟫_ℂ` is bounded above by `‖a‖ₑ * ‖b‖ₑ`. -/
theorem enorm_inner_le' (a b : St m) : ‖⟪a, b⟫_ℂ‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm a b)

/-- The extended norm of `⟪a, a⟫_ℂ` equals `‖a‖ₑ * ‖a‖ₑ`. -/
theorem enorm_inner_self' (a : St m) : ‖⟪a, a⟫_ℂ‖ₑ = ‖a‖ₑ * ‖a‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    inner_self_eq_norm_sq_to_K]
  simp [sq]

/-- Pointwise bound for the commutator integrand by the box kernel. -/
theorem enorm_commInt_le {C : ℝ} (hS : S.Regular C) {ε : ℝ} (hε : 0 < ε) {M₀ M₁ : ℝ}
    (hM₀' : 0 ≤ M₀) (hM₁' : 0 ≤ M₁)
    (hM₀ : ∀ z, (bumpOfRadius (Sp n) ε).normed volume z ≤ M₀ / ε ^ Module.finrank ℝ (Sp n))
    (hM₁ : ∀ z, ‖fderiv ℝ ((bumpOfRadius (Sp n) ε).normed volume) z‖ ≤
      M₁ / (ε ^ Module.finrank ℝ (Sp n) * ε))
    (x : Sp n) (e : St m) (y : Sp n) :
    ‖S.commInt ((bumpOfRadius (Sp n) ε).normed volume) x e y‖ₑ ≤
      boxKernel (Sp n) (C * (n * M₁ + (n + 2) * M₀)) ε (x - y) * ‖e‖ₑ := by
  set d := Module.finrank ℝ (Sp n)
  set ρ := (bumpOfRadius (Sp n) ε).normed volume
  have hC := hS.nonneg
  have hd : 0 < ε ^ d := pow_pos hε _
  by_cases hxy : ‖x - y‖ ≤ ε
  · rw [PDEResLib.boxKernel_of_norm_le hxy, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk : ∀ k, ‖fderiv ℝ ρ (x - y) (EuclideanSpace.single k 1) •
        (S.A k x - S.A k y) e‖ ≤ M₁ / ε ^ d * C * ‖e‖ := by
      intro k
      rw [norm_smul]
      have h1 : ‖fderiv ℝ ρ (x - y) (EuclideanSpace.single k 1)‖ ≤ M₁ / (ε ^ d * ε) :=
        ((fderiv ℝ ρ (x - y)).le_opNorm _).trans (by simpa using hM₁ (x - y))
      have h2 : ‖(S.A k x - S.A k y) e‖ ≤ C * ε * ‖e‖ :=
        ((S.A k x - S.A k y).le_opNorm e).trans (by
          gcongr; exact (S.norm_A_sub_le hS k x y).trans (by gcongr))
      calc _ ≤ M₁ / (ε ^ d * ε) * (C * ε * ‖e‖) := by gcongr
        _ = M₁ / ε ^ d * C * ‖e‖ := by field_simp
    have hB : ‖ρ (x - y) • (ContinuousLinearMap.adjoint (S.B x) -
        ContinuousLinearMap.adjoint (S.B y) + S.divA y) e‖ ≤ M₀ / ε ^ d * ((n + 2) * C) * ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _), mul_assoc]
      gcongr
      · exact hM₀ _
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _)
        (Regular.norm_divA_le S hS y)).trans ?_)
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      linarith [hS.B_le x, hS.B_le y]
    calc ‖S.commInt ρ x e y‖
        ≤ ∑ k : Fin n, ‖fderiv ℝ ρ (x - y) (EuclideanSpace.single k 1) •
            (S.A k x - S.A k y) e‖ + M₀ / ε ^ d * ((n + 2) * C) * ‖e‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ hB)
          rw [norm_neg]; exact norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, M₁ / ε ^ d * C * ‖e‖ + M₀ / ε ^ d * ((n + 2) * C) * ‖e‖ := by
          gcongr with k; exact hk k
      _ = C * (n * M₁ + (n + 2) * M₀) / ε ^ d * ‖e‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · push Not at hxy
    have h0 : ρ (x - y) = 0 := Function.notMem_support.mp fun h => by
      have := PDEResLib.support_bumpOfRadius_normed_subset hε h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    have h1 : fderiv ℝ ρ (x - y) = 0 :=
      ContDiffBump.fderiv_normed_eq_zero _ (by rwa [PDEResLib.bumpOfRadius_rOut hε])
    simp [commInt, h0, h1]

/-- **Friedrichs' commutator bound**: `|L(ρ_ε ⋆ U) − ρ_ε ⋆ F| ≤ K_ε ⋆ |U|` pointwise. -/
theorem enorm_op_convolution_sub_le {U F : L2 n m}
    (h : ∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪U, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ = ⟪F, testToLp hφ⟫_ℂ)
    {C : ℝ} (hS : S.Regular C) {ε : ℝ} (hε : 0 < ε) {M₀ M₁ : ℝ}
    (hM₀' : 0 ≤ M₀) (hM₁' : 0 ≤ M₁)
    (hM₀ : ∀ z, (bumpOfRadius (Sp n) ε).normed volume z ≤ M₀ / ε ^ Module.finrank ℝ (Sp n))
    (hM₁ : ∀ z, ‖fderiv ℝ ((bumpOfRadius (Sp n) ε).normed volume) z‖ ≤
      M₁ / (ε ^ Module.finrank ℝ (Sp n) * ε))
    (x : Sp n) :
    ‖S.op ((bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) x -
        ((bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x‖ₑ ≤
      ∫⁻ y, boxKernel (Sp n) (C * (n * M₁ + (n + 2) * M₀)) ε (x - y) * ‖U y‖ₑ := by
  set ρ := (bumpOfRadius (Sp n) ε).normed volume
  set D := S.op (ρ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) x -
    (ρ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x
  have key : ‖D‖ₑ * ‖D‖ₑ ≤
      ‖D‖ₑ * ∫⁻ y, boxKernel (Sp n) (C * (n * M₁ + (n + 2) * M₀)) ε (x - y) * ‖U y‖ₑ := by
    rw [← enorm_inner_self',
      S.inner_op_convolution_sub h (bumpOfRadius (Sp n) ε).hasCompactSupport_normed
        ((bumpOfRadius (Sp n) ε).contDiff_normed (n := ⊤)) x D,
      ← lintegral_const_mul' _ _ enorm_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    refine (enorm_inner_le' _ _).trans ?_
    calc ‖S.commInt ρ x D y‖ₑ * ‖U y‖ₑ
        ≤ boxKernel (Sp n) (C * (n * M₁ + (n + 2) * M₀)) ε (x - y) * ‖D‖ₑ * ‖U y‖ₑ := by
          gcongr; exact S.enorm_commInt_le hS hε hM₀' hM₁' hM₀ hM₁ x D y
      _ = _ := by ring
  by_cases h0 : ‖D‖ₑ = 0
  · rw [h0]; exact zero_le
  · exact (ENNReal.mul_le_mul_iff_right h0 enorm_ne_top).mp key

end Commutator

/-! ### Approximation and cutoff -/

section Approx

variable {n m : ℕ}

/-- Triangle inequality in `L²` for a pointwise bound. -/
theorem eLpNorm_le_add3 {f a b w : Sp n → St m} (ha : AEStronglyMeasurable a)
    (hb : AEStronglyMeasurable b) (hw : AEStronglyMeasurable w) {r : ℝ}
    (h : ∀ x, ‖f x‖ ≤ ‖a x‖ + ‖b x‖ + r * ‖w x‖) :
    PDEResLib.eLpNormWithoutMeasurability f 2 volume ≤
      eLpNorm a 2 volume + eLpNorm b 2 volume + ‖r‖ₑ * eLpNorm w 2 volume := by
  let A : Sp n → ℝ := fun x => ‖a x‖
  let B : Sp n → ℝ := fun x => ‖b x‖
  let W : Sp n → ℝ := fun x => ‖w x‖
  have hmono : PDEResLib.eLpNormWithoutMeasurability f 2 volume ≤
      PDEResLib.eLpNormWithoutMeasurability (A + B + r • W) 2 volume :=
    PDEResLib.eLpNormWithoutMeasurability_mono_eNorm_ae
      (Filter.Eventually.of_forall fun x => by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((h x).trans (le_abs_self _)))
  have hm : AEStronglyMeasurable (A + B + r • W) := (ha.norm.add hb.norm).add (hw.norm.const_smul r)
  rw [PDEResLib.eLpNormWithoutMeasurability_eq hm] at hmono
  refine hmono.trans ((eLpNorm_add_le one_le_two).trans ?_)
  have hsum : eLpNorm (A + B) 2 volume ≤ eLpNorm A 2 volume + eLpNorm B 2 volume :=
    eLpNorm_add_le one_le_two
  rw [eLpNorm_const_smul, show eLpNorm W 2 volume = eLpNorm w 2 volume from eLpNorm_norm w hw]
  exact add_le_add (hsum.trans_eq (by rw [eLpNorm_norm a ha, eLpNorm_norm b hb])) le_rfl

end Approx

section Cutoff

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- If `v` is smooth, then `S.op v` is continuous. -/
theorem continuous_op {v : Sp n → St m} (hv : ContDiff ℝ ∞ v) : Continuous (S.op v) := by
  have hpd : ∀ k, Continuous (pd k v) := fun k =>
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((continuous_finsetSum _ fun k _ =>
    ((S.contDiff_A k).continuous.clm_apply (hpd k))).add
    (S.contDiff_B.continuous.clm_apply hv.continuous)).neg

/-- If `χ` is smooth and `v` is smooth, then `S.op (fun y => χ y • v y) x` equals `χ x • S.op v x
- ∑ k, fderiv ℝ χ x (EuclideanSpace.single k 1) • S.A k x (v x)`. -/
theorem op_smul {χ : Sp n → ℝ} (hχ : ContDiff ℝ ∞ χ) {v : Sp n → St m}
    (hv : ContDiff ℝ ∞ v) (x : Sp n) :
    S.op (fun y => χ y • v y) x =
      χ x • S.op v x - ∑ k, fderiv ℝ χ x (EuclideanSpace.single k 1) • S.A k x (v x) := by
  have hpd : ∀ k, pd k (fun y => χ y • v y) x =
      χ x • pd k v x + fderiv ℝ χ x (EuclideanSpace.single k 1) • v x := by
    intro k
    rw [pd, show (fun y => χ y • v y) = χ • v from rfl,
      fderiv_smul ((hχ.differentiable (by simp)) x) ((hv.differentiable (by simp)) x)]
    simp [pd]
  simp only [op, hpd, map_add, ContinuousLinearMap.map_smul_of_tower, Finset.sum_add_distrib,
    smul_neg, smul_add, Finset.smul_sum]
  abel

/-- The cutoff error `Σₖ (∂ₖχ_R) Aₖ` is bounded uniformly in `R ≥ 1` (`Aₖ` grows linearly). -/
theorem norm_cutoff_comm_le {C : ℝ} (hS : S.Regular C) {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ)
    (hCχ : ∀ (R : ℝ), 0 < R → ∀ (x : Sp n) (i : Fin n),
      |fderiv ℝ (EuclideanBallCutoff.cutoff 0 R) x (EuclideanSpace.single i 1)| ≤ Cχ / R)
    {R : ℝ} (hR : 1 ≤ R) (v : St m) (x : Sp n) :
    ‖∑ k, fderiv ℝ (EuclideanBallCutoff.cutoff 0 R) x (EuclideanSpace.single k 1) •
        S.A k x v‖ ≤
      (∑ k, Cχ * (‖S.A k 0‖ + 2 * C)) * ‖v‖ := by
  have hR0 : 0 < R := by linarith
  have hC := hS.nonneg
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul]
  by_cases hx : ‖x‖ ≤ 2 * R
  · have hA : ‖S.A k x‖ ≤ ‖S.A k 0‖ + C * (2 * R) := by
      have := S.norm_A_sub_le hS k x 0
      rw [sub_zero] at this
      calc ‖S.A k x‖ ≤ ‖S.A k 0‖ + ‖S.A k x - S.A k 0‖ := norm_le_norm_add_norm_sub' _ _
        _ ≤ _ := by gcongr; exact this.trans (by gcongr)
    calc ‖fderiv ℝ (EuclideanBallCutoff.cutoff 0 R) x (EuclideanSpace.single k 1)‖ *
          ‖S.A k x v‖
        ≤ Cχ / R * ((‖S.A k 0‖ + C * (2 * R)) * ‖v‖) := by
          gcongr
          · exact hCχ R hR0 x k
          · exact ((S.A k x).le_opNorm v).trans (by gcongr)
      _ = Cχ * (‖S.A k 0‖ / R + 2 * C) * ‖v‖ := by field_simp
      _ ≤ Cχ * (‖S.A k 0‖ + 2 * C) * ‖v‖ := by
          gcongr; exact div_le_self (norm_nonneg _) hR
  · have h0 : fderiv ℝ (EuclideanBallCutoff.cutoff 0 R) x = 0 := by
      by_contra h
      have := EuclideanBallCutoff.tsupport_cutoff_subset hR0 (support_fderiv_subset ℝ h)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    simp only [h0, zero_apply, norm_zero, zero_mul]
    positivity

end Cutoff

/-! ### Assembly -/

section Main

variable {n m : ℕ} (S : SymmetricSystem n m)

/-- Green's formula makes `L'` a formal adjoint of `L` on the test domain. -/
theorem isFormalAdjoint_preOp : S.preOp.IsFormalAdjoint S.adjoint.preOp := by
  rintro ⟨_, U, hU, rfl⟩ ⟨_, V, hV, rfl⟩
  rw [S.preOp_apply hU, S.adjoint.preOp_apply hV]
  simp only
  rw [inner_testToLp, inner_testToLp, S.integral_inner_op hU hV]

/-- `ρ_ε ≤ M₀ ε^{-d}` for the mollifiers `ρ_ε = (bumpOfRadius (Sp n) ε).normed volume`, `ε > 0`. -/
theorem exists_bumpOfRadius_normed_bound (n : ℕ) : ∃ M₀, 0 ≤ M₀ ∧ ∀ ε : ℝ, 0 < ε →
    ∀ z : Sp n, (bumpOfRadius (Sp n) ε).normed volume z ≤ M₀ / ε ^ Module.finrank ℝ (Sp n) :=
  ⟨_, div_nonneg (pow_nonneg (zero_le_two (α := ℝ)) _) measureReal_nonneg,
    fun _ hε z => PDEResLib.bumpOfRadius_normed_le hε z⟩

/-- `‖∇ρ_ε‖ ≤ M₁ ε^{-d-1}` for the mollifiers `ρ_ε`, `ε > 0`. -/
theorem exists_fderiv_bumpOfRadius_normed_bound (n : ℕ) : ∃ M₁, 0 ≤ M₁ ∧ ∀ ε : ℝ, 0 < ε →
    ∀ z : Sp n, ‖fderiv ℝ ((bumpOfRadius (Sp n) ε).normed volume) z‖ ≤
      M₁ / (ε ^ Module.finrank ℝ (Sp n) * ε) := by
  obtain ⟨M₁, hM₁', hM₁⟩ := PDEResLib.exists_norm_fderiv_bumpOfRadius_normed_le (E := Sp n) volume
  exact ⟨M₁, hM₁', fun ε hε z => (hM₁ ε hε z).trans_eq (by rw [pow_succ])⟩

/-- **The approximating test functions** `u = χ_R (ρ_ε ⋆ U)`: `u → U` in `L²`, `‖L u‖` bounded. -/
theorem exists_test_approx {U F : L2 n m}
    (h : ∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪U, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ = ⟪F, testToLp hφ⟫_ℂ)
    {C : ℝ} (hS : S.Regular C) :
    ∃ M, ∀ η > 0, ∃ u : Sp n → St m, ∃ hu : IsTest u,
      ‖testToLp hu - U‖ ≤ η ∧ ‖testToLp (IsTest.op S hu)‖ ≤ M := by
  obtain ⟨M₀, hM₀', hM₀⟩ := exists_bumpOfRadius_normed_bound n
  obtain ⟨M₁, hM₁', hM₁⟩ := exists_fderiv_bumpOfRadius_normed_bound n
  obtain ⟨Cχ, hCχ0, hCχ⟩ := EuclideanBallCutoff.exists_deriv_bound (n := n)
  have hC := hS.nonneg
  set K' := C * (n * M₁ + (n + 2) * M₀)
  have hK'0 : 0 ≤ K' := by positivity
  set c := ∑ k, Cχ * (‖S.A k 0‖ + 2 * C)
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun k _ => by positivity
  set B := (ENNReal.ofReal K' * volume (Metric.ball (0 : Sp n) 1)).toReal
  have hBe : ENNReal.ofReal K' * volume (Metric.ball (0 : Sp n) 1) = ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne)).symm
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hUl : LocallyIntegrable (U : Sp n → St m) volume :=
    (Lp.memLp U).locallyIntegrable (by norm_num)
  have hFl : LocallyIntegrable (F : Sp n → St m) volume :=
    (Lp.memLp F).locallyIntegrable (by norm_num)
  have hUe : eLpNorm (U : Sp n → St m) 2 volume = ENNReal.ofReal ‖U‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top U)]
  have hFe : eLpNorm (F : Sp n → St m) 2 volume = ENNReal.ofReal ‖F‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]
  refine ⟨‖F‖ + B * ‖U‖ + c * ‖U‖, fun η hη => ?_⟩
  set δ := η / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hgc, hgU, hg, -⟩ := (Lp.memLp U).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨ε, hgε, hε⟩ := (((PDEResLib.tendsto_eLpNorm_normed_convolution_sub (μ := volume)
    (p := 2) (PDEResLib.tendsto_bumpOfRadius_rOut (Sp n)) one_le_two ENNReal.ofNat_ne_top
    (hg.memLp_of_hasCompactSupport hgc)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  replace hgε := hgε.le
  obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Sp n)
  set R := max 1 (R₀ + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  set χ := EuclideanBallCutoff.cutoff (0 : Sp n) R
  set ρ := (bumpOfRadius (Sp n) ε).normed volume
  set v := ρ ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)
  have hρc : HasCompactSupport ρ := (bumpOfRadius (Sp n) ε).hasCompactSupport_normed
  have hρ : Continuous ρ := (bumpOfRadius (Sp n) ε).continuous_normed
  have hv : ContDiff ℝ ∞ v :=
    hρc.contDiff_convolution_left _ ((bumpOfRadius (Sp n) ε).contDiff_normed (n := ⊤)) hUl
  have hu : IsTest (fun x => χ x • v x) :=
    ⟨(EuclideanBallCutoff.contDiff_cutoff 0 R).smul hv,
      (EuclideanBallCutoff.hasCompactSupport_cutoff hR0).smul_right⟩
  have hYρ : ∀ f : Sp n → St m, AEStronglyMeasurable f →
      eLpNorm (ρ ⋆[lsmul ℝ ℝ, volume] f) 2 volume ≤ eLpNorm f 2 volume := fun f hf =>
    PDEResLib.eLpNorm_normed_convolution_le _ one_le_two hf
  refine ⟨_, hu, ?_, ?_⟩
  · -- `u → U`
    refine norm_testToLp_sub_le hu U hη.le ?_
    have hUg : AEStronglyMeasurable ((U : Sp n → St m) - g) :=
      (Lp.aestronglyMeasurable U).sub hg.aestronglyMeasurable
    have hpt : ∀ x, ‖((fun x => χ x • v x) - (U : Sp n → St m)) x‖ ≤
        ‖(ρ ⋆[lsmul ℝ ℝ, volume] ((U : Sp n → St m) - g)) x‖ +
          ‖(ρ ⋆[lsmul ℝ ℝ, volume] g - g) x‖ + 1 * ‖((U : Sp n → St m) - g) x‖ := by
      intro x
      have hsub : v x - (ρ ⋆[lsmul ℝ ℝ, volume] g) x =
          (ρ ⋆[lsmul ℝ ℝ, volume] ((U : Sp n → St m) - g)) x := by
        simp only [v, convolution_def]
        rw [← integral_sub (hρc.convolutionExists_left _ hρ hUl x)
          (hρc.convolutionExists_left _ hρ hg.locallyIntegrable x)]
        simp [smul_sub]
      have hχg : χ x • g x = g x := by
        by_cases hgx : g x = 0
        · simp [hgx]
        · rw [show χ x = 1 from EuclideanBallCutoff.cutoff_eq_one hR0 ?_, one_smul]
          have := hR₀ (subset_tsupport _ hgx)
          rw [Metric.mem_closedBall, dist_zero_right] at this
          rw [Metric.mem_ball, dist_zero_right]
          linarith [le_max_right 1 (R₀ + 1)]
      have hχ1 : ‖χ x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (EuclideanBallCutoff.cutoff_nonneg _ _ _)]
        exact EuclideanBallCutoff.cutoff_le_one _ _ _
      have e : ((fun x => χ x • v x) - (U : Sp n → St m)) x =
          χ x • (ρ ⋆[lsmul ℝ ℝ, volume] ((U : Sp n → St m) - g)) x +
            χ x • ((ρ ⋆[lsmul ℝ ℝ, volume] g) x - g x) -
            ((U : Sp n → St m) - g) x := by
        rw [← hsub, Pi.sub_apply, Pi.sub_apply, smul_sub, smul_sub, hχg]
        abel
      rw [e, one_mul]
      refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
        (add_le_add ?_ ?_)) _)
      · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hχ1
      · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hχ1
    rw [← PDEResLib.eLpNormWithoutMeasurability_eq
      (hu.1.continuous.aestronglyMeasurable.sub (Lp.aestronglyMeasurable U))]
    refine (eLpNorm_le_add3
      (hρc.continuous_convolution_left _ hρ (hUl.sub hg.locallyIntegrable)).aestronglyMeasurable
      ((hρc.continuous_convolution_left _ hρ hg.locallyIntegrable).sub hg).aestronglyMeasurable
      hUg
      hpt).trans ?_
    rw [enorm_one, one_mul]
    calc _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
          add_le_add (add_le_add ((hYρ _ hUg).trans hgU) hgε) hgU
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
          congr 1
          simp only [δ]
          ring
  · -- `‖L u‖` is bounded
    refine norm_testToLp_le (IsTest.op S hu) (M := ‖F‖ + B * ‖U‖ + c * ‖U‖) (by positivity) ?_
    have hpt : ∀ x, ‖S.op (fun x => χ x • v x) x‖ ≤
        ‖(ρ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x‖ +
          ‖S.op v x - (ρ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x‖ + c * ‖v x‖ := by
      intro x
      rw [S.op_smul (EuclideanBallCutoff.contDiff_cutoff 0 R) hv x]
      refine (norm_sub_le _ _).trans
        (add_le_add ?_ (S.norm_cutoff_comm_le hS hCχ0 (hCχ 0) hR1 _ x))
      rw [norm_smul, Real.norm_of_nonneg (EuclideanBallCutoff.cutoff_nonneg _ _ _)]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (EuclideanBallCutoff.cutoff_le_one _ _ _)).trans ?_
      calc ‖S.op v x‖ = ‖(ρ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x +
            (S.op v x - (ρ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x)‖ := by
            rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have hcF := hρc.continuous_convolution_left (lsmul ℝ ℝ) hρ hFl
    rw [← PDEResLib.eLpNormWithoutMeasurability_eq (S.continuous_op hu.1).aestronglyMeasurable]
    refine (eLpNorm_le_add3 hcF.aestronglyMeasurable
      ((S.continuous_op hv).sub hcF).aestronglyMeasurable hv.continuous.aestronglyMeasurable
      hpt).trans ?_
    have h1 : eLpNorm (ρ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) 2 volume ≤
        ENNReal.ofReal ‖F‖ :=
      (hYρ _ (Lp.aestronglyMeasurable F)).trans hFe.le
    have h2 : eLpNorm (fun x => S.op v x - (ρ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x) 2
        volume ≤ ENNReal.ofReal (B * ‖U‖) := by
      have hm : AEStronglyMeasurable
          (fun x => S.op v x - (ρ ⋆[lsmul ℝ ℝ, volume] (F : Sp n → St m)) x) :=
        ((S.continuous_op hv).sub hcF).aestronglyMeasurable
      rw [← PDEResLib.eLpNormWithoutMeasurability_eq hm]
      refine (PDEResLib.eLpNorm_le_of_enorm_le_boxKernel one_le_two hK'0 hε
        (Lp.aestronglyMeasurable U) (Filter.Eventually.of_forall
          (S.enorm_op_convolution_sub_le h hS hε hM₀' hM₁' (hM₀ ε hε) (hM₁ ε hε)))).trans
        (le_of_eq ?_)
      rw [hBe, hUe, ← ENNReal.ofReal_mul hB0]
    have h3 : eLpNorm v 2 volume ≤ ENNReal.ofReal ‖U‖ :=
      (hYρ _ (Lp.aestronglyMeasurable U)).trans hUe.le
    calc _ ≤ ENNReal.ofReal ‖F‖ + ENNReal.ofReal (B * ‖U‖) + ‖c‖ₑ * ENNReal.ofReal ‖U‖ :=
          add_le_add (add_le_add h1 h2) (by gcongr)
      _ = ENNReal.ofReal (‖F‖ + B * ‖U‖ + c * ‖U‖) := by
          rw [Real.enorm_of_nonneg hc0, ← ENNReal.ofReal_mul hc0,
            ← ENNReal.ofReal_add (norm_nonneg _) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Weak = strong (Friedrichs).** -/
theorem mem_closure_of_weak {C : ℝ} (hS : S.Regular C) {U F : L2 n m}
    (h : ∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪U, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ = ⟪F, testToLp hφ⟫_ℂ) :
    ∃ hU : U ∈ S.preOp.closure.domain, S.preOp.closure ⟨U, hU⟩ = F := by
  obtain ⟨M, hM⟩ := S.exists_test_approx h hS
  refine exists_closure_eq_of_approx (S.isFormalAdjoint_preOp).symm (dense_testDomain n m)
    ?_ (M := M) ?_
  · rintro ⟨_, φ, hφ, rfl⟩
    rw [S.adjoint.preOp_apply hφ]
    exact (h φ hφ).symm
  · intro η hη
    obtain ⟨u, hu, h1, h2⟩ := hM η hη
    exact ⟨⟨testToLp hu, u, hu, rfl⟩, h1, by rw [S.preOp_apply hu]; exact h2⟩

end Main

end HyperbolicEquations.SymmetricSystem
