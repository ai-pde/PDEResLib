import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Friedrichs
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Energy
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.L2.Generation
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.LumerPhillips
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Generation in unweighted `Hᵏ`

For a symmetric system with `‖∂A_k‖, ‖B‖ ≤ C` and derivatives of `A_k`, `B` bounded up to order
`k` (`A_k` may grow linearly), the closure in `Hᵏ` of `L` on test functions generates a
`C₀`-semigroup with `‖T(t)‖ ≤ e^{ωt}` (`exists_c0Semigroup_hk`).

Proof (Lumer–Phillips, `Toolkit/Semigroup/Generation/LumerPhillips.lean`):

* **dissipativity** on test functions is the energy estimate with the constant `hkCst n k C`
  depending only on `n, k, C` (`re_hkInner_op_le_cst`, `Hk/Energy.lean`); it passes to the
  closure (`re_inner_closure_preOpHk_le`), which exists since `L` is closable in `Hᵏ`
  (`isClosable_preOpHk`, via the weak graph in `L²`);
* **range**: for `λ = ω + 1` and a test function `F`, the cutoff systems `χ_R L` (`cutSys`,
  coefficients `χ_R A_k`, `χ_R B`) satisfy the hypotheses uniformly in `R ≥ 1`
  (`exists_cutSys_bound`), and have bounded coefficients for fixed `R`, so `L_R : H^{k+1} → Hᵏ` is
  bounded (`exists_hkNormSq_op_le`, `HkMollAux.testOp`). The regularizations `B_N = J_ε L_R J_ε`
  (`regOp`, `ε = 1/(N+1)`, `R = N + 1`; `J_ε` gains a derivative, `exists_moll_up`) are bounded
  on `Hᵏ` and `ω`-dissipative uniformly in `N` (`J_ε` is a self-adjoint contraction), so
  `λ U_N − B_N U_N = F` has a solution with `‖U_N‖ ≤ ‖F‖`
  (`exists_smul_sub_eq_of_re_inner_le`). A weak cluster point `U` of `(U_N)` in `Hᵏ`
  (Banach–Alaoglu, `exists_weak_clusterPt`) solves `L U = λU − F` weakly in `L²`: the `L²`
  adjoint of `B_N` on test functions is `J_ε L_R' J_ε` (`inner_toL2one_regOp`), and
  `J_ε L_R' J_ε φ → L' φ` in `L²` (`tendsto_tL_adjoint`; for large `R` the cutoff does not see
  `J_ε φ`). Friedrichs in `Hᵏ` (`mem_closure_preOpHk`) puts `U` in the domain of the
  `Hᵏ`-closure with `(λ − L̄) U = F`. The range of `λ − L̄` is closed and contains the test
  functions, hence is everything.
-/

open MeasureTheory Filter Topology TopologicalSpace Distributions PDEResLib
  PDEResLib.WeightedWkpSpace
open ContinuousLinearMap (lsmul)
open PDEResLib (bumpOfRadius)
open scoped InnerProductSpace Convolution

noncomputable section

namespace HyperbolicEquations

/-- The tuple `(e_{i 0}, …, e_{i (r-1)})` of coordinate vectors. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single (i l) (1 : ℝ)

namespace SymmetricSystem

variable {n m : ℕ}

open HkMollAux

/-! ### The cutoff systems `χ_R L` -/

section Cutoff

open scoped ContDiff

/-- The absolute value of `cutoffFn R x` is bounded above by `1`. -/
theorem abs_cutoffFn_le (R : ℝ) (x : Sp n) : |cutoffFn R x| ≤ 1 := by
  unfold cutoffFn
  rw [abs_le]
  exact ⟨by linarith [EuclideanBallCutoff.cutoff_nonneg (0 : Sp n) (2 * R) x],
    EuclideanBallCutoff.cutoff_le_one (0 : Sp n) (2 * R) x⟩

/-- If `0 < R`, then the topological support of `cutoffFn (n := n) R` is contained in
`Metric.closedBall 0 (3 * R)`. -/
theorem tsupport_cutoffFn_subset {R : ℝ} (hR : 0 < R) :
    tsupport (cutoffFn (n := n) R) ⊆ Metric.closedBall 0 (3 * R) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hx (cutoffFn_eq_zero hR (le_of_lt (not_le.1 h)))

/-- The system with coefficients `χ_R Aₖ`, `χ_R B`. -/
def cutSys (S : SymmetricSystem n m) (R : ℝ) : SymmetricSystem n m where
  A k x := cutoffFn R x • S.A k x
  B x := cutoffFn R x • S.B x
  contDiff_A k := (contDiff_cutoffFn R).smul (S.contDiff_A k)
  contDiff_B := (contDiff_cutoffFn R).smul S.contDiff_B
  isSelfAdjoint_A k x := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v => by
    have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (S.isSelfAdjoint_A k x) u v
    change ⟪cutoffFn R x • S.A k x u, v⟫_ℂ = ⟪u, cutoffFn R x • S.A k x v⟫_ℂ
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    congr 1

/-- Leibniz bound for `χ_R a`, uniform in `R ≥ 1` (`a` may grow linearly). -/
theorem norm_iteratedFDeriv_cut_le {a : Sp n → (St m →L[ℂ] St m)} (ha : ContDiff ℝ ∞ a)
    {C a0 : ℝ} (hC : 0 ≤ C) (hgrow : ∀ x, ‖a x‖ ≤ a0 + C * ‖x‖) {Cχ : ℕ → ℝ}
    (hCχ : ∀ (j : ℕ) (R : ℝ), 1 ≤ R → ∀ x : Sp n,
      ‖iteratedFDeriv ℝ j (cutoffFn (n := n) R) x‖ ≤ Cχ j / R ^ j)
    {j : ℕ} (hj : 1 ≤ j) (hder : ∀ i, 1 ≤ i → i ≤ j → ∀ x, ‖iteratedFDeriv ℝ i a x‖ ≤ C)
    {R : ℝ} (hR : 1 ≤ R) (x : Sp n) :
    ‖iteratedFDeriv ℝ j (fun y => cutoffFn R y • a y) x‖ ≤
      (a0 + 3 * C) * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cχ i := by
  have ha0 : 0 ≤ a0 := by
    have := hgrow 0
    simp only [norm_zero, mul_zero, add_zero] at this
    exact (norm_nonneg _).trans this
  have hCχ0 : ∀ i, 0 ≤ Cχ i := fun i => by
    have := hCχ i 1 le_rfl 0
    rw [one_pow, div_one] at this
    exact (norm_nonneg _).trans this
  have hR0 : 0 < R := by linarith
  refine (norm_iteratedFDeriv_smul_le (contDiff_cutoffFn R) ha x (mod_cast le_top)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hχ : ‖iteratedFDeriv ℝ i (cutoffFn R) x‖ ≤ Cχ i :=
    (hCχ i R hR x).trans (div_le_self (hCχ0 i) (one_le_pow₀ hR))
  have hch : (0 : ℝ) ≤ j.choose i := Nat.cast_nonneg _
  rcases lt_or_eq_of_le hi' with hlt | rfl
  · have hD := hder (j - i) (by omega) (by omega) x
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutoffFn R) x‖ *
          ‖iteratedFDeriv ℝ (j - i) a x‖ ≤ (j.choose i : ℝ) * Cχ i * (a0 + 3 * C) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hχ hch) (by linarith) (norm_nonneg _)
            (mul_nonneg hch (hCχ0 i))
      _ = (a0 + 3 * C) * ((j.choose i : ℝ) * Cχ i) := by ring
  · rw [Nat.sub_self, norm_iteratedFDeriv_zero]
    by_cases hx : ‖x‖ ≤ 3 * R
    · have h1 : ‖iteratedFDeriv ℝ i (cutoffFn R) x‖ ≤ Cχ i / R := by
        refine (hCχ i R hR x).trans (div_le_div_of_nonneg_left (hCχ0 i) hR0 ?_)
        calc R = R ^ 1 := (pow_one R).symm
          _ ≤ R ^ i := pow_le_pow_right₀ hR hj
      have h2 : ‖a x‖ ≤ a0 + C * (3 * R) := (hgrow x).trans (by gcongr)
      have h3 : Cχ i / R * (a0 + C * (3 * R)) ≤ Cχ i * (a0 + 3 * C) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
        nlinarith [hCχ0 i, mul_nonneg (hCχ0 i) ha0]
      calc (i.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutoffFn R) x‖ * ‖a x‖
          ≤ (i.choose i : ℝ) * (Cχ i / R * (a0 + C * (3 * R))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) hch
        _ ≤ (i.choose i : ℝ) * (Cχ i * (a0 + 3 * C)) := by gcongr
        _ = (a0 + 3 * C) * ((i.choose i : ℝ) * Cχ i) := by ring
    · have h0 : iteratedFDeriv ℝ i (cutoffFn (n := n) R) x = 0 := by
        by_contra h
        have := tsupport_cutoffFn_subset hR0 (support_iteratedFDeriv_subset i h)
        rw [mem_closedBall_zero_iff] at this
        exact hx this
      rw [h0, norm_zero, mul_zero, zero_mul]
      exact mul_nonneg (by linarith) (mul_nonneg hch (hCχ0 i))

/-- **The cutoff systems satisfy the hypotheses uniformly in `R ≥ 1`.** -/
theorem exists_cutSys_bound (S : SymmetricSystem n m) {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C) :
    ∃ C₁, ∀ R, 1 ≤ R → (S.cutSys R).Regular C₁ ∧ (∀ j, CoeffBound ((S.cutSys R).A j) k C₁) ∧
      CoeffBound (S.cutSys R).B k C₁ := by
  obtain ⟨Cχ, hCχ⟩ := exists_norm_iteratedFDeriv_cutoffFn_le (n := n)
  have hC := hS.nonneg
  have hCχ0 : ∀ i, 0 ≤ Cχ i := fun i => by
    have := hCχ i 1 le_rfl 0
    rw [one_pow, div_one] at this
    exact (norm_nonneg _).trans this
  set a0 := ∑ l, ‖S.A l 0‖ + C
  have ha0 : 0 ≤ a0 := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hC
  set K := k + 1
  set D := (a0 + 3 * C) * ∑ i ∈ Finset.range (K + 1), 2 ^ K * Cχ i
  have hD0 : 0 ≤ D := mul_nonneg (by linarith)
    (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hCχ0 i))
  have hsum : ∀ j, j ≤ K → (a0 + 3 * C) * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cχ i
      ≤ D := fun j hj => by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine (Finset.sum_le_sum fun i _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (by omega)) fun i _ _ => mul_nonneg (by positivity)
        (hCχ0 i))
    refine mul_le_mul_of_nonneg_right ?_ (hCχ0 i)
    calc (j.choose i : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j i
      _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hj

  have hgA : ∀ l x, ‖S.A l x‖ ≤ a0 + C * ‖x‖ := fun l x => by
    have h1 := norm_A_sub_le S hS l x 0
    rw [sub_zero] at h1
    have h2 : ‖S.A l x‖ ≤ ‖S.A l 0‖ + C * ‖x‖ := by
      have := norm_sub_norm_le (S.A l x) (S.A l 0); linarith
    have h3 : ‖S.A l 0‖ ≤ ∑ l, ‖S.A l 0‖ :=
      Finset.single_le_sum (f := fun l => ‖S.A l 0‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ l)
    linarith
  have hgB : ∀ x, ‖S.B x‖ ≤ a0 + C * ‖x‖ := fun x => by
    have := hS.B_le x
    have h3 : 0 ≤ ∑ l, ‖S.A l 0‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith [norm_nonneg x]
  refine ⟨C + D, fun R hR => ⟨⟨by linarith, fun l x => ?_, fun x => ?_⟩, fun l => ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩⟩
  · rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_cut_le (S.contDiff_A l) hC (hgA l) hCχ le_rfl
      (fun i h1 h2 x => ?_) hR x).trans ((hsum 1 (by omega)).trans (by linarith))
    obtain rfl : i = 1 := by omega
    rw [norm_iteratedFDeriv_one]; exact hS.fderiv_A_le l x
  · change ‖cutoffFn R x • S.B x‖ ≤ C + D
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_cutoffFn_le (n := n) R x, hS.B_le x, abs_nonneg (cutoffFn (n := n) R x),
      norm_nonneg (S.B x)]
  · exact contDiff_infty.1 ((S.cutSys R).contDiff_A l) k
  · intro j h1 h2 x
    exact (norm_iteratedFDeriv_cut_le (S.contDiff_A l) hC (hgA l) hCχ h1
      (fun i h1 h2' x => (hA l).deriv_le i h1 (h2'.trans h2) x) hR x).trans
      ((hsum j (by omega)).trans (by linarith))
  · exact contDiff_infty.1 (S.cutSys R).contDiff_B k
  · intro j h1 h2 x
    exact (norm_iteratedFDeriv_cut_le S.contDiff_B hC hgB hCχ h1
      (fun i h1 h2' x => hB.deriv_le i h1 (h2'.trans h2) x) hR x).trans
      ((hsum j (by omega)).trans (by linarith))

/-- For fixed `R`, the coefficients of the cutoff system are bounded. -/
theorem norm_cutSys_A_le (S : SymmetricSystem n m) {C : ℝ} (hS : S.Regular C) {R : ℝ}
    (hR : 0 < R) (l : Fin n) (x : Sp n) :
    ‖(S.cutSys R).A l x‖ ≤ ‖S.A l 0‖ + C * (3 * R) := by
  have hC := hS.nonneg
  change ‖cutoffFn R x • S.A l x‖ ≤ _
  by_cases hx : ‖x‖ ≤ 3 * R
  · have h1 := norm_A_sub_le S hS l x 0
    rw [sub_zero] at h1
    have h2 : ‖S.A l x‖ ≤ ‖S.A l 0‖ + C * (3 * R) := by
      have := norm_sub_norm_le (S.A l x) (S.A l 0)
      nlinarith
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_cutoffFn_le (n := n) R x, abs_nonneg (cutoffFn (n := n) R x),
      norm_nonneg (S.A l x)]
  · rw [norm_smul, cutoffFn_eq_zero hR (le_of_lt (not_le.1 hx)), norm_zero, zero_mul]
    positivity


/-- If `S.Regular C`, then the norm of `(S.cutSys R).B x` is bounded above by `C`. -/
theorem norm_cutSys_B_le (S : SymmetricSystem n m) {C : ℝ} (hS : S.Regular C) (R : ℝ)
    (x : Sp n) : ‖(S.cutSys R).B x‖ ≤ C := by
  change ‖cutoffFn R x • S.B x‖ ≤ C
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [abs_cutoffFn_le (n := n) R x, hS.B_le x, abs_nonneg (cutoffFn (n := n) R x),
    norm_nonneg (S.B x), hS.nonneg]

/-- Away from the cutoff region the formal adjoints agree. -/
theorem adjoint_op_cutSys_eq (S : SymmetricSystem n m) {R : ℝ} (hR : 0 < R)
    {v : Sp n → St m} (hv : tsupport v ⊆ Metric.ball 0 R) :
    (S.cutSys R).adjoint.op v = S.adjoint.op v := by
  funext x
  by_cases hx : x ∈ Metric.ball (0 : Sp n) R
  · have hev : ∀ᶠ y in 𝓝 x, cutoffFn (n := n) R y = 1 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy =>

        cutoffFn_eq_one hR (le_of_lt (mem_ball_zero_iff.1 hy))
    have h1 : cutoffFn (n := n) R x = 1 := hev.self_of_nhds
    have hA : ∀ k, fderiv ℝ (fun y => cutoffFn R y • S.A k y) x = fderiv ℝ (S.A k) x := fun k =>

      Filter.EventuallyEq.fderiv_eq (hev.mono fun y hy => by simp [hy])

    simp [op, adjoint, divA, hA, cutSys, h1]
  · have hx' : x ∉ tsupport v := fun h => hx (hv h)
    have h0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx'
    simp [op, pd_eq_zero_of_notMem_tsupport hx', h0]

end Cutoff


/-! ### `L : H^{k+1} → Hᵏ` for bounded coefficients -/

section OpBound

open scoped ContDiff

/-- `‖∂ᵢ(L U)‖²_{L²_w} ≤ K ‖U‖²_{H^{k+1}_w}`, `|i| ≤ k`, for bounded coefficients. -/
theorem integral_iteratedFDeriv_op_sq_le (T : SymmetricSystem n m) {k : ℕ} {C M : ℝ}
    (hA : ∀ j, CoeffBound (T.A j) k C) (hB : CoeffBound T.B k C)
    (hAM : ∀ j x, ‖T.A j x‖ ≤ M) (hBM : ∀ x, ‖T.B x‖ ≤ M)
    (w : ContinuousWeight (⊤ : Opens (Sp n))) {j : ℕ} (hjk : j ≤ k) (i : Fin j → Fin n)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ∫ x, w x * ‖iteratedFDeriv ℝ j (T.op (U : Sp n → St m)) x 𝐞[i]‖ ^ 2 ≤
      (4 * n * n + 4) * (M ^ 2 + commCst n j C) * hkNormSq (k + 1) w (U : Sp n → St m) := by
  have hU : ContDiff ℝ ∞ (U : Sp n → St m) := U.contDiff
  have hUc := U.hasCompactSupport
  set u : Sp n → St m := (U : Sp n → St m)
  set N := hkNormSq (k + 1) w u
  set cst := commCst n j C
  have hM : 0 ≤ M := (norm_nonneg _).trans (hBM 0)
  set α : Fin n → Sp n → ℝ := fun l x =>
    ‖iteratedFDeriv ℝ (j + 1) u x 𝐞[(Fin.cons l i : Fin (j + 1) → Fin n)]‖
  set γ : Fin n → Sp n → ℝ := fun l x => ‖commut (T.A l) i (pd l u) x‖
  set β : Sp n → ℝ := fun x => ‖iteratedFDeriv ℝ j u x 𝐞[i]‖
  set γB : Sp n → ℝ := fun x => ‖commut T.B i u x‖
  have hc : ∀ l x, pd l (fun y => iteratedFDeriv ℝ j u y 𝐞[i]) x =
      iteratedFDeriv ℝ (j + 1) u x 𝐞[(Fin.cons l i : Fin (j + 1) → Fin n)] := fun l x =>
    (iteratedFDeriv_fderiv_apply_comm (contDiff_infty.1 hU (j + 1)).contDiffAt _ _).symm.trans
      (iteratedFDeriv_pd_apply (contDiff_infty.1 hU (j + 1)).contDiffAt l i)
  have hpt : ∀ x, ‖iteratedFDeriv ℝ j (T.op u) x 𝐞[i]‖ ^ 2 ≤
      4 * n * ∑ l, (M ^ 2 * α l x ^ 2 + γ l x ^ 2) + 4 * (M ^ 2 * β x ^ 2 + γB x ^ 2) :=
    fun x => by
    have e : iteratedFDeriv ℝ j (T.op u) x 𝐞[i] =
        -(∑ l, (T.A l x (iteratedFDeriv ℝ (j + 1) u x 𝐞[(Fin.cons l i : Fin (j + 1) → Fin n)]) +
          commut (T.A l) i (pd l u) x) +
          (T.B x (iteratedFDeriv ℝ j u x 𝐞[i]) + commut T.B i u x)) := by
      rw [T.iteratedFDeriv_op_apply (by exact_mod_cast contDiff_infty.1 hU (j + 1)) i x]
      simp only [op, hc, Finset.sum_add_distrib]
      abel
    have hbA : ∀ l, ‖T.A l x (iteratedFDeriv ℝ (j + 1) u x
        𝐞[(Fin.cons l i : Fin (j + 1) → Fin n)])‖ ≤ M * α l x :=
      fun l => ((T.A l x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAM l x)
        (norm_nonneg _))
    have hbB : ‖T.B x (iteratedFDeriv ℝ j u x 𝐞[i])‖ ≤ M * β x :=
      ((T.B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hBM x) (norm_nonneg _))
    have h1 : ‖iteratedFDeriv ℝ j (T.op u) x 𝐞[i]‖ ≤
        (∑ l, (M * α l x + γ l x)) + (M * β x + γB x) := by
      rw [e, norm_neg]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun l _ => (norm_add_le _ _).trans (add_le_add (hbA l) le_rfl)))
        ((norm_add_le _ _).trans (add_le_add hbB le_rfl)))
    have hP : (∑ l, (M * α l x + γ l x)) ^ 2 ≤ n * ∑ l, (M * α l x + γ l x) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun l => M * α l x + γ l x)
    have hP2 : ∑ l, (M * α l x + γ l x) ^ 2 ≤ ∑ l, 2 * (M ^ 2 * α l x ^ 2 + γ l x ^ 2) :=
      Finset.sum_le_sum fun l _ => by nlinarith [sq_nonneg (M * α l x - γ l x)]
    have hQ : (M * β x + γB x) ^ 2 ≤ 2 * (M ^ 2 * β x ^ 2 + γB x ^ 2) := by
      nlinarith [sq_nonneg (M * β x - γB x)]
    have h0 : 0 ≤ (∑ l, (M * α l x + γ l x)) + (M * β x + γB x) :=
      (norm_nonneg _).trans h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [← Finset.mul_sum] at hP2
    nlinarith [sq_nonneg ((∑ l, (M * α l x + γ l x)) - (M * β x + γB x)),
      mul_le_mul_of_nonneg_left hP2 hn]
  -- integrability
  have iα : ∀ l, Integrable fun x => w x * α l x ^ 2 := fun l =>
    integrable_weight_mul_norm_iteratedFDeriv_sq w U _
  have iγ : ∀ l, Integrable fun x => w x * γ l x ^ 2 := fun l =>
    integrable_weight_mul_norm_sq w
      (continuous_commut (contDiff_infty.1 (T.contDiff_A l) j)
        (contDiff_infty.1 (contDiff_pd_of_contDiff hU l) j) i)
      (hasCompactSupport_commut _ (hUc.fderiv_apply (𝕜 := ℝ) _) i)
  have iβ : Integrable fun x => w x * β x ^ 2 := integrable_weight_mul_norm_iteratedFDeriv_sq w U i
  have iγB : Integrable fun x => w x * γB x ^ 2 :=
    integrable_weight_mul_norm_sq w
      (continuous_commut (contDiff_infty.1 T.contDiff_B j) (contDiff_infty.1 hU j) i)
      (hasCompactSupport_commut _ hUc i)
  have iL : ∀ l, Integrable fun x => 4 * n * M ^ 2 * (w x * α l x ^ 2) +
      4 * n * (w x * γ l x ^ 2) := fun l =>
    ((iα l).const_mul _).add ((iγ l).const_mul _)
  have iR : Integrable fun x => 4 * M ^ 2 * (w x * β x ^ 2) + 4 * (w x * γB x ^ 2) :=
    (iβ.const_mul _).add (iγB.const_mul _)
  have ig : Integrable fun x => ∑ l, (4 * n * M ^ 2 * (w x * α l x ^ 2) +
      4 * n * (w x * γ l x ^ 2)) + (4 * M ^ 2 * (w x * β x ^ 2) +
      4 * (w x * γB x ^ 2)) := (integrable_finsetSum _ fun l _ => iL l).add iR
  have hpt' : ∀ x, w x * ‖iteratedFDeriv ℝ j (T.op u) x 𝐞[i]‖ ^ 2 ≤
      ∑ l, (4 * n * M ^ 2 * (w x * α l x ^ 2) + 4 * n * (w x * γ l x ^ 2)) +
      (4 * M ^ 2 * (w x * β x ^ 2) + 4 * (w x * γB x ^ 2)) := fun x => by
    refine (mul_le_mul_of_nonneg_left (hpt x) (w.pos_of_top x).le).trans_eq ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · ring
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (w.pos_of_top x).le (sq_nonneg _))
    ig (ae_of_all _ hpt')).trans ?_
  rw [integral_add (integrable_finsetSum _ fun l _ => iL l) iR,
    integral_finsetSum _ fun l _ => iL l, integral_add (iβ.const_mul _) (iγB.const_mul _),
    integral_const_mul, integral_const_mul]
  rw [Finset.sum_congr rfl fun l _ => integral_add ((iα l).const_mul _) ((iγ l).const_mul _)]
  simp only [integral_const_mul]
  -- the bounds
  have hcst := commCst_nonneg n j C
  have hαN : ∀ l, ∫ x, w x * α l x ^ 2 ≤ N := fun l =>
    integral_le_hkNormSq (by omega) w _ u
  have hβN : ∫ x, w x * β x ^ 2 ≤ N := integral_le_hkNormSq (by omega) w i u
  have hγN : ∀ l, ∫ x, w x * γ l x ^ 2 ≤ cst * N := fun l =>
    (integral_commut_le_cst (hA l) w hjk i (pdT l U)).trans
      (mul_le_mul_of_nonneg_left ((hkNormSq_mono (by omega) w _).trans
        (hkNormSq_pd_le k (by exact_mod_cast contDiff_infty.1 hU (k + 1)) w l)) hcst)
  have hγBN : ∫ x, w x * γB x ^ 2 ≤ cst * N :=
    (integral_commut_le_cst hB w hjk i U).trans
      (mul_le_mul_of_nonneg_left (hkNormSq_mono (by omega) w _) hcst)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : ∑ l, (4 * n * M ^ 2 * (∫ x, w x * α l x ^ 2) +
      4 * n * ∫ x, w x * γ l x ^ 2) ≤ ∑ _l : Fin n, (4 * n * M ^ 2 * N +
      4 * n * (cst * N)) := Finset.sum_le_sum fun l _ => by
    have := hαN l; have := hγN l
    have h4 : 0 ≤ 4 * n * M ^ 2 := by positivity
    have h5 : (0 : ℝ) ≤ 4 * n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (hαN l) h4, mul_le_mul_of_nonneg_left (hγN l) h5]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h6 : 4 * M ^ 2 * ∫ x, w x * β x ^ 2 ≤ 4 * M ^ 2 * N :=
    mul_le_mul_of_nonneg_left hβN (by positivity)
  nlinarith

/-- `‖L U‖²_{Hᵏ_w} ≤ K ‖U‖²_{H^{k+1}_w}` for bounded coefficients. -/
theorem exists_hkNormSq_op_le (T : SymmetricSystem n m) {k : ℕ} {C M : ℝ}
    (hA : ∀ j, CoeffBound (T.A j) k C) (hB : CoeffBound T.B k C)
    (hAM : ∀ j x, ‖T.A j x‖ ≤ M) (hBM : ∀ x, ‖T.B x‖ ≤ M)
    (w : ContinuousWeight (⊤ : Opens (Sp n))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      hkNormSq k w (T.op (U : Sp n → St m)) ≤ K * hkNormSq (k + 1) w (U : Sp n → St m) := by
  refine ⟨∑ j ∈ Finset.range (k + 1), ∑ _i : Fin j → Fin n,
    (4 * n * n + 4) * (M ^ 2 + commCst n j C), Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (add_nonneg (sq_nonneg _) (commCst_nonneg _ _ _)), fun U => ?_⟩
  rw [hkNormSq, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => integral_iteratedFDeriv_op_sq_le T hA hB hAM hBM w
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) i U

end OpBound

/-! ### Glue: test functions in `Hᵏ`, mollification, and `L` as a bounded map -/

section Glue

/-- The `L²` class of a test function. -/
def tL (U : 𝓓((⊤ : Opens (Sp n)), St m)) : L2 n m := testToLp (isTest_testFunction U)

/-- `toL2one k (ofTestFunction U : Hk n m k)` equals `tL U`. -/
theorem toL2one_ofTest_eq (k : ℕ) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    toL2one k (ofTestFunction U : Hk n m k) = tL U :=
  toL2one_ofTestFunction k U

/-- `hkInner 0 (ContinuousWeight.one (⊤ : Opens (Sp n))) U V` is the integral `∫ x, ⟪U x, V x⟫_ℂ`.
-/
theorem hkInner_zero_one (U V : Sp n → St m) :
    hkInner 0 (ContinuousWeight.one (⊤ : Opens (Sp n))) U V = ∫ x, ⟪U x, V x⟫_ℂ := by
  simp [hkInner]

/-- If `0 < ε`, then `moll k ε (ofTestFunction U : Hk n m k)` equals `ofTestFunction (mollT hε
U)`. -/
theorem moll_ofTest_eq (k : ℕ) {ε : ℝ} (hε : 0 < ε) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    moll k ε (ofTestFunction U : Hk n m k) = ofTestFunction (mollT hε U) := by
  rw [moll_eq k hε, testOp_ofTest _ (isBdd_mollT k hε)]

/-- Mollification is symmetric for the `L²` pairing of test functions. -/
theorem integral_inner_mollT {ε : ℝ} (hε : 0 < ε) (U V : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ∫ x, ⟪(mollT hε U : Sp n → St m) x, (V : Sp n → St m) x⟫_ℂ =
      ∫ x, ⟪(U : Sp n → St m) x, (mollT hε V : Sp n → St m) x⟫_ℂ := by
  have h := inner_moll 0 hε (ofTestFunction U : Hk n m 0) (ofTestFunction V)
  rwa [moll_ofTest_eq, moll_ofTest_eq, inner_ofTestFunction_eq_hkInner,
    inner_ofTestFunction_eq_hkInner, hkInner_zero_one, hkInner_zero_one] at h

/-- Assume `0 < ε` and `∀ u, inclusion ℂ (volume : Measure (Sp n)) (ContinuousWeight.one (⊤ :
Opens (Sp n))) 2 (St m) (Nat.le_succ k) (M u) = moll k ε u`. Then `M (ofTestFunction U)` equals
`ofTestFunction (mollT hε U)`. -/
theorem mollUp_ofTest {k : ℕ} {ε : ℝ} (hε : 0 < ε) {M : Hk n m k →L[ℂ] Hk n m (k + 1)}
    (hM : ∀ u, inclusion ℂ (volume : Measure (Sp n)) (ContinuousWeight.one (⊤ : Opens (Sp n)))
      2 (St m) (Nat.le_succ k) (M u) = moll k ε u) (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    M (ofTestFunction U) = ofTestFunction (mollT hε U) := by
  have h := hM (ofTestFunction U)
  rw [moll_ofTest_eq k hε] at h
  refine ext ?_
  have h2 := congrArg WeightedWkpSpace.toLp h
  rw [toLp_inclusion] at h2
  rw [h2, toLp_ofTestFunction, toLp_ofTestFunction]

/-- `L : H^{k+1} → Hᵏ` on test functions is bounded if `‖L U‖_{Hᵏ} ≲ ‖U‖_{H^{k+1}}`. -/
theorem isBdd_opTest (T : SymmetricSystem n m) {k : ℕ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      hkNormSq k (ContinuousWeight.one (⊤ : Opens (Sp n))) (T.op (U : Sp n → St m)) ≤
        K * hkNormSq (k + 1) (ContinuousWeight.one (⊤ : Opens (Sp n))) (U : Sp n → St m)) :
    IsBdd (n := n) (m := m) (k + 1) k T.opTest := by
  refine ⟨√K, fun U => ?_⟩
  have h1 : ‖(ofTestFunction (T.opTest U) : Hk n m k)‖ ^ 2 ≤
      (√K * ‖(ofTestFunction U : Hk n m (k + 1))‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK0, norm_sq_ofTestFunction_eq_hkNormSq,
      norm_sq_ofTestFunction_eq_hkNormSq]
    exact hK U
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 h1

end Glue

/-! ### Two Hilbert-space facts -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A bounded operator with `Re ⟪B u, u⟫ ≤ om ‖u‖²` has `λ − B` onto for `λ > om`, with
`(λ − om) ‖u‖ ≤ ‖λ u − B u‖`. -/
theorem exists_smul_sub_eq_of_re_inner_le (B : E →L[ℂ] E) {om lam : ℝ}
    (hB : ∀ u, RCLike.re ⟪B u, u⟫_ℂ ≤ om * ‖u‖ ^ 2) (hlam : om < lam) (f : E) :
    ∃ u, (lam : ℂ) • u - B u = f ∧ (lam - om) * ‖u‖ ≤ ‖f‖ := by
  set G : E →L[ℂ] E := (lam : ℂ) • ContinuousLinearMap.id ℂ E - B
  have hG : ∀ u, G u = (lam : ℂ) • u - B u := fun u => rfl
  have hd : 0 < lam - om := sub_pos.2 hlam
  have hkey : ∀ u, (lam - om) * ‖u‖ ^ 2 ≤ RCLike.re ⟪G u, u⟫_ℂ := fun u => by
    have h1 : RCLike.re ⟪G u, u⟫_ℂ = lam * ‖u‖ ^ 2 - RCLike.re ⟪B u, u⟫_ℂ := by
      rw [hG, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, map_sub]
      simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
      norm_cast
    rw [h1]; linarith [hB u]
  have hlow : ∀ u, (lam - om) * ‖u‖ ≤ ‖G u‖ := fun u => by
    have h2 := re_inner_le_norm (𝕜 := ℂ) (G u) u
    have h3 := hkey u
    rcases (norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by nlinarith) hpos
  have hb : ∀ u, ‖u‖ ≤ ((⟨(lam - om)⁻¹, by positivity⟩ : NNReal) : ℝ) * ‖G u‖ := fun u => by
    change ‖u‖ ≤ (lam - om)⁻¹ * ‖G u‖
    rw [← div_eq_inv_mul, le_div_iff₀ hd, mul_comm]
    exact hlow u
  have hcl : IsClosed ((LinearMap.range (G : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) := by
    rw [LinearMap.coe_range]
    exact (G.antilipschitz_of_bound hb).isClosed_range G.uniformContinuous
  have htop : LinearMap.range (G : E →ₗ[ℂ] E) = ⊤ := by
    rw [← hcl.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro v hv
    have h0 : ⟪G v, v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hv _ (LinearMap.mem_range_self (G : E →ₗ[ℂ] E) v)
    have h4 := hkey v
    rw [h0, map_zero] at h4
    have h5 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _)))
  obtain ⟨u, hu⟩ := LinearMap.mem_range.1
    (htop ▸ Submodule.mem_top : f ∈ LinearMap.range (G : E →ₗ[ℂ] E))

  exact ⟨u, (hG u).symm.trans hu, hu ▸ hlow u⟩


/-- **Weak compactness of balls** (Banach–Alaoglu, via the Riesz representation): a bounded
sequence has a weak cluster point. -/
theorem exists_weak_clusterPt (u : ℕ → E) {r : ℝ} (hu : ∀ N, ‖u N‖ ≤ r) :
    ∃ v : E, ∀ (w : E) (c : ℂ), Tendsto (fun N => ⟪u N, w⟫_ℂ) atTop (𝓝 c) → ⟪v, w⟫_ℂ = c := by
  let f : ℕ → WeakDual ℂ E := fun N => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ E (u N))
  have hs := WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := E) 0 r
  have hf : Filter.map f atTop ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r) := by
    rw [Filter.map_le_iff_le_comap, Filter.comap_principal, Filter.le_principal_iff]
    refine Filter.Eventually.of_forall fun N => ?_
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, f,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map]
    exact hu N
  obtain ⟨g, -, hg⟩ := hs.exists_mapClusterPt hf
  refine ⟨(InnerProductSpace.toDual ℂ E).symm (WeakDual.toStrongDual g), fun w c hc => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
  have h1 : MapClusterPt (g w) atTop (fun N => f N w) :=
    hg.tendsto_comp ((WeakDual.eval_continuous w).tendsto g)
  have h2 : ClusterPt (g w) (𝓝 c) := h1.clusterPt.mono hc
  by_contra hne
  exact h2.neBot.ne (disjoint_nhds_nhds.2 hne).eq_bot


omit [CompleteSpace E] in
/-- If `‖Tₙ‖ ≤ 1` eventually, `xₙ → y` and `Tₙ y → y`, then `Tₙ xₙ → y`. -/
theorem tendsto_apply_of_tendsto {T : ℕ → E →L[ℂ] E} (hT : ∀ᶠ N in atTop, ‖T N‖ ≤ 1)
    {x : ℕ → E} {y : E} (hx : Tendsto x atTop (𝓝 y))
    (hy : Tendsto (fun N => T N y) atTop (𝓝 y)) :
    Tendsto (fun N => T N (x N)) atTop (𝓝 y) := by
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hx).add (tendsto_iff_norm_sub_tendsto_zero.1 hy)
  rw [add_zero] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) (hT.mono fun N hN => ?_) h2)
  have e : T N (x N) - y = T N (x N - y) + (T N y - y) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (((T N).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hN)) le_rfl)

/-- **Passing to a weak limit** in `λ uₙ − Bₙ uₙ = F`, tested against `f` through `A`, when the
adjoints of the `Bₙ` (through `A`) applied to `f` converge to `g`. -/
theorem inner_eq_of_weak_clusterPt {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A : E →L[ℂ] K) (B : ℕ → E →L[ℂ] E) {lam : ℝ} {F V : E} {U : ℕ → E}
    (hU : ∀ N, (lam : ℂ) • U N - B N (U N) = F) {c : ℝ} (hUb : ∀ N, ‖U N‖ ≤ c)
    (hV : ∀ (w : E) (z : ℂ), Tendsto (fun N => ⟪U N, w⟫_ℂ) atTop (𝓝 z) → ⟪V, w⟫_ℂ = z)
    {f g : K} {ψ : ℕ → K} (hψ : Tendsto ψ atTop (𝓝 g))
    (hB : ∀ N, ⟪A (B N (U N)), f⟫_ℂ = ⟪A (U N), ψ N⟫_ℂ) :
    ⟪A V, g⟫_ℂ = ⟪A ((lam : ℂ) • V - F), f⟫_ℂ := by
  set w := ContinuousLinearMap.adjoint A ((lam : ℂ) • f - g)
  have hN : ∀ N, ⟪U N, w⟫_ℂ = ⟪A F, f⟫_ℂ + ⟪A (U N), ψ N - g⟫_ℂ := fun N => by
    have e1 := congrArg (fun z => ⟪A z, f⟫_ℂ) (hU N)
    simp only [map_sub, map_smul, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at e1
    rw [hB N] at e1
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right, inner_smul_right,
      inner_sub_right, ← e1]
    exact (sub_add_sub_cancel _ _ _).symm
  have hd : Tendsto (fun N => ψ N - g) atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.2 hψ
  have herr : Tendsto (fun N => ⟪A (U N), ψ N - g⟫_ℂ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hUb N) (norm_nonneg _)))) (norm_nonneg _))) ?_
    simpa using (hd.norm).const_mul (‖A‖ * c)
  have hlim : Tendsto (fun N => ⟪U N, w⟫_ℂ) atTop (𝓝 ⟪A F, f⟫_ℂ) := by
    simp_rw [hN]
    simpa using (tendsto_const_nhds (x := ⟪A F, f⟫_ℂ)).add herr
  have hVw := hV w _ hlim
  rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right, inner_smul_right] at hVw
  simp only [map_sub, map_smul, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  rw [← hVw, sub_sub_cancel]

end Hilbert


/-! ### The bounded regularizations `J_ε T J_ε` -/

section Reg

/-- The regularization `J_ε T J_ε`, bounded on `Hᵏ`. -/
def regOp (T : SymmetricSystem n m) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : Hk n m k →L[ℂ] Hk n m k :=
  moll k ε ∘L (testOp (k + 1) k T.opTest ∘L (exists_moll_up (n := n) (m := m) k hε).choose)

/-- If `0 < ε`, then `T.regOp k hε (ofTestFunction U)` equals `moll k ε (ofTestFunction (T.opTest
(mollT hε U)))`. -/
theorem regOp_ofTest' (T : SymmetricSystem n m) (k : ℕ)
    (h : IsBdd (n := n) (m := m) (k + 1) k T.opTest) {ε : ℝ} (hε : 0 < ε)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    T.regOp k hε (ofTestFunction U) = moll k ε (ofTestFunction (T.opTest (mollT hε U))) := by
  simp only [regOp, ContinuousLinearMap.comp_apply]
  rw [mollUp_ofTest hε (exists_moll_up k hε).choose_spec, testOp_ofTest _ h]

/-- If `0 < ε`, then `T.regOp k hε (ofTestFunction U)` equals `ofTestFunction (mollT hε (T.opTest
(mollT hε U)))`. -/
theorem regOp_ofTest (T : SymmetricSystem n m) (k : ℕ)
    (h : IsBdd (n := n) (m := m) (k + 1) k T.opTest) {ε : ℝ} (hε : 0 < ε)
    (U : 𝓓((⊤ : Opens (Sp n)), St m)) :
    T.regOp k hε (ofTestFunction U) = ofTestFunction (mollT hε (T.opTest (mollT hε U))) := by
  rw [regOp_ofTest' T k h, moll_ofTest_eq]

/-- Dissipativity of `J_ε T J_ε` on `Hᵏ` from the energy estimate for `T`. -/
theorem re_inner_regOp_le (T : SymmetricSystem n m) (k : ℕ)
    (h : IsBdd (n := n) (m := m) (k + 1) k T.opTest) {ε : ℝ} (hε : 0 < ε) {ω : ℝ} (hω : 0 ≤ ω)
    (hT : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      RCLike.re (hkInner k (ContinuousWeight.one (⊤ : Opens (Sp n))) (T.op (U : Sp n → St m))
        (U : Sp n → St m)) ≤
        ω * hkNormSq k (ContinuousWeight.one (⊤ : Opens (Sp n))) (U : Sp n → St m))
    (u : Hk n m k) : RCLike.re ⟪T.regOp k hε u, u⟫_ℂ ≤ ω * ‖u‖ ^ 2 := by
  refine (denseRange_ofTestFunction_hk k).induction_on u (isClosed_le ?_ ?_) fun U => ?_
  · exact RCLike.continuous_re.comp ((T.regOp k hε).continuous.inner continuous_id)
  · exact continuous_const.mul (continuous_norm.pow 2)
  rw [regOp_ofTest' T k h, inner_moll k hε, moll_ofTest_eq, inner_ofTestFunction_eq_hkInner]
  refine (hT _).trans ?_
  rw [← norm_sq_ofTestFunction_eq_hkNormSq, ← moll_ofTest_eq k hε]
  have h1 : ‖moll k ε (ofTestFunction U : Hk n m k)‖ ≤ ‖(ofTestFunction U : Hk n m k)‖ :=
    ((moll k ε).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_moll_le k hε))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hω

/-- The `L²` adjoint of `J_ε T J_ε` on test functions is `J_ε T' J_ε`. -/
theorem inner_toL2one_regOp (T : SymmetricSystem n m) (k : ℕ)
    (h : IsBdd (n := n) (m := m) (k + 1) k T.opTest) {ε : ℝ} (hε : 0 < ε) (u : Hk n m k)
    (φ : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ⟪toL2one k (T.regOp k hε u), tL φ⟫_ℂ =
      ⟪toL2one k u, tL (mollT hε (T.adjoint.opTest (mollT hε φ)))⟫_ℂ := by
  refine (denseRange_ofTestFunction_hk k).induction_on u (isClosed_eq ?_ ?_) fun U => ?_
  · exact ((toL2one k).continuous.comp (T.regOp k hε).continuous).inner continuous_const
  · exact (toL2one k).continuous.inner continuous_const
  rw [regOp_ofTest T k h, toL2one_ofTest_eq, toL2one_ofTest_eq]
  refine (inner_testToLp _ _).trans ((integral_inner_mollT hε _ _).trans
    (Eq.trans ?_ (inner_testToLp _ _).symm))
  change ∫ x, ⟪T.op (mollT hε U : Sp n → St m) x, (mollT hε φ : Sp n → St m) x⟫_ℂ = _
  rw [T.integral_inner_op (isTest_testFunction (mollT hε U)) (isTest_testFunction (mollT hε φ))]
  exact integral_inner_mollT hε U (T.adjoint.opTest (mollT hε φ))

end Reg

/-! ### Convergence of the adjoint regularizations on test functions -/

section Conv

/-- The mollification parameters `εₙ = 1/(N+1)`. -/
def epsN (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

/-- `epsN N` is positive. -/
theorem epsN_pos (N : ℕ) : 0 < epsN N := by unfold epsN; positivity

/-- `epsN N` is bounded above by `1`. -/
theorem epsN_le_one (N : ℕ) : epsN N ≤ 1 := by
  unfold epsN
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- `epsN` tends to `𝓝[>] 0` at infinity. -/
theorem tendsto_epsN : Tendsto epsN atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall epsN_pos⟩

/-- If `0 < ε` and `tsupport (U : Sp n → St m) ⊆ Metric.closedBall 0 r`, then the topological
support of `(mollT hε U : Sp n → St m)` is contained in `Metric.closedBall 0 (r + ε)`. -/
theorem tsupport_mollT_subset {ε : ℝ} (hε : 0 < ε) (U : 𝓓((⊤ : Opens (Sp n)), St m)) {r : ℝ}
    (hr : tsupport (U : Sp n → St m) ⊆ Metric.closedBall 0 r) :
    tsupport (mollT hε U : Sp n → St m) ⊆ Metric.closedBall 0 (r + ε) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  change x ∈ Function.support
    ((bumpOfRadius (Sp n) ε).normed volume ⋆[lsmul ℝ ℝ, volume] (U : Sp n → St m)) at hx
  obtain ⟨b, hb, a, ha, rfl⟩ := Set.mem_add.1 (support_convolution_subset _ hx)
  have ha' := hr (subset_tsupport _ ha)
  have hb' := PDEResLib.support_bumpOfRadius_normed_subset hε hb
  rw [mem_closedBall_zero_iff] at ha' hb' ⊢
  exact (norm_add_le b a).trans (by linarith)

/-- If `xₙ → x` and `εₙ → 0⁺`, then `J_{εₙ} xₙ → x`. -/
theorem tendsto_moll_of_tendsto (k : ℕ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0))
    {x : ℕ → Hk n m k} {y : Hk n m k} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun N => moll k (ε N) (x N)) atTop (𝓝 y) :=
  tendsto_apply_of_tendsto ((hε.eventually self_mem_nhdsWithin).mono fun _ hN =>
    norm_moll_le k hN) hx ((tendsto_moll k y).comp hε)

/-- `L : H^{k+1} → Hᵏ` is bounded for the cutoff systems. -/
theorem isBdd_opTest_cutSys (S : SymmetricSystem n m) {C : ℝ} (hS : S.Regular C)
    {k : ℕ} (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C) {R : ℝ}
    (hR : 1 ≤ R) : IsBdd (n := n) (m := m) (k + 1) k (S.cutSys R).opTest := by
  obtain ⟨C₁, hC₁⟩ := exists_cutSys_bound S hS hA hB
  obtain ⟨-, hA', hB'⟩ := hC₁ R hR
  have hC := hS.nonneg
  set M := ∑ l, ‖S.A l 0‖ + C * (3 * R) + C
  have hs : ∀ l, ‖S.A l 0‖ ≤ ∑ l, ‖S.A l 0‖ := fun l =>
    Finset.single_le_sum (f := fun l => ‖S.A l 0‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  obtain ⟨K, hK0, hK⟩ := exists_hkNormSq_op_le (S.cutSys R) hA' hB' (M := M)
    (fun l x => (norm_cutSys_A_le S hS (by linarith) l x).trans (by linarith [hs l]))
    (fun x => (norm_cutSys_B_le S hS R x).trans (by
      have : 0 ≤ ∑ l, ‖S.A l 0‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      nlinarith)) (ContinuousWeight.one (⊤ : Opens (Sp n)))
  exact isBdd_opTest _ hK0 hK

/-- `L : H¹ → L²` is bounded for the adjoints of the cutoff systems. -/
theorem isBdd_opTest_cutSys_adjoint (S : SymmetricSystem n m) {C : ℝ}
    (hS : S.Regular C) {R : ℝ} (hR : 1 ≤ R) :
    IsBdd (n := n) (m := m) (0 + 1) 0 (S.cutSys R).adjoint.opTest := by
  obtain ⟨C₁, hC₁⟩ := exists_cutSys_bound S hS (k := 0)
    (fun j => ⟨contDiff_infty.1 (S.contDiff_A j) 0,
      fun i h1 h2 => absurd (h1.trans h2) (by omega)⟩)
    ⟨contDiff_infty.1 S.contDiff_B 0, fun i h1 h2 => absurd (h1.trans h2) (by omega)⟩
  obtain ⟨hreg, -, -⟩ := hC₁ R hR
  have hC := hS.nonneg
  have hC₁ : 0 ≤ C₁ := hreg.nonneg
  set M := ∑ l, ‖S.A l 0‖ + C * (3 * R) + C + n * C₁
  have hs : ∀ l, ‖S.A l 0‖ ≤ ∑ l, ‖S.A l 0‖ := fun l =>
    Finset.single_le_sum (f := fun l => ‖S.A l 0‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  have hs0 : 0 ≤ ∑ l, ‖S.A l 0‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hn : (0 : ℝ) ≤ n * C₁ := mul_nonneg (Nat.cast_nonneg n) hC₁
  obtain ⟨K, hK0, hK⟩ := exists_hkNormSq_op_le (S.cutSys R).adjoint (k := 0) (C := 0) (M := M)
    (fun j => ⟨contDiff_infty.1 ((S.cutSys R).adjoint.contDiff_A j) 0,
      fun i h1 h2 => absurd (h1.trans h2) (by omega)⟩)
    ⟨contDiff_infty.1 (S.cutSys R).adjoint.contDiff_B 0,
      fun i h1 h2 => absurd (h1.trans h2) (by omega)⟩
    (fun l x => by
      change ‖-(S.cutSys R).A l x‖ ≤ M
      rw [norm_neg]
      exact (norm_cutSys_A_le S hS (by linarith) l x).trans (by linarith [hs l]))
    (fun x => by
      change ‖ContinuousLinearMap.adjoint ((S.cutSys R).B x) - (S.cutSys R).divA x‖ ≤ M
      refine (norm_sub_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      have h1 := norm_cutSys_B_le S hS R x
      have h2 := Regular.norm_divA_le _ hreg x
      nlinarith) (ContinuousWeight.one (⊤ : Opens (Sp n)))
  exact isBdd_opTest _ hK0 hK

/-- **Consistency**: `J_ε (χ_R L χ_R)' J_ε φ → L' φ` in `L²` along `ε = εₙ`, `R = N + 1`. -/
theorem tendsto_tL_adjoint (S : SymmetricSystem n m) {C : ℝ} (hS : S.Regular C)
    (φ : 𝓓((⊤ : Opens (Sp n)), St m)) :
    Tendsto (fun N : ℕ => tL (mollT (epsN_pos N)
      ((S.cutSys (N + 1)).adjoint.opTest (mollT (epsN_pos N) φ)))) atTop
      (𝓝 (tL (S.adjoint.opTest φ))) := by
  obtain ⟨r₀, hr₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Sp n)
  set r := max r₀ 0
  have hr : tsupport (φ : Sp n → St m) ⊆ Metric.closedBall 0 r :=
    hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hr0 : 0 ≤ r := le_max_right _ _
  set R₀ := r + 2
  have hR₀ : 1 ≤ R₀ := by linarith
  set T₀ := (S.cutSys R₀).adjoint
  have hb₀ := isBdd_opTest_cutSys_adjoint S hS hR₀
  have hsub : ∀ ρ, r + 1 ≤ ρ → Metric.closedBall (0 : Sp n) (r + 1) ⊆ Metric.ball 0 (ρ + 1) :=
    fun ρ hρ x hx => by
      rw [mem_closedBall_zero_iff] at hx; rw [mem_ball_zero_iff]; linarith
  have hball : Metric.closedBall (0 : Sp n) (r + 1) ⊆ Metric.ball 0 R₀ := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx; rw [mem_ball_zero_iff]; simp only [R₀]; linarith
  -- eventually the cutoff system can be replaced by `T₀`
  have hev : ∀ᶠ N : ℕ in atTop, tL (mollT (epsN_pos N)
      ((S.cutSys (N + 1)).adjoint.opTest (mollT (epsN_pos N) φ))) =
      toL2one 0 (moll 0 (epsN N) (testOp (0 + 1) 0 T₀.opTest
        (moll 1 (epsN N) (ofTestFunction φ)))) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (r + 1)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hNr : r + 1 ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast hN)
    have hsupp : tsupport (mollT (epsN_pos N) φ : Sp n → St m) ⊆
        Metric.closedBall 0 (r + 1) :=
      (tsupport_mollT_subset (epsN_pos N) φ hr).trans
        (Metric.closedBall_subset_closedBall (by linarith [epsN_le_one N]))
    have e1 : (S.cutSys ((N : ℝ) + 1)).adjoint.opTest (mollT (epsN_pos N) φ) =
        T₀.opTest (mollT (epsN_pos N) φ) := by
      refine TestFunction.ext fun x => congrFun ?_ x
      change (S.cutSys ((N : ℝ) + 1)).adjoint.op _ = T₀.op _
      rw [adjoint_op_cutSys_eq S (by positivity) (hsupp.trans (hsub _ hNr))]
      exact (adjoint_op_cutSys_eq S (R := R₀) (by positivity) (hsupp.trans hball)).symm
    rw [moll_ofTest_eq 1 (epsN_pos N), testOp_ofTest _ hb₀, moll_ofTest_eq 0 (epsN_pos N),
      toL2one_ofTest_eq, e1]
  have e2 : S.adjoint.opTest φ = T₀.opTest φ := by
    refine TestFunction.ext fun x => congrFun ?_ x
    change S.adjoint.op _ = T₀.op _
    exact (adjoint_op_cutSys_eq S (R := R₀) (by positivity) (hr.trans
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hball))).symm
  rw [tendsto_congr' hev, e2, ← toL2one_ofTest_eq 0, ← testOp_ofTest _ hb₀]
  refine (toL2one 0).continuous.continuousAt.tendsto.comp (tendsto_moll_of_tendsto 0 tendsto_epsN
    ((testOp (0 + 1) 0 T₀.opTest).continuous.continuousAt.tendsto.comp
      ((tendsto_moll 1 (ofTestFunction φ)).comp tendsto_epsN)))

end Conv

/-! ### The `Hᵏ` closure: closability and dissipativity -/

section Closure

variable (S : SymmetricSystem n m)

/-- There exists `U : 𝓓((⊤ : Opens (Sp n)), St m)` such that `(x : WeightedWkpSpace (volume :
Measure (Sp n)) w 2 k (St m))` equals `ofTestFunction U` and `S.preOpHk k w x` equals
`ofTestFunction (S.opTest U)`. -/
theorem exists_ofTest_of_domain {k : ℕ} {w : ContinuousWeight (⊤ : Opens (Sp n))}
    (x : (S.preOpHk k w).domain) :
    ∃ U : 𝓓((⊤ : Opens (Sp n)), St m),
      (x : WeightedWkpSpace (volume : Measure (Sp n)) w 2 k (St m)) = ofTestFunction U ∧
        S.preOpHk k w x = ofTestFunction (S.opTest U) := by
  obtain ⟨U, hU⟩ := x.2
  have hx : x = ⟨ofTestFunction U, ⟨U, rfl⟩⟩ := Subtype.ext hU.symm
  exact ⟨U, hU.symm, by rw [hx, preOpHk_apply]⟩

/-- The pairs `(u, f)` in `Hᵏ × Hᵏ` with `L u = f` weakly. -/
def weakGraphHk (k : ℕ) : Set (Hk n m k × Hk n m k) :=
  {p | ∀ φ : 𝓓((⊤ : Opens (Sp n)), St m),
    ⟪toL2one k p.2, tL φ⟫_ℂ = ⟪toL2one k p.1, tL (S.adjoint.opTest φ)⟫_ℂ}

/-- `((S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).graph.topologicalClosure : Set (Hk n
m k × Hk n m k))` is contained in `S.weakGraphHk k`. -/
theorem closure_graph_preOpHk_subset (k : ℕ) :
    ((S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).graph.topologicalClosure :
      Set (Hk n m k × Hk n m k)) ⊆ S.weakGraphHk k := by
  rw [Submodule.topologicalClosure_coe]
  refine closure_minimal (fun p hp φ => ?_) ?_
  · obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp hp
    obtain ⟨U, hU1, hU2⟩ := S.exists_ofTest_of_domain x
    rw [← h1, ← h2, hU1, hU2, toL2one_ofTest_eq, toL2one_ofTest_eq]
    exact S.inner_testToLp_op (isTest_testFunction U) (isTest_testFunction φ)
  · simp only [weakGraphHk, Set.setOf_forall]
    exact isClosed_iInter fun φ => isClosed_eq
      (((toL2one k).continuous.comp continuous_snd).inner continuous_const)
      (((toL2one k).continuous.comp continuous_fst).inner continuous_const)

/-- The unweighted Sobolev preoperator of the symmetric system is closable. -/
theorem isClosable_preOpHk (k : ℕ) :
    (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).IsClosable := by
  refine ⟨(S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).graph.topologicalClosure
    |>.toLinearPMap, (Submodule.toLinearPMap_graph_eq _ fun x hx hx0 => ?_).symm⟩
  have h := S.closure_graph_preOpHk_subset k hx
  apply toL2one_injective k
  rw [map_zero]
  refine eq_zero_of_inner_testToLp fun ψ hψ => ?_
  have h1 := h hψ.toTestFunction
  rw [hx0, map_zero, inner_zero_left] at h1
  change ⟪tL hψ.toTestFunction, toL2one k x.2⟫_ℂ = 0
  rw [← inner_conj_symm, h1, map_zero]

/-- The real part of the symmetric preoperator's diagonal pairing is bounded above by the growth
rate times the squared Sobolev norm. -/
private theorem re_inner_preOpHk_le {k : ℕ} {ω : ℝ}
    (hω : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      RCLike.re (hkInner k (ContinuousWeight.one (⊤ : Opens (Sp n))) (S.op (U : Sp n → St m))
        (U : Sp n → St m)) ≤
        ω * hkNormSq k (ContinuousWeight.one (⊤ : Opens (Sp n))) (U : Sp n → St m))
    (y : (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).domain) :
    RCLike.re ⟪(S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))) y,
      (y : Hk n m k)⟫_ℂ ≤ ω * ‖(y : Hk n m k)‖ ^ 2 := by
  obtain ⟨U, hU1, hU2⟩ := S.exists_ofTest_of_domain y
  rw [hU1, hU2, inner_ofTestFunction_eq_hkInner, norm_sq_ofTestFunction_eq_hkNormSq]
  exact hω U

/-- `{p : Hk n m k × Hk n m k | RCLike.re ⟪p.2, p.1⟫_ℂ ≤ ω * ‖p.1‖ ^ 2}` is closed. -/
private theorem isClosed_setOf_re_inner_le {k : ℕ} (ω : ℝ) :
    IsClosed {p : Hk n m k × Hk n m k | RCLike.re ⟪p.2, p.1⟫_ℂ ≤ ω * ‖p.1‖ ^ 2} :=
  isClosed_le (RCLike.continuous_re.comp ((continuous_snd : Continuous (fun p : Hk n m k × Hk n m k => p.2)).inner
      (𝕜 := ℂ) continuous_fst))
    (continuous_const.mul (continuous_fst.norm.pow 2))

/-- The `Hᵏ` closure of `L` is dissipative. -/
theorem re_inner_closure_preOpHk_le {k : ℕ} {ω : ℝ}
    (hω : ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      RCLike.re (hkInner k (ContinuousWeight.one (⊤ : Opens (Sp n))) (S.op (U : Sp n → St m))
        (U : Sp n → St m)) ≤
        ω * hkNormSq k (ContinuousWeight.one (⊤ : Opens (Sp n))) (U : Sp n → St m))
    (x : (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure.domain) :
    RCLike.re ⟪(S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure x,
      (x : Hk n m k)⟫_ℂ ≤ ω * ‖(x : Hk n m k)‖ ^ 2 := by
  have hsub : ((S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).graph.topologicalClosure :
      Set (Hk n m k × Hk n m k)) ⊆ {p | RCLike.re ⟪p.2, p.1⟫_ℂ ≤ ω * ‖p.1‖ ^ 2} := by
    rw [Submodule.topologicalClosure_coe]
    refine closure_minimal (fun p hp => ?_) (isClosed_setOf_re_inner_le ω)
    obtain ⟨y, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp hp
    have h3 := S.re_inner_preOpHk_le hω y
    rw [h1, h2] at h3
    exact h3
  have hmem : ((x : Hk n m k),
      (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure x) ∈
      (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).graph.topologicalClosure := by
    rw [(S.isClosable_preOpHk k).graph_closure_eq_closure_graph]
    exact (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure.mem_graph x
  have h5 := hsub hmem
  simp only [Set.mem_setOf_eq] at h5
  exact h5

end Closure

/-- `(λ − ω) ‖x‖ ≤ ‖λ x − A x‖` for an `ω`-dissipative operator. -/
theorem le_norm_smul_sub_of_re_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →ₗ.[ℂ] E) {om : ℝ}
    (hA : ∀ x : A.domain, RCLike.re ⟪A x, (x : E)⟫_ℂ ≤ om * ‖(x : E)‖ ^ 2) (lam : ℝ)
    (x : A.domain) : (lam - om) * ‖(x : E)‖ ≤ ‖(lam : ℂ) • (x : E) - A x‖ := by
  have h1 : RCLike.re ⟪(lam : ℂ) • (x : E) - A x, (x : E)⟫_ℂ =
      lam * ‖(x : E)‖ ^ 2 - RCLike.re ⟪A x, (x : E)⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, map_sub]
    simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
    norm_cast
  have h2 := re_inner_le_norm (𝕜 := ℂ) ((lam : ℂ) • (x : E) - A x) (x : E)
  have h3 := hA x
  rcases (norm_nonneg (x : E)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ hpos
    nlinarith

/-! ### The range condition and generation -/

/-- If `0 ≤ C`, then `‖S.A j x‖ * ‖fderiv ℝ (ContinuousWeight.one (⊤ : Opens (Sp n))) x‖` is
bounded above by `C * (ContinuousWeight.one (⊤ : Opens (Sp n))) x`. -/
theorem hW_one (S : SymmetricSystem n m) {C : ℝ} (hC : 0 ≤ C) (j : Fin n) (x : Sp n) :
    ‖S.A j x‖ * ‖fderiv ℝ (ContinuousWeight.one (⊤ : Opens (Sp n))) x‖ ≤
      C * (ContinuousWeight.one (⊤ : Opens (Sp n))) x := by
  have h : (⇑(ContinuousWeight.one (⊤ : Opens (Sp n))) : Sp n → ℝ) = fun _ => 1 := rfl
  simp [h, hC]

/-- `(ContinuousWeight.one (⊤ : Opens (Sp n)) : Sp n → ℝ)` is of differentiability order `((⊤ :
ℕ∞) : WithTop ℕ∞)`. -/
theorem contDiff_one_weight :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ContinuousWeight.one (⊤ : Opens (Sp n)) : Sp n → ℝ) :=
  contDiff_const

/-- **Range condition**: for `λ = ω + 1`, every test function lies in the range of `λ − L̄`. -/
theorem exists_smul_sub_closure_eq (S : SymmetricSystem n m) {C : ℝ} (hS : S.Regular C)
    {k : ℕ} (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C) {C₁ ω : ℝ}
    (hω : 0 ≤ ω) (hC₁ : ∀ R, 1 ≤ R → (S.cutSys R).Regular C₁ ∧
      (∀ j, CoeffBound ((S.cutSys R).A j) k C₁) ∧ CoeffBound (S.cutSys R).B k C₁)
    (hω₁ : hkCst n k C₁ ≤ ω) (F : 𝓓((⊤ : Opens (Sp n)), St m)) :
    ∃ x : (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure.domain,
      ((ω + 1 : ℝ) : ℂ) • (x : Hk n m k) -
        (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure x =
          ofTestFunction F := by
  set lam : ℝ := ω + 1
  set w := ContinuousWeight.one (⊤ : Opens (Sp n))
  -- the energy estimate for the cutoff systems, uniformly
  have hER : ∀ N : ℕ, ∀ U : 𝓓((⊤ : Opens (Sp n)), St m),
      RCLike.re (hkInner k w ((S.cutSys ((N : ℝ) + 1)).op (U : Sp n → St m))
        (U : Sp n → St m)) ≤ ω * hkNormSq k w (U : Sp n → St m) := fun N U => by
    obtain ⟨hreg, hA', hB'⟩ := hC₁ ((N : ℝ) + 1) (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    exact (re_hkInner_op_le_cst _ hreg hA' hB' w contDiff_one_weight
      (hW_one _ hreg.nonneg) U).trans
      (mul_le_mul_of_nonneg_right hω₁ (hkNormSq_nonneg' _ _ _))
  have hbd : ∀ N : ℕ, IsBdd (n := n) (m := m) (k + 1) k (S.cutSys ((N : ℝ) + 1)).opTest :=
    fun N => isBdd_opTest_cutSys S hS hA hB (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  set B : ℕ → Hk n m k →L[ℂ] Hk n m k := fun N =>
    (S.cutSys ((N : ℝ) + 1)).regOp k (epsN_pos N)
  have hBd : ∀ N u, RCLike.re ⟪B N u, u⟫_ℂ ≤ ω * ‖u‖ ^ 2 := fun N u =>
    re_inner_regOp_le _ _ (hbd N) _ hω (hER N) u
  choose U hU hUb using fun N =>
    exists_smul_sub_eq_of_re_inner_le (B N) (hBd N) (lt_add_one ω)
      (ofTestFunction F : Hk n m k)
  have hUb' : ∀ N, ‖U N‖ ≤ ‖(ofTestFunction F : Hk n m k)‖ := fun N => by
    have := hUb N; simp only [add_sub_cancel_left, one_mul] at this; exact this
  obtain ⟨V, hV⟩ := exists_weak_clusterPt U hUb'
  -- the weak equation
  have hweak : ∀ (φ : Sp n → St m) (hφ : IsTest φ),
      ⟪toL2one k V, testToLp (IsTest.op S.adjoint hφ)⟫_ℂ =
        ⟪toL2one k ((lam : ℂ) • V - ofTestFunction F), testToLp hφ⟫_ℂ := fun φ hφ =>
    inner_eq_of_weak_clusterPt (toL2one k) B hU hUb' hV (tendsto_tL_adjoint S hS hφ.toTestFunction)
      (fun N => inner_toL2one_regOp _ _ (hbd N) _ (U N) hφ.toTestFunction)
  obtain ⟨hVd, hVL⟩ := S.mem_closure_preOpHk hS hA hB hweak
  exact ⟨⟨V, hVd⟩, by rw [hVL]; abel⟩

variable (S : SymmetricSystem n m)

/-- **Generation in `Hᵏ`.** -/
theorem exists_c0Semigroup_hk {C : ℝ} (hS : S.Regular C) {k : ℕ}
    (hA : ∀ j, CoeffBound (S.A j) k C) (hB : CoeffBound S.B k C) :
    ∃ (T : C0Semigroup ℂ (Hk n m k)) (ω : ℝ),
      T.generator = (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure ∧
        T.IsBound 1 ω := by
  obtain ⟨C₁, hC₁⟩ := exists_cutSys_bound S hS hA hB
  set ω := max (max (hkCst n k C) (hkCst n k C₁)) 0
  have hω : 0 ≤ ω := le_max_right _ _
  have hωS : hkCst n k C ≤ ω := (le_max_left _ _).trans (le_max_left _ _)
  have hω₁ : hkCst n k C₁ ≤ ω := (le_max_right _ _).trans (le_max_left _ _)
  set P := (S.preOpHk k (ContinuousWeight.one (⊤ : Opens (Sp n)))).closure
  have hdiss : ∀ x : P.domain, RCLike.re ⟪P x, (x : Hk n m k)⟫_ℂ ≤ ω * ‖(x : Hk n m k)‖ ^ 2 :=
    S.re_inner_closure_preOpHk_le fun U =>
      (re_hkInner_op_le_cst S hS hA hB _ contDiff_one_weight (hW_one S hS.nonneg) U).trans
        (mul_le_mul_of_nonneg_right hωS (hkNormSq_nonneg' _ _ _))
  have hcl := isClosed_range_sub_of_le P (S.isClosable_preOpHk k).closure_isClosed
    ((ω + 1 : ℝ) : ℂ) one_pos fun x => by
      have := le_norm_smul_sub_of_re_inner_le P hdiss (ω + 1) x
      rwa [add_sub_cancel_left] at this
  have hrange : ∀ y : Hk n m k, ∃ x : P.domain,
      ((ω + 1 : ℝ) : ℂ) • (x : Hk n m k) - P x = y := by
    have hsub : Set.range (ofTestFunction : 𝓓((⊤ : Opens (Sp n)), St m) → Hk n m k) ⊆
        Set.range fun x : P.domain => ((ω + 1 : ℝ) : ℂ) • (x : Hk n m k) - P x := by
      rintro _ ⟨F, rfl⟩
      exact S.exists_smul_sub_closure_eq hS hA hB hω hC₁ hω₁ F
    intro y
    have hy : y ∈ closure (Set.range (ofTestFunction :
        𝓓((⊤ : Opens (Sp n)), St m) → Hk n m k)) := by
      rw [(denseRange_ofTestFunction_hk k).closure_range]; trivial
    exact (hcl.closure_subset_iff.2 hsub) hy
  refine ⟨_, _, (C0Semigroup.exists_generator_eq_of_re_inner_le P ω hdiss (lam₀ := ω + 1)
    (by linarith) fun y => ?_).choose_spec⟩
  obtain ⟨x, hx⟩ := hrange y
  exact ⟨x, by rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; exact hx⟩

end SymmetricSystem

end HyperbolicEquations

end
