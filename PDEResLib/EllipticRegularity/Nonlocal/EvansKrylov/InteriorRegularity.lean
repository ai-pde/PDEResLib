import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.Approximation

/-!
# The nonlocal Evans–Krylov theorem

Viscosity solutions of the concave equation `inf_i (∫ δ(u, x, y) k_i(y) dy + f_i(x)) = 0` in `B_1`
are of class `C^{σ+α}` inside, if `u` is bounded and Hölder continuous with a small exponent `α` on
`ℝᵈ`. The kernels are comparable to `(2 − σ) |y|^{−d−σ}`; no regularity of the kernels is assumed.
The functions `f_i` are equi-Lipschitz and semiconcave with the same constant.

The regular approximations satisfy the a priori estimate, and its bounds pass to the limit. Then the
a priori estimate applies to `u` itself, with constants which are uniform for `σ ∈ [σ₀, 2)`,
`σ₀ > 0`.

## Main results

* `exists_evansKrylov`: the general theorem.
* `exists_evansKrylov_const`: the case where every `f_i` is constant.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), Theorem 1.1.
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), Theorem 1.1 (rough kernels).
-/

open MeasureTheory Metric Set Filter Topology
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ lam Lam F A B α : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {u v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Bounds of third differences pass to uniform limits.** -/
theorem abs_fwdDiff_three_le_of_approx {h x : E} {K : ℝ}
    (happ : ∀ τ : ℝ, 0 < τ → ∃ v : E → ℝ, (∀ z, |v z - u z| ≤ τ) ∧ |Δ_[h]^[3] v x| ≤ K) :
    |Δ_[h]^[3] u x| ≤ K := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨v, hv, hK⟩ := happ (η / 8) (by positivity)
  have h0 := hv x
  have h1 := hv (x + h)
  have h2 := hv (x + h + h)
  have h3 := hv (x + h + h + h)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff] at hK ⊢
  rw [abs_le] at h0 h1 h2 h3 hK ⊢
  constructor <;> linarith

/-- **Bounds of the size of the increments pass to uniform limits.** -/
theorem incrementSize_le_of_approx (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) {x x' : E} {K : ℝ}
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y)
    (happ : ∀ τ : ℝ, 0 < τ → ∃ v : E → ℝ, (∀ z, |v z - u z| ≤ τ) ∧
      (Integrable fun y ↦ secondDiff v x y * nlKernel d σ y) ∧
      (Integrable fun y ↦ secondDiff v x' y * nlKernel d σ y) ∧ incrementSize σ v x x' ≤ K) :
    incrementSize σ u x x' ≤ K := by
  have h2σ : 0 < 2 - σ := by linarith
  have hui := integrable_abs_secondDiff_sub hx hx'
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  -- the small jumps
  have hlim := (tendsto_setIntegral_ball_zero hd hui).const_mul (2 - σ)
  rw [mul_zero] at hlim
  obtain ⟨ρ, h1, hρ⟩ := ((hlim.eventually (ge_mem_nhds (half_pos hη))).and
    self_mem_nhdsWithin).exists
  -- the large jumps
  have hKi := integrableOn_nlKernel_of_subset_compl_ball (d := d) hd hσ0 hρ subset_rfl
  set m : ℝ := ∫ y in (ball (0 : E) ρ)ᶜ, nlKernel d σ y
  obtain ⟨τ, hτ0, hτ⟩ := exists_pos_mul_lt (half_pos hη) ((2 - σ) * (8 * m))
  obtain ⟨v, hv, hvx, hvx', hK⟩ := happ τ hτ0
  have hvi := integrable_abs_secondDiff_sub hvx hvx'
  have h2 : ∫ y in (ball (0 : E) ρ)ᶜ, |secondDiff u x y - secondDiff u x' y| * nlKernel d σ y ≤
      (∫ y, |secondDiff v x y - secondDiff v x' y| * nlKernel d σ y) + 8 * τ * m := by
    calc _ ≤ ∫ y in (ball (0 : E) ρ)ᶜ, (|secondDiff v x y - secondDiff v x' y| * nlKernel d σ y +
          8 * τ * nlKernel d σ y) := by
          refine setIntegral_mono hui.integrableOn (hvi.integrableOn.add (hKi.const_mul _))
            fun y ↦ ?_
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
          have b1 := abs_secondDiff_le_four_mul hv x y
          have b2 := abs_secondDiff_le_four_mul hv x' y
          rw [secondDiff_sub, abs_le] at b1 b2
          rw [abs_le]
          constructor <;> linarith [le_abs_self (secondDiff v x y - secondDiff v x' y),
            neg_abs_le (secondDiff v x y - secondDiff v x' y)]
      _ ≤ _ := by
          rw [integral_add hvi.integrableOn (hKi.const_mul _), integral_const_mul]
          exact add_le_add_left (setIntegral_le_integral hvi (.of_forall fun y ↦
            mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ y))) _
  have h4 := mul_le_mul_of_nonneg_left h2 h2σ.le
  unfold incrementSize at hK ⊢
  rw [← integral_add_compl (measurableSet_ball (x := (0 : E)) (ε := ρ)) hui, mul_add]
  linarith

/-- The Hölder bound of the increments for points of distance at most `s` and the bound `M` of the
second differences give a Hölder bound for all points. -/
private theorem incrementSize_le_of_near (hσ : σ ≤ 2) (hα : 0 ≤ α) {D : Set E} {s K M : ℝ}
    (hs : 0 < s) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hi : ∀ x ∈ D, Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hsz : ∀ x ∈ D, secondDiffSize σ u x ≤ M) (h : ∀ x ∈ D, ∀ x' ∈ D, ‖x - x'‖ ≤ s →
      incrementSize σ u x x' ≤ K * ‖x - x'‖ ^ α) (x : E) (hx : x ∈ D) (x' : E) (hx' : x' ∈ D) :
    incrementSize σ u x x' ≤ (K + 2 * M * (s ^ α)⁻¹) * ‖x - x'‖ ^ α := by
  rcases le_total ‖x - x'‖ s with hxx | hxx
  · refine (h x hx x' hx' hxx).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have h1 : 1 ≤ (s ^ α)⁻¹ * ‖x - x'‖ ^ α := by
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * M)
    have h3 : 0 ≤ K * ‖x - x'‖ ^ α := by positivity
    linarith [incrementSize_le_add hσ (hi x hx) (hi x' hx'), hsz x hx, hsz x' hx']

/-- **Qualitative regularity**: viscosity solutions of the concave equation are pointwise solutions,
and the increments of their second differences are Hölder continuous inside. -/
theorem exists_isPointwiseConcaveSol [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 → ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F : ℝ), 0 ≤ F → (∀ i, IsJumpKernel σ lam Lam (k i)) →
        BddBelow (range fun i ↦ f i 0) →
        IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) (ball 0 1) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        IsPointwiseConcaveSol σ k f (ball 0 1) u ∧ ∀ ρ : ℝ, ρ < 1 → ∃ T : ℝ,
          ∀ x ∈ ball (0 : E) ρ, ∀ x' ∈ ball (0 : E) ρ,
            incrementSize σ u x x' ≤ T * ‖x - x'‖ ^ α := by
  obtain ⟨γ₁, hγ₁, happ⟩ := exists_approximation (ι := ι) (d := d) hd hσ₀ hl hlL
  obtain ⟨γ₂, hγ₂, hap⟩ := exists_evansKrylov_apriori_ball (ι := ι) (d := d) hd hl hlL hσ₀
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun α hα hα1 hαγ hασ₀ σ hσσ₀ hσ k f u A F hF hk hb0 hsol huA
    huh hf1 hf2 ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hu : Continuous u := continuous_of_abs_sub_le_rpow hα huh
  have hb := fun x (hx : x ∈ ball (0 : E) 1) ↦ bddBelow_and_abs_iInf_le_of_lipschitz hF hf1 hb0 hx
  -- uniform bounds for the approximations at the points of a smaller ball
  have key (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : ∃ s : ℝ, 0 < s ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ a ∈ ball (0 : E) ρ, ∀ τ : ℝ, 0 < τ → ∃ v : E → ℝ, (∀ z, |v z - u z| ≤ τ) ∧
        (∀ h : E, |Δ_[h]^[3] v a| ≤ K * ‖h‖ ^ (σ + α)) ∧ ∀ x, ‖x - a‖ ≤ s →
          (Integrable fun y ↦ secondDiff v x y * nlKernel d σ y) ∧
          (Integrable fun y ↦ secondDiff v a y * nlKernel d σ y) ∧
          incrementSize σ v x a ≤ K * ‖x - a‖ ^ α := by
    obtain ⟨M, happ⟩ := happ α hα hα1 (hαγ.trans_le (min_le_left _ _)) hασ₀ σ hσσ₀ hσ k f u A
      (|⨅ i, f i 0| + F) F ((1 + ρ) / 2) (by linarith) (by linarith) hF (by positivity) hk hsol huA
      huh hf1 hf2 (fun x hx ↦ (hb x hx).1) fun x hx ↦ (hb x hx).2
    obtain ⟨r, hr⟩ : ∃ r, r = (1 - ρ) / 4 := ⟨_, rfl⟩
    have hr0 : 0 < r := by linarith
    obtain ⟨C, hC, hap⟩ := hap α hα hα1 (hαγ.trans_le (min_le_right _ _)) hασ₀ r hr0 (by linarith)
    refine ⟨3 / 32 * r, by positivity, C * (|M| + F), by positivity, fun a ha τ hτ ↦ ?_⟩
    obtain ⟨k', v, hk', hpt, hvA, hvh, hinc, hvu⟩ := happ τ hτ
    obtain ⟨T, hT⟩ := hinc (ρ + 3 / 4 * r) (by linarith)
    rw [mem_ball_zero_iff] at ha
    have hsR : ball a r ⊆ ball 0 ((1 + ρ) / 2) :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have hs1 := hsR.trans (ball_subset_ball (by linarith : (1 + ρ) / 2 ≤ 1))
    have hs : ball a (3 / 4 * r) ⊆ ball 0 (ρ + 3 / 4 * r) :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith)
    obtain ⟨h1, -, h3⟩ := hap σ hσσ₀ hσ k' f v M F a hF hk' (hpt.mono hsR) hvA hvh
      (fun i x hx x' hx' ↦ hf1 i x (hs1 hx) x' (hs1 hx'))
      (fun i x hx y hy hy' ↦ hf2 i x (hs1 hx) y (hs1 hy) (hs1 hy'))
      ⟨T, fun x hx x' hx' ↦ hT x (hs hx) x' (hs hx')⟩
    rw [abs_of_nonneg ((abs_nonneg _).trans (hvA 0))]
    exact ⟨v, hvu, h3, fun x hx ↦ ⟨hpt.integrable x (hsR (mem_ball_iff_norm.2 (by linarith))),
      hpt.integrable a (hsR (mem_ball_self hr0)), h1 x hx⟩⟩
  have h3 (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ ball (0 : E) ρ, ∀ h : E,
      |Δ_[h]^[3] u a| ≤ K * ‖h‖ ^ (σ + α) := by
    obtain ⟨s, -, K, hK, hKv⟩ := key ρ hρ0 hρ1
    refine ⟨K, hK, fun a ha h ↦ abs_fwdDiff_three_le_of_approx fun τ hτ ↦ ?_⟩
    obtain ⟨v, h1, h2, -⟩ := hKv a ha τ hτ
    exact ⟨v, h1, h2 h⟩
  have hsub {x : E} {ρ : ℝ} (hx : ‖x‖ ≤ ρ) : ball x ((1 - ρ) / 2) ⊆ ball 0 ((1 + ρ) / 2) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hreg : HasLocalSecondDiffBound σ (ball (0 : E) 1) u := by
    refine .of_fwdDiff_three hσ0 hσ hα hα1 huA fun x₀ hx₀ ↦ ?_
    rw [mem_ball_zero_iff] at hx₀
    obtain ⟨K, -, hK⟩ := h3 ((1 + ‖x₀‖) / 2) (by positivity) (by linarith)
    exact ⟨(1 - ‖x₀‖) / 2, by linarith, K, fun y _ z hz ↦ hK z (hsub le_rfl hz) y⟩
  have hpt := isPointwiseConcaveSol_of_viscosity hd hσ0 hσ hl.le hk isOpen_ball
    (fun x hx ↦ (hb x hx).1) hf1 hu huA hreg hsol
  refine ⟨hpt, fun ρ hρ1 ↦ ?_⟩
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · exact ⟨0, fun x hx ↦ by simp [ball_eq_empty.2 hρ0] at hx⟩
  obtain ⟨s, hs, K, hK, hKv⟩ := key ρ hρ0.le hρ1
  obtain ⟨K', hK', h3⟩ := h3 ((1 + ρ) / 2) (by linarith) (by linarith)
  obtain ⟨C, hC, hsize⟩ := exists_secondDiffSize_le (d := d) hd hσ0 hα hα1 one_pos
    (by linarith : 0 < (1 - ρ) / 2)
  have hi := (hpt.mono (ball_subset_ball hρ1.le)).integrable
  exact ⟨_, incrementSize_le_of_near hσ.le hα.le hs hK (by positivity : 0 ≤ 1 * K' + C * A) hi
    (fun x hx ↦ (hsize σ le_rfl hσ u x A K' hA hK' hu.aestronglyMeasurable huA
      fun y _ z hz ↦ h3 z (hsub (mem_ball_zero_iff.1 hx).le hz) y).2)
    fun x hx x' hx' hxx ↦ incrementSize_le_of_approx hd hσ0 hσ (hi x hx) (hi x' hx') fun τ hτ ↦ by
      obtain ⟨v, h1, -, h2⟩ := hKv x' hx' τ hτ
      exact ⟨v, h1, h2 x hxx⟩⟩

/-- **The nonlocal Evans–Krylov theorem.** Let `u` be a viscosity solution of
`inf_i (∫ δ(u, x, y) k_i(y) dy + f_i(x)) = 0` in `B_1`, with kernels comparable to
`(2 − σ) |y|^{−d−σ}` and without any regularity, and `f_i` Lipschitz continuous and semiconcave with
the constant `F`. If `|u| ≤ A` and `|u(x) − u(y)| ≤ A |x − y|^α` on `ℝᵈ`, for an exponent `α` below
`γ`, then `u` solves the equation at every point of `B_1`, and in `B_{1/2}`
`(2 − σ) ∫ |δ(u, x, y)| |y|^{−d−σ} dy ≤ C (A + F)` and `|Δ_h³ u| ≤ C (A + F) |h|^{σ+α}`, which is
the regularity `C^{σ+α}`. The exponent `γ` and the constant `C` are uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_evansKrylov [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < γ → ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F : ℝ), 0 ≤ F → (∀ i, IsJumpKernel σ lam Lam (k i)) →
        BddBelow (range fun i ↦ f i 0) →
        IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) (ball 0 1) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        IsPointwiseConcaveSol σ k f (ball 0 1) u ∧
          ∀ x ∈ ball (0 : E) (1 / 2), secondDiffSize σ u x ≤ C * (A + F) ∧
            ∀ h : E, |Δ_[h]^[3] u x| ≤ C * (A + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨γ₁, hγ₁, hq⟩ := exists_isPointwiseConcaveSol (ι := ι) (d := d) hd hσ₀ hl hlL
  obtain ⟨γ₂, hγ₂, hap⟩ := exists_evansKrylov_apriori (ι := ι) (d := d) hd hl hlL hσ₀
  refine ⟨min (min γ₁ γ₂) (min 1 (σ₀ / 2)), by positivity, fun α hα hαγ ↦ ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (lt_min_iff.1 hαγ).imp lt_min_iff.1 lt_min_iff.1
  obtain ⟨C, hC, hap⟩ := hap α hα h3 h2 h4.le
  refine ⟨C, hC, fun σ hσσ₀ hσ k f u A F hF hk hb hsol huA huh hf1 hf2 ↦ ?_⟩
  obtain ⟨hpt, hT⟩ := hq α hα h3 h1 h4.le σ hσσ₀ hσ k f u A F hF hk hb hsol huA huh hf1 hf2
  exact ⟨hpt, hap σ hσσ₀ hσ k f u A F hF hk hpt huA huh hf1 hf2 (hT (3 / 4) (by norm_num))⟩

/-- **The nonlocal Evans–Krylov theorem for rough kernels and constant terms**: the equation
`inf_i (∫ δ(u, x, y) k_i(y) dy + c_i) = 0`. -/
theorem exists_evansKrylov_const [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < γ → ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k : ι → E → ℝ) (c : ι → ℝ) (u : E → ℝ) (A : ℝ), (∀ i, IsJumpKernel σ lam Lam (k i)) →
        BddBelow (range c) →
        IsNonlocalViscSol σ (concaveNonlocal k fun i _ ↦ c i) (fun _ ↦ 0) (ball 0 1) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        IsPointwiseConcaveSol σ k (fun i _ ↦ c i) (ball 0 1) u ∧
          ∀ x ∈ ball (0 : E) (1 / 2), secondDiffSize σ u x ≤ C * A ∧
            ∀ h : E, |Δ_[h]^[3] u x| ≤ C * A * ‖h‖ ^ (σ + α) := by
  obtain ⟨γ, hγ, h⟩ := exists_evansKrylov (ι := ι) (d := d) hd hσ₀ hl hlL
  refine ⟨γ, hγ, fun α hα hαγ ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h α hα hαγ
  refine ⟨C, hC, fun σ hσσ₀ hσ k c u A hk hb hsol huA huh ↦ ?_⟩
  simpa using h σ hσσ₀ hσ k (fun i _ ↦ c i) u A 0 le_rfl hk hb hsol huA huh (by simp)
    (fun i x _ y _ _ ↦ by simp only [secondDiff]; linarith)

/-- **Scaling of the concave equation** in the viscosity sense. -/
theorem IsNonlocalViscSol.comp_affine_concaveNonlocal {Ω Ω' : Set E} (hσ : 0 ≤ σ)
    (hu : IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) Ω u) (a : E) {r : ℝ} (hr : 0 < r)
    (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsNonlocalViscSol σ (concaveNonlocal (fun i y ↦ r ^ ((d : ℝ) + σ) * k i (r • y))
      fun i z ↦ r ^ σ * f i (a + r • z)) (fun _ ↦ 0) Ω' fun z ↦ u (a + r • z) := by
  simpa only [mul_zero] using hu.comp_affine hσ a hr (fun v z ↦ by
    simp only [concaveNonlocal, integral_secondDiff_comp_affine_mul v _ σ a z hr, ← mul_add]
    exact (Real.mul_iInf_of_nonneg (Real.rpow_nonneg hr.le σ) _).symm) hΩ

/-- **The nonlocal Evans–Krylov theorem in a ball** `B(a, r)`, `r ≤ 1`, with the estimates at the
centre. -/
theorem exists_evansKrylov_ball [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < γ → ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F : ℝ) (a : E), 0 ≤ F →
        (∀ i, IsJumpKernel σ lam Lam (k i)) → BddBelow (range fun i ↦ f i a) →
        IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) (ball a r) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball a r, ∀ x' ∈ ball a r, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball a r, ∀ y, x + y ∈ ball a r → x - y ∈ ball a r →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        IsPointwiseConcaveSol σ k f (ball a r) u ∧
          ∀ h : E, |Δ_[h]^[3] u a| ≤ C * (A + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨γ, hγ, hE⟩ := exists_evansKrylov (ι := ι) (d := d) hd hσ₀ hl hlL
  refine ⟨min γ 1, lt_min hγ one_pos, fun α hα hαγ r hr hr1 ↦ ?_⟩
  have hα1 := hαγ.trans_le (min_le_right _ _)
  obtain ⟨C, hC, hE⟩ := hE α hα (hαγ.trans_le (min_le_left _ _))
  refine ⟨C * (r ^ 3)⁻¹, by positivity,
    fun σ hσσ₀ hσ k f u A F a hF hk ⟨b, hb⟩ hsol huA huh hf1 hf2 ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hmem (z : E) (hz : z ∈ ball (0 : E) 1) : a + r • z ∈ ball a r := by
    simpa using add_smul_mem_ball hr a hz
  obtain ⟨g2, g3, g4⟩ := concave_data_comp_affine hσ0.le hα.le hA hF hr hr1 huh hf1 hf2
  obtain ⟨h1, h2⟩ := hE σ hσσ₀ hσ _ _ _ A F hF (fun i ↦ (hk i).comp_smul hr)
    ⟨r ^ σ * b, forall_mem_range.2 fun i ↦ by
      rw [smul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hb (mem_range_self i)) (by positivity)⟩
    (hsol.comp_affine_concaveNonlocal hσ0.le a hr hmem) (fun x ↦ huA _) g2 g3 g4
  refine ⟨h1.of_comp_affine hr fun x hx ↦ inv_smul_sub_mem_ball hr (by rwa [mul_one]), fun h ↦ ?_⟩
  have h4 := (h2 0 (mem_ball_self (by norm_num))).2 (r⁻¹ • h)
  rw [fwdDiff_iter_comp_affine, smul_zero, add_zero, smul_inv_smul₀ hr.ne', norm_smul,
    Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.inv_rpow hr.le] at h4
  have hr3 : (r ^ (σ + α))⁻¹ ≤ (r ^ 3)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by push_cast; linarith)
  linarith [mul_le_mul_of_nonneg_right hr3 (by positivity : 0 ≤ C * (A + F) * ‖h‖ ^ (σ + α))]

end EllipticRegularity
