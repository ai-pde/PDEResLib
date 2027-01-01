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
  obtain ⟨ρ, h1, hρ⟩ := ((hlim.eventually (ge_mem_nhds (by positivity : 0 < η / 2))).and
    self_mem_nhdsWithin).exists
  -- the large jumps
  have hKi := integrableOn_nlKernel_of_subset_compl_ball (d := d) hd hσ0 hρ subset_rfl
  set m : ℝ := ∫ y in (ball (0 : E) ρ)ᶜ, nlKernel d σ y
  have hm : 0 ≤ m := setIntegral_nonneg measurableSet_ball.compl fun y _ ↦ nlKernel_nonneg σ y
  obtain ⟨v, hv, hvx, hvx', hK⟩ := happ (η / (2 * ((2 - σ) * 8 * m + 1))) (by positivity)
  set τ : ℝ := η / (2 * ((2 - σ) * 8 * m + 1))
  have hτ : (2 - σ) * (8 * τ * m) ≤ η / 2 := by
    have h2 : τ * (2 * ((2 - σ) * 8 * m + 1)) = η := div_mul_cancel₀ _ (by positivity)
    have h3 : 0 < τ := by positivity
    linarith
  have hvi := integrable_abs_secondDiff_sub hvx hvx'
  have h2 : ∫ y in (ball (0 : E) ρ)ᶜ, |secondDiff u x y - secondDiff u x' y| * nlKernel d σ y ≤
      (∫ y, |secondDiff v x y - secondDiff v x' y| * nlKernel d σ y) + 8 * τ * m := by
    have h3 : ∫ y in (ball (0 : E) ρ)ᶜ, |secondDiff u x y - secondDiff u x' y| * nlKernel d σ y ≤
        ∫ y in (ball (0 : E) ρ)ᶜ, (|secondDiff v x y - secondDiff v x' y| * nlKernel d σ y +
          8 * τ * nlKernel d σ y) := by
      refine setIntegral_mono hui.integrableOn (hvi.integrableOn.add (hKi.const_mul _)) fun y ↦ ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
      have g1 : |(secondDiff u x y - secondDiff u x' y) -
          (secondDiff v x y - secondDiff v x' y)| ≤ 8 * τ := by
        have b1 := abs_le.1 (hv (x + y))
        have b2 := abs_le.1 (hv (x - y))
        have b3 := abs_le.1 (hv x)
        have b4 := abs_le.1 (hv (x' + y))
        have b5 := abs_le.1 (hv (x' - y))
        have b6 := abs_le.1 (hv x')
        simp only [secondDiff]
        rw [abs_le]
        constructor <;> linarith
      linarith [abs_sub_abs_le_abs_sub (secondDiff u x y - secondDiff u x' y)
        (secondDiff v x y - secondDiff v x' y)]
    rw [integral_add hvi.integrableOn (hKi.const_mul _), integral_const_mul] at h3
    refine h3.trans (add_le_add_left (setIntegral_le_integral hvi (.of_forall fun y ↦ ?_)) _)
    exact mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ y)
  have h3 := integral_add_compl (measurableSet_ball (x := (0 : E)) (ε := ρ)) hui
  have h4 := mul_le_mul_of_nonneg_left h2 h2σ.le
  unfold incrementSize at hK ⊢
  rw [← h3, mul_add]
  linarith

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
  have h01 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
  have hf0 : ∀ i, ∀ x ∈ ball (0 : E) 1, |f i x - f i 0| ≤ F := fun i x hx ↦ by
    refine (hf1 i x hx 0 h01).trans (mul_le_of_le_one_right hF ?_)
    rw [sub_zero]
    exact (mem_ball_zero_iff.1 hx).le
  have hb : ∀ x ∈ ball (0 : E) 1, BddBelow (range fun i ↦ f i x) := fun x hx ↦ by
    obtain ⟨b, hb⟩ := hb0
    refine ⟨b - F, ?_⟩
    rintro _ ⟨i, rfl⟩
    linarith [(abs_le.1 (hf0 i x hx)).1, hb (mem_range_self i)]
  have hfB : ∀ x ∈ ball (0 : E) 1, |⨅ i, f i x| ≤ |⨅ i, f i 0| + F := fun x hx ↦ by
    have h1 := abs_iInf_sub_iInf_le fun i ↦ hf0 i x hx
    linarith [abs_sub_abs_le_abs_sub (⨅ i, f i x) (⨅ i, f i 0)]
  -- uniform bounds for the approximations at the points of a smaller ball
  have key : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ s : ℝ, 0 < s ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ ball (0 : E) ρ,
      ∀ τ : ℝ, 0 < τ → ∃ v : E → ℝ, (∀ z, |v z - u z| ≤ τ) ∧
        (∀ h : E, |Δ_[h]^[3] v a| ≤ K * ‖h‖ ^ (σ + α)) ∧ ∀ x, ‖x - a‖ ≤ s → x ∈ ball (0 : E) 1 ∧
          (Integrable fun y ↦ secondDiff v x y * nlKernel d σ y) ∧
          (Integrable fun y ↦ secondDiff v a y * nlKernel d σ y) ∧
          incrementSize σ v x a ≤ K * ‖x - a‖ ^ α := by
    intro ρ hρ0 hρ1
    obtain ⟨M, happ⟩ := happ α hα hα1 (hαγ.trans_le (min_le_left _ _)) hασ₀ σ hσσ₀ hσ k f u A
      (|⨅ i, f i 0| + F) F ((1 + ρ) / 2) (by linarith) (by linarith) hF (by positivity) hk hsol huA
      huh hf1 hf2 hb hfB
    set r : ℝ := (1 - ρ) / 4
    have hr : 0 < r := by simp only [r]; linarith
    obtain ⟨C, hC, hap⟩ := hap α hα hα1 (hαγ.trans_le (min_le_right _ _)) hασ₀ r hr
      (by simp only [r]; linarith)
    refine ⟨3 / 32 * r, by positivity, C * (|M| + F), by positivity, fun a ha τ hτ ↦ ?_⟩
    obtain ⟨k', v, hk', hpt, hvA, hvh, hinc, hvu⟩ := happ τ hτ
    have hM : |M| = M := abs_of_nonneg ((abs_nonneg _).trans (hvA 0))
    rw [mem_ball_zero_iff] at ha
    have hsub : ∀ t ≤ r, ball a t ⊆ ball (0 : E) (ρ + t) := fun t _ z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le z a]
    have hsR : ball a r ⊆ ball (0 : E) ((1 + ρ) / 2) :=
      (hsub r le_rfl).trans (ball_subset_ball (by simp only [r]; linarith))
    have hs1 : ball a r ⊆ ball (0 : E) 1 := hsR.trans (ball_subset_ball (by linarith))
    obtain ⟨h1, -, h3⟩ := hap σ hσσ₀ hσ k' f v M F a hF hk'
      ⟨fun x hx ↦ hpt.integrable x (hsR hx), fun x hx ↦ hpt.nonneg x (hsR hx),
        fun x hx ↦ hpt.exists_le x (hsR hx)⟩ hvA hvh
      (fun i x hx x' hx' ↦ hf1 i x (hs1 hx) x' (hs1 hx'))
      (fun i x hx y hy hy' ↦ hf2 i x (hs1 hx) y (hs1 hy) (hs1 hy')) (by
        obtain ⟨T, hT⟩ := hinc (ρ + 3 / 4 * r) (by simp only [r]; linarith)
        have hs := hsub (3 / 4 * r) (by linarith)
        exact ⟨T, fun x hx x' hx' ↦ hT x (hs hx) x' (hs hx')⟩)
    rw [hM]
    refine ⟨v, hvu, h3, fun x hx ↦ ?_⟩
    have hxr : x ∈ ball a r := by
      rw [mem_ball, dist_eq_norm]
      linarith
    exact ⟨hs1 hxr, hpt.integrable x (hsR hxr), hpt.integrable a (hsR (mem_ball_self hr)), h1 x hx⟩
  have h3 : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ ball (0 : E) ρ, ∀ h : E,
      |Δ_[h]^[3] u a| ≤ K * ‖h‖ ^ (σ + α) := fun ρ hρ0 hρ1 ↦ by
    obtain ⟨s, -, K, hK, hKv⟩ := key ρ hρ0 hρ1
    refine ⟨K, hK, fun a ha h ↦ abs_fwdDiff_three_le_of_approx fun τ hτ ↦ ?_⟩
    obtain ⟨v, h1, h2, -⟩ := hKv a ha τ hτ
    exact ⟨v, h1, h2 h⟩
  have hreg : HasLocalSecondDiffBound σ (ball (0 : E) 1) u := by
    refine .of_fwdDiff_three hσ0 hσ hα hα1 huA fun x₀ hx₀ ↦ ?_
    rw [mem_ball_zero_iff] at hx₀
    have hn := norm_nonneg x₀
    obtain ⟨K, -, hK⟩ := h3 ((1 + ‖x₀‖) / 2) (by linarith) (by linarith)
    refine ⟨(1 - ‖x₀‖) / 2, by linarith, K, fun y _ z hz ↦ hK z ?_ y⟩
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    linarith [norm_sub_norm_le z x₀]
  have hpt := isPointwiseConcaveSol_of_viscosity hd hσ0 hσ hl.le hk isOpen_ball hb hf1 hu huA hreg
    hsol
  refine ⟨hpt, fun ρ hρ1 ↦ ?_⟩
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · exact ⟨0, fun x hx ↦ by simp [ball_eq_empty.2 hρ0] at hx⟩
  obtain ⟨s, hs, K, hK, hKv⟩ := key ρ hρ0.le hρ1
  obtain ⟨K', hK', h3⟩ := h3 ((1 + ρ) / 2) (by linarith) (by linarith)
  obtain ⟨C, hC, hsize⟩ := exists_secondDiffSize_le (d := d) hd hσ0 hα hα1 one_pos
    (by linarith : 0 < (1 - ρ) / 2)
  have hsz : ∀ x ∈ ball (0 : E) ρ, secondDiffSize σ u x ≤ K' + C * A := fun x hx ↦ by
    have := (hsize σ le_rfl hσ u x A K' hA hK' hu.aestronglyMeasurable huA
      fun y _ z hz ↦ h3 z (by
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_ball_zero_iff] at hx ⊢
        linarith [norm_sub_norm_le z x]) y).2
    linarith
  have hsub : ball (0 : E) ρ ⊆ ball 0 1 := ball_subset_ball hρ1.le
  refine ⟨K + 2 * (K' + C * A) * (s ^ α)⁻¹, fun x hx x' hx' ↦ ?_⟩
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hxα : 0 ≤ ‖x - x'‖ ^ α := by positivity
  rcases le_total ‖x - x'‖ s with hxx | hxx
  · have h4 : incrementSize σ u x x' ≤ K * ‖x - x'‖ ^ α :=
      incrementSize_le_of_approx hd hσ0 hσ (hpt.integrable x (hsub hx))
        (hpt.integrable x' (hsub hx')) fun τ hτ ↦ by
          obtain ⟨v, h1, -, h2⟩ := hKv x' hx' τ hτ
          exact ⟨v, h1, (h2 x hxx).2⟩
    have h5 : 0 ≤ 2 * (K' + C * A) * (s ^ α)⁻¹ * ‖x - x'‖ ^ α := by positivity
    linarith
  · have h4 := incrementSize_le_add hσ.le (hpt.integrable x (hsub hx))
      (hpt.integrable x' (hsub hx'))
    have h5 : 1 ≤ (s ^ α)⁻¹ * ‖x - x'‖ ^ α := by
      rw [inv_mul_eq_div, one_le_div hsα]
      exact Real.rpow_le_rpow hs.le hxx hα.le
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * (K' + C * A))
    have h7 : 0 ≤ K * ‖x - x'‖ ^ α := by positivity
    linarith [hsz x hx, hsz x' hx']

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
  have hI : ∀ (v : E → ℝ) (z : E), concaveNonlocal (fun i y ↦ r ^ ((d : ℝ) + σ) * k i (r • y))
      (fun i z ↦ r ^ σ * f i (a + r • z)) (fun y ↦ v (a + r • y)) z =
        r ^ σ * concaveNonlocal k f v (a + r • z) := fun v z ↦ by
    simp only [concaveNonlocal, integral_secondDiff_comp_affine_mul v _ σ a z hr, ← mul_add]
    exact (Real.mul_iInf_of_nonneg (Real.rpow_nonneg hr.le σ) _).symm
  obtain ⟨h1, h2⟩ := isNonlocalViscSol_iff.1 hu
  refine isNonlocalViscSol_iff.2 ⟨?_, ?_⟩
  · simpa using h1.comp_affine hσ a hr hI hΩ
  · simpa using h2.comp_affine hσ a hr hI hΩ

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
    fun σ hσσ₀ hσ k f u A F a hF hk hb hsol huA huh hf1 hf2 ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hmem : ∀ z ∈ ball (0 : E) 1, a + r • z ∈ ball a r := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
  obtain ⟨g2, g3, g4⟩ := concave_data_comp_affine hσ0.le hα.le hA hF hr hr1 huh hf1 hf2
  have hb' : BddBelow (range fun i ↦ r ^ σ * f i (a + r • (0 : E))) := by
    obtain ⟨b, hb⟩ := hb
    refine ⟨r ^ σ * b, ?_⟩
    rintro _ ⟨i, rfl⟩
    simp only [smul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (hb (mem_range_self i)) (by positivity)
  obtain ⟨h1, h2⟩ := hE σ hσσ₀ hσ _ _ _ A F hF (fun i ↦ (hk i).comp_smul hr) hb'
    (hsol.comp_affine_concaveNonlocal hσ0.le a hr hmem) (fun x ↦ huA _) g2 g3 g4
  refine ⟨h1.of_comp_affine hr fun x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr]
    linarith
  · have h4 := (h2 0 (mem_ball_self (by norm_num))).2 (r⁻¹ • h)
    rw [fwdDiff_iter_comp_affine, smul_zero, add_zero, smul_inv_smul₀ hr.ne', norm_smul,
      Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.inv_rpow hr.le] at h4
    have hr3 : (r ^ (σ + α))⁻¹ ≤ (r ^ 3)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by push_cast; linarith)
    have h5 := mul_le_mul_of_nonneg_right hr3
      (by positivity : 0 ≤ C * (A + F) * ‖h‖ ^ (σ + α))
    linarith

end EllipticRegularity
