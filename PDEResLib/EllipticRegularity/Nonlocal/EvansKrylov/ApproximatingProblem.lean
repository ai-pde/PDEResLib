import PDEResLib.EllipticRegularity.Nonlocal.Boundary.DirichletHolder
import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.IncrementSize
import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.TruncatedKernels

/-!
# The approximating Dirichlet problems

In a ball `B_R` the concave nonlocal equation with kernels which are regular near the origin is
solved with Lipschitz continuous exterior data. The solutions are Hölder continuous on `ℝᵈ`, with a
constant independent of the size of the neighbourhood in which the kernels are changed, and they
have enough regularity inside to be pointwise solutions and to be used in the a priori estimate of
the Evans–Krylov theorem.

## Main results

* `exists_lipschitz_approximation`: approximation of Hölder continuous functions.
* `incrementSize_le_of_truncatedKernel`: interior regularity for the truncated kernels.
* `exists_truncated_solution`: the solutions of the approximating problems.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), Lemma 2.1.
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), §4.
-/

open MeasureTheory Metric Set
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ lam Lam F A B α β ε R : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {u v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Balls have exterior balls of every radius. -/
theorem hasUniformExteriorBalls_ball (hR : 0 < R) {r : ℝ} (hr : 0 < r) :
    HasUniformExteriorBalls r (ball (0 : E) R) := by
  intro b hb
  rw [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at hb
  refine ⟨(1 + r / R) • b, ?_, ?_⟩
  · rw [dist_eq_norm, show b - (1 + r / R) • b = -((r / R) • b) by module, norm_neg, norm_smul, hb,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hR.ne']
  · refine ball_disjoint_ball ?_
    rw [dist_zero_right, norm_smul, hb, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hR.ne', add_comm]

/-- **Approximation by Lipschitz continuous functions** which preserves the bound and the Hölder
constant: the infimal convolution `inf_z (u(x + z) + L |z|)`. -/
theorem exists_lipschitz_approximation (hα : 0 < α) (huA : ∀ x, |u x| ≤ A)
    (huh : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (g : E → ℝ) (L : ℝ), 0 ≤ L ∧ (∀ x, |g x| ≤ A) ∧ (∀ x y, |g x - g y| ≤ A * ‖x - y‖ ^ α) ∧
      (∀ x y, |g x - g y| ≤ L * ‖x - y‖) ∧ ∀ x, |g x - u x| ≤ τ := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  obtain ⟨s, hs, hsτ⟩ : ∃ s : ℝ, 0 < s ∧ A * s ^ α ≤ τ := by
    refine ⟨(τ / (A + 1)) ^ α⁻¹, by positivity, ?_⟩
    rw [Real.rpow_inv_rpow (by positivity) hα.ne', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set L : ℝ := 2 * A / s
  have hL : 0 ≤ L := by positivity
  have hbdd : ∀ x, BddBelow (range fun z : E ↦ u (x + z) + L * ‖z‖) := fun x ↦ ⟨-A, by
    rintro _ ⟨z, rfl⟩
    have h1 : 0 ≤ L * ‖z‖ := by positivity
    linarith [(abs_le.1 (huA (x + z))).1]⟩
  set g : E → ℝ := fun x ↦ ⨅ z : E, (u (x + z) + L * ‖z‖)
  have hgu : ∀ x, g x ≤ u x := fun x ↦ by simpa using ciInf_le (hbdd x) 0
  have hgl : ∀ x, u x - τ ≤ g x := fun x ↦ le_ciInf fun z ↦ by
    have h1 := huh x (x + z)
    rw [sub_add_cancel_left, norm_neg] at h1
    rcases le_or_gt ‖z‖ s with hz | hz
    · have h2 : A * ‖z‖ ^ α ≤ A * s ^ α := by gcongr
      have h3 : 0 ≤ L * ‖z‖ := by positivity
      linarith [(abs_le.1 h1).2]
    · have h2 : 2 * A ≤ L * ‖z‖ := by
        calc 2 * A = L * s := (div_mul_cancel₀ _ hs.ne').symm
          _ ≤ _ := by gcongr
      linarith [(abs_le.1 (huA x)).2, (abs_le.1 (huA (x + z))).1]
  have hgA : ∀ x, -A ≤ g x := fun x ↦ le_ciInf fun z ↦ by
    have h1 : 0 ≤ L * ‖z‖ := by positivity
    linarith [(abs_le.1 (huA (x + z))).1]
  have hgL : ∀ x y, g x ≤ g y + L * ‖x - y‖ := fun x y ↦ by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun z ↦ ?_
    have h1 := ciInf_le (hbdd x) (y - x + z)
    have h2 : x + (y - x + z) = y + z := by abel
    have h3 : L * ‖y - x + z‖ ≤ L * (‖x - y‖ + ‖z‖) := by
      gcongr
      rw [norm_sub_rev x y]
      exact norm_add_le _ _
    simp only [h2] at h1
    linarith
  refine ⟨g, L, hL, fun x ↦ abs_le.2 ⟨hgA x, (hgu x).trans (abs_le.1 (huA x)).2⟩, fun x y ↦
    abs_iInf_sub_iInf_le fun z ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · simpa using huh (x + z) (y + z)
  · have h1 := hgL y x
    rw [norm_sub_rev] at h1
    rw [abs_le]
    constructor <;> linarith [hgL x y]
  · rw [abs_le]
    constructor <;> linarith [hgu x, hgl x]

/-- Lipschitz bounds in sets of diameter two imply Hölder bounds. -/
theorem abs_sub_le_rpow_of_lipschitz (hF : 0 ≤ F) (hα : 0 ≤ α) (hα1 : α ≤ 1) {x x' : E} {a b : ℝ}
    (hxx : ‖x - x'‖ ≤ 2) (h : |a - b| ≤ F * ‖x - x'‖) : |a - b| ≤ 2 * F * ‖x - x'‖ ^ α := by
  rcases eq_or_ne x x' with rfl | hne
  · rw [sub_self, norm_zero, mul_zero] at h
    exact h.trans (by positivity)
  · have h1 := rpow_le_two_mul_rpow (norm_pos_iff.2 (sub_ne_zero.2 hne)) hxx hα1 hα le_rfl
    rw [Real.rpow_one] at h1
    calc _ ≤ F * (2 * ‖x - x'‖ ^ α) := h.trans (by gcongr)
      _ = _ := by ring

/-- **Third differences of the solutions for truncated kernels.** -/
theorem exists_abs_fwdDiff_three_le_of_truncatedKernel [Nonempty ι] (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : σ < 2) (hl : 0 < lam) (hε : 0 < ε) (hk : ∀ i, IsJumpKernel σ lam Lam (k i))
    (hβ : 0 < β) (hβ1 : β < 1) (hR1 : R ≤ 1) (hvA : ∀ x, |v x| ≤ A)
    (hvB : ∀ x y, |v x - v y| ≤ B * ‖x - y‖ ^ β)
    (hb : ∀ x ∈ ball (0 : E) R, BddBelow (range fun i ↦ f i x)) (hF : 0 ≤ F)
    (hf : ∀ i, ∀ x ∈ ball (0 : E) R, ∀ x' ∈ ball (0 : E) R, |f i x - f i x'| ≤ F * ‖x - x'‖)
    (hsol : IsNonlocalViscSol σ (concaveNonlocal (fun i ↦ truncatedKernel σ lam ε (k i)) f)
      (fun _ ↦ 0) (ball 0 R) v) {R' : ℝ} (hR'0 : 0 ≤ R') (hR' : R' < R) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℝ, 0 ≤ N ∧ ∀ x ∈ ball (0 : E) R', ∀ h : E, ‖h‖ < r →
      |Δ_[h]^[3] v x| ≤ N * ‖h‖ ^ (σ + β) := by
  have hv : Continuous v := continuous_of_abs_sub_le_rpow hβ hvB
  have hlin := isNonlocalViscSol_of_truncatedKernel hd hσ0 hσ hl.le hε hk hv hvA hb hsol
  obtain ⟨C, hC, hest⟩ :=
    exists_abs_fwdDiff_three_le_of_isNonlocalViscSol (d := d) hd hl hσ0 hβ1
  set G : ℝ := |(2 - σ) * Lam * farKernelMass d σ ε * (4 * B) + 2 * F|
  set r : ℝ := R - R'
  have hr : 0 < r := sub_pos.2 hR'
  have hr1 : r ≤ 1 := by simp only [r]; linarith
  refine ⟨r / 12, by positivity, C * (|B| + G) * (r⁻¹) ^ (σ + β), by positivity, fun x hx h hh ↦ ?_⟩
  have hmem : ∀ z ∈ ball (0 : E) 1, x + r • z ∈ ball (0 : E) R := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hx hz ⊢
    have h1 := norm_add_le x (r • z)
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h1
    have h2 : r * ‖z‖ ≤ r := mul_le_of_le_one_right hr.le hz.le
    simp only [r] at h1 h2 ⊢
    linarith
  have hhom : ∀ (w : E → ℝ) (z : E), nonlocalPucciPlus σ lam lam (fun y ↦ w (x + r • y)) z =
      r ^ σ * nonlocalPucciPlus σ lam lam w (x + r • z) :=
    fun w z ↦ nonlocalPucciPlus_comp_affine σ lam lam w x hr z
  obtain ⟨s1, s2⟩ := isNonlocalViscSol_iff.1 hlin
  have hU := isNonlocalViscSol_iff.2
    ⟨s1.comp_affine hσ0.le x hr hhom hmem, s2.comp_affine hσ0.le x hr hhom hmem⟩
  have hn : ∀ y z : E, ‖(x + r • y) - (x + r • z)‖ = r * ‖y - z‖ := fun y z ↦ by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  have hrβ : r ^ β ≤ 1 := Real.rpow_le_one hr.le hr1 hβ.le
  have hscale : ∀ y z : E, ‖(x + r • y) - (x + r • z)‖ ^ β ≤ ‖y - z‖ ^ β := fun y z ↦ by
    rw [hn]
    exact Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hr1) hβ.le
  have h1 := hest σ le_rfl hσ β |B| G _ _ hβ le_rfl (abs_nonneg B) (abs_nonneg _) hU
    (fun y z ↦ (hvB _ _).trans (mul_le_mul (le_abs_self B) (hscale y z) (by positivity)
      (abs_nonneg B))) (fun y hy z hz ↦ ?_) (r⁻¹ • h) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_comm (3 : ℝ),
          mul_assoc, inv_mul_lt_iff₀ hr]
        linarith) 0 (mem_ball_self (by norm_num))
  · rw [fwdDiff_iter_comp_affine, smul_zero, add_zero, smul_inv_smul₀ hr.ne', norm_smul,
      Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _)] at h1
    linarith
  · have m1 := hmem y hy
    have m2 := hmem z hz
    have hdist : ‖(x + r • y) - (x + r • z)‖ ≤ 2 := by
      rw [mem_ball_zero_iff] at m1 m2
      linarith [norm_sub_le (x + r • y) (x + r • z)]
    have h2 := abs_farSource_sub_le (Lam := Lam) hd hσ0 hσ.le hl.le hε hk hv hvA hvB
      fun i ↦ abs_sub_le_rpow_of_lipschitz hF hβ.le hβ1.le hdist (hf i _ m1 _ m2)
    rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr σ)]
    calc _ ≤ 1 * (G * ‖y - z‖ ^ β) := by
          refine mul_le_mul (Real.rpow_le_one hr.le hr1 hσ0.le) (h2.trans ?_) (abs_nonneg _)
            zero_le_one
          exact mul_le_mul (le_abs_self _) (hscale y z) (by positivity) (abs_nonneg _)
      _ = _ := one_mul _

/-- **Interior regularity of the solutions for truncated kernels**: they are pointwise solutions,
and the increments of the second differences are Hölder continuous. The constant depends on the
truncation. -/
theorem incrementSize_le_of_truncatedKernel [Nonempty ι] (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : σ < 2) (hl : 0 < lam) (hlL : lam ≤ Lam) (hε : 0 < ε)
    (hk : ∀ i, IsJumpKernel σ lam Lam (k i))
    (hβ : 0 < β) (hβ1 : β < 1) (hR1 : R ≤ 1) (hvA : ∀ x, |v x| ≤ A)
    (hvB : ∀ x y, |v x - v y| ≤ B * ‖x - y‖ ^ β)
    (hb : ∀ x ∈ ball (0 : E) R, BddBelow (range fun i ↦ f i x)) (hF : 0 ≤ F)
    (hf : ∀ i, ∀ x ∈ ball (0 : E) R, ∀ x' ∈ ball (0 : E) R, |f i x - f i x'| ≤ F * ‖x - x'‖)
    (hsol : IsNonlocalViscSol σ (concaveNonlocal (fun i ↦ truncatedKernel σ lam ε (k i)) f)
      (fun _ ↦ 0) (ball 0 R) v) :
    IsPointwiseConcaveSol σ (fun i ↦ truncatedKernel σ lam ε (k i)) f (ball 0 R) v ∧
      ∀ R' : ℝ, R' < R → ∃ T : ℝ, 0 ≤ T ∧ ∀ x ∈ ball (0 : E) R', ∀ x' ∈ ball (0 : E) R',
        incrementSize σ v x x' ≤ T * ‖x - x'‖ ^ (β ^ 2 / 6) := by
  have hv : Continuous v := continuous_of_abs_sub_le_rpow hβ hvB
  have h3 := fun R' (h0 : 0 ≤ R') (hR' : R' < R) ↦ exists_abs_fwdDiff_three_le_of_truncatedKernel
    hd hσ0 hσ hl hε hk hβ hβ1 hR1 hvA hvB hb hF hf hsol h0 hR'
  refine ⟨isPointwiseConcaveSol_of_viscosity hd hσ0 hσ hl.le
    (fun i ↦ (hk i).truncatedKernel hσ.le hlL ε) isOpen_ball hb hf hv hvA
    (.of_fwdDiff_three hσ0 hσ hβ hβ1 hvA fun x₀ hx₀ ↦ ?_) hsol, fun R' hR' ↦ ?_⟩
  · rw [mem_ball_zero_iff] at hx₀
    obtain ⟨r, hr, N, -, hN⟩ := h3 ((‖x₀‖ + R) / 2) (by linarith [norm_nonneg x₀]) (by linarith)
    refine ⟨min r ((R - ‖x₀‖) / 2), lt_min hr (by linarith), N, fun y hy z hz ↦
      hN z ?_ y (hy.trans_le (min_le_left _ _))⟩
    have h1 := (mem_ball.1 hz).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h1
    rw [mem_ball_zero_iff]
    linarith [norm_sub_norm_le z x₀]
  · rcases le_or_gt R' 0 with h0 | h0
    · exact ⟨0, le_rfl, fun x hx ↦ by simp [ball_eq_empty.2 h0] at hx⟩
    obtain ⟨r, hr, N, hN0, hN⟩ := h3 ((R' + R) / 2) (by linarith) (by linarith)
    have hρ : 0 < min r ((R - R') / 2) := lt_min hr (by linarith)
    obtain ⟨C, hC, hinc⟩ := exists_incrementSize_le_of_fwdDiff_three (d := d) hd hσ0 hσ hβ hβ1 hρ
    have hsub : ∀ x ∈ ball (0 : E) R', ball x (min r ((R - R') / 2)) ⊆ ball 0 ((R' + R) / 2) :=
      fun x hx z hz ↦ by
        have h1 := (mem_ball.1 hz).trans_le (min_le_right _ _)
        rw [dist_eq_norm] at h1
        rw [mem_ball_zero_iff] at hx ⊢
        linarith [norm_sub_norm_le z x]
    refine ⟨C * (|B| + N), by positivity, fun x hx x' hx' ↦ hinc v x x' |B| N (abs_nonneg B) hN0 hv
      ?_ (fun y z ↦ (hvB y z).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
      fun y hy z hz ↦ hN z ?_ y (hy.trans_le (min_le_left _ _))⟩
    · rw [mem_ball_zero_iff] at hx hx'
      linarith [norm_sub_le x x']
    · exact hz.elim (fun h ↦ hsub x hx h) fun h ↦ hsub x' hx' h

/-- **The approximating Dirichlet problems.** For Lipschitz continuous exterior data `g` the concave
equation with the kernels `truncatedKernel` has a pointwise solution `v` in `B_R` with `v = g`
outside `B_R`; the Hölder constant of `v` on `ℝᵈ` depends neither on the truncation nor on the
Lipschitz constant of `g`, and the increments of the second differences are Hölder continuous
inside. -/
theorem exists_truncated_solution [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α ≤ γ → ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ (k f : ι → E → ℝ) (g : E → ℝ) (A B₀ F L : ℝ), 0 ≤ F → 0 ≤ B₀ → 0 ≤ L →
        (∀ i, IsJumpKernel σ lam Lam (k i)) →
        (∀ i, ∀ x ∈ ball (0 : E) R, ∀ x' ∈ ball (0 : E) R, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ x ∈ ball (0 : E) R, BddBelow (range fun i ↦ f i x)) →
        (∀ x ∈ ball (0 : E) R, |⨅ i, f i x| ≤ B₀) → (∀ x, |g x| ≤ A) →
        (∀ x y, |g x - g y| ≤ A * ‖x - y‖ ^ α) → (∀ x y, |g x - g y| ≤ L * ‖x - y‖) →
        ∀ ε : ℝ, 0 < ε → ∃ v : E → ℝ,
          IsPointwiseConcaveSol σ (fun i ↦ truncatedKernel σ lam ε (k i)) f (ball 0 R) v ∧
          (∀ x, |v x| ≤ C * (A + B₀ + F)) ∧
          (∀ x y, |v x - v y| ≤ C * (A + B₀ + F) * ‖x - y‖ ^ α) ∧
          (∀ x ∉ ball (0 : E) R, v x = g x) ∧
          ∀ R' : ℝ, R' < R → ∃ T : ℝ, ∀ x ∈ ball (0 : E) R', ∀ x' ∈ ball (0 : E) R',
            incrementSize σ v x x' ≤ T * ‖x - x'‖ ^ α := by
  obtain ⟨β₁, hβ₁, hdir⟩ :=
    exists_abs_sub_le_of_dirichlet (d := d) hd hσ₀ hl hlL
  set β : ℝ := min β₁ 1 / 2
  have hβ : 0 < β := by positivity
  have hββ₁ : β < β₁ := by
    have := min_le_left β₁ 1
    simp only [β]
    linarith [lt_min hβ₁ one_pos]
  have hβ1 : β < 1 := by
    have := min_le_right β₁ 1
    simp only [β]
    linarith
  refine ⟨β ^ 2 / 6, by positivity, fun α hα hαβ σ hσσ₀ hσ R hR hR1 ↦ ?_⟩
  have hαβ' : α ≤ β := by nlinarith
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  obtain ⟨C₁, hC₁, hdα⟩ := hdir σ hσσ₀ hσ α R 1 hα (by linarith) (by linarith) hR one_pos le_rfl
  obtain ⟨C₂, hC₂, hdβ⟩ := hdir σ hσσ₀ hσ β R 1 hβ hβ1.le hββ₁ hR one_pos le_rfl
  refine ⟨4 * C₁ + 1, by positivity,
    fun k f g A B₀ F L hF hB₀ hL hk hf hb hfB hgA hgh hgL ε hε ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hgA 0)
  have hk' : ∀ i, IsJumpKernel σ lam Lam (truncatedKernel σ lam ε (k i)) :=
    fun i ↦ (hk i).truncatedKernel hσ.le hlL ε
  have hI := isNonlocalElliptic_concaveNonlocal hd hσ0 hσ hl.le hlL hk' hb
  have hT : HasTranslationModulus σ (concaveNonlocal (fun i ↦ truncatedKernel σ lam ε (k i)) f)
    (ball 0 R) fun t ↦ F * t := hasTranslationModulus_concaveNonlocal hf
  have hext := hasUniformExteriorBalls_ball (d := d) hR one_pos
  have hI0 : ∀ x ∈ ball (0 : E) R,
      |concaveNonlocal (fun i ↦ truncatedKernel σ lam ε (k i)) f 0 x| ≤ B₀ := fun x hx ↦ by
    rw [concaveNonlocal_zero]
    exact hfB x hx
  have hgc : Continuous g := continuous_of_abs_sub_le_rpow hα hgh
  obtain ⟨v, ⟨hvc, hv, hvg⟩, -⟩ := existsUnique_isNonlocalViscSol_of_modulus hd hσ0 hσ hl hlL hI hT
    isOpen_ball isBounded_ball (hext.hasExteriorBalls one_pos) (f := fun _ ↦ 0) continuousOn_const
    (B₀ := B₀) (fun x hx ↦ by rw [sub_zero]; exact hI0 x hx) hgc hgA
  have hω : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ t, 0 ≤ t → t ≤ 2 * R → F * t ≤ 2 * F * t ^ δ := by
    intro δ hδ hδ1 t ht htR
    rcases ht.eq_or_lt with rfl | ht
    · rw [mul_zero]
      positivity
    · have h1 := rpow_le_two_mul_rpow ht (by linarith) hδ1 hδ le_rfl
      rw [Real.rpow_one] at h1
      nlinarith
  have hvα := hdα (ball 0 R) _ _ v g A B₀ (2 * F) isOpen_ball subset_rfl hext hI hT (by positivity)
    (hω α hα.le (by linarith)) hI0 hB₀ hv hvc hvg hgA hgh
  -- the qualitative bound with the larger exponent
  have hgβ : ∀ x y, |g x - g y| ≤ (A + L + 2 * A) * ‖x - y‖ ^ β := fun x y ↦ by
    have hn := norm_nonneg (x - y)
    rcases le_total ‖x - y‖ 1 with h1 | h1
    · have h2 : ‖x - y‖ ≤ ‖x - y‖ ^ β := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' hn h1 hβ.le hβ1.le
      calc _ ≤ L * ‖x - y‖ ^ β := (hgL x y).trans (by gcongr)
        _ ≤ _ := by gcongr; linarith
    · have h2 : 1 ≤ ‖x - y‖ ^ β := Real.one_le_rpow h1 hβ.le
      have h3 : |g x - g y| ≤ 2 * A := (abs_sub _ _).trans (by linarith [hgA x, hgA y])
      calc _ ≤ (A + L + 2 * A) * 1 := by linarith
        _ ≤ _ := by gcongr
  have hvβ := hdβ (ball 0 R) _ _ v g (A + L + 2 * A) B₀ (2 * F) isOpen_ball subset_rfl hext hI hT
    (by positivity) (hω β hβ.le hβ1.le) hI0 hB₀ hv hvc hvg
    (fun x ↦ (hgA x).trans (by linarith)) hgβ
  have hCle : C₁ * (A + B₀ + 2 * F) ≤ 2 * C₁ * (A + B₀ + F) := by
    have : 0 ≤ C₁ * (A + B₀) := by positivity
    linarith
  have hvA : ∀ x, |v x| ≤ (4 * C₁ + 1) * (A + B₀ + F) := fun x ↦ by
    by_cases hx : x ∈ ball (0 : E) R
    · obtain ⟨b, hb⟩ : ∃ b : E, ‖b‖ = R := by
        have := nontrivial_euclidean hd
        exact exists_norm_eq E hR.le
      have hbR : b ∉ ball (0 : E) R := by simp [hb]
      have h1 := hvα x b
      have h2 : ‖x - b‖ ^ α ≤ 2 := by
        rw [mem_ball_zero_iff] at hx
        calc _ ≤ (2 : ℝ) ^ α := by
              gcongr
              linarith [norm_sub_le x b]
          _ ≤ 2 := by
              simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : α ≤ 1)
      have h3 : C₁ * (A + B₀ + 2 * F) * ‖x - b‖ ^ α ≤ 2 * C₁ * (A + B₀ + F) * 2 := by gcongr
      rw [hvg b hbR] at h1
      have h4 := abs_sub_abs_le_abs_sub (v x) (g b)
      linarith [hgA b]
    · rw [hvg x hx]
      refine (hgA x).trans ?_
      have : 0 ≤ 4 * C₁ * (A + B₀ + F) := by positivity
      linarith
  obtain ⟨hpt, hinc⟩ := incrementSize_le_of_truncatedKernel hd hσ0 hσ hl hlL hε hk hβ hβ1 hR1 hvA
    hvβ hb hF hf hv
  refine ⟨v, hpt, hvA, fun x y ↦ (hvα x y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),
    hvg, fun R' hR' ↦ ?_⟩
  · have : 0 ≤ (2 * C₁ + 1) * (A + B₀ + F) := by positivity
    linarith
  · obtain ⟨T, hT0, hT⟩ := hinc R' hR'
    refine ⟨T * 2, fun x hx x' hx' ↦ (hT x hx x' hx').trans ?_⟩
    rcases eq_or_ne x x' with rfl | hne
    · rw [sub_self, norm_zero, Real.zero_rpow (by positivity), Real.zero_rpow hα.ne', mul_zero,
        mul_zero]
    · rw [mem_ball_zero_iff] at hx hx'
      have h1 := rpow_le_two_mul_rpow (norm_pos_iff.2 (sub_ne_zero.2 hne))
        (by linarith [norm_sub_le x x']) hαβ hα.le (by nlinarith)
      calc _ ≤ T * (2 * ‖x - x'‖ ^ α) := by gcongr
        _ = _ := by ring

end EllipticRegularity
