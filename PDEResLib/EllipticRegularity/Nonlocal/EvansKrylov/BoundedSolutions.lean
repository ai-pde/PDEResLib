import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.InteriorRegularity
import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.SmoothKernels
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The nonlocal Evans–Krylov theorem for bounded solutions and smooth kernels

For kernels which are twice differentiable away from the origin, with `|D k(y)| ≤ H |y|^{−d−σ−1}`
and `|D² k(y)| ≤ H |y|^{−d−σ−2}`, the Evans–Krylov theorem holds for solutions which are only
bounded on `ℝᵈ`. Near a point `u` is split into `w = η u` and `z = (1 − η) u` with a cutoff function
`η`. The function `w` is Hölder continuous on `ℝᵈ` by the interior Hölder estimate, and the
integrals of the second differences of `z` are Lipschitz continuous and semiconcave, so that they
can be added to the functions `f_i`. Then the general theorem applies to `w`.

## Main results

* `IsNonlocalViscSol.of_add_vanishing`: the equation for `w`.
* `exists_evansKrylov_smoothKernel`: the theorem.
* `exists_evansKrylov_smoothKernel_const`: the case where every `f_i` is constant.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), Theorem 1.1.
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), Corollary 1.2.
-/

open MeasureTheory Metric Set
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ lam Lam H F A B₀ α : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {u w z : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The integrals of second differences are additive. -/
private theorem integral_secondDiff_add {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k) (hσ : σ ≤ 2)
    (hl : 0 ≤ lam) {v : E → ℝ} {x : E} (hv : AEStronglyMeasurable v volume)
    (hz : AEStronglyMeasurable z volume)
    (hvi : Integrable fun y ↦ secondDiff v x y * nlKernel d σ y)
    (hzi : Integrable fun y ↦ secondDiff z x y * nlKernel d σ y) :
    ∫ y, secondDiff (fun y ↦ v y + z y) x y * k y =
      (∫ y, secondDiff v x y * k y) + ∫ y, secondDiff z x y * k y := by
  rw [← integral_add (hk.integrable_secondDiff_mul hσ hl hv hvi)
    (hk.integrable_secondDiff_mul hσ hl hz hzi)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [secondDiff]
  ring

/-- **Functions which vanish in the domain can be moved to the zeroth order terms**: if `w + z` is a
viscosity solution of the concave equation in `Ω` and `z = 0` in `Ω`, then `w` is a solution with
the functions `f_i(x) + ∫ δ(z, x, y) k_i(y) dy`. -/
theorem IsNonlocalViscSol.of_add_vanishing (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hk : ∀ i, IsJumpKernel σ lam Lam (k i)) (hΩ : IsOpen Ω) (hw : IntegrableWeighted σ w)
    (hz : IntegrableWeighted σ z) (hz0 : ∀ x ∈ Ω, z x = 0)
    (hu : IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) Ω fun x ↦ w x + z x) :
    IsNonlocalViscSol σ (concaveNonlocal k fun i x ↦ f i x + ∫ y, secondDiff z x y * k i y)
      (fun _ ↦ 0) Ω w := by
  classical
  have hzad : ∀ x ∈ Ω, IsNonlocalAdmissible σ z x := fun x hx ↦
    ⟨hz, Ω, hΩ, hx, (contDiffOn_const (c := (0 : ℝ))).congr hz0⟩
  have hwu : EqOn w (fun x ↦ w x + z x) Ω := fun x hx ↦ by simp [hz0 x hx]
  have key : ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ N →
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) →
      concaveNonlocal k f (N.piecewise φ fun x ↦ w x + z x) x =
        concaveNonlocal k (fun i x ↦ f i x + ∫ y, secondDiff z x y * k i y)
          (N.piecewise φ w) x := by
    intro x hx N hN hxN hNΩ φ hφ hM
    have hT := isNonlocalAdmissible_piecewise hσ0 hw hN hxN hφ hM
    have e : (N.piecewise φ fun x ↦ w x + z x) = fun y ↦ N.piecewise φ w y + z y := by
      funext y
      by_cases hy : y ∈ N
      · simp [hy, hz0 y (hNΩ hy)]
      · simp [hy]
    simp only [concaveNonlocal, e]
    refine iInf_congr fun i ↦ ?_
    rw [integral_secondDiff_add (hk i) hσ.le hl hT.weighted.aestronglyMeasurable
      hz.aestronglyMeasurable (hT.integrable hd hσ0 hσ) ((hzad x hx).integrable hd hσ0 hσ)]
    ring
  refine ⟨⟨hw, hu.1.2.1.congr hwu, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ ?_⟩,
    ⟨hw, hu.2.2.1.congr hwu, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ ?_⟩⟩
  · rw [← key x hx N hN hxN hNΩ φ hφ hM]
    exact hu.1.2.2 x hx N hN hxN hNΩ φ hφ hM (hφx.trans (hwu hx)) fun y hy ↦
      (hwu (hNΩ hy)).symm.trans_le (hle y hy)
  · rw [← key x hx N hN hxN hNΩ φ hφ hM]
    exact hu.2.2.2 x hx N hN hxN hNΩ φ hφ hM (hφx.trans (hwu hx)) fun y hy ↦
      (hle y hy).trans_eq (hwu (hNΩ hy))

/-- **Cutoff functions**: they are one in `B_{1/8}(x₀)` and zero outside `B_{5/32}(x₀)`. The
product with a bounded function which is Hölder continuous in `B_{3/16}(x₀)` is Hölder continuous on
`ℝᵈ`. -/
private theorem exists_cutoff :
    ∃ L : ℝ, 0 < L ∧ ∀ x₀ : E, ∃ η : E → ℝ,
      Continuous η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ ball x₀ (1 / 8), η x = 1) ∧
      ∀ (u : E → ℝ) (A P α₁ α : ℝ), 0 ≤ P → 0 < α → α ≤ α₁ → α ≤ 1 →
        (∀ x, |u x| ≤ A) → (∀ x ∈ ball x₀ (3 / 16), ∀ y ∈ ball x₀ (3 / 16),
          |u x - u y| ≤ P * ‖x - y‖ ^ α₁) →
        ∀ x y, |η x * u x - η y * u y| ≤ (P + L * A) * ‖x - y‖ ^ α := by
  let b : ContDiffBump (0 : E) := ⟨1 / 8, 5 / 32, by norm_num, by norm_num⟩
  obtain ⟨L, hL⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport b.hasCompactSupport
    one_ne_zero
  refine ⟨L + 32, by positivity, fun x₀ ↦ ⟨fun x ↦ b (x - x₀),
    b.continuous.comp (continuous_id.sub continuous_const), fun x ↦ ⟨b.nonneg, b.le_one⟩,
    fun x hx ↦ b.one_of_mem_closedBall (by
      rw [mem_ball, dist_eq_norm] at hx
      rw [mem_closedBall, dist_zero_right]
      exact hx.le), fun u A P α₁ α hP hα hαα₁ hα1 huA huh ↦ ?_⟩⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hzero : ∀ x : E, 5 / 32 ≤ ‖x - x₀‖ → b (x - x₀) = 0 := fun x hx ↦
    b.zero_of_le_dist (by rwa [dist_zero_right])
  have hηL : ∀ x y : E, |b (x - x₀) - b (y - x₀)| ≤ L * ‖x - y‖ := fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul (x - x₀) (y - x₀)
  have hfar : ∀ x y : E, 3 / 16 ≤ ‖x - x₀‖ →
      |b (x - x₀) * u x - b (y - x₀) * u y| ≤ (P + (L + 32) * A) * ‖x - y‖ ^ α := fun x y hx ↦ by
    rw [hzero x (by linarith), zero_mul, zero_sub, abs_neg]
    rcases le_or_gt (5 / 32) ‖y - x₀‖ with hy | hy
    · rw [hzero y hy, zero_mul, abs_zero]
      positivity
    · have h1 : 1 / 32 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le (x - x₀) (y - x₀)
        rw [sub_sub_sub_cancel_right] at this
        linarith
      have h2 : (1 / 32 : ℝ) ≤ ‖x - y‖ ^ α := by
        calc (1 / 32 : ℝ) ≤ (1 / 32) ^ α := by
              simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 32)
                (by norm_num) hα1
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) h1 hα.le
      have h3 : |b (y - x₀) * u y| ≤ A := by
        rw [abs_mul, abs_of_nonneg b.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (huA y)
      have h4 : 0 ≤ (P + L * A) * ‖x - y‖ ^ α := by positivity
      have h5 := mul_le_mul_of_nonneg_left h2 hA
      linarith
  intro x y
  rcases le_or_gt (3 / 16) ‖x - x₀‖ with hx | hx
  · exact hfar x y hx
  rcases le_or_gt (3 / 16) ‖y - x₀‖ with hy | hy
  · rw [abs_sub_comm, norm_sub_rev]
    exact hfar y x hy
  have hxy : ‖x - y‖ ≤ 1 := by
    have := norm_sub_le (x - x₀) (y - x₀)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have h1 := huh x (by rwa [mem_ball, dist_eq_norm]) y (by rwa [mem_ball, dist_eq_norm])
  have h2 : ‖x - y‖ ^ α₁ ≤ ‖x - y‖ ^ α :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxy hα.le hαα₁
  have h3 : ‖x - y‖ ≤ ‖x - y‖ ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x - y)) hxy hα.le hα1
  have e : b (x - x₀) * u x - b (y - x₀) * u y =
      b (x - x₀) * (u x - u y) + (b (x - x₀) - b (y - x₀)) * u y := by ring
  rw [e]
  calc _ ≤ |b (x - x₀) * (u x - u y)| + |(b (x - x₀) - b (y - x₀)) * u y| := abs_add_le _ _
    _ ≤ P * ‖x - y‖ ^ α + L * ‖x - y‖ ^ α * A := by
        rw [abs_mul, abs_mul, abs_of_nonneg b.nonneg]
        refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans
          (h1.trans (by gcongr))) ?_
        exact mul_le_mul ((hηL x y).trans (by gcongr)) (huA y) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
        have : 0 ≤ 32 * A * ‖x - y‖ ^ α := by positivity
        linarith

/-- **The interior Hölder estimate for the concave equation** in balls `B_{3/16}(x₀)`. -/
private theorem exists_holder_near [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α₁ C : ℝ, 0 < α₁ ∧ 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (k f : ι → E → ℝ) (u : E → ℝ)
      (A S : ℝ) (x₀ : E), 0 ≤ S → (∀ i, IsJumpKernel σ lam Lam (k i)) →
      (∀ x ∈ ball x₀ (3 / 8), BddBelow (range fun i ↦ f i x)) →
      (∀ x ∈ ball x₀ (3 / 8), |⨅ i, f i x| ≤ S) →
      IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) (ball x₀ (3 / 8)) u →
      (∀ x, |u x| ≤ A) → ∀ x ∈ ball x₀ (3 / 16), ∀ y ∈ ball x₀ (3 / 16),
        |u x - u y| ≤ C * (A + S) * ‖x - y‖ ^ α₁ := by
  obtain ⟨α₁, C, hα₁, hC, h⟩ := exists_holder_of_isNonlocalElliptic (d := d) hd hl hlL hσ₀
  refine ⟨α₁, C * (3 / 8 : ℝ)⁻¹ ^ α₁, hα₁, by positivity,
    fun σ hσσ₀ hσ k f u A S x₀ hS hk hb hfS hu huA x hx y hy ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have hr : (0 : ℝ) < 3 / 8 := by norm_num
  have hmem : ∀ z ∈ ball (0 : E) 1, x₀ + (3 / 8 : ℝ) • z ∈ ball x₀ (3 / 8) := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
  have hrσ : (3 / 8 : ℝ) ^ σ ≤ 1 := Real.rpow_le_one hr.le (by norm_num) hσ0.le
  have hrσ0 : 0 ≤ (3 / 8 : ℝ) ^ σ := by positivity
  have hI := isNonlocalElliptic_concaveNonlocal (Ω := ball (0 : E) 1)
    (f := fun i z ↦ (3 / 8 : ℝ) ^ σ * f i (x₀ + (3 / 8 : ℝ) • z)) hd hσ0 hσ hl.le hlL
    (fun i ↦ (hk i).comp_smul hr) fun z hz ↦ by
      obtain ⟨b, hb⟩ := hb _ (hmem z hz)
      refine ⟨(3 / 8 : ℝ) ^ σ * b, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact mul_le_mul_of_nonneg_left (hb (mem_range_self i)) hrσ0
  have h1 := h σ hσσ₀ hσ _ _ _ S A hS hI (hu.comp_affine_concaveNonlocal hσ0.le x₀ hr hmem)
    (fun z hz ↦ by
      rw [concaveNonlocal_zero, zero_sub, abs_neg, ← Real.mul_iInf_of_nonneg hrσ0, abs_mul,
        abs_of_nonneg hrσ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hrσ).trans (hfS _ (hmem z hz)))
    (fun z ↦ huA _) ((3 / 8 : ℝ)⁻¹ • (x - x₀)) ?_ ((3 / 8 : ℝ)⁻¹ • (y - x₀)) ?_
  · rw [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne', add_sub_cancel, add_sub_cancel, dist_eq_norm,
      ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _)] at h1
    exact h1.trans (le_of_eq (by ring))
  · rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr]
    linarith
  · rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr]
    linarith

/-- **The Evans–Krylov estimate for smooth kernels at a point** `x₀ ∈ B_{5/8}`. -/
private theorem exists_estimate_at [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hH : 0 ≤ H) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A B₀ F : ℝ), 0 ≤ F → 0 ≤ B₀ →
        (∀ i, IsSmoothJumpKernel σ lam Lam H (k i)) →
        (∀ x ∈ ball (0 : E) 1, BddBelow (range fun i ↦ f i x)) →
        (∀ x ∈ ball (0 : E) 1, |⨅ i, f i x| ≤ B₀) →
        IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) (ball 0 1) u → (∀ x, |u x| ≤ A) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        ∀ x₀ ∈ ball (0 : E) (5 / 8), IsPointwiseConcaveSol σ k f {x₀} u ∧
          ∀ h : E, |Δ_[h]^[3] u x₀| ≤ C * (A + B₀ + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨α₁, C₁, hα₁, hC₁, hhol⟩ := exists_holder_near (ι := ι) (d := d) hd hσ₀ hl hlL
  obtain ⟨γ, hγ, hE⟩ := exists_evansKrylov_ball (ι := ι) (d := d) hd hσ₀ hl hlL
  obtain ⟨L, hL, hcut⟩ := exists_cutoff (d := d)
  obtain ⟨C₃, hC₃, hfar⟩ :=
    IsSmoothJumpKernel.exists_farPotential_bounds (d := d) (Lam := Lam) hd hσ₀ hl.le hH
  set α : ℝ := min (min α₁ γ) 1 / 2
  have hmin : 0 < min (min α₁ γ) 1 := lt_min (lt_min hα₁ hγ) one_pos
  have hα : 0 < α := by positivity
  have hα2 : α < min (min α₁ γ) 1 := half_lt_self hmin
  obtain ⟨⟨hαα₁, hαγ⟩, hα1⟩ := (lt_min_iff.1 hα2).imp_left lt_min_iff.1
  obtain ⟨C₂, hC₂, hE⟩ := hE α hα hαγ (1 / 16) (by norm_num) (by norm_num)
  refine ⟨α, hα, hα1, C₂ * (C₁ + L + 1 + (1 + C₃)) + 8 * (1 + (1 / 24 : ℝ)⁻¹) ^ 3, by positivity,
    fun σ hσσ₀ hσ k f u A B₀ F hF hB₀ hk hb hfB hu huA hf1 hf2 x₀ hx₀ ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hk' := fun i ↦ (hk i).toIsJumpKernel
  have hsub : ∀ s ≤ (3 / 8 : ℝ), ball x₀ s ⊆ ball (0 : E) 1 := fun s hs y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff] at hx₀ ⊢
    linarith [norm_sub_norm_le y x₀]
  have hres : ∀ s ≤ (3 / 8 : ℝ),
      IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) (ball x₀ s) u := fun s hs ↦
    ⟨⟨hu.1.1, hu.1.2.1.mono (hsub s hs), fun x hx N hN hxN hNΩ ↦
      hu.1.2.2 x (hsub s hs hx) N hN hxN (hNΩ.trans (hsub s hs))⟩, hu.2.1,
      hu.2.2.1.mono (hsub s hs), fun x hx N hN hxN hNΩ ↦
      hu.2.2.2 x (hsub s hs hx) N hN hxN (hNΩ.trans (hsub s hs))⟩
  have h1 := hhol σ hσσ₀ hσ k f u A B₀ x₀ hB₀ hk' (fun x hx ↦ hb x (hsub _ le_rfl hx))
    (fun x hx ↦ hfB x (hsub _ le_rfl hx)) (hres _ le_rfl) huA
  obtain ⟨η, hηc, hη01, hη1, hηh⟩ := hcut x₀
  have hwh := hηh u A (C₁ * (A + B₀)) α₁ α (by positivity) hα hαα₁.le hα1.le huA h1
  set w : E → ℝ := fun x ↦ η x * u x
  set z : E → ℝ := fun x ↦ (1 - η x) * u x
  have hum := hu.1.1.aestronglyMeasurable
  have hwA : ∀ x, |w x| ≤ A := fun x ↦ by
    simp only [w, abs_mul, abs_of_nonneg (hη01 x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hη01 x).2).trans (huA x)
  have hzA : ∀ x, |z x| ≤ A := fun x ↦ by
    simp only [z, abs_mul, abs_of_nonneg (sub_nonneg.2 (hη01 x).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hη01 x).1])).trans (huA x)
  have hwm : AEStronglyMeasurable w volume := hηc.aestronglyMeasurable.mul hum
  have hzm : AEStronglyMeasurable z volume :=
    (continuous_const.sub hηc).aestronglyMeasurable.mul hum
  have hww := integrableWeighted_of_abs_le hσ0 hwm hwA
  have hzw := integrableWeighted_of_abs_le hσ0 hzm hzA
  have hz0 : ∀ y ∈ ball x₀ (1 / 8), z y = 0 := fun y hy ↦ by simp [z, hη1 y hy]
  have hwz : u = fun x ↦ w x + z x := by
    funext x
    simp only [w, z]
    ring
  have hs16 : ball x₀ (1 / 16) ⊆ ball x₀ (1 / 8) := ball_subset_ball (by norm_num)
  have hx₀16 : x₀ ∈ ball x₀ (1 / 16) := mem_ball_self (by norm_num)
  have hres16 := hres (1 / 16) (by norm_num)
  rw [hwz] at hres16
  have hsol := hres16.of_add_vanishing hd hσ0 hσ hl.le hk' isOpen_ball hww hzw
    fun x hx ↦ hz0 x (hs16 hx)
  have hzi : Integrable fun y ↦ secondDiff z x₀ y * nlKernel d σ y :=
    IsNonlocalAdmissible.integrable hd hσ0 hσ ⟨hzw, ball x₀ (1 / 16), isOpen_ball, hx₀16,
      (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ hz0 y (hs16 hy)⟩
  set A' : ℝ := C₁ * (A + B₀) + L * A + A
  have hbdd : BddBelow (range fun i ↦ f i x₀ + ∫ y, secondDiff z x₀ y * k i y) := by
    obtain ⟨b, hb⟩ := hb x₀ (hsub _ (by norm_num : (1 / 16 : ℝ) ≤ 3 / 8) hx₀16)
    refine ⟨b + -((2 - σ) * Lam * ∫ y, |secondDiff z x₀ y| * nlKernel d σ y), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact add_le_add (hb (mem_range_self i))
      (abs_le.1 ((hk' i).abs_integral_secondDiff_mul_le hσ.le hl.le hzi)).1
  have hs1 := hsub (1 / 16) (by norm_num)
  obtain ⟨g1, g2⟩ := hE σ hσσ₀ hσ k _ w A' (F + C₃ * A) x₀ (by positivity) hk' hbdd hsol
    (fun x ↦ (hwA x).trans (by
      have : 0 ≤ C₁ * (A + B₀) + L * A := by positivity
      simp only [A']
      linarith))
    (fun x y ↦ (hwh x y).trans (mul_le_mul_of_nonneg_right (by simp only [A']; linarith)
      (by positivity)))
    (fun i x hx x' hx' ↦ by
      have g3 := hf1 i x (hs1 hx) x' (hs1 hx')
      have g4 := (hfar σ hσσ₀ hσ.le (k i) z x₀ A (hk i) hzm hzA hz0).1 x hx x' hx'
      rw [abs_le] at g3 g4 ⊢
      constructor <;> linarith)
    (fun i x hx y hy hy' ↦ by
      have g3 := hf2 i x (hs1 hx) y (hs1 hy) (hs1 hy')
      have g4 := (abs_le.1 ((hfar σ hσσ₀ hσ.le (k i) z x₀ A (hk i) hzm hzA hz0).2 x hx y hy hy')).2
      simp only [secondDiff] at g3 g4 ⊢
      linarith)
  have hint : ∀ i, (∫ y, secondDiff u x₀ y * k i y) + f i x₀ =
      (∫ y, secondDiff w x₀ y * k i y) + (f i x₀ + ∫ y, secondDiff z x₀ y * k i y) := fun i ↦ by
    rw [hwz, integral_secondDiff_add (hk' i) hσ.le hl.le hwm hzm (g1.integrable x₀ hx₀16) hzi]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, fun h ↦ ?_⟩
  · rintro _ rfl
    refine ((g1.integrable _ hx₀16).add hzi).congr (.of_forall fun y ↦ ?_)
    rw [hwz]
    simp only [Pi.add_apply, secondDiff]
    ring
  · rintro _ rfl i
    rw [hint]
    exact g1.nonneg _ hx₀16 i
  · rintro _ rfl ε hε
    obtain ⟨i, hi⟩ := g1.exists_le _ hx₀16 ε hε
    exact ⟨i, by rwa [hint]⟩
  have hhσ : 0 ≤ ‖h‖ ^ (σ + α) := by positivity
  rcases lt_or_ge ‖h‖ (1 / 24) with hh | hh
  · have hm : ∀ y : E, ‖y - x₀‖ < 1 / 8 → u y = w y := fun y hy ↦ by
      simp [w, hη1 y (by rwa [mem_ball, dist_eq_norm])]
    have e : Δ_[h]^[3] u x₀ = Δ_[h]^[3] w x₀ := by
      have n0 := norm_nonneg h
      have n2 : ‖h + h‖ ≤ 2 * ‖h‖ := (norm_add_le h h).trans (by linarith)
      have n3 : ‖h + h + h‖ ≤ 3 * ‖h‖ := (norm_add_le _ h).trans (by linarith)
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff]
      rw [hm x₀ (by simp), hm (x₀ + h) (by rw [add_sub_cancel_left]; linarith),
        hm (x₀ + h + h) (by rw [add_assoc, add_sub_cancel_left]; linarith),
        hm (x₀ + h + h + h) (by
          rw [add_assoc, add_assoc, add_sub_cancel_left, ← add_assoc]; linarith)]
    rw [e]
    refine (g2 h).trans (mul_le_mul_of_nonneg_right ?_ hhσ)
    have h5 : A' + (F + C₃ * A) ≤ (C₁ + L + 1 + (1 + C₃)) * (A + B₀ + F) := by
      have : 0 ≤ C₁ * F + L * (B₀ + F) + (B₀ + F) + (A + B₀) + C₃ * (B₀ + F) := by positivity
      simp only [A']
      linarith
    have h6 : 0 ≤ 8 * (1 + (1 / 24 : ℝ)⁻¹) ^ 3 * (A + B₀ + F) := by positivity
    linarith [mul_le_mul_of_nonneg_left h5 hC₂.le]
  · refine (abs_fwdDiff_three_le_of_le (β := σ + α) huA (by norm_num) (by linarith) (by linarith) hh
      x₀).trans (mul_le_mul_of_nonneg_right ?_ hhσ)
    have h5 : 0 ≤ C₂ * (C₁ + L + 1 + (1 + C₃)) * (A + B₀ + F) := by positivity
    have h6 : 0 ≤ 8 * (1 + (1 / 24 : ℝ)⁻¹) ^ 3 * (B₀ + F) := by positivity
    linarith

/-- **The nonlocal Evans–Krylov theorem for bounded solutions and smooth kernels.** Let `u` be a
viscosity solution of `inf_i (∫ δ(u, x, y) k_i(y) dy + f_i(x)) = 0` in `B_1`, bounded by `A` on
`ℝᵈ`, with kernels comparable to `(2 − σ) |y|^{−d−σ}` and twice continuously differentiable away
from the origin with `|D k_i(y)| ≤ H |y|^{−d−σ−1}` and `|D² k_i(y)| ≤ H |y|^{−d−σ−2}`. Then, for
some `α > 0`, `u` solves the equation at every point of `B_{1/2}`, and there `(2 − σ) ∫ |δ(u, x, y)|
|y|^{−d−σ} dy ≤ C (A + B₀ + F)` and `|Δ_h³ u| ≤ C (A + B₀ + F) |h|^{σ+α}`. No regularity of `u`
outside `B_1` is assumed. The constants are uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_evansKrylov_smoothKernel [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hH : 0 ≤ H) :
    ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A B₀ F : ℝ), 0 ≤ F →
        (∀ i, IsSmoothJumpKernel σ lam Lam H (k i)) → BddBelow (range fun i ↦ f i 0) →
        |⨅ i, f i 0| ≤ B₀ →
        IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) (ball 0 1) u → (∀ x, |u x| ≤ A) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        IsPointwiseConcaveSol σ k f (ball 0 (1 / 2)) u ∧
          ∀ x ∈ ball (0 : E) (1 / 2), secondDiffSize σ u x ≤ C * (A + B₀ + F) ∧
            ∀ h : E, |Δ_[h]^[3] u x| ≤ C * (A + B₀ + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨α, hα, hα1, C₁, hC₁, hE⟩ :=
    exists_estimate_at (ι := ι) (d := d) hd hσ₀ hl hlL hH
  obtain ⟨C₂, hC₂, hsize⟩ := exists_secondDiffSize_le (d := d) hd hσ₀ hα hα1 one_pos
    (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨α, hα, 2 * C₁ + C₂, by positivity,
    fun σ hσσ₀ hσ k f u A B₀ F hF hk hb hfB hu huA hf1 hf2 ↦ ?_⟩
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans hfB
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hf0 : ∀ i, ∀ x ∈ ball (0 : E) 1, |f i x - f i 0| ≤ F := fun i x hx ↦ by
    refine (hf1 i x hx 0 (mem_ball_self one_pos)).trans (mul_le_of_le_one_right hF ?_)
    rw [sub_zero]
    exact (mem_ball_zero_iff.1 hx).le
  have h1 := hE σ hσσ₀ hσ k f u A (B₀ + F) F hF (by positivity) hk (fun x hx ↦ by
    obtain ⟨b, hb⟩ := hb
    refine ⟨b - F, ?_⟩
    rintro _ ⟨i, rfl⟩
    linarith [(abs_le.1 (hf0 i x hx)).1, hb (mem_range_self i)]) (fun x hx ↦ by
    have := abs_iInf_sub_iInf_le fun i ↦ hf0 i x hx
    linarith [abs_sub_abs_le_abs_sub (⨅ i, f i x) (⨅ i, f i 0)]) hu huA hf1 hf2
  have hle : C₁ * (A + (B₀ + F) + F) ≤ 2 * C₁ * (A + B₀ + F) := by
    have : 0 ≤ C₁ * (A + B₀) := by positivity
    linarith
  have hsub : ball (0 : E) (1 / 2) ⊆ ball 0 (5 / 8) := ball_subset_ball (by norm_num)
  refine ⟨⟨fun x hx ↦ (h1 x (hsub hx)).1.integrable x rfl,
    fun x hx ↦ (h1 x (hsub hx)).1.nonneg x rfl, fun x hx ↦ (h1 x (hsub hx)).1.exists_le x rfl⟩,
    fun x hx ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · have h2 := (hsize σ hσσ₀ hσ u x A (2 * C₁ * (A + B₀ + F)) hA (by positivity)
      hu.1.1.aestronglyMeasurable huA fun y _ z hz ↦ ((h1 z (by
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_ball_zero_iff] at hx ⊢
        linarith [norm_sub_norm_le z x])).2 y).trans
          (mul_le_mul_of_nonneg_right hle (by positivity))).2
    have : 0 ≤ C₂ * (B₀ + F) := by positivity
    linarith
  · refine ((h1 x (hsub hx)).2 h).trans (mul_le_mul_of_nonneg_right (hle.trans ?_) (by positivity))
    have : 0 ≤ C₂ * (A + B₀ + F) := by positivity
    linarith

/-- **The nonlocal Evans–Krylov theorem for bounded solutions, smooth kernels and constant terms**:
the equation `inf_i (∫ δ(u, x, y) k_i(y) dy + c_i) = 0`. -/
theorem exists_evansKrylov_smoothKernel_const [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hH : 0 ≤ H) :
    ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k : ι → E → ℝ) (c : ι → ℝ) (u : E → ℝ) (A : ℝ),
        (∀ i, IsSmoothJumpKernel σ lam Lam H (k i)) → BddBelow (range c) →
        IsNonlocalViscSol σ (concaveNonlocal k fun i _ ↦ c i) (fun _ ↦ 0) (ball 0 1) u →
        (∀ x, |u x| ≤ A) →
        IsPointwiseConcaveSol σ k (fun i _ ↦ c i) (ball 0 (1 / 2)) u ∧
          ∀ x ∈ ball (0 : E) (1 / 2), secondDiffSize σ u x ≤ C * (A + |⨅ i, c i|) ∧
            ∀ h : E, |Δ_[h]^[3] u x| ≤ C * (A + |⨅ i, c i|) * ‖h‖ ^ (σ + α) := by
  obtain ⟨α, hα, C, hC, h⟩ := exists_evansKrylov_smoothKernel (ι := ι) (d := d) hd hσ₀ hl hlL hH
  refine ⟨α, hα, C, hC, fun σ hσσ₀ hσ k c u A hk hb hsol huA ↦ ?_⟩
  simpa using h σ hσσ₀ hσ k (fun i _ ↦ c i) u A |⨅ i, c i| 0 le_rfl hk hb le_rfl hsol huA
    (by simp) (fun i x _ y _ _ ↦ by simp only [secondDiff]; linarith)

end EllipticRegularity
