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
  exact integral_congr_ae (.of_forall fun y ↦ by simp only [secondDiff]; ring)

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
  have hwu : EqOn w (fun x ↦ w x + z x) Ω := fun x hx ↦ by simp [hz0 x hx]
  have key (x : E) (hx : x ∈ Ω) (N : Set E) (hN : IsOpen N) (hxN : x ∈ N) (hNΩ : N ⊆ Ω)
      (φ : E → ℝ) (hφ : ContDiffOn ℝ 2 φ N) (hM : ∃ M, ∀ y ∈ N, |φ y| ≤ M) :
      concaveNonlocal k f (N.piecewise φ fun x ↦ w x + z x) x =
        concaveNonlocal k (fun i x ↦ f i x + ∫ y, secondDiff z x y * k i y)
          (N.piecewise φ w) x := by
    have hT := isNonlocalAdmissible_piecewise hσ0 hw hN hxN hφ hM
    have hzad : IsNonlocalAdmissible σ z x :=
      ⟨hz, Ω, hΩ, hx, (contDiffOn_const (c := (0 : ℝ))).congr hz0⟩
    have e : (N.piecewise φ fun x ↦ w x + z x) = fun y ↦ N.piecewise φ w y + z y := by
      funext y
      by_cases hy : y ∈ N <;> simp [hy]
      exact hz0 y (hNΩ hy)
    simp only [concaveNonlocal, e]
    refine iInf_congr fun i ↦ ?_
    rw [integral_secondDiff_add (hk i) hσ.le hl hT.weighted.aestronglyMeasurable
      hz.aestronglyMeasurable (hT.integrable hd hσ0 hσ) (hzad.integrable hd hσ0 hσ)]
    ring
  refine ⟨⟨hw, hu.1.2.1.congr hwu, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ ?_⟩,
    ⟨hw, hu.2.2.1.congr hwu, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ ?_⟩⟩
  · rw [← key x hx N hN hxN hNΩ φ hφ hM]
    exact hu.1.2.2 x hx N hN hxN hNΩ φ hφ hM (hφx.trans (hwu hx)) fun y hy ↦
      (hwu (hNΩ hy)).symm.trans_le (hle y hy)
  · rw [← key x hx N hN hxN hNΩ φ hφ hM]
    exact hu.2.2.2 x hx N hN hxN hNΩ φ hφ hM (hφx.trans (hwu hx)) fun y hy ↦
      (hle y hy).trans_eq (hwu (hNΩ hy))

/-- Products with a factor in `[0, 1]`. -/
private theorem abs_mul_le_of_le_one {a b c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hb : |b| ≤ c) :
    |a * b| ≤ c := by
  rw [abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hb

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
  refine ⟨L + 64, by positivity, fun x₀ ↦ ⟨fun x ↦ b (x - x₀),
    b.continuous.comp (continuous_id.sub continuous_const), fun x ↦ ⟨b.nonneg, b.le_one⟩,
    fun x hx ↦ b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]
      exact (mem_ball_iff_norm.1 hx).le), fun u A P α₁ α hP hα hαα₁ hα1 huA huh x y ↦ ?_⟩⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  rcases le_or_gt (1 / 32) ‖x - y‖ with hxy | hxy
  · -- distant points: the bound of the function
    have h1 : (1 / 32 : ℝ) ≤ ‖x - y‖ ^ α := by
      calc (1 / 32 : ℝ) ≤ (1 / 32) ^ α :=
            Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) hα1
        _ ≤ _ := by gcongr
    have h2 : 0 ≤ (P + L * A) * ‖x - y‖ ^ α := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 hA, abs_sub (b (x - x₀) * u x) (b (y - x₀) * u y),
      abs_mul_le_of_le_one (b.nonneg' (x - x₀)) b.le_one (huA x),
      abs_mul_le_of_le_one (b.nonneg' (y - x₀)) b.le_one (huA y)]
  by_cases hmem : x ∈ ball x₀ (3 / 16) ∧ y ∈ ball x₀ (3 / 16)
  · have h2 : ‖x - y‖ ^ α₁ ≤ ‖x - y‖ ^ α :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (by linarith) hα.le hαα₁
    have h3 := Real.self_le_rpow_of_le_one (norm_nonneg (x - y)) (by linarith) hα1
    have h4 : |b (x - x₀) - b (y - x₀)| ≤ L * ‖x - y‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul (x - x₀) (y - x₀)
    have h5 : 0 ≤ 64 * A * ‖x - y‖ ^ α := by positivity
    calc _ = |b (x - x₀) * (u x - u y) + (b (x - x₀) - b (y - x₀)) * u y| := by ring_nf
      _ ≤ |b (x - x₀) * (u x - u y)| + |(b (x - x₀) - b (y - x₀)) * u y| := abs_add_le _ _
      _ ≤ P * ‖x - y‖ ^ α + L * ‖x - y‖ ^ α * A := by
          refine add_le_add (abs_mul_le_of_le_one b.nonneg b.le_one
            ((huh x hmem.1 y hmem.2).trans (by gcongr))) ?_
          rw [abs_mul]
          exact mul_le_mul (h4.trans (by gcongr)) (huA y) (abs_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  · -- one point is outside `B_{3/16}(x₀)`: both values are zero
    have h1 : 5 / 32 ≤ ‖x - x₀‖ ∧ 5 / 32 ≤ ‖y - x₀‖ := by
      have h2 := abs_le.1 (abs_norm_sub_norm_le (x - x₀) (y - x₀))
      rw [sub_sub_sub_cancel_right] at h2
      rw [mem_ball_iff_norm, mem_ball_iff_norm, not_and_or, not_lt, not_lt] at hmem
      rcases hmem with h | h <;> constructor <;> linarith
    beta_reduce
    rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact h1.1),
      b.zero_of_le_dist (by rw [dist_zero_right]; exact h1.2), zero_mul, zero_mul, sub_zero,
      abs_zero]
    positivity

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
  have hmem (z : E) (hz : z ∈ ball (0 : E) 1) : x₀ + (3 / 8 : ℝ) • z ∈ ball x₀ (3 / 8) := by
    simpa only [mul_one] using add_smul_mem_ball hr x₀ hz
  have hmem' {z : E} (hz : z ∈ ball x₀ (3 / 16)) :
      (3 / 8 : ℝ)⁻¹ • (z - x₀) ∈ ball (0 : E) (1 / 2) :=
    inv_smul_sub_mem_ball hr (by rwa [show (3 / 8 : ℝ) * (1 / 2) = 3 / 16 by norm_num])
  have hrσ0 : 0 ≤ (3 / 8 : ℝ) ^ σ := by positivity
  have hI := isNonlocalElliptic_concaveNonlocal (Ω := ball (0 : E) 1)
    (f := fun i z ↦ (3 / 8 : ℝ) ^ σ * f i (x₀ + (3 / 8 : ℝ) • z)) hd hσ0 hσ hl.le hlL
    (fun i ↦ (hk i).comp_smul hr) fun z hz ↦ by
      obtain ⟨b, hb⟩ := hb _ (hmem z hz)
      exact ⟨(3 / 8 : ℝ) ^ σ * b, forall_mem_range.2 fun i ↦
        mul_le_mul_of_nonneg_left (hb (mem_range_self i)) hrσ0⟩
  have h1 := h σ hσσ₀ hσ _ _ _ S A hS hI (hu.comp_affine_concaveNonlocal hσ0.le x₀ hr hmem)
    (fun z hz ↦ by
      rw [concaveNonlocal_zero, zero_sub, abs_neg, ← Real.mul_iInf_of_nonneg hrσ0]
      exact abs_mul_le_of_le_one hrσ0 (Real.rpow_le_one hr.le (by norm_num) hσ0.le)
        (hfS _ (hmem z hz)))
    (fun z ↦ huA _) _ (hmem' hx) _ (hmem' hy)
  rw [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne', add_sub_cancel, add_sub_cancel, dist_eq_norm,
    ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _)] at h1
  exact h1.trans_eq (by ring)

/-- Iterated differences with the step `h` at `x₀` only depend on the function in a ball of radius
larger than `n |h|`. -/
private theorem fwdDiff_iter_eq_of_eqOn_ball {v : E → ℝ} {x₀ h : E} {r : ℝ} (n : ℕ)
    (huv : EqOn u v (ball x₀ r)) (hh : n * ‖h‖ < r) : Δ_[h]^[n] u x₀ = Δ_[h]^[n] v x₀ := by
  simp only [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast Finset.mem_range_succ_iff.1 hj
  rw [huv (mem_ball_iff_norm.2 ?_)]
  rw [add_sub_cancel_left]
  exact (norm_nsmul_le.trans (by gcongr)).trans_lt hh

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
  obtain ⟨α, hα, hα2⟩ := exists_between (lt_min (lt_min hα₁ hγ) one_pos)
  obtain ⟨⟨hαα₁, hαγ⟩, hα1⟩ := (lt_min_iff.1 hα2).imp_left lt_min_iff.1
  obtain ⟨C₂, hC₂, hE⟩ := hE α hα hαγ (1 / 16) (by norm_num) (by norm_num)
  refine ⟨α, hα, hα1, C₂ * (C₁ + L + 1 + (1 + C₃)) + 8 * (1 + (1 / 24 : ℝ)⁻¹) ^ 3, by positivity,
    fun σ hσσ₀ hσ k f u A B₀ F hF hB₀ hk hb hfB hu huA hf1 hf2 x₀ hx₀ ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hk' := fun i ↦ (hk i).toIsJumpKernel
  have hsub {s : ℝ} (hs : s ≤ 3 / 8) : ball x₀ s ⊆ ball 0 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith [mem_ball_zero_iff.1 hx₀])
  have h1 := hhol σ hσσ₀ hσ k f u A B₀ x₀ hB₀ hk' (fun x hx ↦ hb x (hsub le_rfl hx))
    (fun x hx ↦ hfB x (hsub le_rfl hx)) (hu.mono (hsub le_rfl)) huA
  -- the decomposition `u = w + z` with a cutoff function
  obtain ⟨η, hηc, hη01, hη1, hηh⟩ := hcut x₀
  have hwh := hηh u A (C₁ * (A + B₀)) α₁ α (by positivity) hα hαα₁.le hα1.le huA h1
  set w : E → ℝ := fun x ↦ η x * u x
  set z : E → ℝ := fun x ↦ (1 - η x) * u x
  have hwA (x : E) : |w x| ≤ A := abs_mul_le_of_le_one (hη01 x).1 (hη01 x).2 (huA x)
  have hzA (x : E) : |z x| ≤ A := abs_mul_le_of_le_one (sub_nonneg.2 (hη01 x).2)
    (sub_le_self _ (hη01 x).1) (huA x)
  have hwm : AEStronglyMeasurable w volume :=
    hηc.aestronglyMeasurable.mul hu.1.1.aestronglyMeasurable
  have hzm : AEStronglyMeasurable z volume :=
    (continuous_const.sub hηc).aestronglyMeasurable.mul hu.1.1.aestronglyMeasurable
  have hzw := integrableWeighted_of_bounded hσ0 hzm hzA
  have hz0 : ∀ y ∈ ball x₀ (1 / 8), z y = 0 := fun y hy ↦ by simp [z, hη1 y hy]
  have hwz : u = fun x ↦ w x + z x := by
    funext x
    simp only [w, z]
    ring
  have hs16 : ball x₀ (1 / 16) ⊆ ball x₀ (1 / 8) := ball_subset_ball (by norm_num)
  have hx₀16 : x₀ ∈ ball x₀ (1 / 16) := mem_ball_self (by norm_num)
  have hs1 : ball x₀ (1 / 16) ⊆ ball 0 1 := hsub (by norm_num)
  have hsol := IsNonlocalViscSol.of_add_vanishing hd hσ0 hσ hl.le hk' isOpen_ball
    (integrableWeighted_of_bounded hσ0 hwm hwA) hzw (fun x hx ↦ hz0 x (hs16 hx))
    (hwz ▸ hu.mono hs1)
  have hzi : Integrable fun y ↦ secondDiff z x₀ y * nlKernel d σ y :=
    IsNonlocalAdmissible.integrable hd hσ0 hσ ⟨hzw, ball x₀ (1 / 16), isOpen_ball, hx₀16,
      (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ hz0 y (hs16 hy)⟩
  have hbdd : BddBelow (range fun i ↦ f i x₀ + ∫ y, secondDiff z x₀ y * k i y) := by
    obtain ⟨b, hb⟩ := hb x₀ (hs1 hx₀16)
    exact ⟨_, forall_mem_range.2 fun i ↦ add_le_add (hb (mem_range_self i))
      (abs_le.1 ((hk' i).abs_integral_secondDiff_mul_le hσ.le hl.le hzi)).1⟩
  have hA' : 0 ≤ C₁ * (A + B₀) + L * A := by positivity
  obtain ⟨g1, g2⟩ := hE σ hσσ₀ hσ k _ w (C₁ * (A + B₀) + L * A + A) (F + C₃ * A) x₀ (by positivity)
    hk' hbdd hsol (fun x ↦ (hwA x).trans (le_add_of_nonneg_left hA'))
    (fun x y ↦ (hwh x y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) (by positivity)))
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
  have hint (i : ι) : (∫ y, secondDiff u x₀ y * k i y) + f i x₀ =
      (∫ y, secondDiff w x₀ y * k i y) + (f i x₀ + ∫ y, secondDiff z x₀ y * k i y) := by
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
  have h6 : 0 ≤ 8 * (1 + (1 / 24 : ℝ)⁻¹) ^ 3 * (A + B₀ + F) := by positivity
  rcases lt_or_ge ‖h‖ (1 / 24) with hh | hh
  · rw [fwdDiff_iter_eq_of_eqOn_ball 3 (fun y hy ↦ by simp [w, hη1 y hy] :
      EqOn u w (ball x₀ (1 / 8))) (by push_cast; linarith)]
    refine (g2 h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h5 : C₁ * (A + B₀) + L * A + A + (F + C₃ * A) ≤
        (C₁ + L + 1 + (1 + C₃)) * (A + B₀ + F) := by
      have : 0 ≤ C₁ * F + L * (B₀ + F) + (B₀ + F) + (A + B₀) + C₃ * (B₀ + F) := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_left h5 hC₂.le]
  · refine (abs_fwdDiff_three_le_of_le (β := σ + α) huA (by norm_num) (by linarith) (by linarith) hh
      x₀).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h5 : 0 ≤ C₂ * (C₁ + L + 1 + (1 + C₃)) * (A + B₀ + F) := by positivity
    have h7 : 0 ≤ 8 * (1 + (1 / 24 : ℝ)⁻¹) ^ 3 * (B₀ + F) := by positivity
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
  have hb := fun x (hx : x ∈ ball (0 : E) 1) ↦ bddBelow_and_abs_iInf_le_of_lipschitz hF hf1 hb hx
  have h1 (x : E) (hx : x ∈ ball (0 : E) (5 / 8)) : IsPointwiseConcaveSol σ k f {x} u ∧
      ∀ h : E, |Δ_[h]^[3] u x| ≤ 2 * C₁ * (A + B₀ + F) * ‖h‖ ^ (σ + α) := by
    have h2 := hE σ hσσ₀ hσ k f u A (B₀ + F) F hF (by positivity) hk (fun x hx ↦ (hb x hx).1)
      (fun x hx ↦ (hb x hx).2.trans (by gcongr)) hu huA hf1 hf2 x hx
    refine ⟨h2.1, fun h ↦ (h2.2 h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    have : 0 ≤ C₁ * (A + B₀) := by positivity
    linarith
  have hsub : ball (0 : E) (1 / 2) ⊆ ball 0 (5 / 8) := ball_subset_ball (by norm_num)
  refine ⟨⟨fun x hx ↦ (h1 x (hsub hx)).1.integrable x rfl,
    fun x hx ↦ (h1 x (hsub hx)).1.nonneg x rfl, fun x hx ↦ (h1 x (hsub hx)).1.exists_le x rfl⟩,
    fun x hx ↦ ⟨?_, fun h ↦ ((h1 x (hsub hx)).2 h).trans ?_⟩⟩
  · have hxs : ball x (1 / 8) ⊆ ball 0 (5 / 8) :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith [mem_ball_zero_iff.1 hx])
    have h2 := (hsize σ hσσ₀ hσ u x A (2 * C₁ * (A + B₀ + F)) hA (by positivity)
      hu.1.1.aestronglyMeasurable huA fun y _ z hz ↦ (h1 z (hxs hz)).2 y).2
    have : 0 ≤ C₂ * (B₀ + F) := by positivity
    linarith
  · gcongr
    exact le_add_of_nonneg_right hC₂.le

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
