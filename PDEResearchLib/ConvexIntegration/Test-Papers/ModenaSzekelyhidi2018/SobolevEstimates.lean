import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.EstimatesTools
import PDEResearchLib.ConvexIntegration.Library.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies

/-!
# The `W^{1,p̃}` estimates of the perturbations (Lemmas 4.7–4.8 of Modena–Székelyhidi)

For a real exponent `p̃ ≥ 1` we bound the `W^{1,p̃}(𝕋^d)` norm
`w1pNorm p̃ v = ‖v‖_{L^{p̃}} + Σᵢ ‖∂ᵢ v‖_{L^{p̃}}` of the perturbations `w(t)` and `w_c(t)`:

* `Setup.w1pNorm_w_le`:  `‖w(t)‖_{W^{1,p̃}} ≤ C₁ K A + C₂ K λ B`,
* `Setup.w1pNorm_wc_le`: `‖w_c(t)‖_{W^{1,p̃}} ≤ C₃ K A + C₄ K (A + B)`,

where `A = μ^{b − (d−1)/p̃} c_{p̃}` and `B = μ^{b + 1 − (d−1)/p̃} c'_{p̃}` are the `L^{p̃}` norms of
the
Mikado block `(W^j_μ)ⱼ` and of its derivatives (`Setup.A`, `Setup.B`), `K` is a uniform bound on the
slow coefficients `cWⱼ` (resp. on `‖∂ⱼ cWⱼ‖_{C²}`) and the constants `Cᵢ` depend only on `d, η`.
Under condition (12) of the paper both exponents of `μ` are negative, so for fixed `λ` the
right-hand
sides tend to `0` as `μ → ∞`.

We also record the elementary facts `w1pNorm_zero`, `w1pNorm_add_le` and `Setup.u₁_sub_u₀`.
-/

open MeasureTheory Set Torus Filter Topology
open scoped ContDiff ENNReal

namespace Torus

variable {ι : Type*} [Fintype ι]

end Torus

namespace ConvexIntegration

/-! ### Elementary facts on `w1pNorm` -/

section w1pNorm

variable {d : ℕ}

end w1pNorm

namespace ModenaSzekelyhidi.Setup

variable {n : ℕ} (S : Setup n)

theorem u₁_sub_u₀ (t : ℝ) : (fun x => S.u₁ t x - S.u₀ t x) = fun x => S.w t x + S.wc t x := by
  funext x; simp only [u₁]; abel

/-! ### Uniform bounds on the slow coefficients -/

theorem exists_bound_cW_pd : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x,
    |S.cW j t x| ≤ K ∧ ∀ i, |pd i (S.cW j t) x| ≤ K := by
  choose C hC using fun j => (S.cW_smooth j).exists_bound_nonneg 0 1
  choose D hD using fun j i => ((S.cW_smooth j).pd i).exists_bound_nonneg 0 1
  refine ⟨∑ j, C j + ∑ j, ∑ i, D j i, add_nonneg (Finset.sum_nonneg fun j _ => (hC j).1)
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hD j i).1), fun t ht j x => ?_⟩
  have hCj : C j ≤ ∑ j, C j + ∑ j, ∑ i, D j i :=
    le_add_of_le_of_nonneg (Finset.single_le_sum (fun j _ => (hC j).1) (Finset.mem_univ j))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hD j i).1)
  refine ⟨((hC j).2 t ht x).trans hCj, fun i => ?_⟩
  have hDji : D j i ≤ ∑ j, C j + ∑ j, ∑ i, D j i :=
    le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ => (hC j).1)
      ((Finset.single_le_sum (fun i _ => (hD j i).1) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun j => ∑ i, D j i)
          (fun j _ => Finset.sum_nonneg fun i _ => (hD j i).1) (Finset.mem_univ j)))
  exact (((hD j i).2 t ht x)).trans hDji

theorem exists_bound_c2Norm_pd_cW : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j,
    c2Norm (pd j (S.cW j t)) ≤ K := by
  choose C hC using fun j => (S.pd_cW_smooth j).exists_bound_nonneg 0 1
  choose D hD using fun j i => ((S.pd_cW_smooth j).pd i).exists_bound_nonneg 0 1
  choose E hE using fun j i k => (((S.pd_cW_smooth j).pd k).pd i).exists_bound_nonneg 0 1
  set Kj : Fin (n + 1) → ℝ := fun j => C j + ∑ i, D j i + ∑ i, ∑ k, E j i k with hKj
  have hKj0 : ∀ j, 0 ≤ Kj j := fun j => add_nonneg (add_nonneg (hC j).1
    (Finset.sum_nonneg fun i _ => (hD j i).1))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => (hE j i k).1)
  refine ⟨∑ j, Kj j, Finset.sum_nonneg fun j _ => hKj0 j, fun t ht j => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => hKj0 j) (Finset.mem_univ j))
  simp only [hKj, c2Norm, c1Norm]
  gcongr with i _ i _ k _
  · exact supNorm_le ((hC j).1) (fun x => (hC j).2 t ht x)
  · exact supNorm_le ((hD j i).1) (fun x => (hD j i).2 t ht x)
  · exact supNorm_le ((hE j i k).1) (fun x => (hE j i k).2 t ht x)

/-! ### The `L^{p̃}` sizes of the building blocks -/

/-- `A = μ^{b − (d−1)/p̃} c_{p̃} = ‖(W^j_μ)ⱼ‖_{L^{p̃}}`. -/
noncomputable def A (pt : ℝ) : ℝ := S.μ ^ (S.b - (n : ℝ) / pt) * S.cr pt

/-- `B = μ^{b + 1 − (d−1)/p̃} c'_{p̃} = ‖∂ᵢ (W^j_μ)ⱼ‖_{L^{p̃}}` (`i ≠ j`). -/
noncomputable def B (pt : ℝ) : ℝ := S.μ ^ (S.b + 1 - (n : ℝ) / pt) * S.cr' pt

theorem A_nonneg (pt : ℝ) : 0 ≤ S.A pt :=
  mul_nonneg (Real.rpow_nonneg S.μ_pos.le _) (S.cr_nonneg pt)

theorem B_nonneg (pt : ℝ) : 0 ≤ S.B pt :=
  mul_nonneg (Real.rpow_nonneg S.μ_pos.le _) (S.cr'_nonneg pt)

section bounds

variable {pt : ℝ} (hpt : 1 ≤ pt)
include hpt

theorem eLpNorm_gWlam_le_A (j : Fin (n + 1)) :
    eLpNorm (fun x => S.gW j ((S.lam : ℝ) • x)) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.A pt) :=
  (S.eLpNorm_gWlam_eq_rpow hpt j).le

theorem eLpNorm_gW_le_A (j : Fin (n + 1)) :
    eLpNorm (S.gW j) (ENNReal.ofReal pt) (vol (Fin (n + 1))) ≤ ENNReal.ofReal (S.A pt) :=
  (S.eLpNorm_gW_eq_rpow hpt j).le

theorem eLpNorm_pd_gW_le_B (i j : Fin (n + 1)) :
    eLpNorm (pd i (S.gW j)) (ENNReal.ofReal pt) (vol (Fin (n + 1))) ≤ ENNReal.ofReal (S.B pt) := by
  by_cases hij : i = j
  · subst hij
    rw [S.pd_gW_self i, eLpNorm_zero]
    exact bot_le
  · exact (S.eLpNorm_pd_gW_of_ne hij hpt).le

theorem eLpNorm_pd_gWlam_le_B (i j : Fin (n + 1)) :
    eLpNorm (fun x => pd i (S.gW j) ((S.lam : ℝ) • x)) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.B pt) := by
  rw [eLpNorm_nsmul ((S.gW_periodic j).pd i) S.lam_ne ENNReal.ofReal_ne_top]
  exact S.eLpNorm_pd_gW_le_B hpt i j

end bounds

/-! ### `W^{1,p̃}` bound for `w` -/

theorem w_apply' (t : ℝ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    S.w t x k = S.η⁻¹ * (S.cW k t x * S.gW k ((S.lam : ℝ) • x)) := by
  simp [w, Wlam_eq, unitVec_apply, Finset.sum_apply]

theorem w_coord_eq (t : ℝ) (k : Fin (n + 1)) :
    (fun y => S.w t y k) = S.η⁻¹ • (S.cW k t * fun y => S.gW k ((S.lam : ℝ) • y)) := by
  funext y; simp [w_apply']

theorem cW_differentiable (j : Fin (n + 1)) (t : ℝ) : Differentiable ℝ (S.cW j t) :=
  ((S.cW_smooth j).contDiff_slice t).differentiable (by simp)

theorem gWlam_differentiable (j : Fin (n + 1)) :
    Differentiable ℝ fun y => S.gW j ((S.lam : ℝ) • y) :=
  (S.gWlam_contDiff j).differentiable (by simp)

theorem pd_w_coord (t : ℝ) (i k : Fin (n + 1)) :
    pd i (fun y => S.w t y k) = fun x => S.η⁻¹ * (pd i (S.cW k t) x * S.gW k ((S.lam : ℝ) • x)
      + S.cW k t x * ((S.lam : ℝ) * pd i (S.gW k) ((S.lam : ℝ) • x))) := by
  rw [w_coord_eq, pd_const_smul ((S.cW_differentiable k t).mul (S.gWlam_differentiable k)) _ i,
    pd_mul (S.cW_differentiable k t) (S.gWlam_differentiable k) i, pd_comp_const_smul]
  funext x
  simp [smul_eq_mul]

theorem η_inv_nonneg : 0 ≤ S.η⁻¹ := inv_nonneg.2 S.η_pos.le

section w

variable {pt : ℝ} (hpt : 1 ≤ pt) {K : ℝ} (hK0 : 0 ≤ K)
include hpt hK0

/-- A single component of `w(t)`. -/
theorem eLpNorm_w_coord_le {t : ℝ} (hK : ∀ j x, |S.cW j t x| ≤ K) (k : Fin (n + 1)) :
    eLpNorm (fun y => S.w t y k) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * K * S.A pt) := by
  rw [w_coord_eq, eLpNorm_const_smul, Real.enorm_eq_ofReal S.η_inv_nonneg,
    ENNReal.ofReal_mul (mul_nonneg S.η_inv_nonneg hK0), ENNReal.ofReal_mul S.η_inv_nonneg,
    mul_assoc]
  gcongr
  exact (Torus.eLpNorm_mul_le_of_abs_le ((S.cW_smooth k).periodic t)
    ((S.cW_smooth k).continuous_slice t) hK0 (hK k) _).trans
    (mul_le_mul' le_rfl (S.eLpNorm_gWlam_le_A hpt k))

theorem eLpNorm_w_le_pt {t : ℝ} (hK : ∀ j x, |S.cW j t x| ≤ K) :
    eLpNorm (S.w t) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * K * S.A pt) := by
  have hpt' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pt := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt
  calc eLpNorm (S.w t) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ∑ k, eLpNorm (fun x => S.w t x k) (ENNReal.ofReal pt) (vol (Fin (n + 1))) :=
        Torus.eLpNorm_le_sum_eLpNorm_apply (S.w_smooth.continuous_slice t) hpt'
    _ ≤ ∑ _k : Fin (n + 1), ENNReal.ofReal (S.η⁻¹ * K * S.A pt) :=
        Finset.sum_le_sum fun k _ => S.eLpNorm_w_coord_le hpt hK0 hK k
    _ = ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * K * S.A pt) := by
        rw [Torus.sum_const_ofReal]; congr 1; push_cast; ring

/-- A single component of `∂ᵢ w(t)`. -/
theorem eLpNorm_pd_w_coord_le {t : ℝ}
    (hK : ∀ j x, |S.cW j t x| ≤ K ∧ ∀ i, |pd i (S.cW j t) x| ≤ K) (i k : Fin (n + 1)) :
    eLpNorm (pd i fun y => S.w t y k) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * K * (S.A pt + S.lam * S.B pt)) := by
  have hpt' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pt := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt
  rw [pd_w_coord]
  have hcW := (S.cW_smooth k).continuous_slice t
  have hpdcW : Continuous (pd i (S.cW k t)) :=
    continuous_pd ((S.cW_smooth k).contDiff_slice t) (by exact_mod_cast le_top) i
  have hg : Continuous fun x => S.gW k ((S.lam : ℝ) • x) := (S.gWlam_contDiff k).continuous
  have hpdg : Continuous fun x => pd i (S.gW k) ((S.lam : ℝ) • x) :=
    (continuous_pd (S.gW_contDiff k) (by exact_mod_cast le_top) i).comp (continuous_const_smul _)
  set F₁ : (Fin (n + 1) → ℝ) → ℝ := fun x => pd i (S.cW k t) x * S.gW k ((S.lam : ℝ) • x) with hF₁
  set F₂ : (Fin (n + 1) → ℝ) → ℝ :=
    fun x => S.cW k t x * ((S.lam : ℝ) * pd i (S.gW k) ((S.lam : ℝ) • x)) with hF₂
  have h1 : eLpNorm F₁ (ENNReal.ofReal pt) (vol (Fin (n + 1))) ≤ ENNReal.ofReal (K * S.A pt) := by
    rw [ENNReal.ofReal_mul hK0]
    exact (Torus.eLpNorm_mul_le_of_abs_le (((S.cW_smooth k).periodic t).pd i) hpdcW hK0
      (fun x => (hK k x).2 i) _).trans (mul_le_mul' le_rfl (S.eLpNorm_gWlam_le_A hpt k))
  have h2 : eLpNorm F₂ (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (K * (S.lam * S.B pt)) := by
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (Torus.eLpNorm_mul_le_of_abs_le ((S.cW_smooth k).periodic t) hcW hK0
      (fun x => (hK k x).1) _).trans (mul_le_mul' le_rfl ?_)
    have : (fun x => (S.lam : ℝ) * pd i (S.gW k) ((S.lam : ℝ) • x))
        = (S.lam : ℝ) • fun x => pd i (S.gW k) ((S.lam : ℝ) • x) := by funext x; simp
    rw [this, eLpNorm_const_smul, Real.enorm_natCast]
    exact mul_le_mul' le_rfl (S.eLpNorm_pd_gWlam_le_B hpt i k)
  have hsum : (fun x => S.η⁻¹ * (F₁ x + F₂ x)) = S.η⁻¹ • (F₁ + F₂) := by funext x; simp
  calc eLpNorm (fun x => S.η⁻¹ * (F₁ x + F₂ x)) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      = ENNReal.ofReal S.η⁻¹ * eLpNorm (F₁ + F₂) (ENNReal.ofReal pt) (vol (Fin (n + 1))) := by
        rw [hsum, eLpNorm_const_smul, Real.enorm_eq_ofReal S.η_inv_nonneg]
    _ ≤ ENNReal.ofReal S.η⁻¹
          * (ENNReal.ofReal (K * S.A pt) + ENNReal.ofReal (K * (S.lam * S.B pt))) := by
        gcongr
        exact (eLpNorm_add_le (hpdcW.mul hg).aestronglyMeasurable
          (hcW.mul (continuous_const.mul hpdg)).aestronglyMeasurable hpt').trans (add_le_add h1 h2)
    _ = ENNReal.ofReal (S.η⁻¹ * K * (S.A pt + S.lam * S.B pt)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hK0 (S.A_nonneg pt))
          (mul_nonneg hK0 (mul_nonneg (Nat.cast_nonneg _) (S.B_nonneg pt))),
          ← ENNReal.ofReal_mul S.η_inv_nonneg]
        congr 1; ring

theorem eLpNorm_pd_w_le_pt {t : ℝ}
    (hK : ∀ j x, |S.cW j t x| ≤ K ∧ ∀ i, |pd i (S.cW j t) x| ≤ K) (i : Fin (n + 1)) :
    eLpNorm (pd i (S.w t)) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * K * (S.A pt + S.lam * S.B pt)) := by
  have hpt' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pt := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt
  have hdiff : Differentiable ℝ (S.w t) := (S.w_smooth.contDiff_slice t).differentiable (by simp)
  have hcont : Continuous (pd i (S.w t)) :=
    continuous_pd (S.w_smooth.contDiff_slice t) (by exact_mod_cast le_top) i
  calc eLpNorm (pd i (S.w t)) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ∑ k, eLpNorm (fun x => pd i (S.w t) x k) (ENNReal.ofReal pt) (vol (Fin (n + 1))) :=
        Torus.eLpNorm_le_sum_eLpNorm_apply hcont hpt'
    _ = ∑ k, eLpNorm (pd i fun y => S.w t y k) (ENNReal.ofReal pt) (vol (Fin (n + 1))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; funext x; exact Torus.pd_apply_coord hdiff i k x
    _ ≤ ∑ _k : Fin (n + 1), ENNReal.ofReal (S.η⁻¹ * K * (S.A pt + S.lam * S.B pt)) :=
        Finset.sum_le_sum fun k _ => S.eLpNorm_pd_w_coord_le hpt hK0 hK i k
    _ = ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * K * (S.A pt + S.lam * S.B pt)) := by
        rw [Torus.sum_const_ofReal]; congr 1; push_cast; ring

/-- **Lemma 4.7**: `‖w(t)‖_{W^{1,p̃}} ≤ η⁻¹ d (1 + d) K A + η⁻¹ d² K λ B`. -/
theorem w1pNorm_w_le
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x, |S.cW j t x| ≤ K ∧ ∀ i, |pd i (S.cW j t) x| ≤ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    w1pNorm (ENNReal.ofReal pt) (S.w t)
      ≤ S.η⁻¹ * ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)) * K * (S.μ ^ (S.b - (n : ℝ) / pt) * S.cr pt)
        + S.η⁻¹ * ((n : ℝ) + 1) ^ 2 * K * S.lam
          * (S.μ ^ (S.b + 1 - (n : ℝ) / pt) * S.cr' pt) := by
  have hA := S.A_nonneg pt
  have hB := S.B_nonneg pt
  have hη := S.η_inv_nonneg
  have h := w1pNorm_le_of_le (p := ENNReal.ofReal pt) (v := S.w t)
    (mul_nonneg (mul_nonneg (mul_nonneg hη (by positivity)) hK0) hA)
    (mul_nonneg (mul_nonneg (mul_nonneg hη (by positivity)) hK0)
      (add_nonneg hA (mul_nonneg (Nat.cast_nonneg _) hB)))
    (S.eLpNorm_w_le_pt hpt hK0 fun j x => (hK t ht j x).1)
    (S.eLpNorm_pd_w_le_pt hpt hK0 (hK t ht))
  refine h.trans (le_of_eq ?_)
  show _ = S.η⁻¹ * ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)) * K * S.A pt
    + S.η⁻¹ * ((n : ℝ) + 1) ^ 2 * K * S.lam * S.B pt
  push_cast
  ring

end w

/-! ### `W^{1,p̃}` bound for `w_c` -/

/-- The `j`-th summand of `w_c`, as a scalar function of the `k`-th component. -/
theorem wc_apply' (t : ℝ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    S.wc t x k = -(S.η⁻¹) * ∑ j, bilinearAntidiv (pd j (S.cW j t))
      (fun y => S.gW j ((S.lam : ℝ) • y)) x k := by
  simp [wc, Finset.sum_apply]

theorem wc_coord_eq (t : ℝ) (k : Fin (n + 1)) :
    (fun y => S.wc t y k) = (-(S.η⁻¹)) • fun y => ∑ j, (fun y => bilinearAntidiv (pd j (S.cW j t))
      (fun z => S.gW j ((S.lam : ℝ) • z)) y k) y := by
  funext y; simp [wc_apply']

theorem pd_cW_contDiff (j : Fin (n + 1)) (t : ℝ) : ContDiff ℝ ∞ (pd j (S.cW j t)) :=
  contDiff_pd_smooth ((S.cW_smooth j).contDiff_slice t) j

theorem bilinear_coord_contDiff (t : ℝ) (j k : Fin (n + 1)) :
    ContDiff ℝ ∞ fun y => bilinearAntidiv (pd j (S.cW j t))
      (fun z => S.gW j ((S.lam : ℝ) • z)) y k :=
  contDiff_coord (contDiff_bilinearAntidiv_smooth (S.pd_cW_contDiff j t) (S.gWlam_contDiff j)) k

section wc

variable {pt : ℝ} (hpt : 1 ≤ pt) {K : ℝ} (hK0 : 0 ≤ K)
include hpt hK0

theorem eLpNorm_wc_coord_le {t : ℝ} (hK : ∀ j, c2Norm (pd j (S.cW j t)) ≤ K) (k : Fin (n + 1)) :
    eLpNorm (fun y => S.wc t y k) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * (4 * K) * S.A pt) := by
  have hpt' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pt := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt
  have hlam : (S.lam : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 S.lam_ne)
  rw [wc_coord_eq, eLpNorm_const_smul, enorm_neg, Real.enorm_eq_ofReal S.η_inv_nonneg]
  calc ENNReal.ofReal S.η⁻¹ * eLpNorm (fun y => ∑ j, (fun y => bilinearAntidiv (pd j (S.cW j t))
        (fun z => S.gW j ((S.lam : ℝ) • z)) y k) y) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal S.η⁻¹ * ∑ j, eLpNorm (fun y => bilinearAntidiv (pd j (S.cW j t))
        (fun z => S.gW j ((S.lam : ℝ) • z)) y k) (ENNReal.ofReal pt) (vol (Fin (n + 1))) := by
        gcongr
        exact Torus.eLpNorm_fun_sum_le _ (fun j _ => (S.bilinear_coord_contDiff t j k).continuous)
          hpt'
    _ ≤ ENNReal.ofReal S.η⁻¹
          * ∑ _j : Fin (n + 1), ENNReal.ofReal (4 * K) * ENNReal.ofReal (S.A pt) := by
        gcongr with j _
        calc eLpNorm (fun y => bilinearAntidiv (pd j (S.cW j t))
              (fun z => S.gW j ((S.lam : ℝ) • z)) y k) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal (4 * c1Norm (pd j (S.cW j t)))
              * ((S.lam : ℝ≥0∞)⁻¹ * eLpNorm (S.gW j) (ENNReal.ofReal pt) (vol (Fin (n + 1)))) :=
              Torus.eLpNorm_bilinearAntidiv_nsmul_le ((S.pd_cW_smooth j).periodic t)
                ((S.pd_cW_contDiff j t).of_le (by exact_mod_cast le_top)) (S.gW_periodic j)
                (S.gW_contDiff j).continuous hpt' ENNReal.ofReal_ne_top S.lam_ne k
          _ ≤ ENNReal.ofReal (4 * K) * (1 * ENNReal.ofReal (S.A pt)) := by
              gcongr
              · linarith [c1Norm_le_c2Norm (pd j (S.cW j t)), hK j]
              · exact S.eLpNorm_gW_le_A hpt j
          _ = ENNReal.ofReal (4 * K) * ENNReal.ofReal (S.A pt) := by rw [one_mul]
    _ = ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * (4 * K) * S.A pt) := by
        rw [← ENNReal.ofReal_mul (by positivity), Torus.sum_const_ofReal,
          ← ENNReal.ofReal_mul S.η_inv_nonneg]
        congr 1; push_cast; ring

theorem eLpNorm_wc_le_pt {t : ℝ} (hK : ∀ j, c2Norm (pd j (S.cW j t)) ≤ K) :
    eLpNorm (S.wc t) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) ^ 2 * (4 * K) * S.A pt) := by
  have hpt' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pt := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt
  calc eLpNorm (S.wc t) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ∑ k, eLpNorm (fun x => S.wc t x k) (ENNReal.ofReal pt) (vol (Fin (n + 1))) :=
        Torus.eLpNorm_le_sum_eLpNorm_apply (S.wc_smooth.continuous_slice t) hpt'
    _ ≤ ∑ _k : Fin (n + 1), ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * (4 * K) * S.A pt) :=
        Finset.sum_le_sum fun k _ => S.eLpNorm_wc_coord_le hpt hK0 hK k
    _ = ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) ^ 2 * (4 * K) * S.A pt) := by
        rw [Torus.sum_const_ofReal]; congr 1; push_cast; ring

theorem eLpNorm_pd_wc_coord_le {t : ℝ} (hK : ∀ j, c2Norm (pd j (S.cW j t)) ≤ K)
    (i k : Fin (n + 1)) :
    eLpNorm (pd i fun y => S.wc t y k) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * (16 * K) * (S.A pt + S.B pt)) := by
  have hpt' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pt := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt
  have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), Differentiable ℝ fun y =>
      bilinearAntidiv (pd j (S.cW j t)) (fun z => S.gW j ((S.lam : ℝ) • z)) y k :=
    fun j _ => (S.bilinear_coord_contDiff t j k).differentiable (by simp)
  rw [wc_coord_eq, pd_const_smul (Differentiable.fun_sum hdiff) _ i, pd_sum _ hdiff i,
    eLpNorm_const_smul, enorm_neg, Real.enorm_eq_ofReal S.η_inv_nonneg]
  calc ENNReal.ofReal S.η⁻¹ * eLpNorm (fun x => ∑ j, pd i (fun y => bilinearAntidiv
        (pd j (S.cW j t)) (fun z => S.gW j ((S.lam : ℝ) • z)) y k) x) (ENNReal.ofReal pt)
        (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal S.η⁻¹ * ∑ j, eLpNorm (pd i (fun y => bilinearAntidiv
        (pd j (S.cW j t)) (fun z => S.gW j ((S.lam : ℝ) • z)) y k)) (ENNReal.ofReal pt)
        (vol (Fin (n + 1))) := by
        gcongr
        exact Torus.eLpNorm_fun_sum_le _ (fun j _ =>
          continuous_pd (S.bilinear_coord_contDiff t j k) (by exact_mod_cast le_top) i) hpt'
    _ ≤ ENNReal.ofReal S.η⁻¹ * ∑ _j : Fin (n + 1),
          ENNReal.ofReal (16 * K) * (ENNReal.ofReal (S.A pt) + ENNReal.ofReal (S.B pt)) := by
        gcongr with j _
        calc eLpNorm (pd i (fun y => bilinearAntidiv (pd j (S.cW j t))
              (fun z => S.gW j ((S.lam : ℝ) • z)) y k)) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal (16 * c2Norm (pd j (S.cW j t)))
              * (eLpNorm (S.gW j) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
                + eLpNorm (pd i (S.gW j)) (ENNReal.ofReal pt) (vol (Fin (n + 1)))) :=
              Torus.eLpNorm_pd_bilinearAntidiv_nsmul_le ((S.pd_cW_smooth j).periodic t)
                ((S.pd_cW_contDiff j t).of_le (WithTop.coe_le_coe.2 le_top)) (S.gW_periodic j)
                ((S.gW_contDiff j).of_le (by exact_mod_cast le_top)) hpt' ENNReal.ofReal_ne_top
                S.lam_ne i k
          _ ≤ ENNReal.ofReal (16 * K) * (ENNReal.ofReal (S.A pt) + ENNReal.ofReal (S.B pt)) := by
              gcongr
              · exact hK j
              · exact S.eLpNorm_gW_le_A hpt j
              · exact S.eLpNorm_pd_gW_le_B hpt i j
    _ = ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * (16 * K) * (S.A pt + S.B pt)) := by
        rw [← ENNReal.ofReal_add (S.A_nonneg pt) (S.B_nonneg pt),
          ← ENNReal.ofReal_mul (by positivity), Torus.sum_const_ofReal,
          ← ENNReal.ofReal_mul S.η_inv_nonneg]
        congr 1; push_cast; ring

theorem eLpNorm_pd_wc_le_pt {t : ℝ} (hK : ∀ j, c2Norm (pd j (S.cW j t)) ≤ K) (i : Fin (n + 1)) :
    eLpNorm (pd i (S.wc t)) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) ^ 2 * (16 * K) * (S.A pt + S.B pt)) := by
  have hpt' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pt := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt
  have hdiff : Differentiable ℝ (S.wc t) := (S.wc_smooth.contDiff_slice t).differentiable (by simp)
  have hcont : Continuous (pd i (S.wc t)) :=
    continuous_pd (S.wc_smooth.contDiff_slice t) (by exact_mod_cast le_top) i
  calc eLpNorm (pd i (S.wc t)) (ENNReal.ofReal pt) (vol (Fin (n + 1)))
      ≤ ∑ k, eLpNorm (fun x => pd i (S.wc t) x k) (ENNReal.ofReal pt) (vol (Fin (n + 1))) :=
        Torus.eLpNorm_le_sum_eLpNorm_apply hcont hpt'
    _ = ∑ k, eLpNorm (pd i fun y => S.wc t y k) (ENNReal.ofReal pt) (vol (Fin (n + 1))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; funext x; exact Torus.pd_apply_coord hdiff i k x
    _ ≤ ∑ _k : Fin (n + 1),
          ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) * (16 * K) * (S.A pt + S.B pt)) :=
        Finset.sum_le_sum fun k _ => S.eLpNorm_pd_wc_coord_le hpt hK0 hK i k
    _ = ENNReal.ofReal (S.η⁻¹ * ((n : ℝ) + 1) ^ 2 * (16 * K) * (S.A pt + S.B pt)) := by
        rw [Torus.sum_const_ofReal]; congr 1; push_cast; ring

/-- **Lemma 4.8**: `‖w_c(t)‖_{W^{1,p̃}} ≤ η⁻¹ d² 4K A + η⁻¹ d³ 16K (A + B)`. -/
theorem w1pNorm_wc_le (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, c2Norm (pd j (S.cW j t)) ≤ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    w1pNorm (ENNReal.ofReal pt) (S.wc t)
      ≤ S.η⁻¹ * ((n : ℝ) + 1) ^ 2 * (4 * K) * (S.μ ^ (S.b - (n : ℝ) / pt) * S.cr pt)
        + S.η⁻¹ * ((n : ℝ) + 1) ^ 3 * (16 * K)
          * (S.μ ^ (S.b - (n : ℝ) / pt) * S.cr pt + S.μ ^ (S.b + 1 - (n : ℝ) / pt) * S.cr' pt) := by
  have hA := S.A_nonneg pt
  have hB := S.B_nonneg pt
  have hη := S.η_inv_nonneg
  have h := w1pNorm_le_of_le (p := ENNReal.ofReal pt) (v := S.wc t)
    (mul_nonneg (mul_nonneg (mul_nonneg hη (by positivity)) (by positivity)) hA)
    (mul_nonneg (mul_nonneg (mul_nonneg hη (by positivity)) (by positivity)) (add_nonneg hA hB))
    (S.eLpNorm_wc_le_pt hpt hK0 (hK t ht)) (S.eLpNorm_pd_wc_le_pt hpt hK0 (hK t ht))
  refine h.trans (le_of_eq ?_)
  show _ = S.η⁻¹ * ((n : ℝ) + 1) ^ 2 * (4 * K) * S.A pt
    + S.η⁻¹ * ((n : ℝ) + 1) ^ 3 * (16 * K) * (S.A pt + S.B pt)
  push_cast
  ring

end wc

end ModenaSzekelyhidi.Setup

end ConvexIntegration
