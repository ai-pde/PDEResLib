import PDEResLib.EllipticRegularity.Elliptic.SobolevRegularity.FirstOrder
import PDEResLib.EllipticRegularity.Elliptic.SobolevRegularity.WeakHessian
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.BallAbsorption
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.AveragingLp

/-!
# Interior `W^{2,p}` estimates

Let `u ∈ W^{2,2}` and let `A` be close to a constant matrix. The second derivatives of `u` are
bounded in `L^p`, `2 < p < ∞`, by `tr(A D²u)` in `L^p` and by `u` in `L²`. The derivatives `∂_e u`
solve equations with constant coefficients in divergence form, whose data contain `D²u` with a small
factor, so the higher integrability of gradients applies.

## Main results

* `exists_eLpNorm_weakHessian_le`: the estimate with the `L²` norm of `D²u`.
* `exists_eLpNorm_weakFDeriv_le_of_const`: Caccioppoli's inequality for constant coefficients.
* `exists_eLpNorm_two_weakHessian_le`: the **interior `W^{2,2}` estimate**.
* `exists_eLpNorm_weakHessian_le_of_hessianTrace`: the **interior `W^{2,p}` estimate**.
* `memLp_weakHessian_of_hessianTrace`: the regularity for continuous coefficients.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 9.5.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib CylinderGeometry

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **The `W^{2,p}` estimate with the `L²` norm of `D²u`**, `2 < p < ∞`. If `|A − A₀| ≤ ω₀` in
`B_{2R}(x₀)`, then `(⨍_{B_R} |D²u|^p)^{1/p} ≤ C ((⨍_{B_{2R}} |D²u|²)^{1/2} +
(⨍_{B_{2R}} |tr(A D²u)|^p)^{1/p})` for `u ∈ W^{2,2}(B_{2R}(x₀))`. -/
theorem exists_eLpNorm_weakHessian_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {p : ℝ≥0}
    (hp : 2 < p) :
    ∃ ω₀ C : ℝ, 0 < ω₀ ∧ 0 < C ∧ ∀ (x₀ : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u : (𝔼 d) → ℝ), 0 < R →
      MemWkp volume ⟨ball x₀ (2 * R), isOpen_ball⟩ 2 2 u →
      AEStronglyMeasurable A (volume.restrict (ball x₀ (2 * R))) →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ x ∂volume.restrict (ball x₀ (2 * R)), ‖A x - A₀‖ ≤ ω₀) →
      eLpNorm (weakHessian ⟨ball x₀ (2 * R), isOpen_ball⟩ u) p ((euclidean d).avgMeasure x₀ R) ≤
        ENNReal.ofReal C *
          (eLpNorm (weakHessian ⟨ball x₀ (2 * R), isOpen_ball⟩ u) 2
              ((euclidean d).avgMeasure x₀ (2 * R)) +
            eLpNorm (fun x ↦ hessianTrace (A x) (weakHessian ⟨ball x₀ (2 * R), isOpen_ball⟩ u x)) p
              ((euclidean d).avgMeasure x₀ (2 * R))) := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  have hs1 : (1 : ℝ) < p / 2 := by linarith
  have hd : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.pos
  obtain ⟨δ, C₀, hδ, hmain⟩ := exists_lintegral_gradient_rpow_le d hlam Lam hs1
  obtain ⟨K, hK, hnorm⟩ := exists_eLpNorm_le_of_lintegral_rpow_le (euclidean d) hp C₀ (2 * d)
  obtain ⟨ω₀, hω0, hωδ⟩ := exists_mul_ofReal_sq_eq (c := 2 * (d : ℕ)) (by positivity) hδ hd
  push_cast at hωδ
  refine ⟨ω₀, K, hω0, hK, fun x₀ R A A₀ u hR hu mA hlow hup hω ↦ ?_⟩
  set Ω : Opens (𝔼 d) := ⟨ball x₀ (2 * R), isOpen_ball⟩ with hΩ
  set H := weakHessian Ω u with hH
  have mH : MemLp H 2 (volume.restrict (ball x₀ (2 * R))) := memLp_weakHessian hu
  set b := stdOrthonormalBasis ℝ (𝔼 d) with hb
  set h : (𝔼 d) → ℝ := fun x ↦ hessianTrace (A x) (H x) with hh
  have mh : AEStronglyMeasurable h (volume.restrict (ball x₀ (2 * R))) :=
    aestronglyMeasurable_hessianTrace mA mH.aestronglyMeasurable
  set Φ : (𝔼 d) → ℝ≥0∞ := fun x ↦
    ∑ i, ‖weakFDeriv volume Ω (fun x ↦ weakFDeriv volume Ω u x (b i)) x‖ₑ ^ 2 with hΦ
  have hflip : ∀ᵐ x ∂volume.restrict (ball x₀ (2 * R)), ∀ i,
      weakFDeriv volume Ω (fun x ↦ weakFDeriv volume Ω u x (b i)) x = (H x).flip (b i) := by
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [(memWkp_weakFDeriv_apply hu (b i)).2] with x hx
    ext v
    exact hx v
  have hΦ1 : ∀ᵐ x ∂volume.restrict (ball x₀ (2 * R)), ‖H x‖ₑ ^ 2 ≤ Φ x := by
    filter_upwards [hflip] with x hx
    simp only [hΦ, hx]
    exact (enorm_sq_le_sum_and_sum_le b (H x)).1
  have hcard : Fintype.card (Fin (finrank ℝ (𝔼 d))) = (d : ℕ) := by simp
  have hωδ' : 2 * (Fintype.card (Fin (finrank ℝ (𝔼 d))) : ℝ≥0∞) *
      ENNReal.ofReal (finrank ℝ (𝔼 d) * ω₀) ^ 2 = δ := by
    rw [hcard, finrank_euclideanSpace_fin]
    exact hωδ
  have hΦ2 : ∀ᵐ x ∂volume.restrict (ball x₀ (2 * R)), Φ x ≤ (2 * d : ℝ≥0) * ‖H x‖ₑ ^ 2 := by
    filter_upwards [hflip] with x hx
    simp only [hΦ, hx]
    refine (enorm_sq_le_sum_and_sum_le b (H x)).2.trans ?_
    rw [hcard]
    push_cast
    gcongr
    exact le_mul_of_one_le_left zero_le one_le_two
  have h1 := hmain A₀ hlow hup x₀ R (fun i x ↦ hessianTrace A₀ (H x) • b i) (fun _ ↦ 0)
    (fun i x ↦ weakFDeriv volume Ω u x (b i)) (fun x ↦ (2 * d : ℝ≥0) * ‖h x‖ₑ ^ 2) hR
    (fun i ↦ isWeakSolution_weakFDeriv_apply hu A₀ (b i)) (fun _ ↦ MemLp.zero)
    (fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp_memLp'
      (memLp_hessianTrace A₀ mH)) ((mh.eNorm.pow_const 2).const_mul _) ?_
  · exact hnorm x₀ R H h Φ _ hR mH.aestronglyMeasurable mh hΦ1 hΦ2 (ae_of_all _ fun x ↦ le_rfl) h1
  · filter_upwards [hω, hΦ1] with x hx hx1
    have h2 := sum_enorm_hessianTrace_smul_le b hx (H x)
    rw [hωδ', hcard] at h2
    simp only [Pi.zero_apply, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    refine h2.trans (add_le_add (by gcongr) (le_of_eq ?_))
    push_cast
    rfl

/-- **Caccioppoli's inequality for constant coefficients.** If `w` solves
`−∇·(A₀ ∇w) = f − ∇·F` in `B_{2r}(z)`, then
`‖∇w‖_{L²(B_r)} ≤ C (r⁻¹ ‖w‖_{L²(B_{2r})} + ‖F‖_{L²(B_{2r})} + r ‖f‖_{L²(B_{2r})})`. -/
theorem exists_eLpNorm_weakFDeriv_le_of_const (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : 𝔼 d) (r : ℝ) (F : (𝔼 d) → 𝔼 d) (f w : (𝔼 d) → ℝ), 0 < r →
      IsWeakSolution ⟨ball z (2 * r), isOpen_ball⟩ (fun _ ↦ A₀) 0 f F w →
      MemLp f 2 (volume.restrict (ball z (2 * r))) →
      MemLp F 2 (volume.restrict (ball z (2 * r))) →
      eLpNorm (weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ w) 2 (volume.restrict (ball z r)) ≤
        C * (ENNReal.ofReal r⁻¹ * eLpNorm w 2 (volume.restrict (ball z (2 * r))) +
          eLpNorm F 2 (volume.restrict (ball z (2 * r))) +
          ENNReal.ofReal r * eLpNorm f 2 (volume.restrict (ball z (2 * r)))) := by
  have hq : (1 : ℝ≥0) < d + 1 := by
    have : (0 : ℝ≥0) < (d : ℕ) := by exact_mod_cast d.pos
    exact lt_add_of_pos_left 1 this
  have hdq : (d : ℝ) < 2 * ((d + 1 : ℝ≥0) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ (d : ℕ) := by positivity
    linarith
  obtain ⟨C₁, hC₁, hcac⟩ := exists_eLpNorm_weakFDeriv_avg_le d hq hdq hlam Lam 0
  set c₁ : ℝ≥0 := Real.toNNReal C₁ with hc₁
  set c₂ : ℝ≥0 := Real.toNNReal lam⁻¹ with hc₂
  refine ⟨c₁ + (4 * c₁ + 1) * (4 * c₂), fun A₀ hlow hup z r F f w hr hw hf hF ↦ ?_⟩
  obtain ⟨h, hh, hg, hD, hP⟩ := exists_comparison_of_const hlam hlow hup hr hw hf hF
  set Ω : Opens (𝔼 d) := ⟨ball z (2 * r), isOpen_ball⟩ with hΩ
  have hA₀ : IsEllipticCoeff Ω lam Lam fun _ ↦ A₀ :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup⟩
  have hsub : ball z r ⊆ ball z (2 * r) := ball_subset_ball (by linarith)
  set Dg := weakFDeriv volume Ω fun x ↦ w x - h x with hDg
  set nw := eLpNorm w 2 (volume.restrict (ball z (2 * r))) with hnw
  set nF := eLpNorm F 2 (volume.restrict (ball z (2 * r))) with hnF
  set nf := eLpNorm f 2 (volume.restrict (ball z (2 * r))) with hnf
  set nD := eLpNorm Dg 2 (volume.restrict (ball z (2 * r))) with hnD
  have h1 : eLpNorm (weakFDeriv volume Ω h) 2 (volume.restrict (ball z r)) ≤
      c₁ * (ENNReal.ofReal r⁻¹ * eLpNorm h 2 (volume.restrict (ball z (2 * r)))) := by
    have h2 := hcac z (2 * r) (fun _ ↦ A₀) 0 0 0 h 0 (by positivity) hh hA₀
      aestronglyMeasurable_zero (ae_of_all _ fun _ ↦ by simp) le_rfl (by simp) MemLp.zero MemLp.zero
    rw [eLpNorm_zero, eLpNorm_zero, add_zero, mul_zero, add_zero,
      mul_div_cancel_left₀ _ two_ne_zero,
      eLpNorm_two_avgMeasure, eLpNorm_two_avgMeasure] at h2
    have hV0 : volume (ball z r) ≠ 0 := (measure_ball_pos volume _ hr).ne'
    have hVt : volume (ball z r) ≠ ∞ := measure_ball_lt_top.ne
    have hk0 : volume (ball z r) ^ (-(1 / 2 : ℝ)) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hV0, hVt]
    have hkt : volume (ball z r) ^ (-(1 / 2 : ℝ)) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hV0 hVt
    refine (ENNReal.mul_le_mul_iff_right hk0 hkt).1 (h2.trans ?_)
    have h3 : volume (ball z (2 * r)) ^ (-(1 / 2 : ℝ)) ≤ volume (ball z r) ^ (-(1 / 2 : ℝ)) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (measure_mono hsub) (by norm_num))
    have h4 : ENNReal.ofReal (2 * r)⁻¹ ≤ ENNReal.ofReal r⁻¹ :=
      ENNReal.ofReal_le_ofReal (inv_anti₀ hr (by linarith))
    calc ENNReal.ofReal C₁ * (ENNReal.ofReal (2 * r)⁻¹ * (volume (ball z (2 * r)) ^ (-(1 / 2 : ℝ)) *
          eLpNorm h 2 (volume.restrict (ball z (2 * r)))))
        ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal r⁻¹ * (volume (ball z r) ^ (-(1 / 2 : ℝ)) *
          eLpNorm h 2 (volume.restrict (ball z (2 * r))))) := by gcongr
      _ = _ := by
          rw [hc₁, ← ENNReal.ofReal]
          ring
  have mw := hw.1.memLp.aestronglyMeasurable
  have mg := hg.memLp.aestronglyMeasurable
  have h2 : eLpNorm h 2 (volume.restrict (ball z (2 * r))) ≤ nw + ENNReal.ofReal (4 * r) * nD := by
    have h3 : h = fun x ↦ w x - (w x - h x) := funext fun x ↦ by ring
    calc eLpNorm h 2 (volume.restrict (ball z (2 * r)))
        = eLpNorm (fun x ↦ w x - (w x - h x)) 2 (volume.restrict (ball z (2 * r))) := by rw [← h3]
      _ ≤ nw + eLpNorm (fun x ↦ w x - h x) 2 (volume.restrict (ball z (2 * r))) :=
          eLpNorm_sub_le one_le_two
      _ ≤ _ := by gcongr
  have h3 : eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict (ball z r)) ≤
      eLpNorm (weakFDeriv volume Ω h) 2 (volume.restrict (ball z r)) + nD := by
    have h4 : weakFDeriv volume Ω w =ᵐ[volume.restrict (ball z r)]
        fun x ↦ weakFDeriv volume Ω h x + Dg x := by
      have h5 : ∀ᵐ x ∂volume.restrict (ball z (2 * r)),
          Dg x = weakFDeriv volume Ω w x - weakFDeriv volume Ω h x :=
        ((hw.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
          (hh.1.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h5] with x hx
      rw [hx]
      abel
    rw [eLpNorm_congr_ae h4]
    exact (eLpNorm_add_le (μ := volume.restrict (ball z r)) (f := weakFDeriv volume Ω h) (g := Dg)
      one_le_two).trans (add_le_add le_rfl
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)))
  have h4r : ENNReal.ofReal (4 * r) = 4 * ENNReal.ofReal r := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hrr : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
  have hD' : nD ≤ 4 * c₂ * (nF + ENNReal.ofReal r * nf) := by
    calc nD ≤ c₂ * (nF + ENNReal.ofReal (4 * r) * nf) := hD
      _ ≤ c₂ * (4 * nF + 4 * (ENNReal.ofReal r * nf)) := by
          rw [h4r, mul_assoc]
          gcongr
          exact le_mul_of_one_le_left zero_le (by norm_num)
      _ = _ := by ring
  calc eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict (ball z r))
      ≤ c₁ * (ENNReal.ofReal r⁻¹ * (nw + ENNReal.ofReal (4 * r) * nD)) + nD :=
        h3.trans (add_le_add (h1.trans (by gcongr)) le_rfl)
    _ = c₁ * (ENNReal.ofReal r⁻¹ * nw) +
          (4 * c₁ * (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) + 1) * nD := by
        rw [h4r]
        ring
    _ ≤ c₁ * (ENNReal.ofReal r⁻¹ * nw) +
          (4 * c₁ + 1) * (4 * c₂ * (nF + ENNReal.ofReal r * nf)) := by
        rw [hrr, mul_one]
        gcongr
    _ ≤ ((c₁ + (4 * c₁ + 1) * (4 * c₂) : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal r⁻¹ * nw) +
          ((c₁ + (4 * c₁ + 1) * (4 * c₂) : ℝ≥0) : ℝ≥0∞) * (nF + ENNReal.ofReal r * nf) := by
        push_cast
        rw [← mul_assoc (4 * (c₁ : ℝ≥0∞) + 1)]
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by ring

/-- **One second derivative for constant coefficients**: the bound of `∇∂_e u` for `‖e‖ = 1` and
`u ∈ W^{2,2}(B_{4r}(z))` by `u` and `tr(A₀ D²u)`. -/
theorem exists_eLpNorm_two_weakHessian_flip_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : 𝔼 d) (r : ℝ) (u : (𝔼 d) → ℝ) (e : 𝔼 d), 0 < r → ‖e‖ = 1 →
      MemWkp volume ⟨ball z (4 * r), isOpen_ball⟩ 2 2 u →
      eLpNorm (weakFDeriv volume ⟨ball z (4 * r), isOpen_ball⟩ fun x ↦
        weakFDeriv volume ⟨ball z (4 * r), isOpen_ball⟩ u x e) 2 (volume.restrict (ball z r)) ≤
        C * (ENNReal.ofReal r⁻¹ ^ 2 * eLpNorm u 2 (volume.restrict (ball z (4 * r))) +
          eLpNorm (fun x ↦ hessianTrace A₀ (weakHessian ⟨ball z (4 * r), isOpen_ball⟩ u x)) 2
            (volume.restrict (ball z (4 * r)))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakFDeriv_le_of_const d hlam Lam
  refine ⟨C * (C * 2 + 1), fun A₀ hlow hup z r u e hr he hu ↦ ?_⟩
  set Ω : Opens (𝔼 d) := ⟨ball z (4 * r), isOpen_ball⟩ with hΩ
  obtain ⟨g, hg⟩ : ∃ g : (𝔼 d) → ℝ, g = fun x ↦ hessianTrace A₀ (weakHessian Ω u x) := ⟨_, rfl⟩
  have hw : IsWeakSolution Ω (fun _ ↦ A₀) 0 0 (fun x ↦ g x • e)
      (fun x ↦ weakFDeriv volume Ω u x e) := hg ▸ isWeakSolution_weakFDeriv_apply hu A₀ e
  have hv : IsWeakSolution Ω (fun _ ↦ A₀) 0 (fun x ↦ -g x) 0 u :=
    hg ▸ isWeakSolution_hessianTrace hu A₀
  have mg : MemLp g 2 (volume.restrict (ball z (4 * r))) :=
    hg ▸ memLp_hessianTrace A₀ (memLp_weakHessian hu)
  have mDu := hu.memLp_weakFDeriv one_le_two
  rw [← hg]
  have hs1 : ball z r ⊆ ball z (2 * r) := ball_subset_ball (by linarith)
  have hs2 : ball z (2 * r) ⊆ ball z (4 * r) := ball_subset_ball (by linarith)
  have hr2 : volume.restrict (ball z (2 * r)) ≤ volume.restrict (ball z (4 * r)) :=
    Measure.restrict_mono hs2 le_rfl
  set nu := eLpNorm u 2 (volume.restrict (ball z (4 * r))) with hnu
  set ng := eLpNorm g 2 (volume.restrict (ball z (4 * r))) with hng
  have hrr : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
  -- the gradient on the ball of radius `2r`
  have hDu : eLpNorm (weakFDeriv volume Ω u) 2 (volume.restrict (ball z (2 * r))) ≤
      C * (ENNReal.ofReal r⁻¹ * nu + 2 * ENNReal.ofReal r * ng) := by
    have h1 := hC A₀ hlow hup z (2 * r) 0 (fun x ↦ -g x) u (by positivity)
    rw [show 2 * (2 * r) = 4 * r by ring] at h1
    refine (h1 hv mg.neg MemLp.zero).trans ?_
    have h2 : eLpNorm (fun x ↦ -g x) 2 (volume.restrict (ball z (4 * r))) = ng :=
      eLpNorm_neg g 2 _
    rw [eLpNorm_zero, add_zero, h2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    gcongr
    linarith
  set U : Opens (𝔼 d) := ⟨ball z (2 * r), isOpen_ball⟩ with hU
  have hUΩ : U ≤ Ω := hs2
  have mge : MemLp (fun x ↦ g x • e) 2 (volume.restrict (ball z (4 * r))) :=
    (ContinuousLinearMap.toSpanSingleton ℝ e).comp_memLp' mg
  have h1 := hC A₀ hlow hup z r (fun x ↦ g x • e) 0 (fun x ↦ weakFDeriv volume Ω u x e) hr
    (hw.mono hUΩ) MemLp.zero (mge.mono_measure hr2)
  have h2 := ae_restrict_of_ae_restrict_of_subset hs1 (weakFDeriv_ae_eq_of_le hw.1 hUΩ)
  rw [eLpNorm_congr_ae h2, eLpNorm_zero, mul_zero, add_zero] at h1
  have h3 : eLpNorm (fun x ↦ weakFDeriv volume Ω u x e) 2 (volume.restrict (ball z (2 * r))) ≤
      eLpNorm (weakFDeriv volume Ω u) 2 (volume.restrict (ball z (2 * r))) := by
    refine eLpNorm_mono ((memLp_clm_apply mDu e).aestronglyMeasurable.mono_measure hr2) fun x ↦ ?_
    have h4 := (weakFDeriv volume Ω u x).le_opNorm e
    rwa [he, mul_one] at h4
  have h5 : eLpNorm (fun x ↦ g x • e) 2 (volume.restrict (ball z (2 * r))) ≤ ng := by
    refine (eLpNorm_mono_measure _ hr2).trans (eLpNorm_mono mge.aestronglyMeasurable fun x ↦ ?_)
    rw [norm_smul, he, mul_one]
  calc _ ≤ C * (ENNReal.ofReal r⁻¹ * (C * (ENNReal.ofReal r⁻¹ * nu + 2 * ENNReal.ofReal r * ng)) +
          ng) := h1.trans (by gcongr; exact h3.trans hDu)
    _ = C * (C * 1 * (ENNReal.ofReal r⁻¹ ^ 2 * nu) +
          (C * 2 * (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) + 1) * ng) := by ring
    _ ≤ C * ((C * 2 + 1) * (ENNReal.ofReal r⁻¹ ^ 2 * nu) + (C * 2 + 1) * ng) := by
        rw [hrr, mul_one (_ * 2)]
        gcongr
        exact (mul_le_mul' le_rfl one_le_two).trans le_self_add
    _ = _ := by
        push_cast
        ring

/-- **Second derivatives for constant coefficients.** For `u ∈ W^{2,2}(B_{4r}(z))`,
`‖D²u‖_{L²(B_r)} ≤ C (r⁻² ‖u‖_{L²(B_{4r})} + ‖tr(A₀ D²u)‖_{L²(B_{4r})})`. -/
theorem exists_eLpNorm_two_weakHessian_le_of_const (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : 𝔼 d) (r : ℝ) (u : (𝔼 d) → ℝ), 0 < r →
      MemWkp volume ⟨ball z (4 * r), isOpen_ball⟩ 2 2 u →
      eLpNorm (weakHessian ⟨ball z (4 * r), isOpen_ball⟩ u) 2 (volume.restrict (ball z r)) ≤
        C * (ENNReal.ofReal r⁻¹ ^ 2 * eLpNorm u 2 (volume.restrict (ball z (4 * r))) +
          eLpNorm (fun x ↦ hessianTrace A₀ (weakHessian ⟨ball z (4 * r), isOpen_ball⟩ u x)) 2
            (volume.restrict (ball z (4 * r)))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_two_weakHessian_flip_le d hlam Lam
  refine ⟨d * C, fun A₀ hlow hup z r u hr hu ↦ ?_⟩
  set b := stdOrthonormalBasis ℝ (𝔼 d) with hb
  have hi := fun i ↦ hC A₀ hlow hup z r u (b i) hr (b.norm_eq_one i) hu
  have hsum := eLpNorm_weakHessian_le_sum b one_le_two hu
    (ball_subset_ball (by linarith) : ball z r ⊆ ball z (4 * r))
  refine hsum.trans ((Finset.sum_le_sum fun i _ ↦ hi i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- One step of the absorption: the `L²` norm of `D²u` in `B_r(z)`, where `B_{4r}(z) ⊆ B_R(x₀)`, is
bounded by the data in `B_R(x₀)` and a multiple of the oscillation of `A` times the norm of `D²u` in
`B_{4r}(z)`. -/
theorem exists_eLpNorm_two_weakHessian_le_add (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (x₀ : 𝔼 d) (R ω : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u : (𝔼 d) → ℝ),
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 2 u →
      AEStronglyMeasurable A (volume.restrict (ball x₀ R)) →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖A x - A₀‖ ≤ ω) →
      ∀ (z : 𝔼 d) (r : ℝ), 0 < r → ball z (4 * r) ⊆ ball x₀ R →
      eLpNorm (weakHessian ⟨ball x₀ R, isOpen_ball⟩ u) 2 (volume.restrict (ball z r)) ≤
        C * (ENNReal.ofReal r⁻¹ ^ 2 * eLpNorm u 2 (volume.restrict (ball x₀ R)) +
          (eLpNorm (fun x ↦ hessianTrace (A x) (weakHessian ⟨ball x₀ R, isOpen_ball⟩ u x)) 2
            (volume.restrict (ball x₀ R)) + ENNReal.ofReal (d * ω) *
              eLpNorm (weakHessian ⟨ball x₀ R, isOpen_ball⟩ u) 2
                (volume.restrict (ball z (4 * r))))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_two_weakHessian_le_of_const d hlam Lam
  refine ⟨C, fun x₀ R ω A A₀ u hu mA hlow hup hω z r hr hs ↦ ?_⟩
  set Ω : Opens (𝔼 d) := ⟨ball x₀ R, isOpen_ball⟩ with hΩ
  have mH : MemLp (weakHessian Ω u) 2 (volume.restrict (ball x₀ R)) := memLp_weakHessian hu
  have hle : (⟨ball z (4 * r), isOpen_ball⟩ : Opens (𝔼 d)) ≤ Ω := hs
  have hres : volume.restrict (ball z (4 * r)) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono hs le_rfl
  have hr4 : ball z r ⊆ ball z (4 * r) := ball_subset_ball (by linarith)
  have hH := weakHessian_ae_eq_of_le hu hle
  have h1 := hC A₀ hlow hup z r u hr (hu.mono_set hle)
  have h2 : (fun x ↦ hessianTrace A₀ (weakHessian ⟨ball z (4 * r), isOpen_ball⟩ u x))
      =ᵐ[volume.restrict (ball z (4 * r))] fun x ↦ hessianTrace A₀ (weakHessian Ω u x) :=
    hH.fun_comp (hessianTrace A₀)
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hr4 hH), eLpNorm_congr_ae h2] at h1
  have h3 := eLpNorm_hessianTrace_le (p := 2) one_le_two (mA.mono_measure hres)
    (mH.aestronglyMeasurable.mono_measure hres) (ae_mono hres hω)
  rw [finrank_euclideanSpace_fin] at h3
  refine h1.trans (mul_le_mul' le_rfl (add_le_add ?_ (h3.trans ?_)))
  · exact mul_le_mul' le_rfl (eLpNorm_mono_measure _ hres)
  · exact add_le_add (eLpNorm_mono_measure _ hres) le_rfl

/-- **Absorption for `L^q` norms on balls.** If the norm of `g` in `B_r(z)` is at most
`(R/r)^k a + ε ‖g‖_{L^q(B_{4r}(z))}` whenever `B_{4r}(z) ⊆ B_R(x₀)`, with a small `ε`, then
`‖g‖_{L^q(B_{R/4}(x₀))} ≤ C a`. -/
theorem exists_eLpNorm_le_of_ball_absorption (d : ℕ+) (k : ℕ) :
    ∃ ε C : ℝ≥0, 0 < ε ∧ ∀ {G : Type*} [NormedAddCommGroup G] {g : (𝔼 d) → G} {q a : ℝ≥0∞}
      {x₀ : 𝔼 d} {R : ℝ}, 1 ≤ q → 0 < R → MemLp g q (volume.restrict (ball x₀ R)) →
      (∀ z r, 0 < r → r ≤ R → ball z (4 * r) ⊆ ball x₀ R →
        eLpNorm g q (volume.restrict (ball z r)) ≤
          ENNReal.ofReal (R / r) ^ k * a + ε * eLpNorm g q (volume.restrict (ball z (4 * r)))) →
      eLpNorm g q (volume.restrict (ball x₀ (R / 4))) ≤ C * a := by
  obtain ⟨ε, C, hε, habs⟩ := exists_le_of_ball_absorption (2 ^ (d : ℕ)) k
  refine ⟨ε, C, hε, fun {G} _ {g q a x₀ R} hq hR hg h ↦ ?_⟩
  exact habs (isDoublingWith_volume d) (fun z r ↦ eLpNorm g q (volume.restrict (ball z r))) x₀ R a
    _ hR hg.eLpNorm_ne_top
    (fun z r ρ t _ ht ↦ eLpNorm_restrict_le_sum t (fun y ↦ ball y ρ) ht _ hq)
    (fun z r hr _ hs ↦ eLpNorm_mono_measure _ (Measure.restrict_mono
      ((ball_subset_ball (by linarith)).trans hs) le_rfl)) h

/-- **The interior `W^{2,2}` estimate.** If `|A − A₀| ≤ ω₀` in `B_R(x₀)`, then
`‖D²u‖_{L²(B_{R/4})} ≤ C (R⁻² ‖u‖_{L²(B_R)} + ‖tr(A D²u)‖_{L²(B_R)})` for
`u ∈ W^{2,2}(B_R(x₀))`. -/
theorem exists_eLpNorm_two_weakHessian_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ (ω₀ : ℝ) (C : ℝ≥0), 0 < ω₀ ∧ ∀ (x₀ : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u : (𝔼 d) → ℝ), 0 < R →
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 2 u →
      AEStronglyMeasurable A (volume.restrict (ball x₀ R)) →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖A x - A₀‖ ≤ ω₀) →
      eLpNorm (weakHessian ⟨ball x₀ R, isOpen_ball⟩ u) 2 (volume.restrict (ball x₀ (R / 4))) ≤
        C * (ENNReal.ofReal R⁻¹ ^ 2 * eLpNorm u 2 (volume.restrict (ball x₀ R)) +
          eLpNorm (fun x ↦ hessianTrace (A x) (weakHessian ⟨ball x₀ R, isOpen_ball⟩ u x)) 2
            (volume.restrict (ball x₀ R))) := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_two_weakHessian_le_add d hlam Lam
  obtain ⟨ε, C₂, hε, habs⟩ := exists_eLpNorm_le_of_ball_absorption d 2
  have hd : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.pos
  obtain ⟨ω₀, hω0, hsmall⟩ := exists_mul_ofReal_le C₁ hε hd
  refine ⟨ω₀, C₂ * C₁, hω0, fun x₀ R A A₀ u hR hu mA hlow hup hω ↦ ?_⟩
  set Ω : Opens (𝔼 d) := ⟨ball x₀ R, isOpen_ball⟩ with hΩ
  have mH : MemLp (weakHessian Ω u) 2 (volume.restrict (ball x₀ R)) := memLp_weakHessian hu
  set nu := eLpNorm u 2 (volume.restrict (ball x₀ R)) with hnu
  set nh := eLpNorm (fun x ↦ hessianTrace (A x) (weakHessian Ω u x)) 2
    (volume.restrict (ball x₀ R)) with hnh
  have key := habs (G := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (g := weakHessian Ω u)
    (a := C₁ * (ENNReal.ofReal R⁻¹ ^ 2 * nu + nh)) one_le_two hR mH ?_
  · refine key.trans (le_of_eq ?_)
    push_cast
    ring
  intro z r hr hrR hs
  have h4 : ENNReal.ofReal r⁻¹ = ENNReal.ofReal (R / r) * ENNReal.ofReal R⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have h5 : 1 ≤ ENNReal.ofReal (R / r) ^ 2 :=
    one_le_pow₀ (ENNReal.one_le_ofReal.2 ((one_le_div hr).2 hrR))
  set N := eLpNorm (weakHessian Ω u) 2 (volume.restrict (ball z (4 * r))) with hN
  calc _ ≤ C₁ * (ENNReal.ofReal r⁻¹ ^ 2 * nu + (nh + ENNReal.ofReal (d * ω₀) * N)) :=
        hC₁ x₀ R ω₀ A A₀ u hu mA hlow hup hω z r hr hs
    _ = ENNReal.ofReal (R / r) ^ 2 * (C₁ * (ENNReal.ofReal R⁻¹ ^ 2 * nu)) + 1 * (C₁ * nh) +
          C₁ * ENNReal.ofReal (d * ω₀) * N := by
        rw [h4]
        ring
    _ ≤ ENNReal.ofReal (R / r) ^ 2 * (C₁ * (ENNReal.ofReal R⁻¹ ^ 2 * nu)) +
          ENNReal.ofReal (R / r) ^ 2 * (C₁ * nh) + ε * N := by gcongr
    _ = _ := by ring

/-- **The interior `W^{2,p}` estimate**, `2 < p < ∞`. If `|A − A₀| ≤ ω₀` in `B_R(x₀)`, then
`(⨍_{B_{R/8}} |D²u|^p)^{1/p} ≤ C (R⁻² (⨍_{B_R} |u|²)^{1/2} + (⨍_{B_R} |tr(A D²u)|^p)^{1/p})` for
`u ∈ W^{2,2}(B_R(x₀))`. -/
theorem exists_eLpNorm_weakHessian_le_of_hessianTrace (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam : ℝ) {p : ℝ≥0} (hp : 2 < p) :
    ∃ (ω₀ : ℝ) (C : ℝ≥0), 0 < ω₀ ∧ ∀ (x₀ : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u : (𝔼 d) → ℝ), 0 < R →
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 2 u →
      AEStronglyMeasurable A (volume.restrict (ball x₀ R)) →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖A x - A₀‖ ≤ ω₀) →
      eLpNorm (weakHessian ⟨ball x₀ R, isOpen_ball⟩ u) p ((euclidean d).avgMeasure x₀ (R / 8)) ≤
        C * (ENNReal.ofReal R⁻¹ ^ 2 * eLpNorm u 2 ((euclidean d).avgMeasure x₀ R) +
          eLpNorm (fun x ↦ hessianTrace (A x) (weakHessian ⟨ball x₀ R, isOpen_ball⟩ u x)) p
            ((euclidean d).avgMeasure x₀ R)) := by
  obtain ⟨ω₁, K, hω₁, hK, h₁⟩ := exists_eLpNorm_weakHessian_le d hlam Lam hp
  obtain ⟨ω₂, C, hω₂, h₂⟩ := exists_eLpNorm_two_weakHessian_le d hlam Lam
  have hp2 : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = ENNReal.ofReal K *
      (ENNReal.ofReal (4 ^ (euclidean d).dim) ^ (1 / (2 : ℝ≥0∞).toReal) * C +
        ENNReal.ofReal (4 ^ (euclidean d).dim)) := ⟨_, rfl⟩
  have hMt : M ≠ ∞ := by
    rw [hM]
    have h4 : ENNReal.ofReal (4 ^ (euclidean d).dim) ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)
    finiteness
  refine ⟨min ω₁ ω₂, M.toNNReal, lt_min hω₁ hω₂,
    fun x₀ R A A₀ u hR hu mA hlow hup hω ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hMt, hM]
  set Ω : Opens (𝔼 d) := ⟨ball x₀ R, isOpen_ball⟩ with hΩ
  have mH : MemLp (weakHessian Ω u) 2 (volume.restrict (ball x₀ R)) := memLp_weakHessian hu
  have mh := aestronglyMeasurable_hessianTrace mA mH.aestronglyMeasurable
  have h28 : 2 * (R / 8) = R / 4 := by ring
  have hs4 : ball x₀ (2 * (R / 8)) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hs8 : ball x₀ (R / 8) ⊆ ball x₀ (2 * (R / 8)) := ball_subset_ball (by linarith)
  have hle : (⟨ball x₀ (2 * (R / 8)), isOpen_ball⟩ : Opens (𝔼 d)) ≤ Ω := hs4
  have hres : volume.restrict (ball x₀ (2 * (R / 8))) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono hs4 le_rfl
  have hH := weakHessian_ae_eq_of_le hu hle
  have h3 := h₁ x₀ (R / 8) A A₀ u (by positivity) (hu.mono_set hle) (mA.mono_measure hres)
    hlow hup (ae_mono hres (hω.mono fun x hx ↦ hx.trans (min_le_left _ _)))
  have h4 : (fun x ↦ hessianTrace (A x) (weakHessian ⟨ball x₀ (2 * (R / 8)), isOpen_ball⟩ u x))
      =ᵐ[volume.restrict (ball x₀ (2 * (R / 8)))]
        fun x ↦ hessianTrace (A x) (weakHessian Ω u x) := by
    filter_upwards [hH] with x hx
    rw [hx]
  have hc {G : Type} {f g : (𝔼 d) → G} {r : ℝ} (h : f =ᵐ[volume.restrict (ball x₀ r)] g) :
      f =ᵐ[(euclidean d).avgMeasure x₀ r] g := Measure.ae_smul_measure h _
  rw [eLpNorm_congr_ae (hc (ae_restrict_of_ae_restrict_of_subset hs8 hH)),
    eLpNorm_congr_ae (hc hH), eLpNorm_congr_ae (hc h4), h28] at h3
  exact eLpNorm_avgMeasure_le_of_two_step (F := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) hp2 hR
    (mH.aestronglyMeasurable.mono_measure (h28 ▸ hres)) hu.memLp.aestronglyMeasurable mh h3
    (h₂ x₀ R A A₀ u hR hu mA hlow hup (hω.mono fun x hx ↦ hx.trans (min_le_right _ _)))

/-- The norm of `D²u` in `L^p(B_{R/8}(x₀))` is finite if `tr(A D²u) ∈ L^p(B_R(x₀))` and `A` is close
to a constant matrix. -/
theorem exists_memLp_weakHessian_ball (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {p : ℝ≥0}
    (hp : 2 < p) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ (x₀ : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u : (𝔼 d) → ℝ), 0 < R →
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 2 u →
      AEStronglyMeasurable A (volume.restrict (ball x₀ R)) →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖A x - A₀‖ ≤ ω₀) →
      MemLp (fun x ↦ hessianTrace (A x) (weakHessian ⟨ball x₀ R, isOpen_ball⟩ u x)) p
        (volume.restrict (ball x₀ R)) →
      MemLp (weakHessian ⟨ball x₀ R, isOpen_ball⟩ u) p (volume.restrict (ball x₀ (R / 8))) := by
  obtain ⟨ω₀, C, hω₀, hmain⟩ := exists_eLpNorm_weakHessian_le_of_hessianTrace d hlam Lam hp
  refine ⟨ω₀, hω₀, fun x₀ R A A₀ u hR hu mA hlow hup hω hf ↦ ?_⟩
  refine memLp_restrict_of_eLpNorm_avgMeasure_lt_top (G := euclidean d)
    (F := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ)
    (two_pos.trans hp).ne' (by positivity)
    ((hmain x₀ R A A₀ u hR hu mA hlow hup hω).trans_lt ?_) (ae_eq_refl _)
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by finiteness)
        ((memLp_avgMeasure_iff (G := euclidean d) hR).2 hu.memLp).eLpNorm_lt_top,
      ((memLp_avgMeasure_iff (G := euclidean d) hR).2 hf).eLpNorm_lt_top⟩)

/-- **`W^{2,p}` regularity for continuous coefficients**, `2 < p < ∞`. If `u ∈ W^{2,2}(Ω)`, the
matrix `A` is continuous and elliptic in `Ω`, and `tr(A D²u) ∈ L^p(Ω)`, then `D²u ∈ L^p(K)` for
every compact subset `K` of `Ω`. -/
theorem memLp_weakHessian_of_hessianTrace {Ω : Opens (𝔼 d)} {lam Lam : ℝ}
    {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {u : (𝔼 d) → ℝ} {p : ℝ≥0} (hp : 2 < p)
    (hu : MemWkp volume Ω 2 2 u) (hA : IsEllipticCoeff Ω lam Lam A) (hc : ContinuousOn A Ω)
    (hf : MemLp (fun x ↦ hessianTrace (A x) (weakHessian Ω u x)) p (volume.restrict Ω))
    {K : Set (𝔼 d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    MemLp (weakHessian Ω u) p (volume.restrict K) := by
  obtain ⟨ω₀, hω₀, hmain⟩ := exists_memLp_weakHessian_ball d hA.lam_pos Lam hp
  refine memLp_restrict_of_isCompact (G := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) hK fun x hx ↦ ?_
  obtain ⟨hlow, hup⟩ := hA.of_continuousOn hc (hKΩ hx)
  have hnhds : (Ω : Set (𝔼 d)) ∩ {y | ‖A y - A x‖ < ω₀} ∈ 𝓝 x :=
    inter_mem (Ω.isOpen.mem_nhds (hKΩ hx))
      ((((hc.continuousAt (Ω.isOpen.mem_nhds (hKΩ hx))).sub continuousAt_const).norm.eventually_lt
        continuousAt_const (by simpa using hω₀)))
  obtain ⟨R, hR, hRΩ⟩ := Metric.mem_nhds_iff.1 hnhds
  have hsub : ball x R ⊆ Ω := fun y hy ↦ (hRΩ hy).1
  have hle : (⟨ball x R, isOpen_ball⟩ : Opens (𝔼 d)) ≤ Ω := hsub
  have hres : volume.restrict (ball x R) ≤ volume.restrict (Ω : Set (𝔼 d)) :=
    Measure.restrict_mono hsub le_rfl
  have hH := weakHessian_ae_eq_of_le hu hle
  have hf' : MemLp (fun y ↦ hessianTrace (A y) (weakHessian ⟨ball x R, isOpen_ball⟩ u y)) p
      (volume.restrict (ball x R)) := by
    refine (hf.mono_measure hres).ae_eq ?_
    filter_upwards [hH] with y hy
    rw [hy]
  have key := hmain x R A (A x) u hR (hu.mono_set hle)
    (hA.aestronglyMeasurable.mono_measure hres) hlow hup
    ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy ↦ (hRΩ hy).2.le)) hf'
  have h8 : 0 < R / 8 := by positivity
  exact ⟨ball x (R / 8), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x h8), key.ae_eq
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hH)⟩

end EllipticRegularity
