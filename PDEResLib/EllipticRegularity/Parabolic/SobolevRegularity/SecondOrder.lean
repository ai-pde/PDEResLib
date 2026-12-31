import PDEResLib.EllipticRegularity.Parabolic.SobolevRegularity.FirstOrder
import PDEResLib.EllipticRegularity.Parabolic.SobolevRegularity.SecondDerivatives

/-!
# Interior `W^{2,1}_p` estimates

Let `u ∈ W^{2,1}_2` and let `A` be close to a constant matrix. The second derivatives of `u` are
bounded in `L^p`, `2 < p < ∞`, by `∂ₜu − tr(A D²u)` in `L^p` and by `u` in `L²`. The derivatives
`∂_e u` solve equations with constant coefficients in divergence form, whose data contain `D²u` with
a small factor, so the higher integrability of gradients applies. All estimates hold on backward
cylinders up to the final time.

## Main results

* `MemW21.exists_eLpNorm_hessian_le`: the estimate with the `L²` norm of `D²u`.
* `MemW21.exists_eLpNorm_two_hessian_le`: the **interior `W^{2,1}_2` estimate**.
* `MemW21.exists_eLpNorm_hessian_le_of_data`: the **interior `W^{2,1}_p` estimate**.
* `MemW21.memLp_of_continuousOn`: the regularity for continuous coefficients.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter VII.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib CylinderGeometry

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **The `W^{2,1}_p` estimate with the `L²` norm of `D²u`**, `2 < p < ∞`. If `|A − A₀| ≤ ω₀` in
`Q_{2R}(Z)`, then `(⨍_{Q_R} |D²u|^p)^{1/p} ≤ C ((⨍_{Q_{2R}} |D²u|²)^{1/2} +
(⨍_{Q_{2R}} |∂ₜu − tr(A D²u)|^p)^{1/p})` for `u ∈ W^{2,1}_2(Q_{2R}(Z))`. -/
theorem MemW21.exists_eLpNorm_hessian_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {p : ℝ≥0}
    (hp : 2 < p) :
    ∃ ω₀ C : ℝ, 0 < ω₀ ∧ 0 < C ∧ ∀ (Z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u ut : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ)
      (H : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ), 0 < R →
      MemW21 (Z.1 - (2 * R) ^ 2) Z.1 (openBall Z.2 (2 * R)) u Du H ut →
      AEStronglyMeasurable A (volume.restrict (cylinder Z (2 * R))) →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ y ∂volume.restrict (cylinder Z (2 * R)), ‖A y - A₀‖ ≤ ω₀) →
      eLpNorm H p ((parabolic d).avgMeasure Z R) ≤ ENNReal.ofReal C *
        (eLpNorm H 2 ((parabolic d).avgMeasure Z (2 * R)) +
          eLpNorm (fun y ↦ ut y - hessianTrace (A y) (H y)) p
            ((parabolic d).avgMeasure Z (2 * R))) := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  have hs1 : (1 : ℝ) < p / 2 := by linarith
  have hd : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.pos
  obtain ⟨δ, C₀, hδ, hmain⟩ := exists_lintegral_gradient_rpow_le d hlam Lam hs1
  obtain ⟨K, hK, hnorm⟩ := exists_eLpNorm_le_of_lintegral_rpow_le (parabolic d) hp C₀ (2 * d)
  obtain ⟨ω₀, hω0, hωδ⟩ := exists_mul_ofReal_sq_eq (c := 2 * (d : ℕ)) (by positivity) hδ hd
  push_cast at hωδ
  refine ⟨ω₀, K, hω0, hK, fun Z R A A₀ u ut Du H hR hu mA hlow hup hω ↦ ?_⟩
  have mH := hu.memLp_hessian
  have mt := hu.memLp_timeDeriv
  have mg := hu.memLp_sub_hessianTrace A₀
  rw [← restrict_cylinder] at mH mt mg
  set b := stdOrthonormalBasis ℝ (𝔼 d) with hb
  set h : ℝ × (𝔼 d) → ℝ := fun y ↦ ut y - hessianTrace (A y) (H y) with hh
  have mh : AEStronglyMeasurable h (volume.restrict (cylinder Z (2 * R))) :=
    mt.aestronglyMeasurable.sub (aestronglyMeasurable_hessianTrace mA mH.aestronglyMeasurable)
  have hcard : Fintype.card (Fin (finrank ℝ (𝔼 d))) = (d : ℕ) := by simp
  have hωδ' : 2 * (Fintype.card (Fin (finrank ℝ (𝔼 d))) : ℝ≥0∞) *
      ENNReal.ofReal (finrank ℝ (𝔼 d) * ω₀) ^ 2 = δ := by
    rw [hcard, finrank_euclideanSpace_fin]
    exact hωδ
  have h1 := hmain A₀ hlow hup Z R (fun i y ↦ -((ut y - hessianTrace A₀ (H y)) • b i)) (fun _ ↦ 0)
    (fun i y ↦ Du y (b i)) (fun i y ↦ (H y).flip (b i)) (fun y ↦ (2 * d : ℝ≥0) * ‖h y‖ₑ ^ 2) hR
    (fun i ↦ hu.isWeakSolution_deriv A₀ (b i)) (fun _ ↦ MemLp.zero)
    (fun i ↦ ((ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp_memLp' mg).neg)
    ((mh.eNorm.pow_const 2).const_mul _) ?_
  · refine hnorm Z R H h (fun y ↦ ∑ i, ‖(H y).flip (b i)‖ₑ ^ 2) _ hR mH.aestronglyMeasurable mh
      (ae_of_all _ fun y ↦ (enorm_sq_le_sum_and_sum_le b (H y)).1) (ae_of_all _ fun y ↦ ?_)
      (ae_of_all _ fun y ↦ le_rfl) h1
    refine (enorm_sq_le_sum_and_sum_le b (H y)).2.trans ?_
    rw [hcard]
    push_cast
    gcongr
    exact le_mul_of_one_le_left zero_le one_le_two
  · filter_upwards [hω] with y hy
    have h2 := sum_enorm_sub_hessianTrace_smul_le b hy (ut y) (H y)
    rw [hωδ', hcard] at h2
    simp only [Pi.zero_apply, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, eNorm_neg]
    refine h2.trans (add_le_add ?_ (le_of_eq ?_))
    · gcongr
      exact (enorm_sq_le_sum_and_sum_le b (H y)).1
    · push_cast
      rfl

/-- **Caccioppoli's inequality for constant coefficients.** If `w` solves
`∂ₜw − ∇·(A₀ ∇w) = f − ∇·F` in `Q_{2r}(z)`, then
`‖∇w‖_{L²(Q_r)} ≤ C (r⁻¹ ‖w‖_{L²(Q_{2r})} + ‖F‖_{L²(Q_{2r})} + r ‖f‖_{L²(Q_{2r})})`. -/
theorem exists_eLpNorm_deriv_le_of_const (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : ℝ × 𝔼 d) (r : ℝ) (F : ℝ × (𝔼 d) → 𝔼 d) (f w : ℝ × (𝔼 d) → ℝ)
      (Dw : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < r →
      IsWeakSolution (z.1 - (2 * r) ^ 2) z.1 (openBall z.2 (2 * r)) (fun _ ↦ A₀) 0 f F w Dw →
      MemLp f 2 (volume.restrict (cylinder z (2 * r))) →
      MemLp F 2 (volume.restrict (cylinder z (2 * r))) →
      eLpNorm Dw 2 (volume.restrict (cylinder z r)) ≤
        C * (ENNReal.ofReal r⁻¹ * eLpNorm w 2 (volume.restrict (cylinder z (2 * r))) +
          eLpNorm F 2 (volume.restrict (cylinder z (2 * r))) +
          ENNReal.ofReal r * eLpNorm f 2 (volume.restrict (cylinder z (2 * r)))) := by
  obtain ⟨C, hC, hcac⟩ := exists_eLpNorm_deriv_le d hlam Lam 0
  refine ⟨4 * C.toNNReal, fun A₀ hlow hup z r F f w Dw hr hw hf hF ↦ ?_⟩
  have h1 := hcac z (2 * r) (fun _ ↦ A₀) 0 F f w Dw 0 (by positivity) hw
    (isEllipticCoeff_const hlam hlow hup _) (by simp) hf hF
  rw [mul_div_cancel_left₀ _ two_ne_zero, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat] at h1
  set N := eLpNorm Dw 2 (volume.restrict (cylinder z r))
  set nw := eLpNorm w 2 (volume.restrict (cylinder z (2 * r)))
  set nF := eLpNorm F 2 (volume.restrict (cylinder z (2 * r)))
  set nf := eLpNorm f 2 (volume.restrict (cylinder z (2 * r)))
  have hrr : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
  have hCc : ENNReal.ofReal C = C.toNNReal := rfl
  rw [hCc] at h1
  push_cast
  have h2 : ∀ a : ℝ≥0∞, a ≤ 4 * a := fun a ↦ le_mul_of_one_le_left zero_le (by norm_num)
  have h3 : ∀ a : ℝ≥0∞, 2 * a ≤ 4 * a := fun a ↦ mul_le_mul' (by norm_num) le_rfl
  calc N ≤ 2 * N := le_mul_of_one_le_left zero_le one_le_two
    _ = ENNReal.ofReal r⁻¹ * (2 * ENNReal.ofReal r * N) := by
        rw [show ENNReal.ofReal r⁻¹ * (2 * ENNReal.ofReal r * N) =
          2 * (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) * N by ring, hrr, mul_one]
    _ ≤ ENNReal.ofReal r⁻¹ * (C.toNNReal * (nw + 2 * ENNReal.ofReal r *
          (nF + 2 * ENNReal.ofReal r * nf))) := by gcongr
    _ = C.toNNReal * (ENNReal.ofReal r⁻¹ * nw + (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) *
          (2 * nF + 4 * (ENNReal.ofReal r * nf))) := by ring
    _ ≤ C.toNNReal * (4 * (ENNReal.ofReal r⁻¹ * nw) +
          (4 * nF + 4 * (ENNReal.ofReal r * nf))) := by
        rw [hrr, one_mul]
        exact mul_le_mul' le_rfl (add_le_add (h2 _) (add_le_add (h3 _) le_rfl))
    _ = _ := by ring

/-- **One second derivative for constant coefficients**: the bound of `∇∂_e u` for `‖e‖ = 1` and
`u ∈ W^{2,1}_2(Q_{4r}(z))` by `u` and `∂ₜu − tr(A₀ D²u)`. -/
theorem MemW21.exists_eLpNorm_two_flip_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : ℝ × 𝔼 d) (r : ℝ) (u ut : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ)
      (H : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (e : 𝔼 d), 0 < r → ‖e‖ = 1 →
      MemW21 (z.1 - (4 * r) ^ 2) z.1 (openBall z.2 (4 * r)) u Du H ut →
      eLpNorm (fun y ↦ (H y).flip e) 2 (volume.restrict (cylinder z r)) ≤
        C * (ENNReal.ofReal r⁻¹ ^ 2 * eLpNorm u 2 (volume.restrict (cylinder z (4 * r))) +
          eLpNorm (fun y ↦ ut y - hessianTrace A₀ (H y)) 2
            (volume.restrict (cylinder z (4 * r)))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_deriv_le_of_const d hlam Lam
  refine ⟨C * (C * 2 + 1), fun A₀ hlow hup z r u ut Du H e hr he hu ↦ ?_⟩
  have mg := hu.memLp_sub_hessianTrace A₀
  have hv := hu.isWeakSolution A₀
  have hu2 := hu.mono (S₀ := z.1 - (2 * r) ^ 2) (S₁ := z.1) (Ω' := openBall z.2 (2 * r))
    (by nlinarith) le_rfl (show openBall z.2 (2 * r) ≤ openBall z.2 (4 * r) from
      ball_subset_ball (by linarith))
  have hw := hu2.isWeakSolution_deriv A₀ e
  have mDu := hu2.memL2H1.memLp_cylinder.2
  rw [← restrict_cylinder] at mg
  set g : ℝ × (𝔼 d) → ℝ := fun y ↦ ut y - hessianTrace A₀ (H y) with hg
  have hr2 : volume.restrict (cylinder z (2 * r)) ≤ volume.restrict (cylinder z (4 * r)) :=
    Measure.restrict_mono (cylinder_subset_cylinder z (by positivity) (by linarith)) le_rfl
  set nu := eLpNorm u 2 (volume.restrict (cylinder z (4 * r))) with hnu
  set ng := eLpNorm g 2 (volume.restrict (cylinder z (4 * r))) with hng
  have hrr : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
  -- the gradient on the cylinder of radius `2r`
  have hDu : eLpNorm Du 2 (volume.restrict (cylinder z (2 * r))) ≤
      C * (ENNReal.ofReal r⁻¹ * nu + 2 * ENNReal.ofReal r * ng) := by
    have h1 := hC A₀ hlow hup z (2 * r) 0 g u Du (by positivity)
    rw [show 2 * (2 * r) = 4 * r by ring] at h1
    refine (h1 hv mg MemLp.zero).trans ?_
    rw [eLpNorm_zero, add_zero, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    gcongr
    linarith
  have mge : MemLp (fun y ↦ -(g y • e)) 2 (volume.restrict (cylinder z (4 * r))) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ e).comp_memLp' mg).neg
  have h1 := hC A₀ hlow hup z r (fun y ↦ -(g y • e)) 0 (fun y ↦ Du y e) _ hr hw MemLp.zero
    (mge.mono_measure hr2)
  rw [eLpNorm_zero, mul_zero, add_zero] at h1
  have h3 : eLpNorm (fun y ↦ Du y e) 2 (volume.restrict (cylinder z (2 * r))) ≤
      eLpNorm Du 2 (volume.restrict (cylinder z (2 * r))) := by
    refine eLpNorm_mono (memLp_clm_apply mDu e).aestronglyMeasurable fun y ↦ ?_
    have h4 := (Du y).le_opNorm e
    rwa [he, mul_one] at h4
  have h5 : eLpNorm (fun y ↦ -(g y • e)) 2 (volume.restrict (cylinder z (2 * r))) ≤ ng := by
    refine (eLpNorm_mono_measure _ hr2).trans (eLpNorm_mono mge.aestronglyMeasurable fun y ↦ ?_)
    rw [norm_neg, norm_smul, he, mul_one]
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

/-- **Second derivatives for constant coefficients.** For `u ∈ W^{2,1}_2(Q_{4r}(z))`,
`‖D²u‖_{L²(Q_r)} ≤ C (r⁻² ‖u‖_{L²(Q_{4r})} + ‖∂ₜu − tr(A₀ D²u)‖_{L²(Q_{4r})})`. -/
theorem MemW21.exists_eLpNorm_two_hessian_le_of_const (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : ℝ × 𝔼 d) (r : ℝ) (u ut : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ)
      (H : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ), 0 < r →
      MemW21 (z.1 - (4 * r) ^ 2) z.1 (openBall z.2 (4 * r)) u Du H ut →
      eLpNorm H 2 (volume.restrict (cylinder z r)) ≤
        C * (ENNReal.ofReal r⁻¹ ^ 2 * eLpNorm u 2 (volume.restrict (cylinder z (4 * r))) +
          eLpNorm (fun y ↦ ut y - hessianTrace A₀ (H y)) 2
            (volume.restrict (cylinder z (4 * r)))) := by
  obtain ⟨C, hC⟩ := MemW21.exists_eLpNorm_two_flip_le d hlam Lam
  refine ⟨d * C, fun A₀ hlow hup z r u ut Du H hr hu ↦ ?_⟩
  set b := stdOrthonormalBasis ℝ (𝔼 d) with hb
  have hi := fun i ↦ hC A₀ hlow hup z r u ut Du H (b i) hr (b.norm_eq_one i) hu
  have hres : volume.restrict (cylinder z r) ≤ volume.restrict (cylinder z (4 * r)) :=
    Measure.restrict_mono (cylinder_subset_cylinder z hr.le (by linarith)) le_rfl
  have mH := hu.memLp_hessian
  have mHi := fun i ↦ (hu.memL2H1_deriv (b i)).memLp_cylinder.2
  rw [← restrict_cylinder] at mH
  have hsum := eLpNorm_le_sum_of_norm_le (G := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (p := 2) one_le_two
    (mH.aestronglyMeasurable.mono_measure hres)
    (fun i ↦ (mHi i).aestronglyMeasurable.mono_measure hres)
    (ae_of_all _ fun y ↦ norm_le_sum_flip_apply b (H y))
  refine hsum.trans ((Finset.sum_le_sum fun i _ ↦ hi i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The interior `W^{2,1}_2` estimate.** If `|A − A₀| ≤ ω₀` in `Q_R(Z)`, then
`‖D²u‖_{L²(Q_{R/4})} ≤ C (R⁻² ‖u‖_{L²(Q_R)} + ‖∂ₜu − tr(A D²u)‖_{L²(Q_R)})` for
`u ∈ W^{2,1}_2(Q_R(Z))`. -/
theorem MemW21.exists_eLpNorm_two_hessian_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ (ω₀ : ℝ) (C : ℝ≥0), 0 < ω₀ ∧ ∀ (Z : ℝ × 𝔼 d) (R : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u ut : ℝ × (𝔼 d) → ℝ)
      (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (H : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ), 0 < R →
      MemW21 (Z.1 - R ^ 2) Z.1 (openBall Z.2 R) u Du H ut →
      AEStronglyMeasurable A (volume.restrict (cylinder Z R)) →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ y ∂volume.restrict (cylinder Z R), ‖A y - A₀‖ ≤ ω₀) →
      eLpNorm H 2 (volume.restrict (cylinder Z (R / 4))) ≤
        C * (ENNReal.ofReal R⁻¹ ^ 2 * eLpNorm u 2 (volume.restrict (cylinder Z R)) +
          eLpNorm (fun y ↦ ut y - hessianTrace (A y) (H y)) 2
            (volume.restrict (cylinder Z R))) := by
  obtain ⟨C₁, hC₁⟩ := MemW21.exists_eLpNorm_two_hessian_le_of_const d hlam Lam
  obtain ⟨ε, C₂, hε, habs⟩ := exists_eLpNorm_le_of_cylinder_absorption d 2
  have hd : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.pos
  obtain ⟨ω₀, hω0, hsmall⟩ := exists_mul_ofReal_le C₁ hε hd
  refine ⟨ω₀, C₂ * C₁, hω0, fun Z R A A₀ u ut Du H hR hu mA hlow hup hω ↦ ?_⟩
  have mH := hu.memLp_hessian
  have mt := hu.memLp_timeDeriv
  rw [← restrict_cylinder] at mH mt
  set nu := eLpNorm u 2 (volume.restrict (cylinder Z R)) with hnu
  set nh := eLpNorm (fun y ↦ ut y - hessianTrace (A y) (H y)) 2
    (volume.restrict (cylinder Z R)) with hnh
  have key := habs (G := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (g := H)
    (a := C₁ * (ENNReal.ofReal R⁻¹ ^ 2 * nu + nh)) one_le_two hR mH ?_
  · refine key.trans (le_of_eq ?_)
    push_cast
    ring
  intro z r hr hrR h0 h1 hball
  have hres : volume.restrict (cylinder z (4 * r)) ≤ volume.restrict (cylinder Z R) := by
    rw [restrict_cylinder Z]
    exact restrict_cylinder_le h0 h1 hball
  have h4 : ENNReal.ofReal r⁻¹ = ENNReal.ofReal (R / r) * ENNReal.ofReal R⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have h5 : 1 ≤ ENNReal.ofReal (R / r) ^ 2 :=
    one_le_pow₀ (ENNReal.one_le_ofReal.2 ((one_le_div hr).2 hrR))
  set N := eLpNorm H 2 (volume.restrict (cylinder z (4 * r))) with hN
  have h6 := hC₁ A₀ hlow hup z r u ut Du H hr
    (hu.mono h0 h1 (show openBall z.2 (4 * r) ≤ openBall Z.2 R from hball))
  have h7 := eLpNorm_sub_hessianTrace_le (p := 2) one_le_two (mt.aestronglyMeasurable.mono_measure
    hres) (mA.mono_measure hres) (mH.aestronglyMeasurable.mono_measure hres) (ae_mono hres hω)
  rw [finrank_euclideanSpace_fin] at h7
  calc _ ≤ C₁ * (ENNReal.ofReal r⁻¹ ^ 2 * nu + (nh + ENNReal.ofReal (d * ω₀) * N)) :=
        h6.trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (eLpNorm_mono_measure _ hres))
          (h7.trans (add_le_add (eLpNorm_mono_measure _ hres) le_rfl))))
    _ = ENNReal.ofReal (R / r) ^ 2 * (C₁ * (ENNReal.ofReal R⁻¹ ^ 2 * nu)) + 1 * (C₁ * nh) +
          C₁ * ENNReal.ofReal (d * ω₀) * N := by
        rw [h4]
        ring
    _ ≤ ENNReal.ofReal (R / r) ^ 2 * (C₁ * (ENNReal.ofReal R⁻¹ ^ 2 * nu)) +
          ENNReal.ofReal (R / r) ^ 2 * (C₁ * nh) + ε * N := by gcongr
    _ = _ := by ring

/-- **The interior `W^{2,1}_p` estimate**, `2 < p < ∞`. If `|A − A₀| ≤ ω₀` in `Q_R(Z)`, then
`(⨍_{Q_{R/8}} |D²u|^p)^{1/p} ≤ C (R⁻² (⨍_{Q_R} |u|²)^{1/2} +
(⨍_{Q_R} |∂ₜu − tr(A D²u)|^p)^{1/p})` for `u ∈ W^{2,1}_2(Q_R(Z))`. -/
theorem MemW21.exists_eLpNorm_hessian_le_of_data (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {p : ℝ≥0} (hp : 2 < p) :
    ∃ (ω₀ : ℝ) (C : ℝ≥0), 0 < ω₀ ∧ ∀ (Z : ℝ × 𝔼 d) (R : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u ut : ℝ × (𝔼 d) → ℝ)
      (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (H : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ), 0 < R →
      MemW21 (Z.1 - R ^ 2) Z.1 (openBall Z.2 R) u Du H ut →
      AEStronglyMeasurable A (volume.restrict (cylinder Z R)) →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ y ∂volume.restrict (cylinder Z R), ‖A y - A₀‖ ≤ ω₀) →
      eLpNorm H p ((parabolic d).avgMeasure Z (R / 8)) ≤
        C * (ENNReal.ofReal R⁻¹ ^ 2 * eLpNorm u 2 ((parabolic d).avgMeasure Z R) +
          eLpNorm (fun y ↦ ut y - hessianTrace (A y) (H y)) p ((parabolic d).avgMeasure Z R)) := by
  obtain ⟨ω₁, K, hω₁, hK, h₁⟩ := MemW21.exists_eLpNorm_hessian_le d hlam Lam hp
  obtain ⟨ω₂, C, hω₂, h₂⟩ := MemW21.exists_eLpNorm_two_hessian_le d hlam Lam
  have hp2 : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = ENNReal.ofReal K *
      (ENNReal.ofReal (4 ^ (parabolic d).dim) ^ (1 / (2 : ℝ≥0∞).toReal) * C +
        ENNReal.ofReal (4 ^ (parabolic d).dim)) := ⟨_, rfl⟩
  have hMt : M ≠ ∞ := by
    rw [hM]
    have h4 : ENNReal.ofReal (4 ^ (parabolic d).dim) ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)
    finiteness
  refine ⟨min ω₁ ω₂, M.toNNReal, lt_min hω₁ hω₂, fun Z R A A₀ u ut Du H hR hu mA hlow hup hω ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hMt, hM]
  have mH := hu.memLp_hessian
  have mt := hu.memLp_timeDeriv
  rw [← restrict_cylinder] at mH mt
  have mh := mt.aestronglyMeasurable.sub
    (aestronglyMeasurable_hessianTrace mA mH.aestronglyMeasurable)
  have h28 : 2 * (R / 8) = R / 4 := by ring
  have hres : volume.restrict (cylinder Z (R / 4)) ≤ volume.restrict (cylinder Z R) :=
    Measure.restrict_mono (cylinder_subset_cylinder Z (by positivity) (by linarith)) le_rfl
  have hu4 := hu.mono (S₀ := Z.1 - (R / 4) ^ 2) (S₁ := Z.1) (Ω' := openBall Z.2 (R / 4))
    (by nlinarith) le_rfl (show openBall Z.2 (R / 4) ≤ openBall Z.2 R from
      ball_subset_ball (by linarith))
  have h3 := h₁ Z (R / 8) A A₀ u ut Du H (by positivity)
  rw [h28] at h3
  exact eLpNorm_avgMeasure_le_of_two_step (G := parabolic d)
    (F := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) hp2 hR (mH.aestronglyMeasurable.mono_measure hres)
    hu.memL2H1.memLp_cylinder.1.aestronglyMeasurable mh
    (h3 hu4 (mA.mono_measure hres) hlow hup
      (ae_mono hres (hω.mono fun x hx ↦ hx.trans (min_le_left _ _))))
    (h₂ Z R A A₀ u ut Du H hR hu mA hlow hup (hω.mono fun x hx ↦ hx.trans (min_le_right _ _)))

/-- The second derivatives and the derivative in time are in `L^p(Q_{R/8}(Z))` if
`∂ₜu − tr(A D²u) ∈ L^p(Q_R(Z))` and `A` is close to a constant matrix. -/
theorem MemW21.exists_memLp_cylinder (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {p : ℝ≥0}
    (hp : 2 < p) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ (Z : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (u ut : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ)
      (H : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ), 0 < R →
      MemW21 (Z.1 - R ^ 2) Z.1 (openBall Z.2 R) u Du H ut →
      AEStronglyMeasurable A (volume.restrict (cylinder Z R)) →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ y ∂volume.restrict (cylinder Z R), ‖A y - A₀‖ ≤ ω₀) →
      (∀ᵐ y ∂volume.restrict (cylinder Z R), ‖A y‖ ≤ Lam) →
      MemLp (fun y ↦ ut y - hessianTrace (A y) (H y)) p (volume.restrict (cylinder Z R)) →
      MemLp H p (volume.restrict (cylinder Z (R / 8))) ∧
        MemLp ut p (volume.restrict (cylinder Z (R / 8))) := by
  obtain ⟨ω₀, C, hω₀, hmain⟩ := MemW21.exists_eLpNorm_hessian_le_of_data d hlam Lam hp
  refine ⟨ω₀, hω₀, fun Z R A A₀ u ut Du H hR hu mA hlow hup hω hA hf ↦ ?_⟩
  have hres : volume.restrict (cylinder Z (R / 8)) ≤ volume.restrict (cylinder Z R) :=
    Measure.restrict_mono (cylinder_subset_cylinder Z (by positivity) (by linarith)) le_rfl
  have hHp : MemLp H p (volume.restrict (cylinder Z (R / 8))) := by
    refine memLp_restrict_of_eLpNorm_avgMeasure_lt_top (G := parabolic d)
      (F := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (two_pos.trans hp).ne' (by positivity)
      ((hmain Z R A A₀ u ut Du H hR hu mA hlow hup hω).trans_lt ?_) (ae_eq_refl _)
    have h1 := ((memLp_avgMeasure_iff (G := parabolic d) hR).2
      hu.memL2H1.memLp_cylinder.1).eLpNorm_lt_top
    have h2 := ((memLp_avgMeasure_iff (G := parabolic d) hR).2 hf).eLpNorm_lt_top
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by finiteness) h1, h2⟩)
  refine ⟨hHp, ?_⟩
  have h3 := memLp_hessianTrace_of_norm_le (mA.mono_measure hres) (ae_mono hres hA) hHp
  exact ((hf.mono_measure hres).add h3).ae_eq (ae_of_all _ fun y ↦ sub_add_cancel _ _)

/-- **`W^{2,1}_p` regularity for continuous coefficients**, `2 < p < ∞`. Let `u ∈ W^{2,1}_2((T₀, T₁)
× Ω)`, where the matrix `A` is elliptic and continuous on `(T₀, T₁] × Ω`, and let `∂ₜu − tr(A D²u) ∈
L^p`. Then `D²u` and `∂ₜu` are in `L^p(K)` for every compact subset `K` of `(T₀, T₁] × Ω`. -/
theorem MemW21.memLp_of_continuousOn {T₀ T₁ lam Lam B : ℝ} {Ω : Opens (𝔼 d)}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {u ut : ℝ × (𝔼 d) → ℝ}
    {Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} {H : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} {p : ℝ≥0}
    (hp : 2 < p) (hu : MemW21 T₀ T₁ Ω u Du H ut)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hc : ContinuousOn A (Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))))
    (hf : MemLp (fun y ↦ ut y - hessianTrace (A y) (H y)) p
      (volume.restrict (timeCylinder T₀ T₁ Ω))) {K : Set (ℝ × 𝔼 d)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))) :
    MemLp H p (volume.restrict K) ∧ MemLp ut p (volume.restrict K) := by
  obtain ⟨ω₀, hω₀, hmain⟩ := MemW21.exists_memLp_cylinder d hA.lam_pos Lam hp
  have hH : ∀ z ∈ K, ∃ U ∈ 𝓝[K] z, MemLp H p (volume.restrict U) ∧
      MemLp ut p (volume.restrict U) := fun z hz ↦ by
    obtain ⟨hlow, hup⟩ := hA.of_continuousOn hc (hKΩ hz)
    have hV : {y | ‖A y - A z‖ < ω₀} ∈ 𝓝[Ioc T₀ T₁ ×ˢ (Ω : Set (𝔼 d))] z :=
      ((hc z (hKΩ hz)).sub continuousWithinAt_const).norm.eventually_lt_const (by simpa using hω₀)
    obtain ⟨R, ⟨h0, h1, h2, h3, -, h5⟩, hR⟩ := ((eventually_cylinder_nhds
      (M := 8) (by norm_num) (hKΩ hz) hV).and self_mem_nhdsWithin).exists
    have hR : 0 < R := hR
    set v := pastVertex T₁ z (R / 2) with hv
    have hres : volume.restrict (cylinder v (8 * R)) ≤ volume.restrict (timeCylinder T₀ T₁ Ω) :=
      restrict_cylinder_le h0 h1 h2
    have key := hmain v (8 * R) A (A z) u ut Du H (by positivity)
      (hu.mono h0 h1 (show openBall z.2 (8 * R) ≤ Ω from h2))
      (hA.aestronglyMeasurable.mono_measure hres) hlow hup
      ((ae_restrict_iff' (measurableSet_cylinder _ _)).2 (ae_of_all _ fun y hy ↦ (h3 hy).le))
      (ae_mono hres hA.upper) (hf.mono_measure hres)
    rw [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)] at key
    exact ⟨cylinder v R, nhdsWithin_mono _ hKΩ h5, key⟩
  refine ⟨memLp_restrict_of_isCompact (G := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) hK fun z hz ↦ ?_,
    memLp_restrict_of_isCompact hK fun z hz ↦ ?_⟩
  · obtain ⟨U, hU, h, -⟩ := hH z hz
    exact ⟨U, hU, h⟩
  · obtain ⟨U, hU, -, h⟩ := hH z hz
    exact ⟨U, hU, h⟩

end EllipticRegularity.Parabolic
