import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.Setup
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.BumpEstimates

/-!
# Tools for the estimates on the new defect field (Section 5)

Generic `L¹` bounds on concentrated bumps `gbump`, on their products with slow coefficients
and their derivatives along a direction, on the antidivergence of a vector field, and on the
directional antidivergence `R_N` (3.10) in terms of `oscErr`-type sums.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

namespace Base

variable {n : ℕ} (B : Base n) (Q : Params n)

theorem exists_profile_bound : ∃ K, 1 ≤ K ∧ ∀ k ≤ B.N + 1, ∀ s, |deriv^[k] B.P.φ s| ≤ K := by
  choose C hC0 hC using fun k : ℕ => ((Profile.isBumpProfile B.P).iterate_deriv k).exists_bound
  refine ⟨1 + ∑ k ∈ Finset.range (B.N + 2), C k, ?_, fun k hk s => ?_⟩
  · linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (B.N + 2)) => hC0 k]
  · have h1 := Finset.single_le_sum (f := C) (fun k _ => hC0 k)
      (Finset.mem_range.2 (show k < B.N + 2 by omega))
    linarith [hC k s]

/-- The squared profiles (`Φⱼ² = gbump φsq`). -/
noncomputable def φsq : Fin (n + 1) → ℝ → ℝ := fun i s => B.φs i s ^ 2

theorem φsq_bump : ∀ i, IsBumpProfile (B.φsq i) := fun i => (B.φs_bump i).sq

theorem Phi_sq (j : Fin (n + 1)) (t : ℝ) (y : Fin (n + 1) → ℝ) :
    B.Phi Q j t y ^ 2 = gbump B.φsq Q.μ Q.lam (mshift (Q.lam * Q.om) t j) y :=
  gbump_sq _ _ _ _ _

theorem abs_φs_le {K : ℝ} (hK : ∀ k ≤ B.N + 1, ∀ s, |deriv^[k] B.P.φ s| ≤ K) :
    ∀ i s, |B.φs i s| ≤ K := fun _ s => hK 0 (Nat.zero_le _) s

theorem abs_φsq_le {K : ℝ} (_hK1 : 1 ≤ K) (hK : ∀ k ≤ B.N + 1, ∀ s, |deriv^[k] B.P.φ s| ≤ K) :
    ∀ i s, |B.φsq i s| ≤ 2 * K ^ 2 := by
  intro i s
  have h := B.abs_φs_le hK i s
  simp only [φsq, abs_pow]
  have : |B.φs i s| ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

theorem deriv_φsq_le {K : ℝ} (hK1 : 1 ≤ K) (hK : ∀ k ≤ B.N + 1, ∀ s, |deriv^[k] B.P.φ s| ≤ K)
    (σ : Fin (n + 1)) : ∀ m ≤ 1, ∀ s, |deriv^[m] (B.φsq σ) s| ≤ 2 * K ^ 2 := by
  intro m hm s
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · exact B.abs_φsq_le hK1 hK σ s
  · have hd : HasDerivAt (fun s => B.P.φ s ^ 2) ((2 : ℕ) * B.P.φ s ^ (2 - 1) * deriv B.P.φ s) s :=
      ((B.P.smooth.differentiable (by simp)) s).hasDerivAt.pow 2
    have e : deriv^[1] (B.φsq σ) s = (2 : ℕ) * B.P.φ s ^ (2 - 1) * deriv B.P.φ s := hd.deriv
    rw [e]
    have h0 := hK 0 (Nat.zero_le _) s
    have h1 := hK 1 (by omega) s
    simp only [Function.iterate_zero, id, Function.iterate_one] at h0 h1
    simp only [Nat.cast_ofNat, abs_mul, abs_two, show 2 - 1 = 1 from rfl, pow_one]
    have : |B.P.φ s| * |deriv B.P.φ s| ≤ K * K :=
      mul_le_mul h0 h1 (abs_nonneg _) (by linarith)
    nlinarith

theorem abs_φsD_le {K : ℝ} (hK : ∀ k ≤ B.N + 1, ∀ s, |deriv^[k] B.P.φ s| ≤ K) (j : Fin (n + 1)) :
    ∀ i s, |Function.update B.φs j (deriv B.P.φ) i s| ≤ K :=
  abs_update_le (B.abs_φs_le hK) (fun s => hK 1 (by omega) s) j

theorem deriv_φsD_le {K : ℝ} (hK : ∀ k ≤ B.N + 1, ∀ s, |deriv^[k] B.P.φ s| ≤ K)
    (j : Fin (n + 1)) :
    ∀ m ≤ B.N, ∀ s, |deriv^[m] (Function.update B.φs j (deriv B.P.φ) (B.σ j)) s| ≤ K := by
  intro m hm s
  rw [Function.update_of_ne (B.σ_ne j)]
  exact hK m (by omega) s

theorem abs_psi_le (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : |B.psi Q j x| ≤ Real.sqrt 2 := by
  have h := abs_oscDir_le (σ := B.σ j) (θ := 0) Q.ν_ne 0 x
  rw [pow_zero] at h
  rw [psi, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  calc Real.sqrt 2 * |oscDir (B.σ j) Q.ν 0 0 x| ≤ Real.sqrt 2 * 1 := by gcongr
    _ = _ := mul_one _

theorem psi_sq_le (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : |B.psi Q j x ^ 2| ≤ 2 := by
  rw [abs_pow]
  have h := B.abs_psi_le Q j x
  calc |B.psi Q j x| ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 2 := Real.sq_sqrt (by norm_num)

theorem μ_rpow_dR : Q.μ ^ B.dR = Q.μ ^ (n + 1) := by
  rw [dR, Real.rpow_natCast]

theorem μab_mul_μd : Q.μ ^ B.a * Q.μ ^ B.b * Q.μ ^ (-((n + 1 : ℕ) : ℝ)) = 1 := by
  rw [← Real.rpow_add Q.μ_pos, ← Real.rpow_add Q.μ_pos, B.a_add_b, dR, add_neg_cancel,
    Real.rpow_zero]

theorem μa_mul_μd : Q.μ ^ B.a * Q.μ ^ (-((n + 1 : ℕ) : ℝ)) = Q.μ ^ (-B.b) := by
  rw [← Real.rpow_add Q.μ_pos]
  congr 1
  have := B.a_add_b
  unfold dR at this
  linarith

theorem μb_mul_μd : Q.μ ^ B.b * Q.μ ^ (-((n + 1 : ℕ) : ℝ)) = Q.μ ^ (-B.a) := by
  rw [← Real.rpow_add Q.μ_pos]
  congr 1
  have := B.a_add_b
  unfold dR at this
  linarith

/-- `‖c · μ^e Φⱼ ψⱼ‖_{L¹} ≤ K_c μ^e √2 μ^{−d} K^d`. -/
theorem eLpNorm_mul_Phi_psi_le {K : ℝ} (hK : ∀ k ≤ B.N + 1, ∀ s, |deriv^[k] B.P.φ s| ≤ K)
    (j : Fin (n + 1)) (t : ℝ) (e : ℝ) {c : (Fin (n + 1) → ℝ) → ℝ} {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hc : ∀ y, |c y| ≤ Kc) :
    eLpNorm (fun y => c y * (Q.μ ^ e * B.Phi Q j t y * B.psi Q j y)) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (Kc * Q.μ ^ e * Real.sqrt 2 * (Q.μ ^ (-((n + 1 : ℕ) : ℝ)) * K ^ (n + 1))) := by
  have hμe : 0 ≤ Q.μ ^ e := Real.rpow_nonneg Q.μ_pos.le e
  refine eLpNorm_le_of_abs_le_mul_gbump B.φs_bump Q.two_le_μ Q.lam_ne
    (mshift (Q.lam * Q.om) t j) (B.abs_φs_le hK)
    (by positivity) fun y => ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμe]
  have h1 := hc y
  have h2 := B.abs_psi_le Q j y
  have h3 : |B.Phi Q j t y| = |gbump B.φs Q.μ Q.lam (mshift (Q.lam * Q.om) t j) y| := rfl
  rw [h3]
  have h4 := abs_nonneg (gbump B.φs Q.μ Q.lam (mshift (Q.lam * Q.om) t j) y)
  calc |c y| * (Q.μ ^ e * |gbump B.φs Q.μ Q.lam (mshift (Q.lam * Q.om) t j) y| * |B.psi Q j y|)
      ≤ Kc * (Q.μ ^ e * |gbump B.φs Q.μ Q.lam (mshift (Q.lam * Q.om) t j) y| * Real.sqrt 2) := by
        gcongr
    _ = _ := by ring

/-- `‖c · Qⱼ‖_{L¹} ≤ 2 K_c (2K²)^d / ω`. -/
theorem eLpNorm_mul_Qcor_le {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ k ≤ B.N + 1, ∀ s, |deriv^[k] B.P.φ s| ≤ K)
    (j : Fin (n + 1)) (t : ℝ) {c : (Fin (n + 1) → ℝ) → ℝ} {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hc : ∀ y, |c y| ≤ Kc) :
    eLpNorm (fun y => c y * B.Qcor Q j t y) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (2 * Kc * (2 * K ^ 2) ^ (n + 1) / Q.om) := by
  have hom := Q.om_pos
  have hab : 0 ≤ Q.μ ^ B.a * Q.μ ^ B.b := by
    have := Q.μ_pos; positivity
  have h := eLpNorm_le_of_abs_le_mul_gbump B.φsq_bump Q.two_le_μ Q.lam_ne
    (mshift (Q.lam * Q.om) t j) (B.abs_φsq_le hK1 hK)
    (M := Kc * Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b) * 2) (by positivity)
    (f := fun y => c y * B.Qcor Q j t y) fun y => by
      simp only [Qcor]
      rw [B.Phi_sq Q j t y]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hab, abs_of_pos (inv_pos.2 hom)]
      have h1 := hc y
      have h2 := B.psi_sq_le Q j y
      have h4 := abs_nonneg (gbump B.φsq Q.μ Q.lam (mshift (Q.lam * Q.om) t j) y)
      calc |c y| * (Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b)
            * |gbump B.φsq Q.μ Q.lam (mshift (Q.lam * Q.om) t j) y| * |B.psi Q j y ^ 2|)
          ≤ Kc * (Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b)
            * |gbump B.φsq Q.μ Q.lam (mshift (Q.lam * Q.om) t j) y| * 2) := by gcongr
        _ = _ := by ring
  refine h.trans (le_of_eq ?_)
  congr 1
  have e := B.μab_mul_μd Q
  calc Kc * Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b) * 2
        * (Q.μ ^ (-((n + 1 : ℕ) : ℝ)) * (2 * K ^ 2) ^ (n + 1))
      = 2 * Kc * (2 * K ^ 2) ^ (n + 1) / Q.om
        * (Q.μ ^ B.a * Q.μ ^ B.b * Q.μ ^ (-((n + 1 : ℕ) : ℝ))) := by
        field_simp
    _ = _ := by rw [e, mul_one]

end Base

end ConvexIntegration.ModenaSattig
