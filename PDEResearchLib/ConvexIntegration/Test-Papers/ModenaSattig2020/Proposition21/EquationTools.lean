import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.Setup

/-!
# Ingredients of the continuity-defect equation for the construction of Proposition 2.1

Helper lemmas for `Proposition21/Equation.lean`: zero data, the derivatives of the moving bumps,
the disjointness `Θᵢ Wⱼ = 0` (`i ≠ j`), the cancellation (4.15) and the divergences of the pieces
of the new defect field up to their spatial means.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig.Prop21

section general

variable {d : ℕ}

theorem pdIter_zero_fun (σ : Fin d) (k : ℕ) :
    pdIter σ k (fun _ : Fin d → ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pdIter_succ, ih, pd_const]; rfl

theorem dirAntidiv_zero_fun (σ : Fin d) (m : ℕ) (θ : ℝ) (N : ℕ) :
    dirAntidiv σ m θ N (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [dirAntidiv, pdIter_zero_fun, antidiv_zero_fun]

theorem hasDerivAt_spow_zero (q : ℝ) {ε : ℝ} (hε : 0 < ε) : HasDerivAt (spow q hε) 0 0 := by
  have hev : spow q hε =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [coeffCutoff.eventually_eq_zero hε (r := 0) (by simpa using hε)] with s hs
    simp [spow, hs]
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev

theorem differentiable_slice {F : ℝ → (Fin d → ℝ) → ℝ} (hF : IsSmoothPeriodic F) (t : ℝ) :
    Differentiable ℝ (F t) := (hF.contDiff_slice t).differentiable (by simp)

theorem differentiable_slice_vec {F : ℝ → (Fin d → ℝ) → Fin d → ℝ} (hF : IsSmoothPeriodic F)
    (t : ℝ) : Differentiable ℝ (F t) := (hF.contDiff_slice t).differentiable (by simp)

theorem pd_mul_apply {f g : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin d) (x : Fin d → ℝ) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x :=
  congrFun (pd_mul hf hg i) x

theorem pd_const_mul_apply {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (i : Fin d)
    (x : Fin d → ℝ) : pd i (fun y => c * f y) x = c * pd i f x :=
  congrFun (pd_const_smul hf c i) x

/-- `div (Σⱼ gⱼ eⱼ) = Σⱼ ∂ⱼ gⱼ`. -/
theorem div_sum_smul_unitVec {g : Fin d → (Fin d → ℝ) → ℝ} (hg : ∀ j, Differentiable ℝ (g j))
    (x : Fin d → ℝ) : div (fun y => ∑ j, g j y • unitVec j) x = ∑ j, pd j (g j) x := by
  rw [div_sum _ fun j _ => (hg j).smul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold div
  rw [Finset.sum_eq_single j]
  · congr 1; funext y; simp
  · intro i _ hi
    have : (fun y => (g j y • unitVec j) i) = fun _ => 0 := by funext y; simp [hi]
    rw [this, pd_const]; rfl
  · intro h; exact absurd (Finset.mem_univ j) h

theorem dt_time (f : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    dt (fun s (_ : Fin d → ℝ) => f s) t x = deriv f t := rfl

theorem integral_const_vol (n : ℕ) (c : ℝ) : ∫ _x, c ∂(vol (Fin (n + 1))) = c := by
  simp [measureReal_def, vol]

end general

variable {n : ℕ} (B : Base n) (Q : Params n)

/-! ### The moving bumps and the oscillation -/

theorem pd_psi_self (j : Fin (n + 1)) : pd j (B.psi Q j) = 0 := by
  have e : B.psi Q j = Real.sqrt 2 • oscDir (B.σ j) Q.ν 0 0 := rfl
  rw [e, pd_const_smul ((contDiff_oscDir _ _ _ _).differentiable (by simp)),
    pd_oscDir_of_ne (B.σ_ne j).symm, smul_zero]

theorem pd_Phi_self (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    pd j (B.Phi Q j t) x = Q.lam * Q.μ * B.PhiD Q j t x := by
  have h := pd_gbump B.φs_bump Q.two_le_μ (Q.lam : ℝ) (mshift (Q.lam * Q.om) t j) j
  exact congrFun h x

theorem hasDerivAt_Phi (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    HasDerivAt (fun s => B.Phi Q j s x) (-(Q.lam * Q.om * Q.μ) * B.PhiD Q j t x) t :=
  hasDerivAt_gbump_mshift B.φs_bump Q.two_le_μ (Q.lam : ℝ) (Q.lam * Q.om) j x t

theorem Phi_mul_Phi {i j : Fin (n + 1)} (hij : i ≠ j) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    B.Phi Q i t x * B.Phi Q j t x = 0 :=
  gbump_mul_gbump_eq_zero B.φs_bump B.φs_bump Q.μ_gt _ _ t hij x

theorem integral_Phi_sq_sub_one (j : Fin (n + 1)) (t : ℝ) :
    ∫ y, ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1) ∂(vol (Fin (n + 1))) = 0 := by
  have hc : Continuous fun y => B.Phi Q j t y ^ 2 := ((B.Phi_smooth Q j).continuous_slice t).pow 2
  rw [integral_sub ((integrable_vol_of_continuous hc).const_mul _) (integrable_const 1),
    integral_const_mul, integral_const_vol]
  have h := integral_gbump_mul_gbump B.φs_bump B.φs_bump Q.two_le_μ Q.lam_ne
    (mshift (Q.lam * Q.om) t j)
  have e : ∫ y, B.Phi Q j t y ^ 2 ∂(vol (Fin (n + 1))) = (Q.μ⁻¹) ^ (n + 1) := by
    simp_rw [sq]
    refine h.trans ?_
    simp only [Base.φs, ← sq, B.P.integral_sq_eq_one, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [e, ← Real.rpow_add Q.μ_pos, B.a_add_b, Base.dR, Real.rpow_natCast, ← mul_pow,
    mul_inv_cancel₀ Q.μ_pos.ne', one_pow, sub_self]

/-! ### The divergence of the perturbation -/

theorem w_eq (t : ℝ) : B.w Q t = fun y => ∑ j, (B.cB j t y * B.gW Q j t y) • unitVec j := by
  funext y; simp only [Base.w, Base.W, smul_smul]

theorem pd_cB_gW (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    pd j (fun y => B.cB j t y * B.gW Q j t y) x = B.fW Q j t x * B.psi Q j x := by
  have e : (fun y => B.cB j t y * B.gW Q j t y)
      = fun y => (B.cB j t y * (Q.μ ^ B.b * B.Phi Q j t y)) * B.psi Q j y := by
    funext y; simp only [Base.gW]; ring
  have hA : Differentiable ℝ fun y => B.cB j t y * (Q.μ ^ B.b * B.Phi Q j t y) :=
    differentiable_slice ((B.cB_smooth j).mul ((B.Phi_smooth Q j).const_smul _)) t
  rw [e, pd_mul_apply hA ((B.psi_contDiff Q j).differentiable (by simp)), pd_psi_self]
  simp [Base.fW]

theorem div_w (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (B.w Q t) x = ∑ j, B.fW Q j t x * B.psi Q j x := by
  rw [w_eq, div_sum_smul_unitVec
    (fun j => differentiable_slice ((B.cB_smooth j).mul (B.gW_smooth Q j)) t)]
  exact Finset.sum_congr rfl fun j _ => pd_cB_gW B Q j t x

/-- `∫ fⱼ G₀ = 0`: `fⱼ` is an `xⱼ`-derivative and `G₀` does not depend on `xⱼ`. -/
theorem integral_fW_mul (j : Fin (n + 1)) (t : ℝ) :
    ∫ y, B.fW Q j t y * oscDir (B.σ j) Q.ν 0 0 y ∂(vol (Fin (n + 1))) = 0 := by
  have hs := (B.cB_smooth j).mul ((B.Phi_smooth Q j).const_smul (Q.μ ^ B.b))
  have h := integral_mul_pd (f := fun y => B.cB j t y * (Q.μ ^ B.b * B.Phi Q j t y))
    (g := oscDir (B.σ j) Q.ν 0 0) ((hs.contDiff_slice t).of_le (by exact_mod_cast le_top))
    ((contDiff_oscDir _ _ _ _).of_le (by exact_mod_cast le_top)) (hs.periodic t)
    (isPeriodic_oscDir _ _ _ _) j
  rw [pd_oscDir_of_ne (B.σ_ne j).symm] at h
  simp only [Pi.zero_apply, mul_zero, integral_zero] at h
  have h2 := neg_eq_zero.1 h.symm
  exact h2

theorem dirAntidiv_fW_differentiable (j : Fin (n + 1)) (t : ℝ) :
    Differentiable ℝ (dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t)) :=
  differentiable_slice_vec (isSmoothPeriodic_dirAntidiv (σ := B.σ j) (m := Q.ν) (θ := 0)
    (N := B.N) (B.fW_smooth Q j)) t

theorem div_wc (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (B.wc Q t) x = -∑ j, B.fW Q j t x * B.psi Q j x := by
  have hd := dirAntidiv_fW_differentiable B Q
  show div (fun x => -∑ j, Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) x) x = _
  rw [div_neg_apply, div_sum (F := fun j x => Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N
    (B.fW Q j t) x) _ (fun j _ => (hd j t).const_smul (Real.sqrt 2))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun x => Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) x)
      = Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) from rfl,
    div_const_smul (hd j t), Pi.smul_apply,
    div_dirAntidiv ((B.fW_smooth Q j).periodic t) ((B.fW_smooth Q j).contDiff_slice t) Q.ν_ne,
    integral_fW_mul]
  simp only [Base.psi, smul_eq_mul, sub_zero]
  ring

theorem div_u₁_eq (t : ℝ) (x : Fin (n + 1) → ℝ) : div (B.u₁ Q t) x = 0 := by
  have hu := differentiable_slice_vec B.s₀.u_smooth t
  have hw := differentiable_slice_vec (B.w_smooth Q) t
  have hwc := differentiable_slice_vec (B.wc_smooth Q) t
  show div (fun y => B.u₀ t y + B.w Q t y + B.wc Q t y) x = 0
  rw [div_add_apply (F := fun y => B.u₀ t y + B.w Q t y) (hu.add hw) hwc, div_add_apply hu hw, B.s₀.sol.divFree t x, div_w, div_wc]
  ring

/-! ### Exact preservation (Section 6.2) -/

section small

variable {B} {t : ℝ}

theorem cA_eq_zero {x : Fin (n + 1) → ℝ} {j : Fin (n + 1)} (h : |B.R₀ t x j| ≤ B.ε) :
    B.cA j t x = 0 := by
  simp [Base.cA, spow_eq_zero_of_abs_le B.ε_pos _ h]

theorem cB_eq_zero {x : Fin (n + 1) → ℝ} {j : Fin (n + 1)} (h : |B.R₀ t x j| ≤ B.ε) :
    B.cB j t x = 0 := by
  simp [Base.cB, apow_eq_zero_of_abs_le B.ε_pos _ h]

variable (h : ∀ x j, |B.R₀ t x j| ≤ B.ε)
include h

theorem ϑ_eq_zero : B.ϑ Q t = fun _ => 0 := by
  funext x
  have := fun j => cA_eq_zero (h x j)
  simp [Base.ϑ, this]

theorem q_eq_zero : B.q Q t = fun _ => 0 := by
  funext x
  have := fun j => cA_eq_zero (h x j)
  simp [Base.q, this]

theorem ϑc_eq_zero : B.ϑc Q t = 0 := by
  simp only [Base.ϑc, ϑ_eq_zero Q h, integral_zero, neg_zero]

theorem qc_eq_zero : B.qc Q t = 0 := by
  simp only [Base.qc, q_eq_zero Q h, integral_zero, neg_zero]

theorem w_eq_zero : B.w Q t = fun _ => 0 := by
  funext x
  have := fun j => cB_eq_zero (h x j)
  simp [Base.w, this]

theorem fW_eq_zero (j : Fin (n + 1)) : B.fW Q j t = fun _ => 0 := by
  have e : (fun x => B.cB j t x * (Q.μ ^ B.b * B.Phi Q j t x)) = fun _ => 0 := by
    funext x; simp [cB_eq_zero (h x j)]
  simp only [Base.fW, e, pd_const]
  rfl

theorem wc_eq_zero : B.wc Q t = fun _ => 0 := by
  funext x
  simp [Base.wc, fW_eq_zero Q h, dirAntidiv_zero_fun]

end small

section zero

variable {B} {t : ℝ} (h : B.R₀ t = 0)
include h

theorem small_of_eq_zero : ∀ x j, |B.R₀ t x j| ≤ B.ε := by
  intro x j; rw [h]; simp [B.ε_pos.le]

theorem dt_cA_eq_zero (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : dt (B.cA j) t x = 0 := by
  have h0 : B.R₀ t x j = 0 := by rw [h]; rfl
  have hR := (B.R₀_apply_smooth j).hasDerivAt_dt t x
  have hc := ((hasDerivAt_spow_zero (1 / B.p) B.ε_pos).comp_of_eq t hR h0.symm).const_mul B.η
  have e : dt (B.cA j) t x = deriv (fun s => B.η * (spow (1 / B.p) B.ε_pos ∘
    fun s => B.R₀ s x j) s) t := rfl
  rw [e, hc.deriv]
  ring

theorem dt_cAB_eq_zero (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : dt (B.cAB j) t x = 0 := by
  have hs := small_of_eq_zero h
  show dt (fun t x => B.cA j t x * B.cB j t x) t x = 0
  rw [IsSmoothPeriodic.dt_mul (B.cA_smooth j) (B.cB_smooth j), cA_eq_zero (hs x j),
    cB_eq_zero (hs x j)]
  ring

theorem cAB_eq_zero (j : Fin (n + 1)) : B.cAB j t = fun _ => 0 := by
  have hs := small_of_eq_zero h
  funext x
  simp [Base.cAB, cA_eq_zero (hs x j)]

theorem pd_cAB_eq_zero (j : Fin (n + 1)) : pd j (B.cAB j t) = fun _ => 0 := by
  rw [cAB_eq_zero h j, pd_const]; rfl

theorem R₁_eq_zero : B.R₁ Q t = 0 := by
  have hs := small_of_eq_zero h
  have hχ : B.Rχ t = fun _ => 0 := by
    funext x; simp [Base.Rχ, cAB_eq_zero h, h]
  have h1 : B.Rtime₁ Q t = fun _ => 0 := by
    funext x; simp [Base.Rtime₁, dt_cAB_eq_zero h, antidiv_zero_fun]
  have h2 : B.Rquadr₁ Q t = fun _ => 0 := by
    funext x; simp [Base.Rquadr₁, pd_cAB_eq_zero h, dirAntidiv_zero_fun]
  have h3 : B.Rquadr₂ Q t = fun _ => 0 := by
    funext x; simp [Base.Rquadr₂, pd_cAB_eq_zero h, bilinearAntidiv_zero_fun]
  have h4 : B.Rlin Q t = fun _ => 0 := by
    funext x
    simp [Base.Rlin, dt_cA_eq_zero h, antidiv_zero_fun, ϑ_eq_zero Q hs, w_eq_zero Q hs]
  have h5 : B.Rtime₂ Q t = fun _ => 0 := by
    funext x
    have := fun y j => cA_eq_zero (hs y j)
    simp [Base.Rtime₂, this, dirAntidiv_zero_fun]
  have h6 : B.Rq Q t = fun _ => 0 := by
    funext x; simp [Base.Rq, q_eq_zero Q hs]
  have h7 : B.Rcorr Q t = fun _ => 0 := by
    funext x; simp [Base.Rcorr, wc_eq_zero Q hs]
  funext x
  simp [Base.R₁, hχ, h1, h2, h3, h4, h5, h6, h7]

end zero

/-! ### The cancellation (4.15) and the quadratic term -/

theorem dt_Θ (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt (B.Θ Q j) t x
      = Q.μ ^ B.a * (-(Q.lam * Q.om * Q.μ) * B.PhiD Q j t x) * B.psi Q j x := by
  show deriv (fun s => Q.μ ^ B.a * B.Phi Q j s x * B.psi Q j x) t = _
  exact (((hasDerivAt_Phi B Q j t x).const_mul (Q.μ ^ B.a)).mul_const (B.psi Q j x)).deriv

theorem dt_Qcor (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt (B.Qcor Q j) t x = Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b)
      * (2 * B.Phi Q j t x * (-(Q.lam * Q.om * Q.μ) * B.PhiD Q j t x)) * B.psi Q j x ^ 2 := by
  show deriv (fun s => Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j s x ^ 2
    * B.psi Q j x ^ 2) t = _
  have hd : HasDerivAt (fun s => Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j s x ^ 2
      * B.psi Q j x ^ 2) _ t := ((((hasDerivAt_Phi B Q j t x).pow 2).const_mul
    (Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b))).mul_const (B.psi Q j x ^ 2))
  rw [hd.deriv]
  push_cast
  ring

theorem pd_Θ_gW (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    pd j (fun y => B.Θ Q j t y * B.gW Q j t y) x = (Q.μ ^ B.a * Q.μ ^ B.b)
      * (2 * B.Phi Q j t x * (Q.lam * Q.μ * B.PhiD Q j t x)) * B.psi Q j x ^ 2 := by
  have e : (fun y => B.Θ Q j t y * B.gW Q j t y) = fun y =>
      ((Q.μ ^ B.a * Q.μ ^ B.b) * (B.Phi Q j t y * B.Phi Q j t y)) * (B.psi Q j y * B.psi Q j y) := by
    funext y; simp only [Base.Θ, Base.gW]; ring
  have hΦ := differentiable_slice (B.Phi_smooth Q j) t
  have hψ : Differentiable ℝ (B.psi Q j) := (B.psi_contDiff Q j).differentiable (by simp)
  have hΦ2 : Differentiable ℝ fun y => B.Phi Q j t y * B.Phi Q j t y := hΦ.mul hΦ
  have hψ2 : Differentiable ℝ fun y => B.psi Q j y * B.psi Q j y := hψ.mul hψ
  have hc : Differentiable ℝ fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * (B.Phi Q j t y * B.Phi Q j t y) :=
    hΦ2.const_mul _
  rw [e, pd_mul_apply hc hψ2, pd_const_mul_apply hΦ2, pd_mul_apply hΦ hΦ, pd_mul_apply hψ hψ, pd_psi_self,
    pd_Phi_self]
  simp only [Pi.zero_apply]
  ring

/-- The disjointness (4.14): `ϑ w = Σⱼ aⱼ bⱼ Θⱼ (Wⱼ)ⱼ eⱼ`. -/
theorem ϑ_smul_w (t : ℝ) (y : Fin (n + 1) → ℝ) :
    B.ϑ Q t y • B.w Q t y
      = ∑ j, (B.cAB j t y * (B.Θ Q j t y * B.gW Q j t y)) • unitVec j := by
  have hdis : ∀ i j, i ≠ j → B.Θ Q i t y * B.gW Q j t y = 0 := by
    intro i j hij
    have h := Phi_mul_Phi B Q hij t y
    calc B.Θ Q i t y * B.gW Q j t y
        = Q.μ ^ B.a * Q.μ ^ B.b * (B.Phi Q i t y * B.Phi Q j t y) * B.psi Q i y * B.psi Q j y := by
          simp only [Base.Θ, Base.gW]; ring
      _ = 0 := by rw [h]; ring
  simp only [Base.w, Base.W, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [Base.ϑ, Finset.sum_mul]
  rw [Finset.sum_eq_single j]
  · simp only [Base.cAB]; ring
  · intro i _ hij
    calc B.cA i t y * B.Θ Q i t y * (B.cB j t y * B.gW Q j t y)
        = B.cA i t y * B.cB j t y * (B.Θ Q i t y * B.gW Q j t y) := by ring
      _ = 0 := by rw [hdis i j hij, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem div_ϑ_smul_w (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (fun y => B.ϑ Q t y • B.w Q t y) x
      = ∑ j, pd j (B.cAB j t) x * (B.Θ Q j t x * B.gW Q j t x)
        + ∑ j, B.cAB j t x * pd j (fun y => B.Θ Q j t y * B.gW Q j t y) x := by
  have e : (fun y => B.ϑ Q t y • B.w Q t y)
      = fun y => ∑ j, (B.cAB j t y * (B.Θ Q j t y * B.gW Q j t y)) • unitVec j :=
    funext (ϑ_smul_w B Q t)
  have hd : ∀ j, Differentiable ℝ fun y => B.Θ Q j t y * B.gW Q j t y := fun j =>
    differentiable_slice ((B.Θ_smooth Q j).mul (B.gW_smooth Q j)) t
  rw [e, div_sum_smul_unitVec fun j => (show Differentiable ℝ fun y => B.cAB j t y
      * (B.Θ Q j t y * B.gW Q j t y) from (differentiable_slice (B.cAB_smooth j) t).mul (hd j)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => pd_mul_apply (differentiable_slice (B.cAB_smooth j) t)
    (hd j) j x

/-- The pointwise cancellation behind (5.1), for each direction `j`. -/
theorem key_identity (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    B.cA j t x * dt (B.Θ Q j) t x + B.cAB j t x * dt (B.Qcor Q j) t x
      + pd j (B.cAB j t) x * (B.Θ Q j t x * B.gW Q j t x)
      + B.cAB j t x * pd j (fun y => B.Θ Q j t y * B.gW Q j t y) x
    = pd j (B.cAB j t) x
      + pd j (B.cAB j t) x * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t x ^ 2)
        * oscDir (B.σ j) (2 * Q.ν) 0 0 x
      + pd j (B.cAB j t) x * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t x ^ 2 - 1)
      + Real.sqrt 2 * (-(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t x * B.PhiD Q j t x
        * oscDir (B.σ j) Q.ν 0 0 x) := by
  rw [dt_Θ, dt_Qcor, pd_Θ_gW]
  have hG2 : oscDir (B.σ j) (2 * Q.ν) 0 0 x = 2 * oscDir (B.σ j) Q.ν 0 0 x ^ 2 - 1 :=
    (two_mul_oscPrim_sq_sub_one _ _).symm
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hom : Q.om⁻¹ * Q.om = 1 := inv_mul_cancel₀ Q.om_pos.ne'
  rw [hG2]
  simp only [Base.Θ, Base.gW, Base.psi]
  linear_combination
    (-(B.cAB j t x * (Q.μ ^ B.a * Q.μ ^ B.b) * 2 * B.Phi Q j t x * (Q.lam * Q.μ)
      * B.PhiD Q j t x * oscDir (B.σ j) Q.ν 0 0 x ^ 2 * Real.sqrt 2 ^ 2)) * hom
    + pd j (B.cAB j t) x * (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t x ^ 2
      * oscDir (B.σ j) Q.ν 0 0 x ^ 2 * hs

/-! ### The divergences of the pieces of `R₁`, up to their spatial means -/

theorem div_antidiv_apply {H : ℝ → (Fin (n + 1) → ℝ) → ℝ} (hH : IsSmoothPeriodic H) (t : ℝ)
    (x : Fin (n + 1) → ℝ) :
    div (antidiv (H t)) x = H t x - ∫ y, H t y ∂(vol (Fin (n + 1))) := by
  rw [div_antidiv (hH.periodic t) ((hH.contDiff_slice t).of_le (by exact_mod_cast le_top))]
  rfl

/-- `div (bilinearAntidiv f h) = f h − ∫ f h` when `∫ h = 0`. -/
theorem div_bilinearAntidiv_sub {f h : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IsPeriodic f) (hfc : ContDiff ℝ 2 f) (hh : IsPeriodic h) (hhc : ContDiff ℝ 1 h)
    (hh0 : ∫ x, h x ∂(vol (Fin (n + 1))) = 0) :
    div (bilinearAntidiv f h) = fun x => f x * h x - ∫ y, f y * h y ∂(vol (Fin (n + 1))) := by
  have hfc1 : ContDiff ℝ 1 f := hfc.of_le (by norm_num)
  have hR : IsPeriodic (antidiv h) := hh.antidiv hhc.continuous
  have hRc : ContDiff ℝ 1 (antidiv h) := contDiff_antidiv hhc
  set w := fun y => dotProduct (grad f y) (antidiv h y) with hwdef
  have hw : IsPeriodic w := hf.dotProduct_grad hR
  have hwc : ContDiff ℝ 1 w := contDiff_dotProduct_grad hfc (by norm_num) hRc
  have hw0 : ∫ x, w x ∂(vol (Fin (n + 1))) = - ∫ y, f y * h y ∂(vol (Fin (n + 1))) := by
    simp only [hwdef]
    rw [integral_dotProduct_grad hfc1 hRc hf hR, div_antidiv_of_integral_eq_zero hh hhc hh0]
  have hfd : Differentiable ℝ f := hfc1.differentiable one_ne_zero
  have hRd : Differentiable ℝ (antidiv h) := hRc.differentiable one_ne_zero
  show div ((fun x => f x • antidiv h x) - antidiv w) = _
  rw [div_sub (F := fun x => f x • antidiv h x) (hfd.smul hRd)
    ((contDiff_antidiv hwc).differentiable one_ne_zero), div_smul hfd hRd, div_antidiv hw hwc,
    div_antidiv_of_integral_eq_zero hh hhc hh0, hw0]
  funext x
  simp only [Pi.sub_apply, hwdef]
  ring

/-- The antidivergence part of `R_lin`. -/
noncomputable def Alin (t : ℝ) : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
  antidiv fun y => ∑ j, dt (B.cA j) t y * B.Θ Q j t y

theorem Alin_smooth : IsSmoothPeriodic fun t x => Alin B Q t x :=
  (IsSmoothPeriodic.sum Finset.univ fun j _ => (B.cA_smooth j).dt.mul (B.Θ_smooth Q j)).antidiv

theorem div_Alin (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (Alin B Q t) x = ∑ j, dt (B.cA j) t x * B.Θ Q j t x
      - ∫ y, ∑ j, dt (B.cA j) t y * B.Θ Q j t y ∂(vol (Fin (n + 1))) :=
  div_antidiv_apply (IsSmoothPeriodic.sum Finset.univ fun j _ =>
    (B.cA_smooth j).dt.mul (B.Θ_smooth Q j)) t x

theorem div_Rtime₁ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (B.Rtime₁ Q t) x = ∑ j, dt (B.cAB j) t x * B.Qcor Q j t x
      - ∫ y, ∑ j, dt (B.cAB j) t y * B.Qcor Q j t y ∂(vol (Fin (n + 1))) :=
  div_antidiv_apply (IsSmoothPeriodic.sum Finset.univ fun j _ =>
    (B.cAB_smooth j).dt.mul (B.Qcor_smooth Q j)) t x

theorem div_Rχ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (B.Rχ t) x = ∑ j, pd j (B.cAB j t) x - div (B.R₀ t) x := by
  have hd : ∀ j, Differentiable ℝ fun y => B.cAB j t y - B.R₀ t y j := fun j =>
    differentiable_slice ((B.cAB_smooth j).sub (B.R₀_apply_smooth j)) t
  show div (fun y => ∑ j, (B.cAB j t y - B.R₀ t y j) • unitVec j) x = _
  rw [div_sum_smul_unitVec hd]
  have h : ∀ j, pd j (fun y => B.cAB j t y - B.R₀ t y j) x
      = pd j (B.cAB j t) x - pd j (fun y => B.R₀ t y j) x := fun j =>
    congrFun (pd_sub (differentiable_slice (B.cAB_smooth j) t)
      (differentiable_slice (B.R₀_apply_smooth j) t) j) x
  simp only [h, Finset.sum_sub_distrib]
  rfl

theorem div_Rquadr₁ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (B.Rquadr₁ Q t) x
      = ∑ j, pd j (B.cAB j t) x * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t x ^ 2)
          * oscDir (B.σ j) (2 * Q.ν) 0 0 x
        - ∑ j, ∫ y, pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2)
          * oscDir (B.σ j) (2 * Q.ν) 0 0 y ∂(vol (Fin (n + 1))) := by
  have hF : ∀ j, IsSmoothPeriodic fun t y =>
      pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2) := fun j =>
    ((B.cAB_smooth j).pd j).mul (B.Phi_sq_smooth Q j _)
  have hd : ∀ j, Differentiable ℝ (dirAntidiv (B.σ j) (2 * Q.ν) 0 1
      (fun y => pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2))) := fun j =>
    differentiable_slice_vec (isSmoothPeriodic_dirAntidiv (hF j)) t
  show div (fun x => ∑ j, dirAntidiv (B.σ j) (2 * Q.ν) 0 1
    (fun y => pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2)) x) x = _
  rw [div_sum (F := fun j => dirAntidiv (B.σ j) (2 * Q.ν) 0 1
    (fun y => pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2))) _
    (fun j _ => hd j), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_dirAntidiv ((hF j).periodic t) ((hF j).contDiff_slice t) Q.two_ν_ne]

theorem div_Rquadr₂ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (B.Rquadr₂ Q t) x
      = ∑ j, pd j (B.cAB j t) x * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t x ^ 2 - 1)
        - ∑ j, ∫ y, pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1)
          ∂(vol (Fin (n + 1))) := by
  have hF : ∀ j, IsSmoothPeriodic fun t y => pd j (B.cAB j t) y := fun j => (B.cAB_smooth j).pd j
  have hH : ∀ j, IsSmoothPeriodic fun t y =>
      (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1 := fun j =>
    (B.Phi_sq_smooth Q j _).sub (IsSmoothPeriodic.const (1 : ℝ))
  have hd : ∀ j, Differentiable ℝ (bilinearAntidiv (pd j (B.cAB j t))
      (fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1)) := fun j =>
    (contDiff_bilinearAntidiv_smooth ((hF j).contDiff_slice t)
      ((hH j).contDiff_slice t)).differentiable (by simp)
  show div (fun x => ∑ j, bilinearAntidiv (pd j (B.cAB j t))
    (fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1) x) x = _
  rw [div_sum (F := fun j => bilinearAntidiv (pd j (B.cAB j t))
    (fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1)) _ (fun j _ => hd j),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_bilinearAntidiv_sub ((hF j).periodic t)
    (((hF j).contDiff_slice t).of_le (WithTop.coe_le_coe.2 le_top)) ((hH j).periodic t)
    (((hH j).contDiff_slice t).of_le (by exact_mod_cast le_top)) (integral_Phi_sq_sub_one B Q j t)]

theorem div_Rtime₂ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (B.Rtime₂ Q t) x
      = ∑ j, Real.sqrt 2 * (-(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t x * B.PhiD Q j t x
          * oscDir (B.σ j) Q.ν 0 0 x)
        - ∑ j, Real.sqrt 2 * ∫ y, -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y
          * oscDir (B.σ j) Q.ν 0 0 y ∂(vol (Fin (n + 1))) := by
  have hF : ∀ j, IsSmoothPeriodic fun t y =>
      -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y := fun j =>
    ((B.cA_smooth j).const_smul (-(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a)).mul (B.PhiD_smooth Q j)
  have hd : ∀ j, Differentiable ℝ (dirAntidiv (B.σ j) Q.ν 0 B.N
      (fun y => -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y)) := fun j =>
    differentiable_slice_vec (isSmoothPeriodic_dirAntidiv (hF j)) t
  show div (fun x => ∑ j, Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N
    (fun y => -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y) x) x = _
  rw [div_sum (F := fun j x => Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N
    (fun y => -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y) x) _
    (fun j _ => (hd j).const_smul (Real.sqrt 2)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun x => Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N
      (fun y => -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y) x)
      = Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N
      (fun y => -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y) from rfl,
    div_const_smul (hd j), Pi.smul_apply,
    div_dirAntidiv ((hF j).periodic t) ((hF j).contDiff_slice t) Q.ν_ne, smul_eq_mul, mul_sub]

/-! ### The time derivative of the density -/

theorem dt_ϑ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt (B.ϑ Q) t x = ∑ j, dt (B.cA j) t x * B.Θ Q j t x
      + ∑ j, B.cA j t x * dt (B.Θ Q j) t x := by
  show dt (fun t x => ∑ j, B.cA j t x * B.Θ Q j t x) t x = _
  rw [IsSmoothPeriodic.dt_sum (F := fun j t x => B.cA j t x * B.Θ Q j t x) _
    (fun j _ => (B.cA_smooth j).mul (B.Θ_smooth Q j)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => IsSmoothPeriodic.dt_mul (B.cA_smooth j) (B.Θ_smooth Q j) t x

theorem dt_q (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt (B.q Q) t x = ∑ j, dt (B.cAB j) t x * B.Qcor Q j t x
      + ∑ j, B.cAB j t x * dt (B.Qcor Q j) t x := by
  show dt (fun t x => ∑ j, B.cAB j t x * B.Qcor Q j t x) t x = _
  rw [IsSmoothPeriodic.dt_sum (F := fun j t x => B.cAB j t x * B.Qcor Q j t x) _
    (fun j _ => (B.cAB_smooth j).mul (B.Qcor_smooth Q j)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    IsSmoothPeriodic.dt_mul (B.cAB_smooth j) (B.Qcor_smooth Q j) t x

theorem dt_ρ₁ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt (B.ρ₁ Q) t x = dt B.ρ₀ t x + dt (B.ϑ Q) t x + deriv (B.ϑc Q) t + dt (B.q Q) t x
      + deriv (B.qc Q) t := by
  have hρ := B.s₀.ρ_smooth
  have hϑ := B.ϑ_smooth Q
  have hc := B.ϑc_smooth Q
  have hq := B.q_smooth Q
  have hqc := B.qc_smooth Q
  show dt (fun t x => B.ρ₀ t x + B.ϑ Q t x + B.ϑc Q t + B.q Q t x + B.qc Q t) t x = _
  rw [IsSmoothPeriodic.dt_add (((hρ.add hϑ).add hc).add hq) hqc,
    IsSmoothPeriodic.dt_add ((hρ.add hϑ).add hc) hq, IsSmoothPeriodic.dt_add (hρ.add hϑ) hc,
    IsSmoothPeriodic.dt_add hρ hϑ]
  rfl

/-! ### The flux and the new defect -/

theorem flux_add_R₁ (t : ℝ) :
    (fun y => B.ρ₁ Q t y • B.u₁ Q t y + B.R₁ Q t y) = fun y =>
      ((B.ρ₀ t y • B.u₀ t y + B.ϑ Q t y • B.w Q t y) + (B.ϑc Q t + B.qc Q t) • B.u₁ Q t y)
        - (((((Alin B Q t y + B.Rχ t y) + B.Rtime₁ Q t y) + B.Rquadr₁ Q t y) + B.Rquadr₂ Q t y)
          + B.Rtime₂ Q t y) := by
  funext y
  simp only [Base.ρ₁, Base.u₁, Base.R₁, Base.Rlin, Base.Rq, Base.Rcorr, Alin, add_smul, smul_add]
  abel

theorem div_flux (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (fun y => B.ρ₁ Q t y • B.u₁ Q t y) x + div (B.R₁ Q t) x
      = div (fun y => B.ρ₀ t y • B.u₀ t y) x + div (fun y => B.ϑ Q t y • B.w Q t y) x
        + div (fun y => (B.ϑc Q t + B.qc Q t) • B.u₁ Q t y) x
        - (div (Alin B Q t) x + div (B.Rχ t) x + div (B.Rtime₁ Q t) x + div (B.Rquadr₁ Q t) x
          + div (B.Rquadr₂ Q t) x + div (B.Rtime₂ Q t) x) := by
  have d0 : Differentiable ℝ fun y => B.ρ₁ Q t y • B.u₁ Q t y :=
    differentiable_slice_vec ((B.ρ₁_smooth Q).smul (B.u₁_smooth Q)) t
  have dR : Differentiable ℝ (B.R₁ Q t) := differentiable_slice_vec (B.R₁_smooth Q) t
  have d1 : Differentiable ℝ fun y => B.ρ₀ t y • B.u₀ t y :=
    differentiable_slice_vec (B.s₀.ρ_smooth.smul B.s₀.u_smooth) t
  have d2 : Differentiable ℝ fun y => B.ϑ Q t y • B.w Q t y :=
    differentiable_slice_vec ((B.ϑ_smooth Q).smul (B.w_smooth Q)) t
  have d3 : Differentiable ℝ fun y => (B.ϑc Q t + B.qc Q t) • B.u₁ Q t y :=
    (differentiable_slice_vec (B.u₁_smooth Q) t).const_smul (B.ϑc Q t + B.qc Q t)
  have d12 : Differentiable ℝ fun y => B.ρ₀ t y • B.u₀ t y + B.ϑ Q t y • B.w Q t y := d1.add d2
  have d123 : Differentiable ℝ fun y => (B.ρ₀ t y • B.u₀ t y + B.ϑ Q t y • B.w Q t y)
      + (B.ϑc Q t + B.qc Q t) • B.u₁ Q t y := d12.add d3
  have e1 : Differentiable ℝ (Alin B Q t) := differentiable_slice_vec (Alin_smooth B Q) t
  have e2 : Differentiable ℝ (B.Rχ t) := differentiable_slice_vec B.Rχ_smooth t
  have e3 : Differentiable ℝ (B.Rtime₁ Q t) := differentiable_slice_vec (B.Rtime₁_smooth Q) t
  have e4 : Differentiable ℝ (B.Rquadr₁ Q t) := differentiable_slice_vec (B.Rquadr₁_smooth Q) t
  have e5 : Differentiable ℝ (B.Rquadr₂ Q t) := differentiable_slice_vec (B.Rquadr₂_smooth Q) t
  have e6 : Differentiable ℝ (B.Rtime₂ Q t) := differentiable_slice_vec (B.Rtime₂_smooth Q) t
  have e12 : Differentiable ℝ fun y => Alin B Q t y + B.Rχ t y := e1.add e2
  have e123 : Differentiable ℝ fun y => (Alin B Q t y + B.Rχ t y) + B.Rtime₁ Q t y := e12.add e3
  have e1234 : Differentiable ℝ fun y =>
      ((Alin B Q t y + B.Rχ t y) + B.Rtime₁ Q t y) + B.Rquadr₁ Q t y := e123.add e4
  have e12345 : Differentiable ℝ fun y =>
      (((Alin B Q t y + B.Rχ t y) + B.Rtime₁ Q t y) + B.Rquadr₁ Q t y) + B.Rquadr₂ Q t y :=
    e1234.add e5
  have e123456 : Differentiable ℝ fun y =>
      ((((Alin B Q t y + B.Rχ t y) + B.Rtime₁ Q t y) + B.Rquadr₁ Q t y) + B.Rquadr₂ Q t y)
        + B.Rtime₂ Q t y := e12345.add e6
  rw [← div_add_apply d0 dR, flux_add_R₁, div_sub_apply d123 e123456, div_add_apply d12 d3,
    div_add_apply d1 d2, div_add_apply e12345 e6, div_add_apply e1234 e5, div_add_apply e123 e4,
    div_add_apply e12 e3, div_add_apply e1 e2]

theorem div_const_smul_u₁ (c t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (fun y => c • B.u₁ Q t y) x = 0 := by
  rw [show (fun y => c • B.u₁ Q t y) = c • B.u₁ Q t from rfl,
    div_const_smul (differentiable_slice_vec (B.u₁_smooth Q) t), Pi.smul_apply, div_u₁_eq,
    smul_zero]

/-- The spatial constant to which `∂ₜρ₁ + div (ρ₁ u₁) + div R₁` is equal. -/
noncomputable def Kmean (t : ℝ) : ℝ :=
  deriv (B.ϑc Q) t + deriv (B.qc Q) t
    + ∫ y, ∑ j, dt (B.cA j) t y * B.Θ Q j t y ∂(vol (Fin (n + 1)))
    + ∫ y, ∑ j, dt (B.cAB j) t y * B.Qcor Q j t y ∂(vol (Fin (n + 1)))
    + ∑ j, ∫ y, pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2)
          * oscDir (B.σ j) (2 * Q.ν) 0 0 y ∂(vol (Fin (n + 1)))
    + ∑ j, ∫ y, pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1)
          ∂(vol (Fin (n + 1)))
    + ∑ j, Real.sqrt 2 * ∫ y, -(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y
          * oscDir (B.σ j) Q.ν 0 0 y ∂(vol (Fin (n + 1)))

/-- **The decomposition (5.1)**: `∂ₜρ₁ + div (ρ₁ u₁) + div R₁` does not depend on `x`. -/
theorem E_eq (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt (B.ρ₁ Q) t x + div (fun y => B.ρ₁ Q t y • B.u₁ Q t y) x + div (B.R₁ Q t) x
      = Kmean B Q t := by
  have h1 := dt_ρ₁ B Q t x
  have h2 := div_flux B Q t x
  have h3 : dt B.ρ₀ t x + div (fun y => B.ρ₀ t y • B.u₀ t y) x = -div (B.R₀ t) x :=
    B.s₀.sol.eq t x
  have h4 := dt_ϑ B Q t x
  have h5 := dt_q B Q t x
  have h6 := div_ϑ_smul_w B Q t x
  have h7 := div_const_smul_u₁ B Q (B.ϑc Q t + B.qc Q t) t x
  have h8 := div_Alin B Q t x
  have h9 := div_Rχ B t x
  have h10 := div_Rtime₁ B Q t x
  have h11 := div_Rquadr₁ B Q t x
  have h12 := div_Rquadr₂ B Q t x
  have h13 := div_Rtime₂ B Q t x
  have h14 : ∑ j, B.cA j t x * dt (B.Θ Q j) t x + ∑ j, B.cAB j t x * dt (B.Qcor Q j) t x
      + ∑ j, pd j (B.cAB j t) x * (B.Θ Q j t x * B.gW Q j t x)
      + ∑ j, B.cAB j t x * pd j (fun y => B.Θ Q j t y * B.gW Q j t y) x
    = ∑ j, pd j (B.cAB j t) x
      + ∑ j, pd j (B.cAB j t) x * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t x ^ 2)
        * oscDir (B.σ j) (2 * Q.ν) 0 0 x
      + ∑ j, pd j (B.cAB j t) x * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t x ^ 2 - 1)
      + ∑ j, Real.sqrt 2 * (-(Q.lam * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t x * B.PhiD Q j t x
        * oscDir (B.σ j) Q.ν 0 0 x) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => key_identity B Q j t x
  unfold Kmean
  linarith

/-! ### The spatial means -/

theorem integral_ρ₁ (τ : ℝ) :
    ∫ x, B.ρ₁ Q τ x ∂(vol (Fin (n + 1))) = ∫ x, B.ρ₀ τ x ∂(vol (Fin (n + 1))) := by
  have i1 : Integrable (fun x => B.ρ₀ τ x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (B.s₀.ρ_smooth.continuous_slice τ)
  have i2 : Integrable (fun x => B.ϑ Q τ x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous ((B.ϑ_smooth Q).continuous_slice τ)
  have i4 : Integrable (fun x => B.q Q τ x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous ((B.q_smooth Q).continuous_slice τ)
  have i12 : Integrable (fun x => B.ρ₀ τ x + B.ϑ Q τ x) (vol (Fin (n + 1))) := i1.add i2
  have i123 : Integrable (fun x => B.ρ₀ τ x + B.ϑ Q τ x + B.ϑc Q τ) (vol (Fin (n + 1))) :=
    i12.add (integrable_const _)
  have i1234 : Integrable (fun x => B.ρ₀ τ x + B.ϑ Q τ x + B.ϑc Q τ + B.q Q τ x)
      (vol (Fin (n + 1))) := i123.add i4
  show ∫ x, (B.ρ₀ τ x + B.ϑ Q τ x + B.ϑc Q τ + B.q Q τ x + B.qc Q τ) ∂(vol (Fin (n + 1))) = _
  rw [integral_add i1234 (integrable_const _), integral_add i123 i4,
    integral_add i12 (integrable_const _), integral_add i1 i2, integral_const_vol,
    integral_const_vol]
  simp only [Base.ϑc, Base.qc]
  ring

theorem integral_dt_ρ₁ (t : ℝ) : ∫ x, dt (B.ρ₁ Q) t x ∂(vol (Fin (n + 1))) = 0 := by
  rw [← (B.ρ₁_smooth Q).deriv_integral t]
  have e : (fun τ => ∫ x, B.ρ₁ Q τ x ∂(vol (Fin (n + 1))))
      = fun τ => ∫ x, B.s₀.ρ τ x ∂(vol (Fin (n + 1))) := funext (integral_ρ₁ B Q)
  rw [e, B.s₀.ρ_smooth.deriv_integral t]
  have h0 : ∀ x, dt B.s₀.ρ t x
      = -(div (fun y => B.s₀.ρ t y • B.s₀.u t y) x + div (B.s₀.R t) x) := fun x => by
    linarith [B.s₀.sol.eq t x]
  have hF := B.s₀.ρ_smooth.smul B.s₀.u_smooth
  have hFc : ContDiff ℝ 1 fun y => B.s₀.ρ t y • B.s₀.u t y :=
    (hF.contDiff_slice t).of_le (by exact_mod_cast le_top)
  have hRc : ContDiff ℝ 1 (B.s₀.R t) := (B.s₀.R_smooth.contDiff_slice t).of_le (by exact_mod_cast le_top)
  simp_rw [h0]
  rw [integral_neg, integral_add (integrable_vol_of_continuous (continuous_div hFc))
    (integrable_vol_of_continuous (continuous_div hRc)), integral_div_eq_zero hFc (hF.periodic t),
    integral_div_eq_zero hRc (B.s₀.R_smooth.periodic t)]
  simp

/-- **The continuity-defect equation** `∂ₜρ₁ + div (ρ₁ u₁) = − div R₁`. -/
theorem defect_eq (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt (B.ρ₁ Q) t x + div (fun y => B.ρ₁ Q t y • B.u₁ Q t y) x = -div (B.R₁ Q t) x := by
  have hE := E_eq B Q t
  have hF := (B.ρ₁_smooth Q).smul (B.u₁_smooth Q)
  have hFc : ContDiff ℝ 1 fun y => B.ρ₁ Q t y • B.u₁ Q t y :=
    (hF.contDiff_slice t).of_le (by exact_mod_cast le_top)
  have hRc : ContDiff ℝ 1 (B.R₁ Q t) :=
    ((B.R₁_smooth Q).contDiff_slice t).of_le (by exact_mod_cast le_top)
  have i1 : Integrable (fun x => dt (B.ρ₁ Q) t x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous ((B.ρ₁_smooth Q).dt.continuous_slice t)
  have i2 : Integrable (fun x => div (fun y => B.ρ₁ Q t y • B.u₁ Q t y) x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (continuous_div hFc)
  have i3 : Integrable (fun x => div (B.R₁ Q t) x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (continuous_div hRc)
  have hint : ∫ x, (dt (B.ρ₁ Q) t x + div (fun y => B.ρ₁ Q t y • B.u₁ Q t y) x
      + div (B.R₁ Q t) x) ∂(vol (Fin (n + 1))) = 0 := by
    have i12 : Integrable (fun x => dt (B.ρ₁ Q) t x
        + div (fun y => B.ρ₁ Q t y • B.u₁ Q t y) x) (vol (Fin (n + 1))) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_dt_ρ₁,
      integral_div_eq_zero hFc (hF.periodic t),
      integral_div_eq_zero hRc ((B.R₁_smooth Q).periodic t)]
    simp
  simp_rw [hE, integral_const_vol] at hint
  linarith [hE x]

end ConvexIntegration.ModenaSattig.Prop21
