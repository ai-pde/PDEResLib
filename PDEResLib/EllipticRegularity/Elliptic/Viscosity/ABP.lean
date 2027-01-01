import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Solutions
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.ABP
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Alexandrov–Bakelman–Pucci estimate

For a viscosity supersolution `u ∈ S̄(λ, Λ, f)` in `B_1` with `u ≥ 0` on `∂B_1` and `f` continuous,

  `sup_{B_1} u⁻ ≤ C ‖f⁺‖_{L^d({u = Γ} ∩ B_1)}`,   `C = C(d, λ, Λ)`,

where `Γ` is the convex envelope in `B_3` of `−u⁻` (extended by `0` outside `B_1`) and `{u = Γ}` is
the **contact set** (Caffarelli–Cabré, Theorem 3.2). The norm over the contact set, not over all of
`B_1`, is what the measure estimates of Krylov–Safonov theory use.

* `pinch_of_isPucciSuper` — **paraboloid lemma** (Caffarelli–Cabré, Lemma 3.5): at a contact point
  `x₀` the envelope stays within `C (sup_{B_{4r}(x₀)} f⁺) r²` of any supporting affine function on
  `B_{2r}(x₀)`, for all small `r`. This is the only place the equation enters. If `Γ − ℓ = h` at
  `y ∈ B_{2r}(x₀)`, an affine minorant of `g` nearly attaining `Γ(y)` (from the definition of `Γ` as
  a supremum, so no subgradient is needed) puts `u − ℓ ≥ h/2` on a half-space at distance `< 2r`
  from `x₀`, while `u − ℓ ≥ 0 = (u − ℓ)(x₀)`; sliding a Gaussian barrier below `u − ℓ`
  (`exists_le_of_isPucciSuper_halfspace`) gives `f ≥ c h / r²` in `B_{4r}(x₀)`;
* `abp` — the estimate: `pinch_of_isPucciSuper` fed into `abp_integral`
  (`Foundations/Mechanisms/ABP.lean`), whose geometric half (slopes lemma, pinching bound) is
  `Toolkit/Calculus/Convex/ConvexEnvelope.lean`.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 3.
-/

open MeasureTheory Metric Filter Geometry
open scoped RealInnerProductSpace Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Hessian of the Gaussian barrier -/

/-- Derivative of the Gaussian `G(y) = exp(−μ |y − z|²)`. -/
theorem hasFDerivAt_gauss (z : E) (μ : ℝ) (y : E) :
    HasFDerivAt (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2))
      (Real.exp (-μ * ‖y - z‖ ^ 2) • ((-μ) • (2 • innerSL ℝ (y - z)))) y := by
  have := HasFDerivAt.exp (f := fun y ↦ -μ * ‖y - z‖ ^ 2)
    ((((hasFDerivAt_id y).sub_const z).norm_sq).const_mul (-μ))
  refine this.congr_fderiv ?_
  ext v
  simp

/-- The Gaussian `G(y) = exp(−μ |y − z|²)` is smooth. -/
theorem contDiff_gauss (z : E) (μ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2)) :=
  Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))

/-- Hessian of the Gaussian: `D²G(x) = G(x) (4μ² (x − z)(x − z)ᵀ − 2μ I)`. -/
theorem hessian_gauss (z : E) (μ : ℝ) (x : E) :
    hessian (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2)) x =
      Real.exp (-μ * ‖x - z‖ ^ 2) • ((4 * μ ^ 2) • Matrix.vecMulVec (fun k ↦ (x - z) k)
        (fun k ↦ (x - z) k) - (2 * μ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  ext i j
  simp only [hessian]
  set e := EuclideanSpace.single j (1 : ℝ)
  have h1 : (fun y ↦ fderiv ℝ (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2)) y e) =
      fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2) * (-(2 * μ) * (innerSL ℝ e y - innerSL ℝ e z)) := by
    funext y
    rw [(hasFDerivAt_gauss z μ y).fderiv]
    simp [real_inner_comm]
    ring
  have h2 : HasFDerivAt (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2) *
      (-(2 * μ) * (innerSL ℝ e y - innerSL ℝ e z))) _ x :=
    (hasFDerivAt_gauss z μ x).mul (((innerSL ℝ e).hasFDerivAt.sub_const _).const_mul _)
  rw [h1, h2.fderiv]
  simp [e, Matrix.vecMulVec_apply, Matrix.one_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  split_ifs <;> ring

variable {lam Lam : ℝ}

/-! ### Pucci bounds for the Gaussian -/

/-- `𝓜⁻(a v vᵀ − b I) ≥ λ a |v|² − Λ b d` for `a, b ≥ 0`. -/
theorem le_pucciMinus_vecMulVec_sub (hl : 0 < lam) (hlL : lam ≤ Lam) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (v : Fin d → ℝ) :
    lam * a * (v ⬝ᵥ v) - Lam * b * d ≤
      pucciMinus lam Lam (a • Matrix.vecMulVec v v - b • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hP : (a • Matrix.vecMulVec v v).PosSemidef := by
    simpa using (Matrix.posSemidef_vecMulVec_self_star v).smul ha
  have h1 := (pucciPlus_le_of_posSemidef hlL hP).2
  have h2 := (pucciPlus_le_of_posSemidef (M := b • (1 : Matrix (Fin d) (Fin d) ℝ)) hlL
    (Matrix.PosSemidef.one.smul hb)).1
  have h3 := pucciMinus_add_pucciMinus_le hl hlL (M := a • Matrix.vecMulVec v v)
    (N := -(b • (1 : Matrix (Fin d) (Fin d) ℝ)))
  rw [pucciMinus_eq_neg_pucciPlus (M := -(b • _)), neg_neg] at h3
  rw [sub_eq_add_neg (a • Matrix.vecMulVec v v)]
  simp only [Matrix.trace_smul, Matrix.trace_vecMulVec, Matrix.trace_one, smul_eq_mul,
    Fintype.card_fin] at h1 h2
  nlinarith

/-- `𝓜⁻(D²G(x)) ≥ G(x) (4μ²λ |x − z|² − 2μ d Λ)` for the Gaussian `G(y) = exp(−μ |y − z|²)`. -/
theorem le_pucciMinus_hessian_gauss (hl : 0 < lam) (hlL : lam ≤ Lam) (z x : E) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    Real.exp (-μ * ‖x - z‖ ^ 2) * (4 * μ ^ 2 * lam * ‖x - z‖ ^ 2 - 2 * μ * d * Lam) ≤
      pucciMinus lam Lam (hessian (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2)) x) := by
  rw [hessian_gauss, pucciMinus_smul (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (le_pucciMinus_vecMulVec_sub hl hlL (by positivity) (by positivity) _)) (Real.exp_pos _).le
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, ← sq]
  ring

/-! ### The barrier argument -/

/-- **Barrier lemma.** Let `u ∈ S̄(λ, Λ, f)` in `B_1`, continuous on `B̄_1`, with
`B_{7r}(x₀) ⊆ B_1`. If `u` lies above the affine function `ℓ = L + c` on `B_1`, touches it at `x₀`,
and lies above `ℓ + h` (`h > 0`) on the half-space `{⟪ν, y − x₀⟫ ≥ 2r}` (`|ν| = 1`), then
`f ≥ κ h / r²` somewhere in `B_{4r}(x₀)`, `κ = 2 d² Λ² / λ · exp(−(49/4) d Λ / λ)`.
Proof: the Gaussian `h (exp(−μ|y − z|²) − exp(−μR²))`, `z = x₀ + 3rν`, `R = 7r/2`, `μ = dΛ/(λr²)`,
satisfies `𝓜⁻ ≥ κ h / r²` for `|y − z| ≥ r`; the minimum of `u − ℓ` minus it over `B̄_R(z)` is
negative and lies outside the half-space, so in the annulus and in `B_{4r}(x₀)`. -/
theorem exists_le_of_isPucciSuper_halfspace (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    {u f : E → ℝ} (hu : IsPucciSuper lam Lam f (ball 0 1) u)
    (hcont : ContinuousOn u (closedBall 0 1)) (L : E →L[ℝ] ℝ) (c : ℝ) {x₀ ν : E} {r h : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hν : ‖ν‖ = 1) (hB : ball x₀ (7 * r) ⊆ ball 0 1)
    (hℓ : ∀ y ∈ ball (0 : E) 1, L y + c ≤ u y) (hx₀ : u x₀ = L x₀ + c)
    (hH : ∀ y ∈ ball (0 : E) 1, 2 * r ≤ ⟪ν, y - x₀⟫ → L y + c + h ≤ u y) :
    ∃ p ∈ ball x₀ (4 * r),
      h * (2 * d ^ 2 * Lam ^ 2 / lam * Real.exp (-(49 / 4) * (d * Lam / lam))) / r ^ 2 ≤ f p := by
  have hLam : 0 < Lam := hl.trans_le hlL
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set μ : ℝ := d * Lam / (lam * r ^ 2) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμr : μ * lam * r ^ 2 = d * Lam := by rw [hμ]; field_simp
  set R : ℝ := 7 / 2 * r with hR
  set z : E := x₀ + (3 * r) • ν with hz
  set e₀ : ℝ := Real.exp (-μ * R ^ 2) with he₀
  obtain ⟨F, hF⟩ : ∃ F : E → ℝ, F = fun y ↦
      u y - (L y + c) - (h * Real.exp (-μ * ‖y - z‖ ^ 2) + -(h * e₀)) := ⟨_, rfl⟩
  have hsplit : ∀ y, y - x₀ = (y - z) + (3 * r) • ν := fun y ↦ by rw [hz]; abel
  have hzx : ‖x₀ - z‖ = 3 * r := by
    rw [hz, sub_add_cancel_left, norm_neg, norm_smul, hν, Real.norm_of_nonneg (by positivity),
      mul_one]
  -- the closed ball `B̄_R(z)` lies in `B_{7r}(x₀) ⊆ B_1`
  have hK1 : closedBall z R ⊆ ball (0 : E) 1 := by
    intro y hy
    apply hB
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball, dist_eq_norm, hsplit]
    calc ‖(y - z) + (3 * r) • ν‖ ≤ ‖y - z‖ + ‖(3 * r) • ν‖ := norm_add_le _ _
      _ = ‖y - z‖ + 3 * r := by rw [norm_smul, hν, Real.norm_of_nonneg (by positivity), mul_one]
      _ < 7 * r := by linarith
  have hFc : ContinuousOn F (closedBall z R) := by
    rw [hF]
    exact ((hcont.mono (hK1.trans ball_subset_closedBall)).sub
      (L.continuous.add continuous_const).continuousOn).sub
      (((continuous_const.mul (contDiff_gauss z μ (n := 0)).continuous).add
        continuous_const).continuousOn)
  obtain ⟨p, hpK, hpmin⟩ := (isCompact_closedBall z R).exists_isMinOn
    ⟨z, mem_closedBall_self (by positivity)⟩ hFc
  have hp1 : p ∈ ball (0 : E) 1 := hK1 hpK
  have hx₀K : x₀ ∈ closedBall z R := by
    rw [mem_closedBall, dist_eq_norm, hzx]; linarith
  -- `F < 0` at `x₀`, hence at `p`
  have hFx₀ : F x₀ < 0 := by
    have : e₀ < Real.exp (-μ * ‖x₀ - z‖ ^ 2) := by
      have : (3 * r) ^ 2 < R ^ 2 := by
        have hr2 : 0 < r ^ 2 := by positivity
        have e1 : (3 * r) ^ 2 = 9 * r ^ 2 := by ring
        have e2 : R ^ 2 = 49 / 4 * r ^ 2 := by rw [hR]; ring
        rw [e1, e2]; linarith
      rw [he₀, hzx, Real.exp_lt_exp]
      have := mul_lt_mul_of_pos_left this hμ0
      linarith
    have hmul := mul_lt_mul_of_pos_left this hh
    rw [hF]; dsimp only; rw [hx₀]; linarith
  have hFp : F p < 0 := (hpmin hx₀K).trans_lt hFx₀
  have hFp' := hFp
  rw [hF] at hFp'
  dsimp only at hFp'
  have hG1 : Real.exp (-μ * ‖p - z‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by
      have := mul_nonneg hμ0.le (sq_nonneg ‖p - z‖)
      linarith)
  -- `p` is not in the half-space
  have htp : ⟪ν, p - x₀⟫ < 2 * r := by
    by_contra hcon
    push Not at hcon
    have := hH p hp1 hcon
    have : 0 < h * e₀ := mul_pos hh (Real.exp_pos _)
    have := mul_le_mul_of_nonneg_left hG1 hh.le
    linarith
  have hdec : ⟪ν, p - x₀⟫ = ⟪ν, p - z⟫ + 3 * r := by
    rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]; ring
  have hCS : -‖p - z‖ ≤ ⟪ν, p - z⟫ := by
    have := abs_real_inner_le_norm ν (p - z)
    rw [hν, one_mul] at this
    linarith [neg_abs_le ⟪ν, p - z⟫]
  have hpr : r ≤ ‖p - z‖ := by linarith
  -- `p` is not on the outer sphere
  have hpR : ‖p - z‖ < R := by
    by_contra hcon
    push Not at hcon
    have hle : Real.exp (-μ * ‖p - z‖ ^ 2) ≤ e₀ := by
      rw [he₀, Real.exp_le_exp]
      have : R ^ 2 ≤ ‖p - z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hcon 2
      have := mul_le_mul_of_nonneg_left this hμ0.le
      linarith
    have := hℓ p hp1
    have := mul_le_mul_of_nonneg_left hle hh.le
    linarith
  have hp4 : p ∈ ball x₀ (4 * r) := by
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖p - x₀‖ ^ 2 = ‖p - z‖ ^ 2 + 6 * r * ⟪ν, p - z⟫ + 9 * r ^ 2 := by
      rw [hsplit, norm_add_sq_real, real_inner_smul_right, norm_smul, hν,
        Real.norm_of_nonneg (by positivity), real_inner_comm]
      ring
    have : ‖p - x₀‖ ^ 2 < (4 * r) ^ 2 := by
      have : ‖p - z‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hpR (norm_nonneg _) two_ne_zero
      have e2 : R ^ 2 = 49 / 4 * r ^ 2 := by rw [hR]; ring
      have hr2 : 0 < r ^ 2 := by positivity
      have hin := mul_lt_mul_of_pos_left (show ⟪ν, p - z⟫ < -r by linarith) hr
      have e3 : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
      rw [hsq, e3]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  refine ⟨p, hp4, ?_⟩
  -- touch `u` from below at `p` by the shifted barrier
  have hdiff : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ
      (fun y ↦ h * Real.exp (-μ * ‖y - z‖ ^ 2) + (-(h * e₀) + F p)) y :=
    Eventually.of_forall fun y ↦
      (((hasFDerivAt_gauss z μ y).differentiableAt).const_mul h).add_const _
  have hψ : ContDiffAt ℝ 2 (fun y ↦ (h * Real.exp (-μ * ‖y - z‖ ^ 2) + (-(h * e₀) + F p)) +
      (L y + c)) p :=
    (((contDiff_const.mul (contDiff_gauss z μ)).add contDiff_const).add
      (L.contDiff.add contDiff_const)).contDiffAt
  have he : u p = (h * Real.exp (-μ * ‖p - z‖ ^ 2) + (-(h * e₀) + F p)) + (L p + c) := by
    simp only [hF]; ring
  have hle : ∀ᶠ y in 𝓝 p, (h * Real.exp (-μ * ‖y - z‖ ^ 2) + (-(h * e₀) + F p)) +
      (L y + c) ≤ u y := by
    filter_upwards [isOpen_ball.mem_nhds (show p ∈ ball z R by rwa [mem_ball, dist_eq_norm])]
      with y hy
    have := hpmin (ball_subset_closedBall hy)
    rw [Set.mem_ofPred_eq, hF] at this
    dsimp only at this
    linarith
  have hv := hu.2 p hp1 _ hψ he hle
  dsimp only at hv
  rw [hessian_add_affine hdiff, hessian_const_mul_add, pucciMinus_smul hh.le] at hv
  -- lower bound for `𝓜⁻` of the Gaussian at `p`
  have hlow := le_pucciMinus_hessian_gauss hl hlL z p hμ0.le
  have hGp : e₀ ≤ Real.exp (-μ * ‖p - z‖ ^ 2) := by
    rw [he₀, Real.exp_le_exp]
    have : ‖p - z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpR.le 2
    have := mul_le_mul_of_nonneg_left this hμ0.le
    linarith
  have hbr : 2 * μ * d * Lam ≤ 4 * μ ^ 2 * lam * ‖p - z‖ ^ 2 - 2 * μ * d * Lam := by
    have : r ^ 2 ≤ ‖p - z‖ ^ 2 := pow_le_pow_left₀ hr.le hpr 2
    have h1 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * μ ^ 2 * lam)
    have h2 : 4 * μ ^ 2 * lam * r ^ 2 = 4 * μ * (d * Lam) := by rw [← hμr]; ring
    linarith
  have key : e₀ * (2 * μ * d * Lam) ≤
      pucciMinus lam Lam (hessian (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2)) p) :=
    le_trans (mul_le_mul hGp hbr (by positivity) (Real.exp_pos _).le) hlow
  have he₀' : e₀ = Real.exp (-(49 / 4) * (d * Lam / lam)) := by
    rw [he₀, hR, hμ]; congr 1; field_simp; ring
  calc h * (2 * d ^ 2 * Lam ^ 2 / lam * Real.exp (-(49 / 4) * (d * Lam / lam))) / r ^ 2
      = h * (e₀ * (2 * μ * d * Lam)) := by rw [he₀', hμ]; field_simp
    _ ≤ h * pucciMinus lam Lam (hessian (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2)) p) :=
      mul_le_mul_of_nonneg_left key hh.le
    _ ≤ f p := by linarith

/-- **Paraboloid lemma.** For `u ∈ S̄(λ, Λ, f)` in `B_1`, continuous on `B̄_1`, `u ≥ 0` on `∂B_1`,
and `g = −u⁻` (extended by `0`), at every contact point the convex envelope is pinched at all small
scales with opening `C f⁺` on the doubled ball. -/
theorem pinch_of_isPucciSuper (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : EuclideanSpace ℝ (Fin d) → ℝ),
      IsPucciSuper lam Lam f (ball 0 1) u → ContinuousOn u (closedBall 0 1) →
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ u x) →
      let g := (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator fun y' ↦ -max (-u y') 0
      ∀ x₀ ∈ abpContact g, ∀ ξ₀ : EuclideanSpace ℝ (Fin d),
        (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3,
          convexEnvelope (ball 0 3) g x₀ + ⟪ξ₀, y - x₀⟫ ≤ convexEnvelope (ball 0 3) g y) →
        ∀ᶠ r in 𝓝[>] 0, ∀ A : ℝ, (∀ z ∈ ball x₀ (4 * r), C * max (f z) 0 ≤ A) →
          ∀ y ∈ ball x₀ (2 * r), convexEnvelope (ball 0 3) g y ≤
            convexEnvelope (ball 0 3) g x₀ + ⟪ξ₀, y - x₀⟫ + A * r ^ 2 := by
  have hLam : 0 < Lam := hl.trans_le hlL
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set κ : ℝ := 2 * d ^ 2 * Lam ^ 2 / lam * Real.exp (-(49 / 4) * (d * Lam / lam)) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨2 / κ, by positivity, ?_⟩
  intro u f hu hcont hbdry g x₀ hx₀ ξ₀ hsupp
  have hg : g = (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator fun y' ↦ -max (-u y') 0 := rfl
  clear_value g
  set Γ := convexEnvelope (ball (0 : EuclideanSpace ℝ (Fin d)) 3) g with hΓ
  obtain ⟨hx₀1, hΓx₀, hgx₀⟩ := hx₀
  rw [← hΓ] at hΓx₀
  -- `g = −u⁻` (extended by `0`) is bounded below, `g ≤ u` on `B_1`, and `Γ ≤ g` on `B_3`
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  have hgM : ∀ y, -M ≤ g y := by
    intro y
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
    · have := hM y (ball_subset_closedBall hy)
      rw [Real.norm_eq_abs] at this
      simp only [hg, Set.indicator_of_mem hy, neg_le_neg_iff]
      exact max_le (by linarith [neg_abs_le (u y)]) hM0
    · simp only [hg, Set.indicator_of_notMem hy]
      linarith
  have hbdd : BddBelow (g '' ball (0 : EuclideanSpace ℝ (Fin d)) 3) :=
    ⟨-M, by rintro _ ⟨y, -, rfl⟩; exact hgM y⟩
  have hgu : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, g y ≤ u y := by
    intro y hy
    simp only [hg, Set.indicator_of_mem hy]
    linarith [le_max_left (-u y) 0]
  have hB13 : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have hΓg : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3, Γ y ≤ g y :=
    fun y hy ↦ convexEnvelope_le hbdd hy
  -- at the contact point, `u x₀ = g x₀ = Γ x₀`
  have hux₀ : u x₀ = Γ x₀ := by
    rw [hΓx₀]
    simp only [hg, Set.indicator_of_mem hx₀1] at hgx₀ ⊢
    rcases le_total (-u x₀) 0 with h | h
    · rw [max_eq_right h] at hgx₀; linarith
    · rw [max_eq_left h, neg_neg]
  have hρ : 0 < (1 - ‖x₀‖) / 7 := by rw [mem_ball_zero_iff] at hx₀1; linarith
  filter_upwards [Ioo_mem_nhdsGT hρ] with r ⟨hr, hr1⟩ A hA y hy
  have hB : ball x₀ (7 * r) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro y' hy'
    rw [mem_ball, dist_eq_norm] at hy'
    rw [mem_ball_zero_iff]
    calc ‖y'‖ = ‖(y' - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖y' - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hy1 : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := hB (ball_subset_ball (by linarith) hy)
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA x₀ (mem_ball_self (by positivity)))
  by_contra hcon
  push Not at hcon
  set h := Γ y - (Γ x₀ + ⟪ξ₀, y - x₀⟫) with hh
  have hhA : A * r ^ 2 < h := by linarith
  have hh0 : 0 < h := lt_of_le_of_lt (by positivity) hhA
  -- an affine minorant `L' + c'` of `g` on `B_3` above `ℓ + h/2` at `y`
  obtain ⟨L', c', hL'g, hL'y⟩ : ∃ (L' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c' : ℝ),
      (∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3, L' y' + c' ≤ g y') ∧
      Γ x₀ + ⟪ξ₀, y - x₀⟫ + h / 2 < L' y + c' := by
    have hne : {t | ∃ (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ),
      (∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3, ℓ y' + c ≤ g y') ∧
        t = ℓ y + c}.Nonempty :=
      ⟨_, 0, -M, fun y' _ ↦ by simpa using hgM y', rfl⟩
    have hlt : Γ x₀ + ⟪ξ₀, y - x₀⟫ + h / 2 < Γ y := by linarith
    obtain ⟨t, ⟨L', c', hL', rfl⟩, ht⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨L', c', hL', ht⟩
  -- its slope relative to `ξ₀`, as a vector `v`
  set v : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (L' - innerSL ℝ ξ₀) with hv
  have hi : ∀ y', ⟪ξ₀, y' - x₀⟫ = ⟪ξ₀, y'⟫ - ⟪ξ₀, x₀⟫ := fun y' ↦ inner_sub_right _ _ _
  have hD : ∀ y', L' y' + c' - (Γ x₀ + ⟪ξ₀, y' - x₀⟫) = (L' x₀ + c' - Γ x₀) + ⟪v, y' - x₀⟫ := by
    intro y'
    rw [hv, InnerProductSpace.toDual_symm_apply]
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, innerSL_apply_apply, hi]
    ring
  have hDx₀ : L' x₀ + c' - Γ x₀ ≤ 0 := by
    have := hL'g x₀ (hB13 hx₀1)
    rw [← hΓx₀] at this
    linarith
  have hvy : h / 2 < ⟪v, y - x₀⟫ := by linarith [hD y]
  have hv0 : 0 < ‖v‖ := by
    refine (norm_nonneg v).lt_of_ne fun h0 ↦ ?_
    rw [eq_comm, norm_eq_zero] at h0
    rw [h0, inner_zero_left] at hvy
    linarith
  set ν : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v with hν
  have hν1 : ‖ν‖ = 1 := by rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  -- the hypotheses of the barrier lemma for `u − ℓ`, `ℓ y = Γ x₀ + ⟪ξ₀, y − x₀⟫`
  have hℓ : ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      innerSL ℝ ξ₀ y' + (Γ x₀ - ⟪ξ₀, x₀⟫) ≤ u y' := by
    intro y' hy'
    rw [innerSL_apply_apply]
    linarith [hsupp y' (hB13 hy'), hΓg y' (hB13 hy'), hgu y' hy', hi y']
  have hℓx₀ : u x₀ = innerSL ℝ ξ₀ x₀ + (Γ x₀ - ⟪ξ₀, x₀⟫) := by
    rw [innerSL_apply_apply, hux₀]
    ring
  have hH : ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, 2 * r ≤ ⟪ν, y' - x₀⟫ →
      innerSL ℝ ξ₀ y' + (Γ x₀ - ⟪ξ₀, x₀⟫) + h / 2 ≤ u y' := by
    intro y' hy' ht
    have h1 : ⟪v, y' - x₀⟫ = ‖v‖ * ⟪ν, y' - x₀⟫ := by
      rw [hν, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hv0.ne', one_mul]
    have h3 : ‖y - x₀‖ < 2 * r := by rwa [mem_ball, dist_eq_norm] at hy
    have h4 := mul_lt_mul_of_pos_left h3 hv0
    have h5 := mul_le_mul_of_nonneg_left ht hv0.le
    rw [innerSL_apply_apply]
    linarith [real_inner_le_norm v (y - x₀), hD y, hD y', hL'g y' (hB13 hy'), hgu y' hy', hi y']
  -- the barrier lemma gives a point of `B_{4r}(x₀)` where `f ≥ κ h / (2 r²) > κ A / 2`
  obtain ⟨p, hp, hfp⟩ := exists_le_of_isPucciSuper_halfspace hd hl hlL hu hcont (innerSL ℝ ξ₀)
    (Γ x₀ - ⟪ξ₀, x₀⟫) hr (half_pos hh0) hν1 hB hℓ hℓx₀ hH
  have h1 := hA p hp
  have h2 : max (f p) 0 ≤ A * κ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ0] at h1
    linarith
  have h3 : A * κ / 2 < h / 2 * κ / r ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  linarith [le_max_left (f p) 0]

/-- **The Alexandrov–Bakelman–Pucci estimate.** -/
theorem abp (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : EuclideanSpace ℝ (Fin d) → ℝ),
      IsPucciSuper lam Lam f (ball 0 1) u → ContinuousOn u (closedBall 0 1) →
      ContinuousOn f (closedBall 0 1) → (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ u x) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ENNReal.ofReal (max (-u x) 0) ≤ ENNReal.ofReal C *
          eLpNorm (fun y ↦ max (f y) 0) d
            (volume.restrict {y | y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
              u y = convexEnvelope (ball 0 3)
                ((ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator fun y' ↦
                -max (-u y') 0) y}) := by
  obtain ⟨C₁, hC₁, hpinch⟩ := pinch_of_isPucciSuper d hd hl hlL
  obtain ⟨C₀, hC₀, hint⟩ := abp_integral d hd
  refine ⟨C₀ * C₁, by positivity, fun u f hu hcont hfc hbdry x hx ↦ ?_⟩
  set g : EuclideanSpace ℝ (Fin d) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator fun y' ↦ -max (-u y') 0 with hg
  -- on `B_1`, `g = −u⁻`; on `B̄_1` too, since `u ≥ 0` on the sphere
  have hgin : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, g y = -max (-u y) 0 :=
    fun y hy ↦ Set.indicator_of_mem hy _
  have hgeq : Set.EqOn g (fun y ↦ -max (-u y) 0) (closedBall 0 1) := by
    intro y hy
    by_cases hy' : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
    · exact hgin y hy'
    · have hs : y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [← closedBall_sdiff_ball]; exact ⟨hy, hy'⟩
      simp [hg, Set.indicator_of_notMem hy', hbdry y hs]
  have hgc : ContinuousOn g (closedBall 0 1) :=
    (by fun_prop : ContinuousOn (fun y ↦ -max (-u y) 0) (closedBall 0 1)).congr hgeq
  have hg0 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3,
      y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) 1 → 0 ≤ g y :=
    fun y _ hy ↦ by simp [hg, Set.indicator_of_notMem hy]
  have hac : ContinuousOn (fun y ↦ C₁ * max (f y) 0) (closedBall 0 1) :=
    by fun_prop
  have key := hint g (fun y ↦ C₁ * max (f y) 0) hgc hg0 hac (hpinch u f hu hcont hbdry) x hx
  -- rewrite the left side, pull `C₁` out, and enlarge the contact set
  have h1 : max (-g x) 0 = max (-u x) 0 := by
    rw [hgin x hx, neg_neg, max_eq_left (le_max_right _ _)]
  have h2 : (fun y ↦ max (C₁ * max (f y) 0) 0) = C₁ • fun y ↦ max (f y) 0 := by
    funext y
    rw [max_eq_left (by positivity)]
    rfl
  have hsub : abpContact g ⊆ {y | y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      u y = convexEnvelope (ball 0 3) g y} := by
    rintro y ⟨hy1, hΓ, hgy⟩
    rw [hgin y hy1] at hΓ hgy
    refine ⟨hy1, ?_⟩
    rw [hΓ]
    rcases le_total (-u y) 0 with h | h
    · rw [max_eq_right h] at hgy; linarith
    · rw [max_eq_left h, neg_neg]
  rw [h1, h2, eLpNorm_const_smul, Real.eNorm_of_nonneg hC₁.le] at key
  calc ENNReal.ofReal (max (-u x) 0)
      ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal C₁ *
          eLpNorm (fun y ↦ max (f y) 0) d (volume.restrict (abpContact g))) := key
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal C₁ * eLpNorm (fun y ↦ max (f y) 0) d
          (volume.restrict {y | y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
            u y = convexEnvelope (ball 0 3) g y})) := by
      gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hC₀.le, mul_assoc]

end EllipticRegularity
