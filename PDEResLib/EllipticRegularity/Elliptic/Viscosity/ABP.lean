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

/-- **Hessian of a radial function** `y ↦ F(|y − z|²)`:
`4F''(|x − z|²) (x − z)(x − z)ᵀ + 2F'(|x − z|²) I`. -/
theorem hessian_comp_norm_sub_sq {F F' : ℝ → ℝ} {F'' : ℝ} (z x : E)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : HasDerivAt F' F'' (‖x - z‖ ^ 2)) :
    hessian (fun y ↦ F (‖y - z‖ ^ 2)) x =
      (4 * F'') • Matrix.vecMulVec (fun k ↦ (x - z) k) (fun k ↦ (x - z) k) +
        (2 * F' (‖x - z‖ ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h0 (y : E) : HasFDerivAt (fun y ↦ ‖y - z‖ ^ 2) (2 • innerSL ℝ (y - z)) y :=
    ((hasFDerivAt_id y).sub_const z).norm_sq
  ext i j
  set e := EuclideanSpace.single j (1 : ℝ) with he
  have h1 : (fun y ↦ fderiv ℝ (fun y ↦ F (‖y - z‖ ^ 2)) y e) =
      fun y ↦ F' (‖y - z‖ ^ 2) * (2 * (innerSL ℝ e y - innerSL ℝ e z)) := by
    funext y
    refine (congrArg (· e) ((hF _).comp_hasFDerivAt y (h0 y)).fderiv).trans ?_
    simp [real_inner_comm]
  have h2 : HasFDerivAt (fun y ↦ F' (‖y - z‖ ^ 2) * (2 * (innerSL ℝ e y - innerSL ℝ e z))) _ x :=
    (hF'.comp_hasFDerivAt x (h0 x)).mul (((innerSL ℝ e).hasFDerivAt.sub_const _).const_mul 2)
  rw [hessian, ← he, h1, h2.fderiv]
  simp [e, Matrix.vecMulVec_apply, Matrix.one_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  split_ifs <;> ring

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
  have h (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (-μ * t)) (-μ * Real.exp (-μ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ)).exp
  rw [hessian_comp_norm_sub_sq z x h ((h _).const_mul (-μ)), smul_sub, smul_smul, smul_smul,
    sub_eq_add_neg (_ • Matrix.vecMulVec _ _), ← neg_smul]
  congr 2 <;> ring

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

/-- **Comparison with a smooth function.** Let `u ∈ S̄(λ, Λ, f)` in `Ω`, `K ⊆ Ω` compact, `V ⊆ K`
open and `φ ∈ C²`. If `φ ≤ u` on `K ∖ V` and `u < φ` at some point of `K`, then `𝓜⁻(D²φ) ≤ f` and
`u < φ` at some point of `V`, namely at the minimum of `u − φ` over `K`. -/
theorem IsPucciSuper.exists_pucciMinus_hessian_le {u f φ : E → ℝ} {Ω K V : Set E}
    (hu : IsPucciSuper lam Lam f Ω u) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hV : IsOpen V)
    (hVK : V ⊆ K) (hφ : ContDiff ℝ 2 φ) {x₀ : E} (hx₀ : x₀ ∈ K) (h₀ : u x₀ < φ x₀)
    (hle : ∀ y ∈ K, y ∉ V → φ y ≤ u y) :
    ∃ p ∈ V, u p < φ p ∧ pucciMinus lam Lam (hessian φ p) ≤ f p := by
  obtain ⟨p, hpK, hmin⟩ := hK.exists_isMinOn ⟨x₀, hx₀⟩
    ((hu.1.mono hKΩ).sub hφ.continuous.continuousOn)
  have h1 : u p - φ p ≤ u x₀ - φ x₀ := hmin hx₀
  have hpV : p ∈ V := by
    by_contra h
    linarith [hle p hpK h]
  refine ⟨p, hpV, by linarith, ?_⟩
  have h2 := hu.2 p (hKΩ hpK) (fun y ↦ 1 * φ y + (u p - φ p))
    ((contDiff_const.mul hφ).add contDiff_const).contDiffAt (by ring) (by
      filter_upwards [hV.mem_nhds hpV] with y hy
      have : u p - φ p ≤ u y - φ y := hmin (hVK hy)
      linarith)
  dsimp only at h2
  rw [hessian_const_mul_add, one_smul] at h2
  linarith

/-- A point `p` with `⟪ν, p − x₀⟫ < s`, `|ν| = 1`, has distance more than `t − s` from
`x₀ + t ν`. -/
theorem sub_lt_norm_sub_add_smul {x₀ ν p : E} (hν : ‖ν‖ = 1) {s t : ℝ} (h : ⟪ν, p - x₀⟫ < s) :
    t - s < ‖p - (x₀ + t • ν)‖ := by
  have h1 := neg_le_of_abs_le (abs_real_inner_le_norm ν (p - (x₀ + t • ν)))
  rw [hν, one_mul, ← sub_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hν] at h1
  rw [← sub_sub]
  linarith

/-- The part of the ball `B_{7r/2}(x₀ + 3rν)`, `|ν| = 1`, outside the half-space
`{⟪ν, · − x₀⟫ ≥ 2r}` lies in `B_{4r}(x₀)`. -/
private theorem mem_ball_of_inner_lt_of_norm_lt {x₀ ν p : E} {r : ℝ} (hν : ‖ν‖ = 1) (hr : 0 < r)
    (hp : ⟪ν, p - x₀⟫ < 2 * r) (hp' : ‖p - (x₀ + (3 * r) • ν)‖ < 7 / 2 * r) :
    p ∈ ball x₀ (4 * r) := by
  rw [mem_ball_iff_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have h1 : ‖p - (x₀ + (3 * r) • ν)‖ ^ 2 < (7 / 2 * r) ^ 2 := by gcongr
  rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, hν,
    Real.norm_of_nonneg (by positivity), real_inner_comm] at h1
  linarith [mul_lt_mul_of_pos_left hp hr, pow_pos hr 2]

/-- For `|ν| = 1` the ball `B̄_{7r/2}(x₀ + 3rν)` lies in `B_{7r}(x₀)`. -/
theorem closedBall_add_smul_subset_ball {x₀ ν : E} {r : ℝ} (hν : ‖ν‖ = 1) (hr : 0 < r) :
    closedBall (x₀ + (3 * r) • ν) (7 / 2 * r) ⊆ ball x₀ (7 * r) := by
  refine closedBall_subset_ball' ?_
  rw [dist_self_add_left, norm_smul, hν, Real.norm_of_nonneg (by positivity)]
  linarith

/-- **Barrier lemma.** Let `u ∈ S̄(λ, Λ, f)` in `B_1`, continuous on `B̄_1`, with
`B_{7r}(x₀) ⊆ B_1`. If `u` lies above the affine function `ℓ = L + c` on `B_1`, touches it at `x₀`,
and lies above `ℓ + h` (`h > 0`) on the half-space `{⟪ν, y − x₀⟫ ≥ 2r}` (`|ν| = 1`), then
`f ≥ κ h / r²` somewhere in `B_{4r}(x₀)`, `κ = 2 d² Λ² / λ · exp(−(49/4) d Λ / λ)`.
Proof: the Gaussian `h (exp(−μ|y − z|²) − exp(−μR²))`, `z = x₀ + 3rν`, `R = 7r/2`, `μ = dΛ/(λr²)`,
satisfies `𝓜⁻ ≥ κ h / r²` for `|y − z| ≥ r`; the minimum of `u − ℓ` minus it over `B̄_R(z)` is
negative and lies outside the half-space, so in the annulus and in `B_{4r}(x₀)`. -/
theorem exists_le_of_isPucciSuper_halfspace (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    {u f : E → ℝ} (hu : IsPucciSuper lam Lam f (ball 0 1) u)
    (_hcont : ContinuousOn u (closedBall 0 1)) (L : E →L[ℝ] ℝ) (c : ℝ) {x₀ ν : E} {r h : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hν : ‖ν‖ = 1) (hB : ball x₀ (7 * r) ⊆ ball 0 1)
    (hℓ : ∀ y ∈ ball (0 : E) 1, L y + c ≤ u y) (hx₀ : u x₀ = L x₀ + c)
    (hH : ∀ y ∈ ball (0 : E) 1, 2 * r ≤ ⟪ν, y - x₀⟫ → L y + c + h ≤ u y) :
    ∃ p ∈ ball x₀ (4 * r),
      h * (2 * d ^ 2 * Lam ^ 2 / lam * Real.exp (-(49 / 4) * (d * Lam / lam))) / r ^ 2 ≤ f p := by
  have hLam : 0 < Lam := hl.trans_le hlL
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = d * Lam / (lam * r ^ 2) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμr : μ * lam * r ^ 2 = d * Lam := by rw [hμ]; field_simp
  set z : E := x₀ + (3 * r) • ν with hz
  set e₀ : ℝ := Real.exp (-μ * (7 / 2 * r) ^ 2) with he₀
  have he : 0 < e₀ := Real.exp_pos _
  have hzx : ‖x₀ - z‖ = 3 * r := by
    rw [hz, sub_add_cancel_left, norm_neg, norm_smul, hν, Real.norm_of_nonneg (by positivity),
      mul_one]
  have hG1 : ∀ y : E, Real.exp (-μ * ‖y - z‖ ^ 2) ≤ 1 := fun y ↦
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hμ0.le) (sq_nonneg _))
  have hφ : ContDiff ℝ 2 fun y : E ↦ h * Real.exp (-μ * ‖y - z‖ ^ 2) + -(h * e₀) :=
    (contDiff_const.mul (contDiff_gauss z μ)).add contDiff_const
  have hK1 := (closedBall_add_smul_subset_ball (x₀ := x₀) hν hr).trans hB
  -- compare `u` with `ℓ + h (G − e₀)` on `B̄_R(z)`, `R = 7r/2`
  obtain ⟨p, ⟨hpR, hpt⟩, -, hfp⟩ := hu.exists_pucciMinus_hessian_le
    (isCompact_closedBall z (7 / 2 * r)) hK1
    (V := ball z (7 / 2 * r) ∩ {y | ⟪ν, y - x₀⟫ < 2 * r})
    (isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const))
    (Set.inter_subset_left.trans ball_subset_closedBall)
    (φ := fun y ↦ h * Real.exp (-μ * ‖y - z‖ ^ 2) + -(h * e₀) + (L y + c))
    (hφ.add (L.contDiff.add contDiff_const)) (x₀ := x₀)
    (by rw [mem_closedBall, dist_eq_norm, hzx]; linarith) (by
      have : e₀ < Real.exp (-μ * ‖x₀ - z‖ ^ 2) := by
        rw [he₀, hzx, Real.exp_lt_exp, neg_mul, neg_mul, neg_lt_neg_iff]
        gcongr
        norm_num
      rw [hx₀]
      linarith [mul_lt_mul_of_pos_left this hh]) fun y hy hyV ↦ by
      by_cases hyR : y ∈ ball z (7 / 2 * r)
      · linarith [hH y (hK1 hy) (not_lt.1 fun h ↦ hyV ⟨hyR, h⟩), mul_pos hh he,
          mul_le_mul_of_nonneg_left (hG1 y) hh.le]
      · rw [mem_closedBall_iff_norm.1 hy |>.antisymm (not_lt.1 (mem_ball_iff_norm.not.1 hyR))]
        linarith [hℓ y (hK1 hy)]
  rw [Set.mem_ofPred_eq] at hpt
  rw [mem_ball_iff_norm] at hpR
  have hpr : r ≤ ‖p - z‖ := by linarith [sub_lt_norm_sub_add_smul hν hpt (t := 3 * r)]
  refine ⟨p, mem_ball_of_inner_lt_of_norm_lt hν hr hpt hpR, le_trans ?_ hfp⟩
  -- lower bound for `𝓜⁻` of the Gaussian at `p`
  rw [hessian_add_affine (.of_forall fun y ↦ (hφ.differentiable two_ne_zero) y),
    hessian_const_mul_add, pucciMinus_smul hh.le, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_pucciMinus_hessian_gauss hl hlL z p hμ0.le))
    hh.le
  have h1 : 2 * d ^ 2 * Lam ^ 2 / lam * Real.exp (-(49 / 4) * (d * Lam / lam)) / r ^ 2 =
      e₀ * (2 * μ * (d * Lam)) := by
    rw [he₀, show -μ * (7 / 2 * r) ^ 2 = -(49 / 4) * (d * Lam / lam) by rw [hμ]; field_simp; ring,
      hμ]
    field_simp
  have h2 : 4 * μ * (μ * lam * r ^ 2) ≤ 4 * μ * (μ * lam * ‖p - z‖ ^ 2) := by gcongr
  rw [h1]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (by positivity) (Real.exp_pos _).le
  · rw [neg_mul, neg_mul, neg_le_neg_iff]
    gcongr
  · rw [hμr] at h2
    linarith

/-- **Half-space above an affine function.** Let `Γ` be the convex envelope on `s` of a function `g`
bounded below and `x₀ ∈ s`. If `Γ(x₀) + ⟪ξ, y − x₀⟫ + h < Γ(y)` for some `y ∈ B_ρ(x₀)`, `h ≥ 0`,
then `Γ(x₀) + ⟪ξ, · − x₀⟫ + h ≤ g` on `s ∩ {⟪ν, · − x₀⟫ ≥ ρ}` for some unit vector `ν`. -/
theorem exists_halfspace_add_le_of_lt_convexEnvelope {s : Set E} {g : E → ℝ}
    (hg : BddBelow (g '' s)) {x₀ y ξ : E} (hx₀ : x₀ ∈ s) {ρ h : ℝ} (hh : 0 ≤ h)
    (hy : y ∈ ball x₀ ρ)
    (hlt : convexEnvelope s g x₀ + ⟪ξ, y - x₀⟫ + h < convexEnvelope s g y) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ∀ y' ∈ s, ρ ≤ ⟪ν, y' - x₀⟫ →
      convexEnvelope s g x₀ + ⟪ξ, y' - x₀⟫ + h ≤ g y' := by
  obtain ⟨_, ⟨ℓ, c, hℓ, rfl⟩, ht⟩ := exists_lt_of_lt_csSup (affineMinorants_nonempty hg y) hlt
  -- `v` is the slope of the affine minorant `ℓ + c` relative to `ξ`
  obtain ⟨v, hv⟩ : ∃ v : E, ∀ w, ⟪v, w⟫ = ℓ w - ⟪ξ, w⟫ :=
    ⟨(InnerProductSpace.toDual ℝ E).symm (ℓ - innerSL ℝ ξ), fun w ↦ by
      rw [InnerProductSpace.toDual_symm_apply]; simp⟩
  have h1 := affine_le_convexEnvelope ℓ c hℓ hx₀
  have h2 := hv (y - x₀)
  rw [map_sub] at h2
  have h3 := real_inner_le_norm v (y - x₀)
  have hv0 : 0 < ‖v‖ := by
    refine (norm_nonneg v).lt_of_ne fun h0 ↦ ?_
    rw [← h0, zero_mul] at h3
    linarith
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne'],
    fun y' hy' hρ ↦ ?_⟩
  rw [real_inner_smul_left, le_inv_mul_iff₀ hv0, hv, map_sub] at hρ
  linarith [hℓ y' hy', mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hy).le hv0.le]

/-- If `u ≥ 0` on `∂B_1`, the extension of `−u⁻` by `0` is `−u⁻` on `B̄_1`. -/
private theorem eqOn_indicator_neg_max {u : E → ℝ} (h : ∀ x ∈ sphere (0 : E) 1, 0 ≤ u x) :
    Set.EqOn ((ball (0 : E) 1).indicator fun y ↦ -max (-u y) 0) (fun y ↦ -max (-u y) 0)
      (closedBall 0 1) := fun y hy ↦ by
  by_cases hy' : y ∈ ball (0 : E) 1
  · exact Set.indicator_of_mem hy' _
  · simp [Set.indicator_of_notMem hy', h y ((mem_closedBall.1 hy).antisymm (not_lt.1 hy'))]

/-- At a contact point of `g = −u⁻` the function `u` agrees with the convex envelope of `g`. -/
private theorem eq_convexEnvelope_of_mem_abpContact {u : E → ℝ} {x : E}
    (hx : x ∈ abpContact ((ball (0 : E) 1).indicator fun y ↦ -max (-u y) 0)) :
    u x = convexEnvelope (ball 0 3) ((ball (0 : E) 1).indicator fun y ↦ -max (-u y) 0) x := by
  obtain ⟨hx1, hΓ, hgx⟩ := hx
  rw [hΓ]
  rw [Set.indicator_of_mem hx1] at hgx ⊢
  rcases le_total (-u x) 0 with h | h
  · rw [max_eq_right h, neg_zero] at hgx
    exact absurd hgx (lt_irrefl 0)
  · rw [max_eq_left h, neg_neg]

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
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * d ^ 2 * Lam ^ 2 / lam *
    Real.exp (-(49 / 4) * (d * Lam / lam)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  refine ⟨1 / κ, by positivity, ?_⟩
  intro u f hu hcont hbdry g x₀ hx₀ ξ₀ hsupp
  have hux₀ : u x₀ = convexEnvelope (ball 0 3) g x₀ := eq_convexEnvelope_of_mem_abpContact hx₀
  have hx₀1 := mem_ball_zero_iff.1 hx₀.1
  have hbdd : BddBelow (g '' ball 0 3) := bddBelow_image_ball_three
    ((by fun_prop : ContinuousOn (fun y ↦ -max (-u y) 0) (closedBall 0 1)).congr
      (eqOn_indicator_neg_max hbdry)) fun y _ hy ↦ (Set.indicator_of_notMem hy _).ge
  have hgu : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, g y ≤ u y := fun y hy ↦
    (Set.indicator_of_mem hy _).trans_le (neg_le.1 (le_max_left _ _))
  have hB13 : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (1 - ‖x₀‖) / 7)] with r ⟨hr, hr1⟩ A hA y hy
  have hB : ball x₀ (7 * r) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA x₀ (mem_ball_self (by positivity)))
  by_contra! hcon
  obtain ⟨h, hAh, hh⟩ := exists_between (lt_sub_iff_add_lt'.2 hcon)
  have hh0 : 0 < h := lt_of_le_of_lt (by positivity) hAh
  obtain ⟨ν, hν, hH⟩ := exists_halfspace_add_le_of_lt_convexEnvelope hbdd (hB13 hx₀.1) hh0.le hy
    (lt_sub_iff_add_lt'.1 hh)
  -- the barrier lemma gives a point of `B_{4r}(x₀)` where `f ≥ κ h / r² > κ A`
  have hi : ∀ y', innerSL ℝ ξ₀ y' + (convexEnvelope (ball 0 3) g x₀ - ⟪ξ₀, x₀⟫) =
      convexEnvelope (ball 0 3) g x₀ + ⟪ξ₀, y' - x₀⟫ := fun y' ↦ by
    rw [innerSL_apply_apply, inner_sub_right]
    ring
  obtain ⟨p, hp, hfp⟩ := exists_le_of_isPucciSuper_halfspace hd hl hlL hu hcont (innerSL ℝ ξ₀)
    (convexEnvelope (ball 0 3) g x₀ - ⟪ξ₀, x₀⟫) hr hh0 hν hB
    (fun y' hy' ↦ (hi y').trans_le ((hsupp y' (hB13 hy')).trans
      ((convexEnvelope_le hbdd (hB13 hy')).trans (hgu y' hy'))))
    (by rw [hi, sub_self, inner_zero_right, add_zero, hux₀])
    fun y' hy' ht ↦ by rw [hi]; exact (hH y' (hB13 hy') ht).trans (hgu y' hy')
  have h1 := hA p hp
  rw [one_div_mul_eq_div, div_le_iff₀ hκ0] at h1
  rw [← hκ, div_le_iff₀ (by positivity)] at hfp
  nlinarith [le_max_left (f p) 0, pow_pos hr 2]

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
  -- on `B̄_1`, `g = −u⁻`, since `u ≥ 0` on the sphere
  have hgeq := eqOn_indicator_neg_max hbdry
  have key := hint _ (fun y ↦ C₁ * max (f y) 0)
    ((by fun_prop : ContinuousOn (fun y ↦ -max (-u y) 0) (closedBall 0 1)).congr hgeq)
    (fun y _ hy ↦ (Set.indicator_of_notMem hy _).ge) (by fun_prop) (hpinch u f hu hcont hbdry) x hx
  -- rewrite the left side, pull `C₁` out, and enlarge the contact set
  have h2 : (fun y ↦ max (C₁ * max (f y) 0) 0) = C₁ • fun y ↦ max (f y) 0 :=
    funext fun y ↦ max_eq_left (by positivity)
  rw [hgeq (ball_subset_closedBall hx), neg_neg, max_eq_left (le_max_right _ _), h2,
    eLpNorm_const_smul, Real.eNorm_of_nonneg hC₁.le, ← mul_assoc, ← ENNReal.ofReal_mul hC₀.le]
    at key
  refine key.trans (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)) _)
  exact fun y hy ↦ ⟨hy.1, eq_convexEnvelope_of_mem_abpContact hy⟩

end EllipticRegularity
