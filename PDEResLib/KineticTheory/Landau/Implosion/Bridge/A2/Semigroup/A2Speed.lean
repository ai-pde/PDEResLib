import PDEResLib.HyperbolicEquations.SymmetricSystems.FiniteSpeed
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Operator.K5Bridge

/-!
# Outward finite speed of propagation for `L_E`

The construction of `A₂` (BCGJVY (9.4)) needs bounds in the weight `⟨X⟩^{η̄}`, which part B's
spaces `X^{2k}_{ℂ,η}` (`η < η̄`) do not control. They follow from compact support: a `C¹`
solution of `∂ₛu = L_E u` (`s ≥ 0`) with compactly supported data stays compactly supported on
bounded time intervals (`LE_eq_zero_far`).

The characteristic speeds of `L_E` grow linearly (`‖Aₖ(X)‖ ≲ ⟨X⟩`, `exists_norm_LEsys_A_le`), so the
support may grow exponentially. Proof: K5's `eq_zero_on_cone` for the symmetric hyperbolic
system `LEsys` (on `ℂ⁵` with the real inner product) on balls `B(X₀, |X₀|/2)` around far points
`X₀`: in a time step `τ = 1/(12K_A + 1)` (uniform in `X₀`) the support radius at most doubles
(`LE_step`); iterate.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability

variable (P : ImplodingProfile)

/-- The principal coefficients `Aₖ` of `L_E` (`LEsys`), as real-linear maps (time-independent). -/
def aR (k : Fin 3) (_t : ℝ) (X : R3) : St5 →L[ℝ] St5 := ((LEsys P).A k X).restrictScalars ℝ

/-- The zeroth-order coefficient `B` of `L_E` (`LEsys`), as a real-linear map. -/
def bR (_t : ℝ) (X : R3) : St5 →L[ℝ] St5 := ((LEsys P).B X).restrictScalars ℝ

/-- `aR P k t` is smooth. -/
theorem contDiff_aR (k : Fin 3) (t : ℝ) : ContDiff ℝ ∞ (aR P k t) :=
  (ContinuousLinearMap.restrictScalarsL ℂ St5 St5 ℝ ℝ).contDiff.comp ((LEsys P).contDiff_A k)

/-- `bR P t` is smooth. -/
theorem contDiff_bR (t : ℝ) : ContDiff ℝ ∞ (bR P t) :=
  (ContinuousLinearMap.restrictScalarsL ℂ St5 St5 ℝ ℝ).contDiff.comp (LEsys P).contDiff_B

/-- `⟪aR P k t X ξ, ζ⟫` equals `⟪ξ, aR P k t X ζ⟫`. -/
theorem aR_symm (k : Fin 3) (t : ℝ) (X : R3) (ξ ζ : St5) :
    ⟪aR P k t X ξ, ζ⟫ = ⟪ξ, aR P k t X ζ⟫ :=
  congrArg RCLike.re (((LEsys P).isSelfAdjoint_A k X).isSymmetric ξ ζ)

/-- `gsq X ^ ((1 : ℝ) / 2)` is bounded above by `1 + ‖X‖`. -/
theorem gsq_rpow_half_le (X : R3) : gsq X ^ ((1 : ℝ) / 2) ≤ 1 + ‖X‖ := by
  rw [← Real.sqrt_eq_rpow, gsq]
  have h : 1 + ‖X‖ ^ 2 ≤ (1 + ‖X‖) ^ 2 := by nlinarith [norm_nonneg X]
  calc √(1 + ‖X‖ ^ 2) ≤ √((1 + ‖X‖) ^ 2) := Real.sqrt_le_sqrt h
    _ = 1 + ‖X‖ := Real.sqrt_sq (by positivity)

/-- **The speed bound** `|Σₖ νₖ⟨Aₖξ, ξ⟩| ≤ 3K_A⟨X⟩‖ξ‖²`. -/
theorem speed_aR {KA : ℝ} (hKA0 : 0 ≤ KA)
    (hKA : ∀ l X, ‖(LEsys P).A l X‖ ≤ KA * gsq X ^ ((1 : ℝ) / 2)) (t : ℝ) (X ν : R3)
    (hν : ‖ν‖ ≤ 1) (ξ : St5) :
    |∑ k, ν k * ⟪aR P k t X ξ, ξ⟫| ≤ 3 * KA * (1 + ‖X‖) * ‖ξ‖ ^ 2 := by
  have hk : ∀ k : Fin 3, |ν k * ⟪aR P k t X ξ, ξ⟫| ≤ KA * (1 + ‖X‖) * ‖ξ‖ ^ 2 := by
    intro k
    have h1 : |ν k| ≤ 1 := (by simpa using PiLp.norm_apply_le ν k : |ν k| ≤ ‖ν‖).trans hν
    have h2 : |⟪aR P k t X ξ, ξ⟫| ≤ ‖(LEsys P).A k X‖ * ‖ξ‖ * ‖ξ‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((LEsys P).A k X).le_opNorm ξ) (norm_nonneg _))
    have h3 : ‖(LEsys P).A k X‖ ≤ KA * (1 + ‖X‖) :=
      (hKA k X).trans (mul_le_mul_of_nonneg_left (gsq_rpow_half_le X) hKA0)
    rw [abs_mul]
    calc |ν k| * |⟪aR P k t X ξ, ξ⟫| ≤ 1 * (‖(LEsys P).A k X‖ * ‖ξ‖ * ‖ξ‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ ≤ 1 * (KA * (1 + ‖X‖) * ‖ξ‖ * ‖ξ‖) := by gcongr
      _ = KA * (1 + ‖X‖) * ‖ξ‖ ^ 2 := by ring
  calc |∑ k, ν k * ⟪aR P k t X ξ, ξ⟫| ≤ ∑ k : Fin 3, |ν k * ⟪aR P k t X ξ, ξ⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, KA * (1 + ‖X‖) * ‖ξ‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hk k
    _ = 3 * KA * (1 + ‖X‖) * ‖ξ‖ ^ 2 := by simp; ring

/-- `L_E` in the form `−(Σₖ Aₖ ∂ₖW + B W)` of K5's `eq_zero_on_cone`. -/
theorem LE_eq_aR (W : R3 → St5) (X : R3) :
    LE P W X = -(∑ k, aR P k 0 X (fderiv ℝ W X (EuclideanSpace.single k 1)) + bR P 0 X (W X)) := by
  rw [← LEsys_op]
  rfl

/-! ### Partial derivatives of a jointly `C¹` function -/

section Slice

variable {u : ℝ → R3 → St5}

/-- If `(fun q : ℝ × R3 ↦ u q.1 q.2)` is continuously differentiable, then the Fréchet derivative
of `u t` at `x` is `(fderiv ℝ (fun q : ℝ × R3 ↦ u q.1 q.2) (t, x)).comp (ContinuousLinearMap.inr
ℝ ℝ R3)`. -/
theorem hasFDerivAt_slice (hu : Differentiable ℝ (fun q : ℝ × R3 ↦ u q.1 q.2)) (t : ℝ) (x : R3) :
    HasFDerivAt (u t) ((fderiv ℝ (fun q : ℝ × R3 ↦ u q.1 q.2) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ R3)) x := by
  have hF := (hu (t, x)).hasFDerivAt
  exact hF.comp x (hasFDerivAt_prodMk_right t x)

/-- If `(fun q : ℝ × R3 ↦ u q.1 q.2)` is continuously differentiable, then `fun q : ℝ × R3 ↦
fderiv ℝ (u q.1) q.2` is continuous. -/
theorem continuous_fderiv_slice (hu : ContDiff ℝ 1 (fun q : ℝ × R3 ↦ u q.1 q.2)) :
    Continuous fun q : ℝ × R3 ↦ fderiv ℝ (u q.1) q.2 := by
  have e : (fun q : ℝ × R3 ↦ fderiv ℝ (u q.1) q.2) = fun q ↦
      (fderiv ℝ (fun q : ℝ × R3 ↦ u q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ ℝ R3) :=
    funext fun q ↦ (hasFDerivAt_slice (hu.differentiable one_ne_zero) q.1 q.2).fderiv
  rw [e]
  exact (hu.continuous_fderiv one_ne_zero).clm_comp continuous_const

/-- If `(fun q : ℝ × R3 ↦ u q.1 q.2)` is continuously differentiable, then `fun q : ℝ × R3 ↦ LE
P (u q.1) q.2` is continuous. -/
theorem continuous_LE_slice (hu : ContDiff ℝ 1 (fun q : ℝ × R3 ↦ u q.1 q.2)) :
    Continuous fun q : ℝ × R3 ↦ LE P (u q.1) q.2 := by
  simp_rw [LE_eq_aR]
  have hD := continuous_fderiv_slice hu
  refine (continuous_finsetSum _ fun k _ ↦ ?_).add ?_ |>.neg
  · exact (((contDiff_aR P k 0).continuous.comp continuous_snd).clm_apply
      (hD.clm_apply continuous_const))
  · exact ((contDiff_bR P 0).continuous.comp continuous_snd).clm_apply hu.continuous

end Slice

/-! ### One time step -/

variable {P}

/-- **One step of outward finite speed**: if `u(t₀)` vanishes off `B(0, ρ)` (`ρ ≥ 1`), then
`u(t₀ + t)` vanishes off `B(0, 2ρ)` for `t ∈ [0, 1/(12K_A + 1)]`. -/
theorem LE_step {KA : ℝ} (hKA0 : 0 ≤ KA)
    (hKA : ∀ l X, ‖(LEsys P).A l X‖ ≤ KA * gsq X ^ ((1 : ℝ) / 2)) {u : ℝ → R3 → St5}
    (hu : ContDiff ℝ 1 (fun q : ℝ × R3 ↦ u q.1 q.2))
    (heq : ∀ s, 0 ≤ s → ∀ X, HasDerivWithinAt (fun τ ↦ u τ X) (LE P (u s) X) (Ici 0) s)
    {t₀ ρ : ℝ} (ht₀ : 0 ≤ t₀) (hρ : 1 ≤ ρ) (h0 : ∀ x : R3, ρ < ‖x‖ → u t₀ x = 0) :
    ∀ t ∈ Icc 0 (1 / (12 * KA + 1)), ∀ X : R3, 2 * ρ < ‖X‖ → u (t₀ + t) X = 0 := by
  intro t ht X₀ hX₀
  set r := ‖X₀‖
  set τ := 1 / (12 * KA + 1)
  have hτ : 0 < τ := by positivity
  set R := r / 2
  set c := 3 * KA * (1 + r + R)
  have hc : 0 ≤ c := by positivity
  have hcτ : c * τ ≤ R := by
    simp only [c, τ, R]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hU := HyperbolicEquations.eq_zero_on_cone (A := aR P) (B := bR P)
    (U := fun t x ↦ u (t₀ + t) x) (Ut := fun t x ↦ LE P (u (t₀ + t)) x) (x₀ := X₀)
    (R := R) (c := c) (T := τ) hc hτ.le hcτ
    (fun t _ ↦ fun x ↦
      ((hasFDerivAt_slice (hu.differentiable one_ne_zero) (t₀ + t) x).differentiableAt))
    (fun t ht x ↦ by
      have h := (heq (t₀ + t) (by linarith [ht.1]) x).scomp t
        ((hasDerivAt_id t).const_add t₀).hasDerivWithinAt (s := Icc 0 τ)
        (fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1])
      have h' : HasDerivWithinAt (fun τ ↦ u (t₀ + τ) x) (LE P (u (t₀ + t)) x) (Icc 0 τ) t := by
        simpa [Function.comp_def] using h
      exact h')
    ((hu.continuous.comp ((continuous_const.add continuous_fst).prodMk
      continuous_snd)).continuousOn)
    ((continuous_LE_slice P hu |>.comp ((continuous_const.add continuous_fst).prodMk
      continuous_snd)).continuousOn)
    ((continuous_fderiv_slice hu |>.comp ((continuous_const.add continuous_fst).prodMk
      continuous_snd)).continuousOn)
    (fun k t _ ↦ (contDiff_aR P k t).differentiable (by simp))
    (fun k ↦ ((contDiff_aR P k 0).continuous.comp continuous_snd).continuousOn)
    (fun k ↦ (((contDiff_aR P k 0).continuous_fderiv (by simp)).comp
      continuous_snd).continuousOn)
    (((contDiff_bR P 0).continuous.comp continuous_snd).continuousOn)
    (aR_symm P)
    (fun p hp ν hν ξ ↦ by
      obtain ⟨hp1, -, hp3⟩ := hp
      have hp2 : ‖p.2‖ ≤ r + R := by
        have h1 : ‖p.2‖ ≤ ‖p.2 - X₀‖ + ‖X₀‖ := norm_le_norm_sub_add _ _
        have h2 : 0 ≤ c * p.1 := mul_nonneg hc hp1
        linarith
      refine (speed_aR P hKA0 hKA p.1 p.2 ν hν ξ).trans ?_
      have : 3 * KA * (1 + ‖p.2‖) ≤ c := by
        simp only [c]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _))
    (fun p _ ↦ by
      rw [LE_eq_aR]
      simp only [aR, bR]
      abel)
    (fun x hx ↦ by
      simp only [add_zero]
      refine h0 x ?_
      have h1 : ‖X₀‖ ≤ ‖X₀ - x‖ + ‖x‖ := norm_le_norm_sub_add _ _
      rw [norm_sub_rev] at h1
      simp only [R, r] at hx
      linarith)
  have hmem : (t, X₀) ∈ HyperbolicEquations.cone X₀ R c τ := by
    refine ⟨ht.1, ht.2, ?_⟩
    simp only [sub_self, norm_zero]
    nlinarith [ht.2]
  exact hU (t, X₀) hmem

/-- **Outward finite speed for `L_E`**: a `C¹` solution of `∂ₛu = L_E u` (`s ≥ 0`) whose initial
value vanishes off a ball vanishes, on every bounded time interval `[0, T]`, off a larger ball. -/
theorem LE_eq_zero_far {u : ℝ → R3 → St5} (hu : ContDiff ℝ 1 (fun q : ℝ × R3 ↦ u q.1 q.2))
    (heq : ∀ s, 0 ≤ s → ∀ X, HasDerivWithinAt (fun τ ↦ u τ X) (LE P (u s) X) (Ici 0) s)
    {ρ : ℝ} (h0 : ∀ x : R3, ρ < ‖x‖ → u 0 x = 0) (T : ℝ) :
    ∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ X : R3, R < ‖X‖ → u s X = 0 := by
  obtain ⟨KA, hKA0, hKA⟩ := exists_norm_LEsys_A_le P
  set τ := 1 / (12 * KA + 1)
  have hτ : 0 < τ := by positivity
  set ρ₀ := max ρ 1
  have hρ₀ : 1 ≤ ρ₀ := le_max_right _ _
  have hP : ∀ m : ℕ, ∀ s ∈ Icc 0 (m * τ), ∀ X : R3, 2 ^ m * ρ₀ < ‖X‖ → u s X = 0 := by
    intro m
    induction m with
    | zero =>
      intro s hs X hX
      have hs0 : s = 0 := by simp only [Nat.cast_zero, zero_mul] at hs; exact le_antisymm hs.2 hs.1
      subst hs0
      exact h0 X (by simp only [pow_zero, one_mul] at hX; exact (le_max_left _ _).trans_lt hX)
    | succ m ih =>
      intro s hs X hX
      have h2 : 2 ^ m * ρ₀ ≤ 2 ^ (m + 1) * ρ₀ := by
        rw [pow_succ]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) m]
      by_cases hsm : s ≤ m * τ
      · exact ih s ⟨hs.1, hsm⟩ X (h2.trans_lt hX)
      · push Not at hsm
        have hmτ : 0 ≤ (m : ℝ) * τ := by positivity
        have hstep := LE_step hKA0 hKA hu heq hmτ (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ one_le_two) hρ₀) (fun x hx ↦ ih _ ⟨hmτ, le_rfl⟩ x hx)
          (s - m * τ) ⟨by linarith, by
            have := hs.2; push_cast at this; simp only [τ] at this ⊢; linarith⟩ X
          (by rw [pow_succ] at hX; linarith)
        simpa using hstep
  obtain ⟨m, hm⟩ := exists_nat_ge (T / τ)
  refine ⟨2 ^ m * ρ₀, fun s hs X hX ↦ hP m s ⟨hs.1, ?_⟩ X hX⟩
  calc s ≤ T := hs.2
    _ ≤ m * τ := by rwa [div_le_iff₀ hτ] at hm

end KineticTheory.Landau.Implosion.A2
