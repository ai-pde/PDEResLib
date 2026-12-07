import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Generator
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Abstract `L²` hypocoercivity

Let `S` be a `C₀`-semigroup on a complex Hilbert space `H` with generator `G`, and `P` the
orthogonal projection onto a closed subspace `U` (the macroscopic subspace, the null space of the
symmetric part). Dolbeault–Mouhot–Schmeiser (DMS, *Hypocoercivity for linear kinetic equations
conserving mass*, Trans. AMS 367 (2015)) prove exponential decay of `S` from

* (H1) microscopic coercivity: `-re ⟪G f, f⟫ ≥ λₘ ‖(1 - P) f‖²`;
* (H2) macroscopic coercivity: `‖T P f‖² ≥ λ_M ‖P f‖²` for the transport `T`;
* (H3) `P T P = 0`;
* (H4) boundedness of the auxiliary operators `A T (1 - P)` and `A L`.

(H3) fails when the macroscopic subspace carries several conservation laws: for the linearized
Boltzmann operator `P (v·n) P` is the linear acoustic system. This file proves a version without
(H3). Its data are bounded operators:

* `B = (1 - P) B P`, the microscopic part of the transport of macroscopic states (in DMS's
  notation `(1 - P) T P`);
* `N` with `P (G f) = N f`, the macroscopic dynamics (`-P T` in DMS's notation);
* `A = P A P`, a macroscopic compensator for the directions `B` does not see (a Kawashima-type
  compensating operator for the hyperbolic part `P T P`; `A = 0` when (H3) holds).

The hypotheses are

* dissipation: `re ⟪G f, f⟫ ≤ -D f` and (H1) `λₘ ‖f - P f‖² ≤ D f`;
* macroscopic coercivity: `λ_M ‖P f‖² + re (⟪A N P f, P f⟫ + ⟪A P f, N P f⟫) ≤ ‖B P f‖²`
  (DMS (H2) and (H3) when `A = 0` and `B = T P`);
* auxiliary bound (H4): `‖B† (G f) + B† B f‖ ≤ K₁ √(D f) + K₂ ‖f - P f‖`. DMS bound
  `‖A L f‖ ≤ C ‖(1 - P) f‖`; here the dissipation `D f` may appear instead, which is weaker by
  (H1), and in the kinetic application needs the auxiliary functions only in the form domain.

The modified entropy is `½ ‖f‖² + ε re ⟪(B† + A) f, f⟫`. A generic Lyapunov lemma
(`re_inner_apply_le_of_lyapunov`) turns its decay along the semigroup into the decay of `S`.

## Main results

* `C0Semigroup.re_inner_apply_le_of_lyapunov`: a quadratic Lyapunov functional decaying along
  trajectories in the generator domain decays along all trajectories;
* `C0Semigroup.norm_apply_le_of_hypocoercive`: `‖S t f‖ ≤ 2 e^{-(min λₘ (ε λ_M)/3) t} ‖f‖`;
* `C0Semigroup.norm_sub_starProjection_apply_le`: with conservation `P (G f) = 0` (no transport),
  `‖(1 - P) S t f‖ ≤ e^{-λₘ t} ‖(1 - P) f‖`.
-/

open Set Filter Topology RCLike
open scoped InnerProductSpace

noncomputable section

namespace C0Semigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Local notation for `@inner ℂ _ _ x y`. -/
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ### Lyapunov functionals -/

/-- If `0 < s`, then the derivative of `fun r => re ⟪Q (S r x), S r x⟫` at `s` is `re ⟪Q (S s x),
S s (S.generator x)⟫ + re ⟪Q (S s (S.generator x)), S s x⟫`. -/
private theorem hasDerivAt_re_inner_apply (S : C0Semigroup ℂ H) (Q : H →L[ℂ] H)
    (x : S.generator.domain) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => re ⟪Q (S r x), S r x⟫)
      (re ⟪Q (S s x), S s (S.generator x)⟫ + re ⟪Q (S s (S.generator x)), S s x⟫) s := by
  have hy := S.hasDerivAt_apply x hs
  have hQ : HasDerivAt (fun r => Q (S r x)) (Q (S s (S.generator x))) s :=
    (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hy
  have hi := hQ.inner ℂ hy
  have hre := (reCLM (K := ℂ)).hasFDerivAt.comp_hasDerivAt s hi
  exact hre.congr_deriv (by rw [reCLM_apply]; exact AddMonoidHom.map_add _ _ _)

/-- **Lyapunov lemma.** If the quadratic form `q f = re ⟪Q f, f⟫` satisfies
`re ⟪Q (G f), f⟫ + re ⟪Q f, G f⟫ ≤ -c q f` on the generator domain, then
`q (S t f) ≤ e^{-c t} q f` for all `f` and `t ≥ 0`. -/
theorem re_inner_apply_le_of_lyapunov (S : C0Semigroup ℂ H) (Q : H →L[ℂ] H) {c : ℝ}
    (h : ∀ x : S.generator.domain,
      re ⟪Q (S.generator x), (x : H)⟫ + re ⟪Q x, S.generator x⟫ ≤ -c * re ⟪Q x, (x : H)⟫)
    {t : ℝ} (ht : 0 ≤ t) (f : H) :
    re ⟪Q (S t f), S t f⟫ ≤ Real.exp (-c * t) * re ⟪Q f, f⟫ := by
  have hdom : ∀ x : S.generator.domain,
      re ⟪Q (S t x), S t x⟫ ≤ Real.exp (-c * t) * re ⟪Q x, (x : H)⟫ := by
    intro x
    set q : ℝ → ℝ := fun r => re ⟪Q (S r x), S r x⟫
    set F : ℝ → ℝ := fun r => Real.exp (c * r) * q r
    have hqc : ContinuousOn q (Ici 0) := by
      have hc := S.continuousOn_apply x
      exact (continuous_re.comp_continuousOn
        ((Q.continuous.comp_continuousOn hc).inner hc))
    have hFc : ContinuousOn F (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hqc
    have hFd : ∀ r ∈ interior (Ici (0 : ℝ)), HasDerivAt F
        (Real.exp (c * r) * (c * q r) + Real.exp (c * r) *
          (re ⟪Q (S r x), S r (S.generator x)⟫ + re ⟪Q (S r (S.generator x)), S r x⟫)) r := by
      intro r hr
      rw [interior_Ici] at hr
      have he : HasDerivAt (fun r => Real.exp (c * r)) (Real.exp (c * r) * c) r := by
        simpa using HasDerivAt.exp ((hasDerivAt_id r).const_mul c)
      exact (he.mul (hasDerivAt_re_inner_apply S Q x hr)).congr_deriv (by ring)
    have hanti : AntitoneOn F (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hFc
        (fun r hr => (hFd r hr).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [(hFd r hr).deriv]
      have hr' : 0 ≤ r := (interior_subset hr : r ∈ Ici (0 : ℝ))
      have hmem := S.apply_mem_domain x.2 hr'
      have hgen := S.generator_apply_apply x hr'
      have hx := h ⟨S r x, hmem⟩
      simp only [hgen] at hx
      have hpos := Real.exp_pos (c * r)
      have : c * q r + (re ⟪Q (S r x), S r (S.generator x)⟫ +
          re ⟪Q (S r (S.generator x)), S r x⟫) ≤ 0 := by
        simp only [q]; linarith
      nlinarith
    have hle := hanti self_mem_Ici ht ht
    simp only [F, q, mul_zero, Real.exp_zero, one_mul, S.map_zero_apply] at hle
    have hpos := Real.exp_pos (c * t)
    rw [show -c * t = -(c * t) by ring, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hpos]
    linarith
  have hcl : IsClosed {f : H | re ⟪Q (S t f), S t f⟫ ≤ Real.exp (-c * t) * re ⟪Q f, f⟫} := by
    refine isClosed_le ?_ ?_
    · exact continuous_re.comp (((Q.comp (S t)).continuous).inner (S t).continuous)
    · exact continuous_const.mul (continuous_re.comp (Q.continuous.inner continuous_id))
  have hsub : (S.generator.domain : Set H) ⊆
      {f : H | re ⟪Q (S t f), S t f⟫ ≤ Real.exp (-c * t) * re ⟪Q f, f⟫} :=
    fun x hx => hdom ⟨x, hx⟩
  have := closure_minimal hsub hcl
  rw [S.dense_domain.closure_eq] at this
  exact this (mem_univ f)

/-! ### Projections -/

section Projection

omit [CompleteSpace H]

variable (U : Submodule ℂ H) [U.HasOrthogonalProjection]

/-- If `u ∈ U`, then `⟪u, f - U.starProjection f⟫` vanishes. -/
private theorem inner_starProjection_sub_left (u f : H) (hu : u ∈ U) :
    ⟪u, f - U.starProjection f⟫ = 0 := by
  rw [← inner_conj_symm, Submodule.starProjection_inner_eq_zero f u hu, _root_.map_zero]

/-- If `u ∈ U`, then `⟪u, f⟫` equals `⟪u, U.starProjection f⟫`. -/
private theorem inner_eq_inner_starProjection (u f : H) (hu : u ∈ U) :
    ⟪u, f⟫ = ⟪u, U.starProjection f⟫ := by
  have := inner_starProjection_sub_left U u f hu
  rw [inner_sub_right, sub_eq_zero] at this
  exact this

/-- The squared norm of `f` equals `‖U.starProjection f‖ ^ 2 + ‖f - U.starProjection f‖ ^ 2`. -/
private theorem norm_sq_eq_starProjection (f : H) :
    ‖f‖ ^ 2 = ‖U.starProjection f‖ ^ 2 + ‖f - U.starProjection f‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
    (U.starProjection f) (f - U.starProjection f)
    (inner_starProjection_sub_left U _ f (U.starProjection_apply_mem f))
  rw [add_sub_cancel] at h
  simpa only [sq] using h

/-- `re ⟪((1 : H →L[ℂ] H) - U.starProjection) f, f⟫` equals the squared norm of `f -
U.starProjection f`. -/
private theorem re_inner_one_sub_starProjection (f : H) :
    re ⟪((1 : H →L[ℂ] H) - U.starProjection) f, f⟫ = ‖f - U.starProjection f‖ ^ 2 := by
  have h1 : ((1 : H →L[ℂ] H) - U.starProjection) f = f - U.starProjection f := rfl
  have h0 : ⟪f - U.starProjection f, U.starProjection f⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero f _ (U.starProjection_apply_mem f)
  have h2 : ⟪f - U.starProjection f, f⟫ =
      ⟪f - U.starProjection f, f - U.starProjection f⟫ := by
    calc ⟪f - U.starProjection f, f⟫ =
          ⟪f - U.starProjection f, (f - U.starProjection f) + U.starProjection f⟫ := by
            rw [sub_add_cancel]
      _ = _ := by rw [inner_add_right, h0, add_zero]
  rw [h1, h2, inner_self_eq_norm_sq]

end Projection

/-! ### Conservation and microscopic coercivity -/

/-- **Decay of the microscopic part under conservation.** If `P (G f) = 0` (the macroscopic part
is conserved) and `re ⟪G f, f⟫ ≤ -λₘ ‖f - P f‖²`, then `‖(1 - P) S t f‖ ≤ e^{-λₘ t} ‖(1 - P) f‖`.
This is the zero Fourier mode of the kinetic application, where there is no transport. -/
theorem norm_sub_starProjection_apply_le (S : C0Semigroup ℂ H) (G : H →ₗ.[ℂ] H)
    (hG : S.generator = G) (U : Submodule ℂ H) [U.HasOrthogonalProjection] {lm : ℝ}
    (hcons : ∀ x : G.domain, U.starProjection (G x) = 0)
    (hgap : ∀ x : G.domain, re ⟪G x, (x : H)⟫ ≤ -lm * ‖(x : H) - U.starProjection x‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ‖S t f - U.starProjection (S t f)‖ ≤ Real.exp (-lm * t) * ‖f - U.starProjection f‖ := by
  subst hG
  set Q : H →L[ℂ] H := 1 - U.starProjection
  have hL : ∀ x : S.generator.domain, re ⟪Q (S.generator x), (x : H)⟫ +
      re ⟪Q x, S.generator x⟫ ≤ -(2 * lm) * re ⟪Q x, (x : H)⟫ := by
    intro x
    have hQ1 : Q (S.generator x) = S.generator x := by
      change S.generator x - U.starProjection (S.generator x) = _
      rw [hcons x, sub_zero]
    have hQ2 : ⟪Q x, S.generator x⟫ = ⟪(x : H), S.generator x⟫ := by
      change ⟪(x : H) - U.starProjection x, S.generator x⟫ = _
      rw [inner_sub_left, Submodule.inner_starProjection_left_eq_right, hcons x,
        inner_zero_right, sub_zero]
    rw [hQ1, hQ2, re_inner_one_sub_starProjection U, ← inner_conj_symm (x : H), conj_re]
    linarith [hgap x]
  have h := S.re_inner_apply_le_of_lyapunov Q hL ht f
  rw [re_inner_one_sub_starProjection U, re_inner_one_sub_starProjection U] at h
  have h2 : Real.exp (-(2 * lm) * t) = Real.exp (-lm * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-! ### Hypocoercivity -/

/-- The real inequality behind the entropy estimate: with `X = ‖P f‖`, `Y = ‖(1 - P) f‖`,
`R = √(D f)`, the time derivative of the modified entropy is at most `-(m/2)(X² + Y²)`. -/
private theorem hypocoercive_arith {lm lM ε K₁ K₃ K₄ X Y R : ℝ} (hlM : 0 < lM) (hε : 0 < ε)
    (hgap : lm * Y ^ 2 ≤ R ^ 2) (h1 : 4 * ε * K₁ ^ 2 ≤ lM)
    (h2 : 4 * ε * (K₃ ^ 2 + K₄ * lM) ≤ lm * lM) :
    -R ^ 2 + ε * (-lM * X ^ 2 + K₁ * R * X + K₃ * X * Y + K₄ * Y ^ 2) ≤
      -(min lm (ε * lM) / 2) * (X ^ 2 + Y ^ 2) := by
  have hy1 : lM * (K₁ * R * X) ≤ lM ^ 2 / 4 * X ^ 2 + K₁ ^ 2 * R ^ 2 := by
    nlinarith [sq_nonneg (lM / 2 * X - K₁ * R)]
  have hy2 : lM * (K₃ * X * Y) ≤ lM ^ 2 / 4 * X ^ 2 + K₃ ^ 2 * Y ^ 2 := by
    nlinarith [sq_nonneg (lM / 2 * X - K₃ * Y)]
  -- multiply the target by `lM > 0`
  have key : lM * (-R ^ 2 + ε * (-lM * X ^ 2 + K₁ * R * X + K₃ * X * Y + K₄ * Y ^ 2)) ≤
      lM * (-(lm / 2) * Y ^ 2 - ε * lM / 2 * X ^ 2) := by
    have e1 : ε * (lM * (K₁ * R * X)) ≤ ε * (lM ^ 2 / 4 * X ^ 2) + lM / 4 * R ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy1 hε.le
      nlinarith [sq_nonneg R]
    have e2 : ε * (lM * (K₃ * X * Y)) + ε * K₄ * lM * Y ^ 2 ≤
        ε * (lM ^ 2 / 4 * X ^ 2) + lm * lM / 4 * Y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy2 hε.le
      nlinarith [sq_nonneg Y]
    nlinarith [mul_le_mul_of_nonneg_left hgap hlM.le]
  have hm1 : min lm (ε * lM) ≤ lm := min_le_left _ _
  have hm2 : min lm (ε * lM) ≤ ε * lM := min_le_right _ _
  have key' := le_of_mul_le_mul_left key hlM
  nlinarith [sq_nonneg X, sq_nonneg Y]

/-- **Abstract `L²` hypocoercivity** (Dolbeault–Mouhot–Schmeiser, Trans. AMS 2015, Theorem 2,
without their hypothesis (H3) `P T P = 0`; the macroscopic transport is compensated by `A`).

Data: the semigroup `S` with generator `G` (`hG : S.generator = G`); the orthogonal projection
`P` onto `U`; bounded operators `B = (1 - P) B P`, `N` (`P G = N`), `A = P A P`; the dissipation
`D`. Hypotheses:

* `hdiss`: `re ⟪G f, f⟫ ≤ -D f`; `hmicro`: `λₘ ‖f - P f‖² ≤ D f` (H1);
* `hmacro`: `P (G f) = N f`;
* `haux`: `‖B† (G f) + B† (B f)‖ ≤ K₁ √(D f) + K₂ ‖f - P f‖` (H4);
* `hcoer`: `λ_M ‖P f‖² + re (⟪A N P f, P f⟫ + ⟪A P f, N P f⟫) ≤ ‖B P f‖²` (H2);
* `‖B‖ ≤ b`, `‖N‖ ≤ ν`, `‖A‖ ≤ a`, and `ε > 0` with `4 ε K₁² ≤ λ_M`,
  `4 ε ((K₂ + (b + 2a) ν)² + b ν λ_M) ≤ λₘ λ_M`, `4 ε (b + a) ≤ 1`.

Conclusion: `‖S t f‖ ≤ 2 e^{-(min λₘ (ε λ_M) / 3) t} ‖f‖`. The modified entropy is
`½ ‖f‖² + ε re ⟪(B† + A) f, f⟫`. -/
theorem norm_apply_le_of_hypocoercive (S : C0Semigroup ℂ H) (G : H →ₗ.[ℂ] H)
    (hG : S.generator = G) (U : Submodule ℂ H)
    [U.HasOrthogonalProjection] (B N A : H →L[ℂ] H) (D : H → ℝ)
    {lm lM K₁ K₂ b ν a ε : ℝ}
    (hB₁ : ∀ f, B (U.starProjection f) = B f) (hB₂ : ∀ f, U.starProjection (B f) = 0)
    (hA₁ : ∀ f, A (U.starProjection f) = A f) (hA₂ : ∀ f, U.starProjection (A f) = A f)
    (hdiss : ∀ x : G.domain, re ⟪G x, (x : H)⟫ ≤ -D x)
    (hmicro : ∀ x : G.domain, lm * ‖(x : H) - U.starProjection x‖ ^ 2 ≤ D x)
    (hmacro : ∀ x : G.domain, U.starProjection (G x) = N x)
    (haux : ∀ x : G.domain,
      ‖ContinuousLinearMap.adjoint B (G x) + ContinuousLinearMap.adjoint B (B x)‖ ≤
        K₁ * Real.sqrt (D x) + K₂ * ‖(x : H) - U.starProjection x‖)
    (hcoer : ∀ f, lM * ‖U.starProjection f‖ ^ 2 +
      re (⟪A (N (U.starProjection f)), U.starProjection f⟫ +
        ⟪A (U.starProjection f), N (U.starProjection f)⟫) ≤ ‖B (U.starProjection f)‖ ^ 2)
    (hlM : 0 < lM) (hb : ‖B‖ ≤ b) (hν : ‖N‖ ≤ ν) (ha : ‖A‖ ≤ a)
    (hε : 0 < ε) (hε₁ : 4 * ε * K₁ ^ 2 ≤ lM)
    (hε₂ : 4 * ε * ((K₂ + (b + 2 * a) * ν) ^ 2 + b * ν * lM) ≤ lm * lM)
    (hε₃ : 4 * ε * (b + a) ≤ 1) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ‖S t f‖ ≤ 2 * Real.exp (-(min lm (ε * lM) / 3) * t) * ‖f‖ := by
  subst hG
  set P := U.starProjection with hP
  set B' := ContinuousLinearMap.adjoint B
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  -- structure of `B†`
  have hB'mem : ∀ g, B' g ∈ U := by
    intro g
    rw [← Submodule.starProjection_eq_self_iff (K := U)]
    refine ext_inner_left ℂ fun w => ?_
    rw [← Submodule.inner_starProjection_left_eq_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hB₁]
  have hB'P : ∀ g, B' (P g) = 0 := by
    intro g
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, ← hB₁ w,
      ← Submodule.inner_starProjection_left_eq_right, hB₂, inner_zero_left]
  have hAmem : ∀ g, A g ∈ U := fun g => by rw [← hA₂]; exact U.starProjection_apply_mem _
  have hnB' : ‖B'‖ ≤ b := by rw [LinearIsometryEquiv.norm_map]; exact hb
  -- the modified entropy
  set Q : H →L[ℂ] H := ((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) + (ε : ℂ) • (B' + A) with hQ
  have hsmul : ∀ (r : ℝ) (u v : H), re ⟪(r : ℂ) • u, v⟫ = r * re ⟪u, v⟫ := by
    intro r u v
    rw [inner_smul_left, Complex.conj_ofReal]
    exact Complex.re_ofReal_mul r _
  have hQapp : ∀ g, Q g = ((1 / 2 : ℝ) : ℂ) • g + (ε : ℂ) • (B' g + A g) := fun g => rfl
  have hQf : ∀ g, re ⟪Q g, g⟫ = ‖g‖ ^ 2 / 2 + ε * re ⟪(B' + A) g, g⟫ := by
    intro g
    rw [hQapp, inner_add_left, _root_.map_add, hsmul, hsmul, inner_self_eq_norm_sq,
      show (B' + A) g = B' g + A g from rfl]
    ring
  have hBA : ∀ g, |re ⟪(B' + A) g, g⟫| ≤ (b + a) * ‖g‖ ^ 2 := by
    intro g
    refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have : ‖(B' + A) g‖ ≤ (b + a) * ‖g‖ :=
      ((B' + A).le_opNorm g).trans (mul_le_mul_of_nonneg_right
        ((norm_add_le _ _).trans (add_le_add hnB' ha)) (norm_nonneg _))
    calc ‖(B' + A) g‖ * ‖g‖ ≤ (b + a) * ‖g‖ * ‖g‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = (b + a) * ‖g‖ ^ 2 := by ring
  have hεBA : ∀ g, ε * |re ⟪(B' + A) g, g⟫| ≤ ‖g‖ ^ 2 / 4 := by
    intro g
    have h1 := mul_le_mul_of_nonneg_left (hBA g) hε.le
    have h2 := mul_le_mul_of_nonneg_right hε₃ (sq_nonneg ‖g‖)
    linarith
  have hQlo : ∀ g, ‖g‖ ^ 2 / 4 ≤ re ⟪Q g, g⟫ := by
    intro g
    rw [hQf]
    have h3 := hεBA g
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (re ⟪(B' + A) g, g⟫)) hε.le
    linarith
  have hQhi : ∀ g, re ⟪Q g, g⟫ ≤ 3 / 4 * ‖g‖ ^ 2 := by
    intro g
    rw [hQf]
    have h3 := hεBA g
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self (re ⟪(B' + A) g, g⟫)) hε.le
    linarith
  have hlm0 : 0 ≤ lm := by
    have h0 : 0 ≤ lm * lM := le_trans (by positivity) hε₂
    exact (mul_nonneg_iff_of_pos_right hlM).1 h0
  set m := min lm (ε * lM)
  have hm0 : 0 ≤ m := le_min hlm0 (by positivity)
  -- the entropy inequality on the domain
  have hL : ∀ x : S.generator.domain, re ⟪Q (S.generator x), (x : H)⟫ +
      re ⟪Q x, S.generator x⟫ ≤ -(2 * m / 3) * re ⟪Q x, (x : H)⟫ := by
    intro x
    set g := S.generator x
    set f₀ : H := (x : H)
    set X := ‖P f₀‖
    set Y := ‖f₀ - P f₀‖
    set R := Real.sqrt (D x)
    have hD0 : 0 ≤ D x := le_trans (by positivity) (hmicro x)
    have hRsq : R ^ 2 = D x := Real.sq_sqrt hD0
    -- the four auxiliary terms
    set E := B' g + B' (B f₀)
    have hE : ‖E‖ ≤ K₁ * R + K₂ * Y := haux x
    have hBf : B f₀ = B (P f₀) := (hB₁ f₀).symm
    have hT1 : re ⟪B' g, f₀⟫ ≤ -‖B (P f₀)‖ ^ 2 + (K₁ * R + K₂ * Y) * X := by
      have hg : B' g = E - B' (B f₀) := by simp [E]
      have h1 : ⟪B' g, f₀⟫ = ⟪B' g, P f₀⟫ := inner_eq_inner_starProjection U _ _ (hB'mem g)
      have h2 : ⟪B' (B f₀), P f₀⟫ = ⟪B (P f₀), B (P f₀)⟫ := by
        rw [ContinuousLinearMap.adjoint_inner_left, hBf]
      rw [h1, hg, inner_sub_left, map_sub, h2, inner_self_eq_norm_sq]
      have h3 : re ⟪E, P f₀⟫ ≤ (K₁ * R + K₂ * Y) * X :=
        (re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hE (norm_nonneg _)))
      linarith
    have hT2 : re ⟪B' f₀, g⟫ ≤ b * ν * Y * (X + Y) := by
      have h1 : ⟪B' f₀, g⟫ = ⟪B' f₀, P g⟫ := inner_eq_inner_starProjection U _ _ (hB'mem f₀)
      have h2 : B' f₀ = B' (f₀ - P f₀) := by rw [map_sub, hB'P, sub_zero]
      rw [h1, hmacro x, h2]
      refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      have hn1 : ‖B' (f₀ - P f₀)‖ ≤ b * Y :=
        (B'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hnB' (norm_nonneg _))
      have hn2 : ‖N f₀‖ ≤ ν * (X + Y) := by
        refine (N.le_opNorm _).trans (mul_le_mul hν ?_ (norm_nonneg _) hν0)
        calc ‖f₀‖ = ‖P f₀ + (f₀ - P f₀)‖ := by rw [add_sub_cancel]
          _ ≤ X + Y := norm_add_le _ _
      calc ‖B' (f₀ - P f₀)‖ * ‖N f₀‖ ≤ (b * Y) * (ν * (X + Y)) :=
            mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
        _ = b * ν * Y * (X + Y) := by ring
    have hT34 : re ⟪A g, f₀⟫ + re ⟪A f₀, g⟫ ≤
        ‖B (P f₀)‖ ^ 2 - lM * X ^ 2 + 2 * a * ν * X * Y := by
      have hAg : A g = A (N (P f₀)) + A (N (f₀ - P f₀)) := by
        rw [← hA₁ g, hmacro x, ← _root_.map_add, ← _root_.map_add, add_sub_cancel]
      have h1 : ⟪A g, f₀⟫ = ⟪A g, P f₀⟫ := inner_eq_inner_starProjection U _ _ (hAmem g)
      have hAf : A f₀ = A (P f₀) := (hA₁ f₀).symm
      have h2 : ⟪A f₀, g⟫ = ⟪A (P f₀), N (P f₀)⟫ + ⟪A (P f₀), N (f₀ - P f₀)⟫ := by
        rw [inner_eq_inner_starProjection U _ _ (hAmem f₀), hmacro x, hAf, ← inner_add_right,
          ← _root_.map_add, add_sub_cancel]
      rw [h1, hAg, inner_add_left, h2, _root_.map_add, _root_.map_add]
      have hc := hcoer f₀
      have hn : ∀ z w : H, re ⟪z, w⟫ ≤ ‖z‖ * ‖w‖ := fun z w =>
        (re_le_norm _).trans (norm_inner_le_norm _ _)
      have hNy : ‖N (f₀ - P f₀)‖ ≤ ν * Y :=
        (N.le_opNorm _).trans (mul_le_mul_of_nonneg_right hν (norm_nonneg _))
      have hA1 : ‖A (N (f₀ - P f₀))‖ ≤ a * (ν * Y) :=
        (A.le_opNorm _).trans (mul_le_mul ha hNy (norm_nonneg _) ha0)
      have hA2 : ‖A (P f₀)‖ ≤ a * X :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      have e1 := hn (A (N (f₀ - P f₀))) (P f₀)
      have e2 := hn (A (P f₀)) (N (f₀ - P f₀))
      have e3 : ‖A (N (f₀ - P f₀))‖ * ‖P f₀‖ ≤ a * (ν * Y) * X :=
        mul_le_mul_of_nonneg_right hA1 (norm_nonneg _)
      have e4 : ‖A (P f₀)‖ * ‖N (f₀ - P f₀)‖ ≤ a * X * (ν * Y) :=
        mul_le_mul hA2 hNy (norm_nonneg _) (by positivity)
      rw [_root_.map_add] at hc
      linarith
    -- assemble
    have hdx := hdiss x
    have hsum : re ⟪Q g, f₀⟫ + re ⟪Q f₀, g⟫ = re ⟪g, f₀⟫ +
        ε * (re ⟪B' g, f₀⟫ + re ⟪A g, f₀⟫ + re ⟪B' f₀, g⟫ + re ⟪A f₀, g⟫) := by
      have hre : re ⟪f₀, g⟫ = re ⟪g, f₀⟫ := by rw [← inner_conj_symm, conj_re]
      rw [hQapp, hQapp, inner_add_left, inner_add_left, _root_.map_add, _root_.map_add, hsmul,
        hsmul, hsmul, hsmul, inner_add_left, inner_add_left, _root_.map_add, _root_.map_add, hre]
      ring
    have hX : 0 ≤ X := norm_nonneg _
    have hY : 0 ≤ Y := norm_nonneg _
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hgapR : lm * Y ^ 2 ≤ R ^ 2 := by rw [hRsq]; exact hmicro x
    have harith := hypocoercive_arith (K₃ := K₂ + (b + 2 * a) * ν) (K₄ := b * ν) (X := X)
      hlM hε hgapR hε₁ hε₂
    have hnorm : ‖f₀‖ ^ 2 = X ^ 2 + Y ^ 2 := norm_sq_eq_starProjection U f₀
    have hQx := hQhi f₀
    rw [hsum]
    have hbr : re ⟪B' g, f₀⟫ + re ⟪A g, f₀⟫ + re ⟪B' f₀, g⟫ + re ⟪A f₀, g⟫ ≤
        -lM * X ^ 2 + K₁ * R * X + (K₂ + (b + 2 * a) * ν) * X * Y + b * ν * Y ^ 2 := by
      linear_combination hT1 + hT2 + hT34
    have hstep : re ⟪g, f₀⟫ + ε * (re ⟪B' g, f₀⟫ + re ⟪A g, f₀⟫ + re ⟪B' f₀, g⟫ +
        re ⟪A f₀, g⟫) ≤ -(m / 2) * (X ^ 2 + Y ^ 2) := by
      have := mul_le_mul_of_nonneg_left hbr hε.le
      rw [hRsq] at harith
      linarith
    rw [← hnorm] at hstep
    have := mul_le_mul_of_nonneg_left hQx (by positivity : (0 : ℝ) ≤ 2 * m / 3)
    linarith
  -- conclusion
  have hly := S.re_inner_apply_le_of_lyapunov Q hL ht f
  have h1 := hQlo (S t f)
  have h2 := hQhi f
  have hexp := Real.exp_pos (-(2 * m / 3) * t)
  have hsq : ‖S t f‖ ^ 2 ≤ 3 * Real.exp (-(2 * m / 3) * t) * ‖f‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 hexp.le
    linarith
  have hexp2 : Real.exp (-(2 * m / 3) * t) = Real.exp (-(m / 3) * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp2] at hsq
  have hfin : ‖S t f‖ ^ 2 ≤ (2 * Real.exp (-(m / 3) * t) * ‖f‖) ^ 2 := by
    nlinarith [sq_nonneg (Real.exp (-(m / 3) * t) * ‖f‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hfin

end C0Semigroup
