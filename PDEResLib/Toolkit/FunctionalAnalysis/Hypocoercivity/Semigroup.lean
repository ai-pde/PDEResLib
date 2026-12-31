import PDEResLib.Toolkit.FunctionalAnalysis.Hypocoercivity.OffDiagonal
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Approximation.TrotterKato
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hypocoercive decay of a `C₀`-semigroup

The Dolbeault–Mouhot–Schmeiser theorem ([DMS15] Theorem 2): if the generator of a `C₀`-semigroup
`S` on a Hilbert space is `L - T` on a core, with (H1)–(H4), then

  `‖S t f‖ ≤ C e^{-λ t} ‖f‖`,   `C = √((1 + ε)/(1 - ε))`,   `λ = κ/(1 + ε)`,

for `0 ≤ ε < 1`, `δ > 0` and `0 ≤ κ ≤ min (λm - ε (1 + C_M) (1 + 1/(2δ)))
(ε (λM/(1 + λM) - (1 + C_M) δ/2))`.

## Main results

* `C0Semigroup.re_inner_apply_le_of_lyapunov_of_hasCore`: a quadratic Lyapunov functional
  `re ⟪Q f, f⟫` whose dissipation inequality holds on a core of the generator decays along all
  trajectories;
* `C0Semigroup.norm_apply_le_of_hypocoercive_compensator`: parity-free hypocoercive decay for an
  abstract compensator;
* `C0Semigroup.norm_apply_le_of_hypocoercive_compensator_of_parity`: [DMS15] Theorem 2.

## Implementation notes

The scalar field is any `RCLike 𝕜` (real and complex Hilbert spaces). The generator is only
required to agree with `L - T` on a core `C` with `C ⊆ D(L) ∩ D(T)` and `P C ⊆ D(T)`: the
dissipation inequality is proved on `C` and extended to the generator domain by closedness of the
generator graph, which avoids identifying the full domain `D(L - T)`.

In the parity case the microscopic coefficient is `λm - ε (1 + C_M) (1 + 1/(2δ))`, as in the
argument of [DMS15, Theorem 2]; the general theorem gives the larger coefficient
`λm - ε (1 + C_M/(2δ))` (see `Hypocoercivity.Dissipation`).

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828, Theorem 2.
* [DMS09] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for kinetic equations with
  linear relaxation terms*, C. R. Math. Acad. Sci. Paris 347 (2009) 511–516.
* C. Villani, *Hypocoercivity*, Mem. Amer. Math. Soc. 202 (2009), no. 950.
-/

open Set Filter Topology
open scoped InnerProductSpace

namespace C0Semigroup

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

omit [InnerProductSpace 𝕜 H] in
/-- The domain of the generator is a core. -/
theorem generator_hasCore_domain [NormedSpace 𝕜 H] (S : C0Semigroup 𝕜 H) :
    S.generator.HasCore S.generator.domain := by
  have hc := S.isClosed_generator
  have h : S.generator.closure = S.generator := LinearPMap.eq_of_eq_graph (by
    rw [← hc.isClosable.graph_closure_eq_closure_graph]
    exact IsClosed.submodule_topologicalClosure_eq hc)
  have h' := LinearPMap.closureHasCore S.generator
  rwa [h] at h'

/-! ### Lyapunov functionals -/

/-- `d/dr re ⟪Q (S r x), S r x⟫` for `x` in the generator domain. -/
private theorem hasDerivAt_re_inner_apply (S : C0Semigroup 𝕜 H) (Q : H →L[𝕜] H)
    (x : S.generator.domain) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ RCLike.re ⟪Q (S r x), S r x⟫_𝕜)
      (RCLike.re ⟪Q (S s x), S s (S.generator x)⟫_𝕜 +
        RCLike.re ⟪Q (S s (S.generator x)), S s x⟫_𝕜) s := by
  have hy := S.hasDerivAt_apply x hs
  have hQ : HasDerivAt (fun r ↦ Q (S r x)) (Q (S s (S.generator x))) s :=
    (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hy
  have hi := hQ.inner 𝕜 hy
  have hre := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt s hi
  exact hre.congr_deriv (by rw [RCLike.reCLM_apply]; exact AddMonoidHom.map_add _ _ _)

/-- The dissipation inequality on a core extends to the generator domain. -/
private theorem lyapunov_of_hasCore (S : C0Semigroup 𝕜 H) (Q : H →L[𝕜] H) {c : ℝ}
    {C : Submodule 𝕜 H} (hC : S.generator.HasCore C)
    (h : ∀ x : S.generator.domain, (x : H) ∈ C →
      RCLike.re ⟪Q (S.generator x), (x : H)⟫_𝕜 + RCLike.re ⟪Q x, S.generator x⟫_𝕜 ≤
        -c * RCLike.re ⟪Q x, (x : H)⟫_𝕜)
    (x : S.generator.domain) :
    RCLike.re ⟪Q (S.generator x), (x : H)⟫_𝕜 + RCLike.re ⟪Q x, S.generator x⟫_𝕜 ≤
      -c * RCLike.re ⟪Q x, (x : H)⟫_𝕜 := by
  set K : Set (H × H) := {p | RCLike.re ⟪Q p.2, p.1⟫_𝕜 + RCLike.re ⟪Q p.1, p.2⟫_𝕜 ≤
    -c * RCLike.re ⟪Q p.1, p.1⟫_𝕜}
  have hK : IsClosed K := by
    refine isClosed_le ?_ ?_
    · exact (RCLike.continuous_re.comp
        ((Q.continuous.comp continuous_snd).inner continuous_fst)).add
          (RCLike.continuous_re.comp ((Q.continuous.comp continuous_fst).inner continuous_snd))
    · exact continuous_const.mul
        (RCLike.continuous_re.comp ((Q.continuous.comp continuous_fst).inner continuous_fst))
  have hsub : ((S.generator.domRestrict C).graph : Set (H × H)) ⊆ K := by
    rintro p hp
    obtain ⟨y, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 hp
    have hy : (y : H) ∈ S.generator.domain := y.property.2
    have hval : S.generator.domRestrict C y = S.generator ⟨y, hy⟩ :=
      LinearPMap.domRestrict_apply rfl
    have := h ⟨y, hy⟩ y.property.1
    simp only [K, mem_ofPred_eq, ← h1, ← h2, hval]
    exact this
  exact closure_minimal hsub hK (mem_closure_graph_domRestrict_of_hasCore hC x)

/-- **Lyapunov lemma.** If the quadratic form `q f = re ⟪Q f, f⟫` satisfies
`re ⟪Q (G f), f⟫ + re ⟪Q f, G f⟫ ≤ -c q f` for `f` in a core of the generator `G`, then
`q (S t f) ≤ e^{-c t} q f` for all `f` and `t ≥ 0`. -/
theorem re_inner_apply_le_of_lyapunov_of_hasCore (S : C0Semigroup 𝕜 H) (Q : H →L[𝕜] H) {c : ℝ}
    {C : Submodule 𝕜 H} (hC : S.generator.HasCore C)
    (h : ∀ x : S.generator.domain, (x : H) ∈ C →
      RCLike.re ⟪Q (S.generator x), (x : H)⟫_𝕜 + RCLike.re ⟪Q x, S.generator x⟫_𝕜 ≤
        -c * RCLike.re ⟪Q x, (x : H)⟫_𝕜)
    {t : ℝ} (ht : 0 ≤ t) (f : H) :
    RCLike.re ⟪Q (S t f), S t f⟫_𝕜 ≤ Real.exp (-c * t) * RCLike.re ⟪Q f, f⟫_𝕜 := by
  have h' := lyapunov_of_hasCore S Q hC h
  have hdom : ∀ x : S.generator.domain,
      RCLike.re ⟪Q (S t x), S t x⟫_𝕜 ≤ Real.exp (-c * t) * RCLike.re ⟪Q x, (x : H)⟫_𝕜 := by
    intro x
    set q : ℝ → ℝ := fun r ↦ RCLike.re ⟪Q (S r x), S r x⟫_𝕜
    set F : ℝ → ℝ := fun r ↦ Real.exp (c * r) * q r
    have hqc : ContinuousOn q (Ici 0) := by
      have hc := S.continuousOn_apply x
      exact RCLike.continuous_re.comp_continuousOn
        ((Q.continuous.comp_continuousOn hc).inner hc)
    have hFc : ContinuousOn F (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hqc
    have hFd : ∀ r ∈ interior (Ici (0 : ℝ)), HasDerivAt F
        (Real.exp (c * r) * (c * q r) + Real.exp (c * r) *
          (RCLike.re ⟪Q (S r x), S r (S.generator x)⟫_𝕜 +
            RCLike.re ⟪Q (S r (S.generator x)), S r x⟫_𝕜)) r := by
      intro r hr
      rw [interior_Ici] at hr
      have he : HasDerivAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * r) * c) r := by
        simpa using HasDerivAt.exp ((hasDerivAt_id r).const_mul c)
      exact (he.mul (hasDerivAt_re_inner_apply S Q x hr)).congr_deriv (by ring)
    have hanti : AntitoneOn F (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hFc
        (fun r hr ↦ (hFd r hr).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
      rw [(hFd r hr).deriv]
      have hr' : 0 ≤ r := (interior_subset hr : r ∈ Ici (0 : ℝ))
      have hmem := S.apply_mem_domain x.property hr'
      have hgen := S.generator_apply_apply x hr'
      have hx := h' ⟨S r x, hmem⟩
      simp only [hgen] at hx
      have hpos := Real.exp_pos (c * r)
      have : c * q r + (RCLike.re ⟪Q (S r x), S r (S.generator x)⟫_𝕜 +
          RCLike.re ⟪Q (S r (S.generator x)), S r x⟫_𝕜) ≤ 0 := by
        simp only [q]; linarith
      nlinarith
    have hle := hanti self_mem_Ici ht ht
    simp only [F, q, mul_zero, Real.exp_zero, one_mul, S.map_zero_apply] at hle
    have hpos := Real.exp_pos (c * t)
    rw [show -c * t = -(c * t) by ring, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hpos]
    linarith
  have hcl : IsClosed {f : H | RCLike.re ⟪Q (S t f), S t f⟫_𝕜 ≤
      Real.exp (-c * t) * RCLike.re ⟪Q f, f⟫_𝕜} := by
    refine isClosed_le ?_ ?_
    · exact RCLike.continuous_re.comp (((Q.comp (S t)).continuous).inner (S t).continuous)
    · exact continuous_const.mul (RCLike.continuous_re.comp (Q.continuous.inner continuous_id))
  have hsub : (S.generator.domain : Set H) ⊆ {f : H | RCLike.re ⟪Q (S t f), S t f⟫_𝕜 ≤
      Real.exp (-c * t) * RCLike.re ⟪Q f, f⟫_𝕜} :=
    fun x hx ↦ hdom ⟨x, hx⟩
  have := closure_minimal hsub hcl
  rw [S.dense_domain.closure_eq] at this
  exact this (mem_univ f)

/-- **Decay from a coercive quadratic Lyapunov functional.** If
`m ‖f‖² ≤ re ⟪Q f, f⟫ ≤ M ‖f‖²` with `0 < m ≤ M`, and
`re ⟪Q (G x), x⟫ + re ⟪Q x, G x⟫ ≤ -κ ‖x‖²` (`κ ≥ 0`) for `x` in a core of the generator `G`,
then `‖S t f‖ ≤ √(M/m) e^{-κ t/(2M)} ‖f‖`. -/
theorem norm_apply_le_of_lyapunov_of_hasCore (S : C0Semigroup 𝕜 H) (Q : H →L[𝕜] H)
    {C : Submodule 𝕜 H} (hC : S.generator.HasCore C) {m M κ : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hκ : 0 ≤ κ) (hlo : ∀ f, m * ‖f‖ ^ 2 ≤ RCLike.re ⟪Q f, f⟫_𝕜)
    (hhi : ∀ f, RCLike.re ⟪Q f, f⟫_𝕜 ≤ M * ‖f‖ ^ 2)
    (h : ∀ x : S.generator.domain, (x : H) ∈ C →
      RCLike.re ⟪Q (S.generator x), (x : H)⟫_𝕜 + RCLike.re ⟪Q x, S.generator x⟫_𝕜 ≤
        -κ * ‖(x : H)‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ‖S t f‖ ≤ √(M / m) * Real.exp (-(κ / (2 * M)) * t) * ‖f‖ := by
  have hM : 0 < M := hm.trans_le hmM
  set c := κ / M
  have hc : 0 ≤ c := div_nonneg hκ hM.le
  have hcore : ∀ x : S.generator.domain, (x : H) ∈ C →
      RCLike.re ⟪Q (S.generator x), (x : H)⟫_𝕜 + RCLike.re ⟪Q x, S.generator x⟫_𝕜 ≤
        -c * RCLike.re ⟪Q x, (x : H)⟫_𝕜 := by
    intro x hx
    have h1 : c * RCLike.re ⟪Q x, (x : H)⟫_𝕜 ≤ c * (M * ‖(x : H)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hhi x) hc
    have h2 : c * (M * ‖(x : H)‖ ^ 2) = κ * ‖(x : H)‖ ^ 2 := by
      simp only [c]; field_simp
    linarith [h x hx]
  have hly := S.re_inner_apply_le_of_lyapunov_of_hasCore Q hC hcore ht f
  have he := Real.exp_pos (-c * t)
  have hsq : ‖S t f‖ ^ 2 ≤ M / m * Real.exp (-c * t) * ‖f‖ ^ 2 := by
    have h2 : m * ‖S t f‖ ^ 2 ≤ Real.exp (-c * t) * (M * ‖f‖ ^ 2) :=
      (hlo _).trans (hly.trans (mul_le_mul_of_nonneg_left (hhi f) he.le))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have hR : 0 ≤ √(M / m) * Real.exp (-(κ / (2 * M)) * t) * ‖f‖ := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 (hsq.trans_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hM.le hm.le), ← Real.exp_natCast_mul]
  congr 3
  simp only [c]
  push_cast
  field_simp

/-- **Hypocoercive decay** (parity-free [DMS15] Theorem 2 for an abstract compensator). Let the
generator of `S` agree with `L - T` on a core `C ⊆ D(L) ∩ D(T)` with `P C ⊆ D(T)`, where `T` is
skew, `P` is the orthogonal projection onto `U` and `P L = 0`. Let `(A, K)` be a hypocoercive
compensator (`LinearPMap.IsHypocoerciveCompensator`) with the microscopic seminorm
`m f = ‖f - P f‖` and constants `k ≥ 0`, `β`, `γ ≥ 0`, `λM` — e.g. the [DMS15] compensator of
`(1 - P) T P` with a Kawashima-type `K`
(`LinearPMap.isHypocoerciveCompensator_macroscopicCompensator`). Assume, for a dissipation
functional `D`,

* (H1) `λm ‖(1 - P) f‖² ≤ D(f) ≤ -re ⟪L f, f⟫`;
* (H4) `‖A (L f - T (1 - P) f)‖ + ‖(K + K†) T (1 - P) f‖ ≤ C₁ √D(f) + C_M ‖(1 - P) f‖`.

Then for `ε ≥ 0` with `2 ε k < 1`, `δ, δ₁ > 0` with `ε C₁ ≤ 2 δ₁`, and
`0 ≤ κ ≤ min (λm (1 - ε C₁/(2δ₁)) - ε (β + C/(2δ))) (ε (λM - C δ/2 - C₁ δ₁/2))`,
`C = C_M + γ`,

  `‖S t f‖ ≤ √((1 + 2εk)/(1 - 2εk)) e^{-κ t/(1 + 2εk)} ‖f‖`. -/
theorem norm_apply_le_of_hypocoercive_compensator (S : C0Semigroup 𝕜 H) {C : Submodule 𝕜 H}
    (hC : S.generator.HasCore C) {L T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H}
    [U.HasOrthogonalProjection] {A K : H →L[𝕜] H} {k β γ lM : ℝ}
    (hA : T.IsHypocoerciveCompensator U U.orthogonalSeminorm A K k β γ lM)
    (hskew : ∀ u v : T.domain, ⟪T u, (v : H)⟫_𝕜 = -⟪(u : H), T v⟫_𝕜)
    (hCL : C ≤ L.domain) (hCT : C ≤ T.domain) (hCP : ∀ x ∈ C, U.starProjection x ∈ T.domain)
    (hgen : ∀ (x : S.generator.domain) (hL : (x : H) ∈ L.domain) (hT : (x : H) ∈ T.domain),
      (x : H) ∈ C → S.generator x = L ⟨x, hL⟩ - T ⟨x, hT⟩)
    (hPL : ∀ x : L.domain, U.starProjection (L x) = 0) (D : H → ℝ)
    {lm C₁ CM ε δ δ₁ κ : ℝ}
    (hdiss : ∀ x : L.domain, D x ≤ -RCLike.re ⟪L x, (x : H)⟫_𝕜)
    (hmicro : ∀ x : L.domain, lm * ‖(x : H) - U.starProjection x‖ ^ 2 ≤ D x)
    (hγ : 0 ≤ γ) (hC₁ : 0 ≤ C₁) (hCM : 0 ≤ CM) (haux : ∀ (x : L.domain) (hT : (x : H) ∈ T.domain)
      (hP : U.starProjection x ∈ T.domain),
      ‖A (L x - (T ⟨x, hT⟩ - T ⟨U.starProjection x, hP⟩))‖ +
        ‖(K + ContinuousLinearMap.adjoint K) (T ⟨x, hT⟩ - T ⟨U.starProjection x, hP⟩)‖ ≤
          C₁ * √(D x) + CM * ‖(x : H) - U.starProjection x‖)
    (hk : 0 ≤ k) (hlm : 0 ≤ lm) (hε : 0 ≤ ε) (hεk : 2 * ε * k < 1)
    (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hεC₁ : ε * C₁ ≤ 2 * δ₁) (hκ : 0 ≤ κ)
    (hκ₁ : κ ≤ lm * (1 - ε * C₁ / (2 * δ₁)) - ε * (β + (CM + γ) / (2 * δ)))
    (hκ₂ : κ ≤ ε * (lM - (CM + γ) * δ / 2 - C₁ * δ₁ / 2)) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ‖S t f‖ ≤ √((1 + 2 * ε * k) / (1 - 2 * ε * k)) * Real.exp (-(κ / (1 + 2 * ε * k)) * t) *
      ‖f‖ := by
  set Q := A.modifiedEntropyOperator K ε
  have hlo : ∀ f, (1 - 2 * ε * k) / 2 * ‖f‖ ^ 2 ≤ RCLike.re ⟪Q f, f⟫_𝕜 := fun f ↦ by
    have h := hA.le_re_inner_modifiedEntropyOperator hε f
    linarith
  have hhi : ∀ f, RCLike.re ⟪Q f, f⟫_𝕜 ≤ (1 + 2 * ε * k) / 2 * ‖f‖ ^ 2 := fun f ↦ by
    have h := hA.re_inner_modifiedEntropyOperator_le hε f
    linarith
  -- the dissipation inequality on the core
  have hcore : ∀ x : S.generator.domain, (x : H) ∈ C →
      RCLike.re ⟪Q (S.generator x), (x : H)⟫_𝕜 + RCLike.re ⟪Q x, S.generator x⟫_𝕜 ≤
        -κ * ‖(x : H)‖ ^ 2 := by
    intro x hx
    have hxL := hCL hx
    have hxT := hCT hx
    have hxP := hCP x hx
    rw [hgen x hxL hxT hx]
    have hD := hA.re_inner_modifiedEntropyOperator_add_le hskew hlm hγ hC₁ hCM hε hδ hδ₁ hεC₁
      ⟨x, hxT⟩ hxP (hPL ⟨x, hxL⟩) (hdiss ⟨x, hxL⟩)
      (by rw [Submodule.orthogonalSeminorm_apply]; exact hmicro ⟨x, hxL⟩)
      (by rw [Submodule.orthogonalSeminorm_apply]; exact haux ⟨x, hxL⟩ hxT hxP)
    rw [Submodule.orthogonalSeminorm_apply] at hD
    have hpy : ‖(x : H)‖ ^ 2 = ‖U.starProjection (x : H)‖ ^ 2 +
        ‖(x : H) - U.starProjection x‖ ^ 2 := by
      have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (x : H) U
      rwa [Submodule.starProjection_orthogonal_val] at h
    rw [hpy]
    nlinarith [mul_le_mul_of_nonneg_right hκ₁ (sq_nonneg ‖(x : H) - U.starProjection x‖),
      mul_le_mul_of_nonneg_right hκ₂ (sq_nonneg ‖U.starProjection (x : H)‖)]
  have h1 : 0 < (1 - 2 * ε * k) / 2 := by linarith
  have h2 : (1 - 2 * ε * k) / 2 ≤ (1 + 2 * ε * k) / 2 := by nlinarith [mul_nonneg hε hk]
  have h := S.norm_apply_le_of_lyapunov_of_hasCore Q hC h1 h2 hκ hlo hhi hcore ht f
  have e1 : (1 + 2 * ε * k) / 2 / ((1 - 2 * ε * k) / 2) = (1 + 2 * ε * k) / (1 - 2 * ε * k) := by
    field_simp
  have e2 : κ / (2 * ((1 + 2 * ε * k) / 2)) = κ / (1 + 2 * ε * k) := by ring
  rwa [e1, e2] at h

/-- **Hypocoercive decay under parity** ([DMS15] Theorem 2): the parity instance
`LinearPMap.isHypocoerciveCompensator_of_parity` (`K = 0`, `γ = 0`, `C₁ = 0`,
`D(f) = λm ‖(1 - P) f‖²`) of `norm_apply_le_of_hypocoercive_compensator`. Let the generator of
`S` agree with `L - T` on a core `C ⊆ D(L) ∩ D(T)` with `P C ⊆ D(T)`, where `T` is closed and
skew, `P` is the orthogonal projection onto `U`, `P L = 0`, and

* (H1) `λm ‖(1 - P) f‖² ≤ -re ⟪L f, f⟫`;
* (H2) `λM ‖u‖² ≤ ‖T u‖²` for `u ∈ U ∩ D(T)`;
* (H3) `P T P = 0`;
* (H4) `‖A T (1 - P) f‖ + ‖A L f‖ ≤ C_M ‖(1 - P) f‖`, `A` the compensator of `T P`.

Then for `0 ≤ ε < 1`, `δ > 0` and `0 ≤ κ ≤ min (λm - ε (1 + C_M) (1 + 1/(2δ)))
(ε (λM/(1 + λM) - (1 + C_M) δ/2))`, `‖S t f‖ ≤ √((1 + ε)/(1 - ε)) e^{-κ t/(1 + ε)} ‖f‖`. The
conditions on `κ` are those of the argument of [DMS15]; the general theorem gives the
same conclusion under the weaker conditions `κ ≤ λm - ε (1 + C_M/(2δ))` and
`κ ≤ ε (λM/(1 + λM) - C_M δ/2)`. -/
theorem norm_apply_le_of_hypocoercive_compensator_of_parity (S : C0Semigroup 𝕜 H)
    {C : Submodule 𝕜 H} (hC : S.generator.HasCore C) {L T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H}
    [U.HasOrthogonalProjection] (hT : T.IsClosed)
    (hskew : ∀ u v : T.domain, ⟪T u, (v : H)⟫_𝕜 = -⟪(u : H), T v⟫_𝕜)
    (hCL : C ≤ L.domain) (hCT : C ≤ T.domain) (hCP : ∀ x ∈ C, U.starProjection x ∈ T.domain)
    (hgen : ∀ (x : S.generator.domain) (hL : (x : H) ∈ L.domain) (hT : (x : H) ∈ T.domain),
      (x : H) ∈ C → S.generator x = L ⟨x, hL⟩ - T ⟨x, hT⟩)
    (hPL : ∀ x : L.domain, U.starProjection (L x) = 0)
    {lm lM CM ε δ κ : ℝ}
    (hmicro : ∀ x : L.domain, lm * ‖(x : H) - U.starProjection x‖ ^ 2 ≤ -RCLike.re ⟪L x, (x : H)⟫_𝕜)
    (hlM : 0 ≤ lM) (hmacro : ∀ u : T.domain, (u : H) ∈ U → lM * ‖(u : H)‖ ^ 2 ≤ ‖T u‖ ^ 2)
    (hpar : ∀ u : T.domain, (u : H) ∈ U → U.starProjection (T u) = 0)
    (hCM : 0 ≤ CM) (haux : ∀ (x : L.domain) (hT : (x : H) ∈ T.domain)
      (hP : U.starProjection x ∈ T.domain),
      ‖(T.compStarProjection U).compensator (T ⟨x, hT⟩ - T ⟨U.starProjection x, hP⟩)‖ +
        ‖(T.compStarProjection U).compensator (L x)‖ ≤ CM * ‖(x : H) - U.starProjection x‖)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hκ₁ : κ ≤ lm - ε * (1 + CM) * (1 + 1 / (2 * δ)))
    (hκ₂ : κ ≤ ε * (lM / (1 + lM) - (1 + CM) * δ / 2)) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ‖S t f‖ ≤ √((1 + ε) / (1 - ε)) * Real.exp (-(κ / (1 + ε)) * t) * ‖f‖ := by
  have hA := (LinearPMap.isHypocoerciveCompensator_of_parity hT hpar hlM hmacro).mono
    (k' := 1 / 2) (by norm_num) le_rfl le_rfl le_rfl
  have hδ' : 0 < 2 * δ := by positivity
  have hlm : 0 ≤ lm := by
    have : 0 ≤ ε * (1 + CM) * (1 + 1 / (2 * δ)) := by positivity
    linarith
  have hκ₁' : κ ≤ lm * (1 - ε * 0 / (2 * 1)) - ε * (1 + (CM + 0) / (2 * δ)) := by
    have : ε * (1 + CM / (2 * δ)) ≤ ε * (1 + CM) * (1 + 1 / (2 * δ)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hε
      rw [div_eq_mul_one_div CM]
      nlinarith [one_div_pos.2 hδ']
    simp only [mul_zero, zero_div, sub_zero, mul_one, add_zero]
    linarith
  have hκ₂' : κ ≤ ε * (lM / (1 + lM) - (CM + 0) * δ / 2 - 0 * 1 / 2) := by
    have : ε * (lM / (1 + lM) - (1 + CM) * δ / 2) ≤ ε * (lM / (1 + lM) - CM * δ / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hε
    simp only [add_zero, zero_mul, zero_div, sub_zero]
    linarith
  have h := S.norm_apply_le_of_hypocoercive_compensator hC hA hskew hCL hCT hCP hgen hPL
    (fun x ↦ lm * ‖x - U.starProjection x‖ ^ 2) (C₁ := 0) (δ₁ := 1) hmicro (fun _ ↦ le_rfl)
    le_rfl le_rfl hCM (fun x hT hP ↦ by
      simp only [_root_.map_zero, add_zero, _root_.zero_apply, norm_zero, zero_mul, zero_add]
      rw [_root_.map_sub]
      linarith [haux x hT hP, norm_sub_le ((T.compStarProjection U).compensator (L x))
        ((T.compStarProjection U).compensator (T ⟨x, hT⟩ - T ⟨U.starProjection x, hP⟩))])
    (by norm_num) hlm hε (by linarith) hδ one_pos (by simp) hκ hκ₁' hκ₂' ht f
  rwa [show 2 * ε * (1 / 2 : ℝ) = ε by ring] at h

end C0Semigroup
