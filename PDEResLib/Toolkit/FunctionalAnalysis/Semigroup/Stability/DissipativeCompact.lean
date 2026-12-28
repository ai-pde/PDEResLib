import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Stability.CompactPerturbation
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.LumerPhillips
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Dissipative modulo compact

Let `T` be a `C₀`-semigroup on a complex Hilbert space `H` whose generator `A` satisfies an energy
inequality with a compact lower-order term,

  `Re ⟪A x, x⟫ ≤ −λ ‖x‖² + ‖J x‖²`   on `D(A)`,   `J : H → Y` compact.

This is the form in which energy estimates for linearized operators (e.g. around self-similar
profiles) come: `J` is typically a localization followed by a Rellich embedding. Then:

* `isBound_of_re_inner_le`: a generator with `Re ⟪A x, x⟫ ≤ ω ‖x‖²` gives `‖T t‖ ≤ e^{ωt}`;
* `exists_dissipative_compact_split`: for every `ε > 0`, `A = (A − K) + K` with `K` compact and
  `A − K` generating a semigroup with `‖e^{t(A−K)}‖ ≤ e^{(−λ+ε)t}`;
* `exists_stable_splitting_of_dissipative`: hence finite-codimension stability for `T` at any rate
  `ω' > −λ` (`C0Semigroup.exists_stable_splitting`).

The compact `K` is `J* P J`, with `P` the orthogonal projection onto the span of a finite
`√ε`-net of `J (closed unit ball)`: then `‖J x‖² − Re ⟪K x, x⟫ = ‖(1 − P) J x‖² ≤ ε ‖x‖²`
(`exists_compact_energy_approx`).
-/

open Set

open scoped InnerProductSpace

noncomputable section

namespace C0Semigroup

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- A dissipativity bound on the generator gives the semigroup bound. -/
theorem isBound_of_re_inner_le (T : C0Semigroup ℂ H) {ω : ℝ}
    (h : ∀ x : T.generator.domain, RCLike.re ⟪T.generator x, (x : H)⟫_ℂ ≤ ω * ‖(x : H)‖ ^ 2) :
    T.IsBound 1 ω := by
  obtain ⟨M, ω₀, -, -, hT⟩ := T.exists_isBound
  have hlt : ω₀ < max ω ω₀ + 1 := by linarith [le_max_right ω ω₀]
  obtain ⟨T'', hgen, hb⟩ := C0Semigroup.exists_generator_eq_of_re_inner_le T.generator ω h
    (lam₀ := max ω ω₀ + 1) (by linarith [le_max_left ω ω₀]) fun y ↦
      ⟨⟨_, C0Semigroup.resolvent_mem_domain hT hlt y⟩,
        C0Semigroup.smul_sub_generator_resolvent hT hlt y⟩
  intro t ht
  rw [C0Semigroup.eq_of_generator_eq T T'' hgen.symm ht]
  exact hb t ht

/-- The energy `‖J x‖²` of a compact `J` is captured, up to `ε ‖x‖²`, by a compact operator on
`H`: `K = J* P J`, with `P` the orthogonal projection onto the span of a finite `√ε`-net of
`J (closed unit ball)`. -/
theorem exists_compact_energy_approx (J : H →L[ℂ] Y) (hJ : IsCompactOperator J) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
      ∀ x : H, ‖J x‖ ^ 2 ≤ RCLike.re ⟪K x, x⟫_ℂ + ε * ‖x‖ ^ 2 := by
  obtain ⟨S, hSfin, hS⟩ := Metric.totallyBounded_iff.1
    ((hJ.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure)
    (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  set F := Submodule.span ℂ S
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ hSfin
  set P := F.starProjection
  have hunit : ∀ u : H, ‖u‖ ≤ 1 → ‖J u - P (J u)‖ ≤ Real.sqrt ε := by
    intro u hu
    have hmem : J u ∈ J '' Metric.closedBall 0 1 := ⟨u, by simpa using hu, rfl⟩
    obtain ⟨s, hs, hus⟩ := Set.mem_iUnion₂.1 (hS hmem)
    rw [Submodule.starProjection_minimal]
    refine (ciInf_le ⟨0, ?_⟩ ⟨s, Submodule.subset_span hs⟩).trans (le_of_lt ?_)
    · rintro _ ⟨z, rfl⟩; exact norm_nonneg _
    · simpa [dist_eq_norm] using hus
  have hall : ∀ x : H, ‖J x - P (J x)‖ ≤ Real.sqrt ε * ‖x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := hunit (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne'])
    rw [map_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_real, norm_inv, norm_norm] at h1
    rwa [inv_mul_le_iff₀ hxpos, mul_comm] at h1
  refine ⟨(ContinuousLinearMap.adjoint J).comp (P.comp J),
    hJ.clm_comp ((ContinuousLinearMap.adjoint J).comp P), fun x ↦ ?_⟩
  have h0 : ⟪P (J x), J x - P (J x)⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm]
    exact Submodule.starProjection_inner_eq_zero _ _ (F.starProjection_apply_mem _)
  have hK : RCLike.re ⟪(ContinuousLinearMap.adjoint J).comp (P.comp J) x, x⟫_ℂ =
      ‖P (J x)‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← sub_eq_zero, ← map_sub, ← inner_sub_right, h0, _root_.map_zero]
  have hpy := norm_add_sq (𝕜 := ℂ) (P (J x)) (J x - P (J x))
  rw [add_sub_cancel, h0, _root_.map_zero, mul_zero, add_zero] at hpy
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hall x) 2
  rw [mul_pow, Real.sq_sqrt hε.le] at hsq
  rw [hK, hpy]
  linarith

/-- **Dissipative modulo compact.** -/
theorem exists_dissipative_compact_split (T : C0Semigroup ℂ H) (J : H →L[ℂ] Y)
    (hJ : IsCompactOperator J) {lam : ℝ}
    (hdiss : ∀ x : T.generator.domain,
      RCLike.re ⟪T.generator x, (x : H)⟫_ℂ ≤ -lam * ‖(x : H)‖ ^ 2 + ‖J x‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, IsCompactOperator K ∧ ∃ T' : C0Semigroup ℂ H,
      T'.generator = C0Semigroup.addBounded T.generator (-K) ∧ T'.IsBound 1 (-lam + ε) := by
  obtain ⟨K, hK, hJK⟩ := exists_compact_energy_approx J hJ hε
  obtain ⟨M, ω₀, -, -, hT⟩ := T.exists_isBound
  obtain ⟨T', hgen, -, -⟩ := T.exists_perturbation hT (-K)
  refine ⟨K, hK, T', hgen, isBound_of_re_inner_le T' fun x ↦ ?_⟩
  have hx : (x : H) ∈ T.generator.domain :=
    (SetLike.ext_iff.1 (LinearPMap.ext_iff.1 hgen).1 _).1 x.property
  have hval : T'.generator x = T.generator ⟨x, hx⟩ - K x := by
    rw [(LinearPMap.ext_iff.1 hgen).2 (hf := x.property) (hg := hx), C0Semigroup.addBounded_apply,
      neg_apply, ← sub_eq_add_neg]
    rfl
  rw [hval, inner_sub_left, map_sub]
  have h1 := hdiss ⟨x, hx⟩
  have h2 := hJK x
  simp only at h1
  linarith

/-- **Finite-codimension stability from an energy inequality.** -/
theorem exists_stable_splitting_of_dissipative (T : C0Semigroup ℂ H) (J : H →L[ℂ] Y)
    (hJ : IsCompactOperator J) {lam : ℝ}
    (hdiss : ∀ x : T.generator.domain,
      RCLike.re ⟪T.generator x, (x : H)⟫_ℂ ≤ -lam * ‖(x : H)‖ ^ 2 + ‖J x‖ ^ 2)
    {ω' : ℝ} (hω' : -lam < ω') :
    ∃ P : H →L[ℂ] H, P * P = P ∧
      FiniteDimensional ℂ (LinearMap.range (P : H →ₗ[ℂ] H)) ∧
      (∀ t : ℝ, 0 ≤ t → Commute (T t) P) ∧
      (∀ x : H, P x ∈ T.generator.domain) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : H, P x = 0 → ‖T t x‖ ≤ C * Real.exp (ω' * t) * ‖x‖) ∧
      (Spectral.spectrum T.generator ∩ {z : ℂ | ω' < z.re}).Finite ∧
      ∀ z ∈ Spectral.spectrum T.generator, ω' < z.re → Spectral.HasEigenvalue T.generator z := by
  obtain ⟨K, hK, T', hgen, hT'⟩ := exists_dissipative_compact_split T J hJ hdiss
    (ε := (ω' + lam) / 2) (by linarith)
  have hS : T.generator = C0Semigroup.addBounded T'.generator K := by
    have hdom : T'.generator.domain = T.generator.domain := by rw [hgen]; rfl
    refine LinearPMap.ext hdom.symm fun y hy hy' ↦ ?_
    change T.generator ⟨y, hy⟩ = T'.generator ⟨y, hy'⟩ + K y
    rw [(LinearPMap.ext_iff.1 hgen).2 (hf := hy') (hg := hy), C0Semigroup.addBounded_apply]
    simp
  exact C0Semigroup.exists_stable_splitting T' T hT' K hK hS (by linarith)

end C0Semigroup
