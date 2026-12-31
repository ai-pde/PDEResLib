import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.MaximumPrinciple
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.HolderTwoBound
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.DifferenceQuotients

/-!
# The maximum principle for parabolic equations in bounded domains

Let `Ω` be a bounded open set, let `A ≥ lam`, `|b| ≤ M` and `c ≤ 0`, and let `J` be an open set of
times which contains with `t` all earlier times. Functions of class `C^{2,1}` in `J × Ω` which are
nonpositive up to the time `t₀` and at the lateral boundary, and which satisfy
`∂ₜu ≤ tr(A D²u) + b·∇u + c u + N`, are bounded from above by `C N`. The constant `C` is the
constant of the elliptic maximum principle and does not depend on the length of the time interval.

## Main results

* `exists_le_of_timeDeriv_le_operator_Ioo`, `exists_le_of_timeDeriv_le_operator`: the one-sided
  bound.
* `exists_abs_le_of_isClassicalSolution`: the bound of solutions, uniform in time.
* `IsClassicalSolution.eqOn`: uniqueness for the Cauchy–Dirichlet problem.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter I.
-/

open Set Filter Bornology
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The bound from above** for parabolic operators with `c ≤ 0` on a time interval `(t₀, T)`. The
function is nonpositive at the initial time and at the lateral boundary in the sense of limits. -/
theorem exists_le_of_timeDeriv_le_operator_Ioo [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) {lam : ℝ} (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (t₀ T : ℝ) (A : ℝ × E → E →L[ℝ] E) (b : ℝ × E → E) (c u : ℝ × E → ℝ) (N : ℝ),
      0 ≤ N → (∀ z ∈ Ioo t₀ T ×ˢ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) →
      (∀ z ∈ Ioo t₀ T ×ˢ Ω, ‖b z‖ ≤ M) → (∀ z ∈ Ioo t₀ T ×ˢ Ω, c z ≤ 0) →
      IsC21On u (Ioo t₀ T ×ˢ Ω) →
      (∀ z ∈ Ioo t₀ T ×ˢ Ω, timeDeriv u z ≤ hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z) +
        spaceFDeriv u z (b z) + c z * u z + N) →
      (∀ z ∈ Ico t₀ T ×ˢ closure Ω, z ∉ Ioo t₀ T ×ˢ Ω →
        ∀ ε > 0, ∀ᶠ y in 𝓝[Ioo t₀ T ×ˢ Ω] z, u y < ε) → ∀ z ∈ Ioo t₀ T ×ˢ Ω, u z ≤ C * N := by
  obtain ⟨C, e, hC, he, hbar⟩ := exists_exp_barrier hb hlam M
  refine ⟨C, hC, fun t₀ T A b c u N hN hlow hbM hc hu hle hbd z₁ hz₁ ↦ ?_⟩
  have ht := hz₁.1.1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨k, hk0, hk⟩ := hbar N ε hN hε
  set B : E → ℝ := fun x ↦ k * Real.exp ((|M| + 1) / lam * innerSL ℝ e x) with hB
  have hBc : Continuous fun z : ℝ × E ↦ B z.2 := by fun_prop
  have hopen : IsOpen (Ioo t₀ T ×ˢ Ω) := isOpen_Ioo.prod hΩ
  -- the maximum
  set p : ℝ × E → ℝ := (Ioo t₀ T ×ˢ Ω).indicator fun x ↦ max (u x) 0 with hp
  have hpc : ContinuousOn p (Icc t₀ z₁.1 ×ˢ closure Ω) := fun z hz ↦
    (continuousAt_indicator_max hopen (fun h ↦ hu.continuousOn.continuousAt (hopen.mem_nhds h))
      (hbd z ⟨⟨hz.1.1, hz.1.2.trans_lt hz₁.1.2⟩, hz.2⟩)).continuousWithinAt
  have hz₁' : z₁ ∈ Icc t₀ z₁.1 ×ˢ closure Ω := ⟨⟨ht.le, le_rfl⟩, subset_closure hz₁.2⟩
  obtain ⟨q, hq, hmax⟩ := (isCompact_Icc.prod hb.isCompact_closure).exists_isMaxOn ⟨z₁, hz₁'⟩
    (hpc.add hBc.continuousOn)
  have hmax' : ∀ y ∈ Icc t₀ z₁.1 ×ˢ closure Ω, p y + B y.2 ≤ p q + B q.2 := fun y hy ↦ hmax hy
  have hpos : 0 < p q := by
    have h1 := hmax' z₁ hz₁'
    have h2 : u z₁ ≤ p z₁ := by rw [hp, indicator_of_mem hz₁]; exact le_max_left _ _
    have h3 : B q.2 ≤ C * N + ε := (hk q.2 hq.2).2
    have h4 : 0 ≤ B z₁.2 := by positivity
    linarith
  have hqU : q ∈ Ioo t₀ T ×ˢ Ω := by
    by_contra h
    rw [hp, indicator_of_notMem h] at hpos
    exact lt_irrefl _ hpos
  have hpu : p q = u q := by
    rw [hp, indicator_of_mem hqU] at hpos ⊢
    exact max_eq_left_iff.2 (le_of_not_ge fun h ↦ by rw [max_eq_right h] at hpos; exact hpos.false)
  have hq0 : t₀ < q.1 := hqU.1.1
  have hle' : ∀ y ∈ Ioo t₀ T ×ˢ Ω, t₀ ≤ y.1 → y.1 ≤ z₁.1 → u y + B y.2 ≤ u q + B q.2 := by
    intro y hy h1 h2
    have h3 := hmax' y ⟨⟨h1, h2⟩, subset_closure hy.2⟩
    have h4 : u y ≤ p y := by rw [hp, indicator_of_mem hy]; exact le_max_left _ _
    rw [hpu] at h3
    linarith
  -- the derivatives at the maximum
  have h1 : 0 ≤ timeDeriv u q := timeDeriv_nonneg_of_le hq0 (hu.differentiableAt_time q hqU)
    fun s hs ↦ by
      have := hle' (s, q.2) ⟨⟨hs.1, hs.2.trans hqU.1.2⟩, hqU.2⟩ hs.1.le (hs.2.le.trans hq.1.2)
      exact le_of_add_le_add_right this
  have hloc : IsLocalMax (fun x ↦ u (q.1, x) + B x) q.2 := by
    filter_upwards [hΩ.mem_nhds hqU.2] with y hy
    exact hle' (q.1, y) ⟨hqU.1, hy⟩ hq0.le hq.1.2
  have h2 := operator_le_of_isLocalMax_add_exp (u := fun x ↦ u (q.1, x)) hlam hk0.le he
    (hlow q hqU) (hbM q hqU) (hc q hqU) (hpu ▸ hpos.le)
    (hu.contDiffAt_slice hopen hqU) hloc
  have h3 : timeDeriv u q ≤ hessianTrace (A q) (fderiv ℝ (fderiv ℝ fun x ↦ u (q.1, x)) q.2) +
      fderiv ℝ (fun x ↦ u (q.1, x)) q.2 (b q) + c q * u (q.1, q.2) + N := hle q hqU
  linarith [(hk q.2 hq.2).1]

/-- **The bound from above** for parabolic operators with `c ≤ 0`, uniform in time. -/
theorem exists_le_of_timeDeriv_le_operator [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) {lam : ℝ} (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (J : Set ℝ) (A : ℝ × E → E →L[ℝ] E) (b : ℝ × E → E) (c u : ℝ × E → ℝ) (N t₀ : ℝ),
      IsOpen J → IsLowerSet J → 0 ≤ N →
      (∀ z ∈ J ×ˢ Ω, t₀ < z.1 → ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) →
      (∀ z ∈ J ×ˢ Ω, t₀ < z.1 → ‖b z‖ ≤ M) → (∀ z ∈ J ×ˢ Ω, t₀ < z.1 → c z ≤ 0) →
      IsC21On u (J ×ˢ Ω) →
      (∀ z ∈ J ×ˢ Ω, t₀ < z.1 → timeDeriv u z ≤ hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z) +
        spaceFDeriv u z (b z) + c z * u z + N) →
      (∀ t ∈ J, t₀ ≤ t → ∀ x ∈ frontier Ω, ∀ ε > 0, ∀ᶠ y in 𝓝[J ×ˢ Ω] (t, x), u y < ε) →
      (∀ z ∈ J ×ˢ Ω, z.1 ≤ t₀ → u z ≤ 0) → ∀ z ∈ J ×ˢ Ω, u z ≤ C * N := by
  obtain ⟨C, hC, h⟩ := exists_le_of_timeDeriv_le_operator_Ioo hΩ hb hlam M
  refine ⟨C, hC, fun J A b c u N t₀ hJ hJl hN hlow hbM hc hu hle hbd h0 z₁ hz₁ ↦ ?_⟩
  rcases le_or_gt z₁.1 t₀ with ht | ht
  · exact (h0 z₁ hz₁ ht).trans (by positivity)
  -- a slightly larger time interval
  obtain ⟨T, hT, hTJ⟩ : ∃ T, z₁.1 < T ∧ T ∈ J :=
    ((eventually_mem_nhdsWithin (s := Ioi z₁.1)).and
      (mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds hz₁.1))).exists
  have hsub : Ioo t₀ T ×ˢ Ω ⊆ J ×ˢ Ω := prod_mono (fun t h ↦ hJl h.2.le hTJ) Subset.rfl
  refine h t₀ T A b c u N hN (fun z hz ↦ hlow z (hsub hz) hz.1.1)
    (fun z hz ↦ hbM z (hsub hz) hz.1.1) (fun z hz ↦ hc z (hsub hz) hz.1.1) (hu.mono hsub)
    (fun z hz ↦ hle z (hsub hz) hz.1.1) (fun z hz hzU ε hε ↦ ?_) z₁ ⟨⟨ht, hT⟩, hz₁.2⟩
  have hzJ : z.1 ∈ J := hJl hz.1.2.le hTJ
  by_cases hzΩ : z.2 ∈ Ω
  · have hz0 : z.1 ≤ t₀ := not_lt.1 fun h ↦ hzU ⟨⟨h, hz.1.2⟩, hzΩ⟩
    have h1 : ContinuousAt u z :=
      hu.continuousOn.continuousAt ((hJ.prod hΩ).mem_nhds ⟨hzJ, hzΩ⟩)
    exact (h1.eventually_lt_const ((h0 z ⟨hzJ, hzΩ⟩ hz0).trans_lt hε)).filter_mono
      nhdsWithin_le_nhds
  · refine (hbd z.1 hzJ hz.1.1 z.2 ?_ ε hε).filter_mono (nhdsWithin_mono _ hsub)
    rw [hΩ.frontier_eq]
    exact ⟨hz.2, hzΩ⟩

end General

open PDEResLib

variable {d : ℕ+} {α lam M : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Linear combinations of classical solutions. -/
theorem IsClassicalSolution.add_smul {U : Set (ℝ × 𝔼 d)} (hU : IsOpen U)
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c f g u v : ℝ × (𝔼 d) → ℝ}
    (hu : IsClassicalSolution U A b c f u) (hv : IsClassicalSolution U A b c g v) (k : ℝ) :
    IsClassicalSolution U A b c (fun z ↦ f z + k • g z) fun z ↦ u z + k • v z := by
  obtain ⟨h0, h1, h2, h3⟩ := hu.isC21On.add_smul hU hv.isC21On k
  refine ⟨h0, fun z hz ↦ ?_⟩
  rw [h1 hz, h2 hz, h3 hz]
  beta_reduce
  rw [hu.equation z hz, hv.equation z hz, hessianTrace_add, hessianTrace_smul, add_apply,
    smul_apply]
  simp only [smul_eq_mul]
  ring

/-- **The bound of solutions** of the Cauchy–Dirichlet problem with zero boundary values and
`c ≤ 0`, uniform in time. The solution vanishes up to the time `t₀`. -/
theorem exists_abs_le_of_isClassicalSolution {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (J : Set ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d)
      (c f u : ℝ × (𝔼 d) → ℝ) (N t₀ : ℝ), IsOpen J → IsLowerSet J → 0 ≤ N →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) → (∀ z ∈ J ×ˢ Ω, ‖b z‖ ≤ M) →
      (∀ z ∈ J ×ˢ Ω, c z ≤ 0) → IsClassicalSolution (J ×ˢ Ω) A b c f u →
      (∀ z ∈ J ×ˢ Ω, |f z| ≤ N) →
      (∀ t ∈ J, ∀ x ∈ frontier Ω, Tendsto u (𝓝[J ×ˢ Ω] (t, x)) (𝓝 0)) →
      (∀ z ∈ J ×ˢ Ω, z.1 ≤ t₀ → u z = 0) → ∀ z ∈ J ×ˢ Ω, |u z| ≤ C * N := by
  obtain ⟨C, hC, h⟩ := exists_le_of_timeDeriv_le_operator hΩ hb hlam M
  have key : ∀ (J : Set ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d)
      (c f u : ℝ × (𝔼 d) → ℝ) (N t₀ : ℝ), IsOpen J → IsLowerSet J → 0 ≤ N →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) → (∀ z ∈ J ×ˢ Ω, ‖b z‖ ≤ M) →
      (∀ z ∈ J ×ˢ Ω, c z ≤ 0) → IsClassicalSolution (J ×ˢ Ω) A b c f u →
      (∀ z ∈ J ×ˢ Ω, |f z| ≤ N) →
      (∀ t ∈ J, ∀ x ∈ frontier Ω, Tendsto u (𝓝[J ×ˢ Ω] (t, x)) (𝓝 0)) →
      (∀ z ∈ J ×ˢ Ω, z.1 ≤ t₀ → u z = 0) → ∀ z ∈ J ×ˢ Ω, u z ≤ C * N :=
    fun J A b c f u N t₀ hJ hJl hN hlow hbM hc hu hf hbd h0 ↦
      h J A b c u N t₀ hJ hJl hN (fun z hz _ ↦ hlow z hz) (fun z hz _ ↦ hbM z hz)
        (fun z hz _ ↦ hc z hz) hu.isC21On
        (fun z hz _ ↦ by rw [hu.equation z hz]; linarith [le_abs_self (f z), hf z hz])
        (fun t ht _ x hx ε hε ↦ (hbd t ht x hx).eventually_lt_const hε)
        fun z hz ht ↦ (h0 z hz ht).le
  refine ⟨C, hC, fun J A b c f u N t₀ hJ hJl hN hlow hbM hc hu hf hbd h0 z hz ↦
    abs_le.2 ⟨?_, key J A b c f u N t₀ hJ hJl hN hlow hbM hc hu hf hbd h0 z hz⟩⟩
  have h1 : IsClassicalSolution (J ×ˢ Ω) A b c 0 0 := by
    have h2 := hu.add_smul (hJ.prod hΩ) hu (-1)
    have h3 : ∀ g : ℝ × (𝔼 d) → ℝ, (fun z ↦ g z + (-1 : ℝ) • g z) = 0 := fun g ↦ by
      ext z
      simp
    rwa [h3, h3] at h2
  have h4 := key J A b c _ _ N t₀ hJ hJl hN hlow hbM hc (h1.add_smul (hJ.prod hΩ) hu (-1))
    (fun z hz ↦ by simpa using hf z hz) (fun t ht x hx ↦ by simpa using (hbd t ht x hx).neg)
    (fun z hz ht ↦ by simp [h0 z hz ht]) z hz
  have h5 : (0 : ℝ × (𝔼 d) → ℝ) z + (-1 : ℝ) • u z = -u z := by simp
  rw [h5] at h4
  linarith

/-- **Uniqueness for the Cauchy–Dirichlet problem** with `c ≤ 0`. -/
theorem IsClassicalSolution.eqOn {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hlam : 0 < lam) {J : Set ℝ} (hJ : IsOpen J) (hJl : IsLowerSet J) {t₀ : ℝ}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c f u v : ℝ × (𝔼 d) → ℝ}
    (hlow : ∀ z ∈ J ×ˢ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) (hbM : ∀ z ∈ J ×ˢ Ω, ‖b z‖ ≤ M)
    (hc : ∀ z ∈ J ×ˢ Ω, c z ≤ 0) (hu : IsClassicalSolution (J ×ˢ Ω) A b c f u)
    (hv : IsClassicalSolution (J ×ˢ Ω) A b c f v)
    (hbd : ∀ t ∈ J, ∀ x ∈ frontier Ω, Tendsto (fun z ↦ u z - v z) (𝓝[J ×ˢ Ω] (t, x)) (𝓝 0))
    (h0 : ∀ z ∈ J ×ˢ Ω, z.1 ≤ t₀ → u z = v z) : EqOn u v (J ×ˢ Ω) := by
  obtain ⟨C, -, h⟩ := exists_abs_le_of_isClassicalSolution hΩ hb hlam M
  have e : ∀ g k : ℝ × (𝔼 d) → ℝ, ∀ z, g z + (-1 : ℝ) • k z = g z - k z := fun g k z ↦ by
    rw [smul_eq_mul]
    ring
  intro z hz
  have h1 := h J A b c _ _ 0 t₀ hJ hJl le_rfl hlow hbM hc (hu.add_smul (hJ.prod hΩ) hv (-1))
    (fun z _ ↦ by simp) (fun t ht x hx ↦ by simpa only [e] using hbd t ht x hx)
    (fun z hz ht ↦ by simp [h0 z hz ht]) z hz
  rw [mul_zero, e] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

/-- Zero boundary values on the time slices of a Hölder continuous function are zero boundary values
in space-time. -/
theorem tendsto_lateral_of_slice {E : Type*} [NormedAddCommGroup E] {J : Set ℝ} {Ω : Set E}
    {u : ℝ × E → ℝ} (hα : 0 < α) (hu : ParabolicHolderBound α M u (J ×ˢ Ω)) {t : ℝ} (ht : t ∈ J)
    {x : E} (h : Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0)) :
    Tendsto u (𝓝[J ×ˢ Ω] (t, x)) (𝓝 0) := by
  have hsnd : Tendsto (fun z : ℝ × E ↦ z.2) (𝓝[J ×ˢ Ω] (t, x)) (𝓝[Ω] x) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto (t, x)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz ↦ hz.2⟩
  have h1 : Tendsto (fun z : ℝ × E ↦ M * √|z.1 - t| ^ α) (𝓝[J ×ˢ Ω] (t, x)) (𝓝 0) := by
    have h2 : Continuous fun z : ℝ × E ↦ M * √|z.1 - t| ^ α := by
      have : Continuous fun z : ℝ × E ↦ √|z.1 - t| := by fun_prop
      exact continuous_const.mul (this.rpow_const fun _ ↦ Or.inr hα.le)
    have h3 := (h2.tendsto (t, x)).mono_left (nhdsWithin_le_nhds (s := J ×ˢ Ω))
    simpa [Real.zero_rpow hα.ne'] using h3
  have h4 : Tendsto (fun z ↦ u z - u (t, z.2)) (𝓝[J ×ˢ Ω] (t, x)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h5 := hu.norm_sub_le z hz (t, z.2) ⟨ht, hz.2⟩
    have h6 : parabolicDist z (t, z.2) = √|z.1 - t| := by simp [parabolicDist]
    exact h5.trans_eq (congrArg (fun q ↦ M * q ^ α) h6)
  simpa using h4.add (h.comp hsnd)

end EllipticRegularity.Parabolic
