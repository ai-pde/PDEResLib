import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.GlobalEstimate
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.MaximumPrinciple
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.TimeMollification
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.Limits

/-!
# The Cauchy–Dirichlet problem for the heat equation
 For data `f ∈ C^{α,α/2}(ℝ × Ω)` which vanish up to the time zero, the equation `∂ₜu = Δu − u + f`
has a solution in `C^{2+α,1+α/2}(ℝ × Ω)` with zero boundary values which vanishes up to the time
zero. It is the limit of the solutions for averages of `f` in time.

## Main results

* `IsClassicalSolution.of_tendstoUniformlyOn`: uniform limits of classical solutions with uniform
  bounds in `C^{2+α,1+α/2}`.
* `exists_cauchyDirichlet_estimate`: the estimate in `C^{2+α,1+α/2}` by the data only.
* `exists_isClassicalSolution_heat`: existence for the heat equation.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter IV.
-/

open Metric Set Filter Bornology TopologicalSpace
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {α lam : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Evaluation at a vector is continuous. -/
private theorem tendsto_apply {ι F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι} {L : ι → F →L[ℝ] G} {L₀ : F →L[ℝ] G}
    (h : Tendsto L l (𝓝 L₀)) (v : F) : Tendsto (fun i ↦ L i v) l (𝓝 (L₀ v)) :=
  ((ContinuousLinearMap.apply ℝ G v).continuous.tendsto L₀).comp h

/-- **Uniform limits of classical solutions** with uniform bounds in `C^{2+α,1+α/2}`. -/
theorem IsClassicalSolution.of_tendstoUniformlyOn {U : Set (ℝ × 𝔼 d)} (hU : IsOpen U) (hα : 0 < α)
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c f u : ℝ × (𝔼 d) → ℝ} {K : ℝ}
    {g v : ℕ → ℝ × (𝔼 d) → ℝ} (hv : ∀ n, IsClassicalSolution U A b c (g n) (v n))
    (hK : ∀ n, ParabolicHolderTwoBound α K (v n) U)
    (hg : ∀ z ∈ U, Tendsto (fun n ↦ g n z) atTop (𝓝 (f z)))
    (hlim : TendstoUniformlyOn v u atTop U) :
    IsClassicalSolution U A b c f u ∧ ParabolicHolderTwoBound α K u U := by
  have hloc : ∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ IsC21On u V ∧
      Tendsto (fun n ↦ timeDeriv (v n) z) atTop (𝓝 (timeDeriv u z)) ∧
      Tendsto (fun n ↦ spaceFDeriv (v n) z) atTop (𝓝 (spaceFDeriv u z)) ∧
      Tendsto (fun n ↦ spaceFDeriv (spaceFDeriv (v n)) z) atTop
        (𝓝 (spaceFDeriv (spaceFDeriv u) z)) := fun z hz ↦ by
    obtain ⟨r, hr, -, hrU⟩ := (eventually_parabolicBall_subset hU hz).exists
    have h1 := isC21On_of_tendstoUniformlyOn hα hr (fun n ↦ (hv n).isC21On.mono hrU)
      (fun n ↦ HolderBound.mono (X := ParabolicSpace (𝔼 d)) (hK n).time hrU le_rfl)
      (fun n ↦ HolderBound.mono (X := ParabolicSpace (𝔼 d)) (hK n).two hrU le_rfl)
      (hlim.mono hrU)
    have hz' : z ∈ parabolicBall z (r / 2) := mem_parabolicBall_self z (by positivity)
    exact ⟨_, isOpen_parabolicBall z (r / 2), hz',
      (parabolicBall_subset z (by positivity) (by linarith)).trans hrU, h1.1, h1.2 z hz'⟩
  choose! V hV hzV hVU hC h1 h2 h3 using hloc
  have hB : ParabolicHolderTwoBound α K u U :=
    ⟨HolderBound.of_tendsto (X := ParabolicSpace (𝔼 d)) (fun n ↦ (hK n).zero)
        fun z hz ↦ hlim.tendsto_at hz,
      HolderBound.of_tendsto (X := ParabolicSpace (𝔼 d)) (fun n ↦ (hK n).one) h2,
      HolderBound.of_tendsto (X := ParabolicSpace (𝔼 d)) (fun n ↦ (hK n).two) h3,
      HolderBound.of_tendsto (X := ParabolicSpace (𝔼 d)) (fun n ↦ (hK n).time) h1⟩
  have hC21 : IsC21On u U :=
    { differentiableAt_time := fun z hz ↦ (hC z hz).differentiableAt_time z (hzV z hz)
      differentiableAt_space := fun z hz ↦ (hC z hz).differentiableAt_space z (hzV z hz)
      differentiableAt_spaceFDeriv := fun z hz ↦
        (hC z hz).differentiableAt_spaceFDeriv z (hzV z hz)
      continuousOn := ParabolicHolderBound.continuousOn hB.zero hα hU
      continuousOn_timeDeriv := ParabolicHolderBound.continuousOn hB.time hα hU
      continuousOn_spaceFDeriv := ParabolicHolderBound.continuousOn hB.one hα hU
      continuousOn_spaceFDeriv_two := ParabolicHolderBound.continuousOn hB.two hα hU }
  refine ⟨⟨hC21, fun z hz ↦ ?_⟩, hB⟩
  have h4 : Tendsto (fun n ↦ hessianTrace (A z) (spaceFDeriv (spaceFDeriv (v n)) z)) atTop
      (𝓝 (hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z))) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_apply (tendsto_apply (h3 z hz) _) _
  have h5 := ((h4.add (tendsto_apply (h2 z hz) (b z))).add
    ((hlim.tendsto_at hz).const_mul (c z))).add (hg z hz)
  exact tendsto_nhds_unique (h1 z hz) (h5.congr fun n ↦ ((hv n).equation z hz).symm)

/-- Uniform limits of functions with zero lateral boundary values. -/
theorem tendsto_lateral_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E] {J : Set ℝ}
    {Ω : Set E} {u : ℝ × E → ℝ} {v : ℕ → ℝ × E → ℝ} (hlim : TendstoUniformlyOn v u atTop (J ×ˢ Ω))
    {t : ℝ} (ht : t ∈ J) {x : E} (h : ∀ n, Tendsto (fun x ↦ v n (t, x)) (𝓝[Ω] x) (𝓝 0)) :
    Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hlim (ε / 2) (half_pos hε)).exists
  filter_upwards [Metric.tendsto_nhds.1 (h n) (ε / 2) (half_pos hε), self_mem_nhdsWithin]
    with y hy hyΩ
  linarith [dist_triangle (u (t, y)) (v n (t, y)) 0, hn (t, y) ⟨ht, hyΩ⟩]

variable {Ω : Opens (𝔼 d)}

/-- **The estimate for the Cauchy–Dirichlet problem** with zero boundary values and `c ≤ 0`. The
solution which vanishes up to the time zero is bounded in `C^{2+α,1+α/2}` by the norm of `f` in
`C^α`, uniformly in time. -/
theorem exists_cauchyDirichlet_estimate (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (J : Set ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d)
      (c f u : ℝ × (𝔼 d) → ℝ) (N K : ℝ), IsOpen J → IsLowerSet J →
      (∀ z ∈ J ×ˢ (Ω : Set (𝔼 d)), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) →
      (∀ z ∈ J ×ˢ (Ω : Set (𝔼 d)), ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) →
      ParabolicHolderBound α M A (J ×ˢ (Ω : Set (𝔼 d))) →
      ParabolicHolderBound α M b (J ×ˢ (Ω : Set (𝔼 d))) →
      ParabolicHolderBound α M c (J ×ˢ (Ω : Set (𝔼 d))) →
      (∀ z ∈ J ×ˢ (Ω : Set (𝔼 d)), c z ≤ 0) →
      IsClassicalSolution (J ×ˢ (Ω : Set (𝔼 d))) A b c f u →
      ParabolicHolderTwoBound α K u (J ×ˢ (Ω : Set (𝔼 d))) →
      (∀ t ∈ J, ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0)) →
      (∀ z ∈ J ×ˢ (Ω : Set (𝔼 d)), z.1 ≤ 0 → u z = 0) →
      ParabolicHolderBound α N f (J ×ˢ (Ω : Set (𝔼 d))) →
      ParabolicHolderTwoBound α (C * N) u (J ×ˢ (Ω : Set (𝔼 d))) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_abs_le_of_isClassicalSolution Ω.isOpen hΩb hlam M
  obtain ⟨C₁, hC₁, h1⟩ :=
    exists_parabolicHolderTwoBound_of_isClassicalSolution Ω.isOpen hΩb hα hα1 hbd hlam M
  refine ⟨C₁ * (1 + C₀), by positivity, fun J A b c f u N K hJ hJl hlow hsym hA hb hc hc0 hu hK
    hu0 hu1 hf ↦ ?_⟩
  have hN : 0 ≤ N := HolderBound.nonneg (X := ParabolicSpace (𝔼 d)) hf
  have h2 := h0 J A b c f u N 0 hJ hJl hN hlow
    (HolderBound.norm_le (X := ParabolicSpace (𝔼 d)) hb) hc0 hu
    (HolderBound.norm_le (X := ParabolicSpace (𝔼 d)) hf)
    (fun t ht x hx ↦ tendsto_lateral_of_slice hα hK.zero ht (hu0 t ht x hx)) hu1
  have h3 : C₀ * N ≤ (1 + C₀) * N := by linarith
  rw [mul_assoc]
  exact h1 J A b c f u _ K hJ hJl hlow hsym hA hb hc hu hK hu0
    (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hf Subset.rfl (by nlinarith))
    fun z hz ↦ (h2 z hz).trans h3

/-- Constant functions as coefficients. -/
theorem parabolicHolderBound_const {G : Type*} [NormedAddCommGroup G] {v : G} {r : ℝ}
    (hv : ‖v‖ ≤ r) (U : Set (ℝ × 𝔼 d)) :
    ParabolicHolderBound α r (fun _ : ℝ × (𝔼 d) ↦ v) U :=
  HolderBound.mono (X := ParabolicSpace (𝔼 d)) (holderBound_const v) Subset.rfl hv

/-- **Existence for the heat equation.** For `f ∈ C^{α,α/2}(ℝ × Ω)` which vanishes up to the time
zero, there is a solution `u ∈ C^{2+α,1+α/2}(ℝ × Ω)` of `∂ₜu = Δu − u + f` with zero boundary values
which vanishes up to the time zero. -/
theorem exists_isClassicalSolution_heat (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) {f : ℝ × (𝔼 d) → ℝ} {N : ℝ}
    (hf : ParabolicHolderBound α N f (univ ×ˢ (Ω : Set (𝔼 d))))
    (hf0 : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), z.1 ≤ 0 → f z = 0) :
    ∃ u : ℝ × (𝔼 d) → ℝ, IsClassicalSolution (univ ×ˢ (Ω : Set (𝔼 d)))
        (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 (fun _ ↦ -1) f u ∧
      (∃ K, ParabolicHolderTwoBound α K u (univ ×ˢ (Ω : Set (𝔼 d)))) ∧
      (∀ t, ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0)) ∧
      ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), z.1 ≤ 0 → u z = 0 := by
  have hopen : IsOpen (univ ×ˢ (Ω : Set (𝔼 d)) : Set (ℝ × 𝔼 d)) := isOpen_univ.prod Ω.isOpen
  have hlow : ∀ z ∈ (univ ×ˢ (Ω : Set (𝔼 d)) : Set (ℝ × 𝔼 d)), ∀ ξ : 𝔼 d,
      1 * ‖ξ‖ ^ 2 ≤ inner ℝ (ContinuousLinearMap.id ℝ (𝔼 d) ξ) ξ := fun _ _ ξ ↦ by
    rw [one_mul]
    exact (real_inner_self_eq_norm_sq ξ).ge
  have hb1 : ‖(0 : 𝔼 d)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  obtain ⟨C₀, hC₀, h0⟩ := exists_abs_le_of_isClassicalSolution Ω.isOpen hΩb one_pos 1
  obtain ⟨C₁, hC₁, h1⟩ := exists_cauchyDirichlet_estimate hΩb hα hα1 hbd one_pos 1
  -- the approximations
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ Nat.one_div_pos_of_nat
  choose F hF hFN hFf using fun n : ℕ ↦ exists_timeConv_approximation hf hα
    (fun t ht x hx ↦ hf0 (t, x) ⟨mem_univ _, hx⟩ ht) (hpos n)
  choose v hv hvK hv0 hv1 using fun n ↦ (hF n).exists_isClassicalSolution hΩb hα hα1 hbd
  have hvB : ∀ n, ParabolicHolderTwoBound α (C₁ * N) (v n) (univ ×ˢ (Ω : Set (𝔼 d))) := fun n ↦
    let ⟨K, hK⟩ := hvK n
    h1 univ _ _ _ _ (v n) N K isOpen_univ isLowerSet_univ hlow (fun _ _ _ _ ↦ rfl)
      (parabolicHolderBound_const ContinuousLinearMap.norm_id_le _)
      (parabolicHolderBound_const hb1 _) (parabolicHolderBound_const (by simp) _)
      (fun _ _ ↦ by norm_num) (hv n) hK (fun t _ ↦ hv0 n t) (hv1 n) (hFN n)
  -- the approximations converge uniformly
  set e : ℕ → ℝ := fun n ↦ N * √(1 / ((n : ℝ) + 1)) ^ α with he
  have hN : 0 ≤ N := HolderBound.nonneg (X := ParabolicSpace (𝔼 d)) hf
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ √(1 / ((n : ℝ) + 1)) ^ α) atTop (𝓝 (√0 ^ α)) :=
      ((Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).rpow_const
        (Or.inr hα.le)
    rw [Real.sqrt_zero, Real.zero_rpow hα.ne'] at h2
    have h3 := h2.const_mul N
    rwa [mul_zero] at h3
  have hdiff : ∀ n m, ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), |v n z - v m z| ≤ C₀ * (e n + e m) := by
    intro n m z hz
    have h2 := h0 univ _ _ _ _ _ (e n + e m) 0 isOpen_univ isLowerSet_univ (by positivity) hlow
      (fun _ _ ↦ hb1) (fun _ _ ↦ by norm_num) ((hv n).add_smul hopen (hv m) (-1))
      (fun y hy ↦ by
        have h3 : F n 0 y.1 y.2 + (-1 : ℝ) • F m 0 y.1 y.2 =
            (F n 0 y.1 y.2 - f y) - (F m 0 y.1 y.2 - f y) := by
          rw [smul_eq_mul]
          ring
        rw [h3]
        exact (abs_sub _ _).trans (add_le_add (hFf n y hy) (hFf m y hy)))
      (fun t ht x hx ↦ by
        have h3 := (tendsto_lateral_of_slice hα (hvB n).zero ht (hv0 n t x hx)).add
          ((tendsto_lateral_of_slice hα (hvB m).zero ht (hv0 m t x hx)).const_smul (-1 : ℝ))
        simpa using h3)
      (fun y hy hy0 ↦ by simp [hv1 n y hy hy0, hv1 m y hy hy0]) z hz
    rwa [neg_one_smul, ← sub_eq_add_neg] at h2
  have hcauchy : UniformCauchySeqOn v atTop (univ ×ˢ (Ω : Set (𝔼 d))) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    have h2 : Tendsto (fun n ↦ C₀ * e n) atTop (𝓝 0) := by simpa using he0.const_mul C₀
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h2.eventually_lt_const (half_pos hε))
    refine ⟨n₀, fun m hm n hn z hz ↦ (hdiff m n z hz).trans_lt ?_⟩
    linarith [hn₀ m hm, hn₀ n hn]
  have hex : ∀ z, ∃ y, z ∈ univ ×ˢ (Ω : Set (𝔼 d)) → Tendsto (fun n ↦ v n z) atTop (𝓝 y) := by
    intro z
    by_cases hz : z ∈ univ ×ˢ (Ω : Set (𝔼 d))
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hz)
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ (hz h).elim⟩
  choose u hu using hex
  have hlim := hcauchy.tendstoUniformlyOn_of_tendsto hu
  have hFlim : ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)),
      Tendsto (fun n ↦ F n 0 z.1 z.2) atTop (𝓝 (f z)) := fun z hz ↦
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hFf n z hz) he0)
  have h3 := IsClassicalSolution.of_tendstoUniformlyOn hopen hα hv hvB hFlim hlim
  refine ⟨u, h3.1, ⟨_, h3.2⟩, fun t x hx ↦ tendsto_lateral_of_tendstoUniformlyOn hlim (mem_univ t)
    fun n ↦ hv0 n t x hx, fun z hz hz0 ↦ tendsto_nhds_unique (hu z hz) ?_⟩
  exact tendsto_const_nhds.congr fun n ↦ (hv1 n z hz hz0).symm

end EllipticRegularity.Parabolic
