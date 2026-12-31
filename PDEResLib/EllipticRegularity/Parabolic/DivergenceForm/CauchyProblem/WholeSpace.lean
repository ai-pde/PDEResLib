import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.Comparison
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.Duality

/-!
# The Cauchy problem on the whole space

Solutions of `∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ` as continuous paths in `L²(ℝᵈ)`: existence,
uniqueness, linear combinations, restriction to smaller time intervals, and duality.

## Main definitions

* `IsSolutionPath T₀ T₁ A u Du uc`: `u` is a weak solution and `uc` is its continuous path in
  `L²(ℝᵈ)` on the closed interval `[T₀, T₁]`.

## Main results

* `exists_isSolutionPath`: for every initial value in `L²(ℝᵈ)` there is a solution.
* `IsSolutionPath.eqOn`, `IsSolutionPath.ae_eq_of_eq`: **uniqueness**.
* `IsSolutionPath.ae_abs_le`: pointwise bounds at almost every time hold at every time.
* `exists_isSolutionPath_adjoint`: **duality** with the adjoint equation backwards in time.

## References

* L. C. Evans, *Partial Differential Equations*, American Mathematical Society, 2010, Section 7.1.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology InnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {T₀ T₁ lam Lam B : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {Du Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {uc vc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}

/-- **Solutions as continuous paths in `L²(ℝᵈ)`**: `u` is a weak solution of `∂ₜu − ∇·(A ∇u) = 0` on
`(T₀, T₁) × ℝᵈ`, and `uc` is a continuous path in `L²(ℝᵈ)` on `[T₀, T₁]` with `uc t = u(t, ·)` for
almost every `t`. -/
structure IsSolutionPath (T₀ T₁ : ℝ)
    (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop where
  /-- The function is a weak solution. -/
  isWeakSolution : IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du
  /-- The path is continuous up to the ends. -/
  continuousOn : ContinuousOn uc (Icc T₀ T₁)
  /-- The path consists of the time slices. -/
  ae_eq : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), uc t =ᵐ[volume] fun x ↦ u (t, x)

/-- **Existence for the Cauchy problem on the whole space.** -/
theorem exists_isSolutionPath (hT : T₀ < T₁)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∃ u Du uc, IsSolutionPath T₀ T₁ A u Du uc ∧ uc T₀ = f := by
  have h (g : Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))) :=
    exists_isWeakSolution_adjoint ⟨0, mem_univ _⟩ hT hA g g
  rw [Opens.coe_top, Measure.restrict_univ] at h
  obtain ⟨u, -, Du, -, uc, -, h1, -, h2, -, h3, -, h4, -⟩ := h f
  exact ⟨u, Du, uc, ⟨h1, h2, h4⟩, h3⟩

/-- **Duality for the Cauchy problem on the whole space**: `⟪u(T₁), g⟫ = ⟪f, v(T₁)⟫`, where `v` is
the solution with initial value `g` for the coefficients `A(T₀ + T₁ − t, x)ᵀ`. -/
theorem exists_isSolutionPath_adjoint (hT : T₀ < T₁)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0)
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∃ u v Du Dv uc vc, IsSolutionPath T₀ T₁ A u Du uc ∧
      IsSolutionPath T₀ T₁ (reversedAdjoint T₀ T₁ A) v Dv vc ∧ uc T₀ = f ∧ vc T₀ = g ∧
      ⟪uc T₁, g⟫_ℝ = ⟪f, vc T₁⟫_ℝ := by
  have h (f g : Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))) :=
    exists_isWeakSolution_adjoint ⟨0, mem_univ _⟩ hT hA f g
  rw [Opens.coe_top, Measure.restrict_univ] at h
  obtain ⟨u, v, Du, Dv, uc, vc, h1, h1', h2, h2', h3, h3', h4, h4', h5⟩ := h f g
  exact ⟨u, v, Du, Dv, uc, vc, ⟨h1, h2, h4⟩, ⟨h1', h2', h4'⟩, h3, h3', h5⟩

namespace IsSolutionPath

/-- The value of the path is the initial value at every time. -/
theorem hasInitialValue (h : IsSolutionPath T₀ T₁ A u Du uc) {s : ℝ} (hs : s ∈ Ico T₀ T₁) :
    HasInitialValue s T₁ ⊤ u (uc s) := by
  have key (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν : ν = volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))
      (wc : ℝ → Lp ℝ 2 ν) (h1 : ContinuousOn wc (Icc T₀ T₁))
      (h2 : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), wc t =ᵐ[ν] fun x ↦ u (t, x)) :
      HasInitialValue s T₁ ⊤ u (wc s) := by
    subst hν
    exact hasInitialValue_of_continuousOn h1 h2 hs .rfl
  exact key volume (by simp) uc h.continuousOn h.ae_eq

/-- Solution paths restrict to smaller time intervals. -/
theorem mono (h : IsSolutionPath T₀ T₁ A u Du uc) {S₀ S₁ : ℝ} (h₀ : T₀ ≤ S₀) (h₁ : S₁ ≤ T₁) :
    IsSolutionPath S₀ S₁ A u Du uc :=
  ⟨h.isWeakSolution.mono h₀ h₁ le_rfl, h.continuousOn.mono (Icc_subset_Icc h₀ h₁),
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo h₀ h₁) h.ae_eq⟩

/-- Linear combinations of solution paths. -/
theorem add_const_mul (h : IsSolutionPath T₀ T₁ A u Du uc) (h' : IsSolutionPath T₀ T₁ A v Dv vc)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (c : ℝ) :
    IsSolutionPath T₀ T₁ A (fun z ↦ u z + c * v z) (fun z ↦ Du z + c • Dv z)
      fun t ↦ uc t + c • vc t := by
  refine ⟨h.isWeakSolution.add_const_mul h'.isWeakSolution hA c,
    h.continuousOn.add (h'.continuousOn.const_smul c), ?_⟩
  filter_upwards [h.ae_eq, h'.ae_eq] with t h1 h2
  filter_upwards [Lp.coeFn_add (uc t) (c • vc t), Lp.coeFn_smul c (vc t), h1, h2]
    with x j1 j2 j3 j4
  rw [j1, Pi.add_apply, j2, Pi.smul_apply, j3, j4, smul_eq_mul]

/-- **Uniqueness**: solutions with the same initial value are equal almost everywhere. -/
theorem ae_eq_of_eq (h : IsSolutionPath T₀ T₁ A u Du uc) (h' : IsSolutionPath T₀ T₁ A v Dv vc)
    (hT : T₀ < T₁) (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0)
    (h0 : uc T₀ = vc T₀) :
    u =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))))] v :=
  h.isWeakSolution.ae_eq_of_hasInitialValue h'.isWeakSolution hA (Lp.memLp (uc T₀))
    (h.hasInitialValue (left_mem_Ico.2 hT)) (h0 ▸ h'.hasInitialValue (left_mem_Ico.2 hT))

/-- **Uniqueness**: paths with the same initial value are equal at every time. -/
theorem eqOn (h : IsSolutionPath T₀ T₁ A u Du uc) (h' : IsSolutionPath T₀ T₁ A v Dv vc)
    (hT : T₀ < T₁) (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0)
    (h0 : uc T₀ = vc T₀) : EqOn uc vc (Icc T₀ T₁) := by
  refine TimeDependent.eqOn_Icc_of_ae_eq hT.ne h.continuousOn h'.continuousOn ?_
  have h1 := h.ae_eq_of_eq h' hT hA h0
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  have h2 : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), (fun x ↦ u (t, x)) =ᵐ[volume] fun x ↦ v (t, x) :=
    Measure.ae_ae_of_ae_prod h1
  filter_upwards [h.ae_eq, h'.ae_eq, h2] with t j1 j2 j3
  exact Lp.ext (j1.trans (j3.trans j2.symm))

/-- Every time in `(T₀, T₁]` is a limit of times with a given property that holds almost everywhere,
along which the slices converge almost everywhere. -/
theorem exists_seq_tendsto (h : IsSolutionPath T₀ T₁ A u Du uc) {t : ℝ} (ht : t ∈ Ioc T₀ T₁)
    {p : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁), p s) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo T₀ T₁ ∧ p (s n)) ∧ Tendsto s atTop (𝓝 t) ∧
      ∀ᵐ x, Tendsto (fun n ↦ u (s n, x)) atTop (𝓝 (uc t x)) := by
  -- times that tend to `t`
  have hex (n : ℕ) : ∃ s ∈ Ioo T₀ T₁, |s - t| < 1 / ((n : ℝ) + 1) ∧
      p s ∧ uc s =ᵐ[volume] fun x ↦ u (s, x) := by
    have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : max T₀ (t - 1 / ((n : ℝ) + 1)) < t := max_lt ht.1 (by linarith)
    have hsub : Ioo (max T₀ (t - 1 / ((n : ℝ) + 1))) t ⊆ Ioo T₀ T₁ :=
      Ioo_subset_Ioo (le_max_left _ _) ht.2
    have h2 : (ae (volume.restrict (Ioo (max T₀ (t - 1 / ((n : ℝ) + 1))) t))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      exact sub_pos.2 h1
    obtain ⟨s, h3, h4, h5⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub hp).and
      ((ae_restrict_of_ae_restrict_of_subset hsub h.ae_eq).and
        (ae_restrict_mem measurableSet_Ioo))).exists
    refine ⟨s, hsub h5, ?_, h3, h4⟩
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 h5.2)]
    linarith [(le_max_right T₀ (t - 1 / ((n : ℝ) + 1))).trans_lt h5.1]
  choose s hs hst hsp hsu using hex
  have hlim : Tendsto s atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ (hst n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 : Tendsto (fun n ↦ uc (s n)) atTop (𝓝 (uc t)) :=
    (h.continuousOn t ⟨ht.1.le, ht.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, .of_forall fun n ↦ Ioo_subset_Icc_self (hs n)⟩)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  refine ⟨s ∘ ns, fun n ↦ ⟨hs _, hsp _⟩, hlim.comp hns.tendsto_atTop, ?_⟩
  filter_upwards [hae, ae_all_iff.2 hsu] with x j1 j2
  exact j1.congr fun n ↦ j2 _

/-- **Pointwise bounds at every time**: a bound `|u(t, x)| ≤ m(t) ρ(x)` for almost every `t` holds
at every time where `m` is continuous. -/
theorem ae_abs_le (h : IsSolutionPath T₀ T₁ A u Du uc) {t : ℝ} (ht : t ∈ Ioc T₀ T₁) {m : ℝ → ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContinuousAt m t)
    (hb : ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁), ∀ᵐ x, |u (s, x)| ≤ m s * ρ x) :
    ∀ᵐ x, |uc t x| ≤ m t * ρ x := by
  obtain ⟨s, hs, hlim, hae⟩ := h.exists_seq_tendsto ht hb
  filter_upwards [hae, ae_all_iff.2 fun n ↦ (hs n).2] with x j1 j2
  exact le_of_tendsto_of_tendsto' j1.abs ((hm.tendsto.comp hlim).mul_const (ρ x)) j2

/-- **Contraction in `L²(ℝᵈ)`** at every time. -/
theorem norm_le (h : IsSolutionPath T₀ T₁ A u Du uc) (hT : T₀ < T₁)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) {t : ℝ} (ht : t ∈ Icc T₀ T₁) :
    ‖uc t‖ ≤ ‖uc T₀‖ := by
  have h1 : (fun t ↦ max ‖uc t‖ ‖uc T₀‖) =ᵐ[volume.restrict (Ioo T₀ T₁)] fun _ ↦ ‖uc T₀‖ := by
    filter_upwards [h.isWeakSolution.ae_eLpNorm_le hA (Lp.memLp (uc T₀))
      (h.hasInitialValue (left_mem_Ico.2 hT)), h.ae_eq] with t j1 j2
    rw [← eLpNorm_congr_ae j2] at j1
    exact max_eq_right (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) j1)
  have h2 := TimeDependent.eqOn_Icc_of_ae_eq hT.ne (h.continuousOn.norm.sup continuousOn_const)
    continuousOn_const h1 ht
  exact (le_max_left _ _).trans h2.le

end IsSolutionPath

end EllipticRegularity.Parabolic
