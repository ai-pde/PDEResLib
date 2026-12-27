import PDEResLib.Galerkin.Hyperbolic.SecondOrder.EnergyBound
import PDEResLib.Galerkin.Hyperbolic.SecondOrder.UniquenessPrincipal
import Mathlib.Analysis.ODE.Gronwall

/-!
# Second-order hyperbolic problems: uniqueness, and the existence-uniqueness theorem

**Theorem** (`exists_unique_pointwiseSolution_secondOrder`; Evans §7.2.2 in abstract form). Under
`SecondOrderForm`, for `f ∈ L²(0,T; H)`, `u₀ ∈ V`, `u₁ ∈ H` there is a pointwise solution of
`u'' + A(t)u = f`, `u(0) = u₀`, `u'(0) = u₁`, and it is unique (a.e. in `t`).

Uniqueness: the lower-order part `a₁` is only measurable in `t`, so Evans' trick does not apply
to it directly. Instead, for the difference `u` of two solutions, the lower-order term is a
forcing `g = −A₁u ∈ L²(0,T; H)` (as `|a₁(t; u, v)| ≤ M‖u‖_V ‖ιv‖_H`, via the Riesz representation in
`H`). Let `ū` be the solution of `ū'' + A₀ū = g` with zero data from
`exists_weakSolution_secondOrder_bound`; then `u − ū` solves the principal problem with zero data,
so `u = ū` (`pointwise_principal_eq_zero`). The energy bound gives
`Φ(τ) := ∫₀^τ ‖u‖²_V ≤ C₀ M² ∫₀^τ Φ`, hence `Φ = 0` by Grönwall.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {G : GelfandTriple V H} {a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M K θ γ : ℝ} {T : ℝ}
  {f : ℝ → H} {u₀ : V} {u₁ : H}

/-- Differences of pointwise solutions are pointwise solutions. -/
private theorem IsPointwiseSolutionSecondOrder.sub {f' : ℝ → H} {u₀' : V} {u₁' : H}
    {u v : ℝ → V} (hu : IsPointwiseSolutionSecondOrder G a₀ a₁ f u₀ u₁ T u)
    (hv : IsPointwiseSolutionSecondOrder G a₀ a₁ f' u₀' u₁' T v) :
    IsPointwiseSolutionSecondOrder G a₀ a₁ (f - f') (u₀ - u₀') (u₁ - u₁') T (u - v) := by
  obtain ⟨hu, w, z, hw, hz, hvel, hd, heq, ⟨uc, huc, huca, huc0⟩, ⟨wc, hwc, hwca, hwc0⟩⟩ := hu
  obtain ⟨hv, w', z', hw', hz', hvel', hd', heq', ⟨uc', huc', huca', huc0'⟩,
    ⟨wc', hwc', hwca', hwc0'⟩⟩ := hv
  refine ⟨hu.sub hv, w - w', z - z', hw.sub hw', hz.sub hz',
    (hvel.sub hvel').congr_ae (Eventually.of_forall fun t => by simp) EventuallyEq.rfl,
    (hd.sub hd').congr_ae (Eventually.of_forall fun t => by simp) EventuallyEq.rfl,
    fun x => ?_, ⟨uc - uc', huc.sub huc', ?_, by simp [huc0, huc0']⟩,
    ⟨wc - wc', hwc.sub hwc', ?_, by simp [hwc0, hwc0']⟩⟩
  · filter_upwards [heq x, heq' x] with t h h'
    simp only [Pi.sub_apply, map_sub, inner_sub_left, sub_apply]
    linarith
  · filter_upwards [huca, huca'] with t h h'; simp [h, h']
  · filter_upwards [hwca, hwca'] with t h h'; simp [h, h']

/-- A lower-order term which is a forcing in `H` can be moved to the right-hand side. -/
private theorem IsPointwiseSolutionSecondOrder.toForcing {u : ℝ → V} {g : ℝ → H}
    (hu : IsPointwiseSolutionSecondOrder G a₀ a₁ 0 0 0 T u)
    (hg : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), ∀ x, ⟪g t, G.ι x⟫ = -a₁ t (u t) x) :
    IsPointwiseSolutionSecondOrder G a₀ 0 g 0 0 T u := by
  obtain ⟨h1, w, z, h2, h3, h4, h5, h6, h7, h8⟩ := hu
  refine ⟨h1, w, z, h2, h3, h4, h5, fun x => ?_, h7, h8⟩
  filter_upwards [h6 x, hg] with t ht hgt
  simp only [Pi.zero_apply, inner_zero_left, zero_apply, add_zero] at ht ⊢
  rw [hgt]; linarith

/-- Riesz representation in `H` of a functional bounded in the `H`-norm, as the series
`Σₖ ℓ(wₖ) ι wₖ`. -/
private theorem exists_rep (B : Basis G) (ℓ : StrongDual ℝ V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, |ℓ x| ≤ C * ‖G.ι x‖) :
    ∃ g : H, HasSum (fun k => ℓ (B.w k) • G.ι (B.w k)) g ∧ (∀ x, ⟪g, G.ι x⟫ = ℓ x) ∧ ‖g‖ ≤ C := by
  have hs : ∀ s : Finset ℕ,
      ∑ k ∈ s, ‖ℓ (B.w k)‖ ^ (2 : ENNReal).toReal ≤ C ^ (2 : ENNReal).toReal := by
    intro s
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    set S := ∑ k ∈ s, ℓ (B.w k) ^ 2
    have hι : ‖G.ι (∑ k ∈ s, ℓ (B.w k) • B.w k)‖ ^ 2 = S := by
      rw [← real_inner_self_eq_norm_sq, map_sum]; simp only [map_smul]
      rw [B.orthonormal.inner_sum]; simp [S, sq]
    have hℓ : ℓ (∑ k ∈ s, ℓ (B.w k) • B.w k) = S := by simp [map_sum, S, sq]
    have h1 := h (∑ k ∈ s, ℓ (B.w k) • B.w k)
    rw [hℓ] at h1
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := pow_le_pow_left₀ hS ((le_abs_self S).trans h1) 2
    rw [mul_pow, hι] at this
    nlinarith
  let c : lp (fun _ : ℕ => ℝ) 2 := ⟨fun k => ℓ (B.w k), memℓp_gen' hs⟩
  have hsum := B.hilbertBasisH.hasSum_repr_symm c
  simp only [B.hilbertBasisH_apply] at hsum
  refine ⟨_, hsum, fun x => ?_, ?_⟩
  · have := ContinuousLinearMap.ext_on (s := Set.range B.w)
      (Submodule.dense_iff_topologicalClosure_eq_top.2 B.dense)
      (f := (innerSL ℝ (B.hilbertBasisH.repr.symm c)).comp G.ι) (g := ℓ) (by
        rintro _ ⟨k, rfl⟩
        have := B.hilbertBasisH.repr_apply_apply (B.hilbertBasisH.repr.symm c) k
        simp only [LinearIsometryEquiv.apply_symm_apply, B.hilbertBasisH_apply] at this
        simp [real_inner_comm, ← this, c])
    exact congrArg (fun L => L x) this
  · rw [LinearIsometryEquiv.norm_map]; exact lp.norm_le_of_forall_sum_le (by norm_num) hC hs

/-- **Uniqueness of pointwise solutions of second-order hyperbolic problems.** -/
theorem pointwiseSolution_secondOrder_unique (B : Basis G) (ha : SecondOrderForm G a₀ a₁ M K θ γ)
    (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) {u v : ℝ → V}
    (hu : IsPointwiseSolutionSecondOrder G a₀ a₁ f u₀ u₁ T u)
    (hv : IsPointwiseSolutionSecondOrder G a₀ a₁ f u₀ u₁ T v) :
    u =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] v := by
  -- the principal problem, with constant `|M|`
  have ha' : SecondOrderForm G a₀ 0 |M| K θ γ :=
    { ha with
      bound₀ := fun t x y => (ha.bound₀ t x y).trans (by gcongr; exact le_abs_self M)
      meas₁ := fun _ _ => by simp
      bound₁ := fun t x y => by simp; positivity }
  -- 1. the difference `e = u - v`, and `E = 𝟙_(0,T] e`
  have he : IsPointwiseSolutionSecondOrder G a₀ a₁ 0 0 0 T (u - v) := by
    simpa only [sub_self] using hu.sub hv
  set e := u - v
  set E := (Ioc (0 : ℝ) T).indicator e
  have hE : MemLp E 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).2 he.1
  -- 2. `g = -A₁ E ∈ L²(0,T; H)`
  set g : ℝ → H := fun t => ∑' k, (-(a₁ t (E t))) (B.w k) • G.ι (B.w k)
  have hrep : ∀ t, HasSum (fun k => (-(a₁ t (E t))) (B.w k) • G.ι (B.w k)) (g t) ∧
      (∀ x, ⟪g t, G.ι x⟫ = -a₁ t (E t) x) ∧ ‖g t‖ ≤ |M| * ‖E t‖ := fun t => by
    obtain ⟨g', h1, h2, h3⟩ := exists_rep B (-(a₁ t (E t))) (C := |M| * ‖E t‖) (by positivity)
      fun x => by
        rw [neg_apply, abs_neg]
        exact (ha.bound₁ t _ x).trans (by gcongr; exact le_abs_self M)
    rw [show g t = g' from h1.tsum_eq]; exact ⟨h1, h2, h3⟩
  have hgm : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => Finset.aestronglyMeasurable_fun_sum _
      fun k _ => (UniquenessAux.aestronglyMeasurable_apply_apply a₁ ha.meas₁ hE.aestronglyMeasurable
        aestronglyMeasurable_const).neg.smul_const _)
      (ae_of_all _ fun t => (hrep t).1.tendsto_sum_nat)
  have hg : MemLp g 2 volume := (hE.norm.const_mul |M|).of_le hgm (ae_of_all _ fun t => by
    simpa [abs_mul] using (hrep t).2.2)
  have hgR := hg.restrict (Ioc (0 : ℝ) T)
  -- 3. `e` solves the principal problem with forcing `g`
  have he' : IsPointwiseSolutionSecondOrder G a₀ 0 g 0 0 T e :=
    he.toForcing (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht x => by
      rw [(hrep t).2.1, show E t = e t from indicator_of_mem ht _])
  -- 4. the comparison solution `eb`, and `e = eb`
  obtain ⟨C₀, hC₀⟩ := exists_weakSolution_secondOrder_bound G B ha' hT
  obtain ⟨eb, wb, heb, hwb, hvel, hweak, hen⟩ := hC₀ g hgR 0 0
  have heq : e =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] eb := by
    have h := he'.sub (isPointwise_of_weakSolution B ha' hT hgR heb hwb hvel hweak)
    simp only [sub_self] at h
    filter_upwards [pointwise_principal_eq_zero B ha' hT h] with t ht
    simpa [sub_eq_zero] using ht
  -- 5. Grönwall for `Φ(τ) = ∫₀^τ ‖E‖²`
  have hint : Integrable (fun t => ‖E t‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hE.aestronglyMeasurable).1 hE
  have hgint : Integrable (fun t => ‖g t‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hgm).1 hg
  set Φ : ℝ → ℝ := fun τ => ∫ t in (0 : ℝ)..τ, ‖E t‖ ^ 2
  have hΦc : Continuous Φ :=
    intervalIntegral.continuous_primitive (fun _ _ => hint.intervalIntegrable) 0
  have hΦ0 : ∀ τ, 0 ≤ τ → 0 ≤ Φ τ := fun τ hτ =>
    intervalIntegral.integral_nonneg hτ fun _ _ => by positivity
  set L := max C₀ 0 * |M| ^ 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hen
  have hX := intervalIntegral.continuous_primitive (fun _ _ => hgint.intervalIntegrable) 0
  have hkey : ∀ τ ∈ Icc 0 T, Φ τ ≤ L * ∫ t in (0 : ℝ)..τ, Φ t := by
    intro τ hτ
    have h1 : ∫ t in (0 : ℝ)..τ, ‖eb t‖ ^ 2 = Φ τ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 heq] with t ht htτ
      rw [uIoc_of_le hτ.1] at htτ
      have htT := Ioc_subset_Ioc_right hτ.2 htτ
      rw [show E t = e t from indicator_of_mem htT _, ht htT]
    have h2 : ∀ t ∈ Icc 0 τ, ∫ s in (0 : ℝ)..t, ‖g s‖ ^ 2 ≤ |M| ^ 2 * Φ t := fun t ht => by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1 hgint.intervalIntegrable
        (hint.intervalIntegrable.const_mul _) fun s _ => by
          rw [← mul_pow]; gcongr; exact (hrep s).2.2
    have h3 : 0 ≤ ∫ t in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..t, ‖g s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hτ.1 fun t ht =>
        intervalIntegral.integral_nonneg ht.1 fun s _ => sq_nonneg ‖g s‖
    have h4 := intervalIntegral.integral_mono_on (μ := volume) (g := fun t => |M| ^ 2 * Φ t) hτ.1
      (hX.intervalIntegrable _ _) ((continuous_const.mul hΦc).intervalIntegrable _ _) h2
    rw [intervalIntegral.integral_const_mul] at h4
    have := hen τ hτ
    rw [h1] at this
    calc Φ τ ≤ max C₀ 0 * _ := this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h3)
      _ ≤ max C₀ 0 * (|M| ^ 2 * ∫ t in (0 : ℝ)..τ, Φ t) :=
          mul_le_mul_of_nonneg_left h4 (le_max_right _ _)
      _ = _ := by ring
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (ε := 0) (K := L)
    (intervalIntegral.continuous_primitive (fun _ _ => hΦc.intervalIntegrable _ _) 0).continuousOn
    (fun x _ => (hΦc.integral_hasStrictDerivAt 0 x).hasDerivAt.hasDerivWithinAt) (by simp)
    (fun x hx => by
      rw [Real.norm_of_nonneg (hΦ0 x hx.1), add_zero]
      exact (hkey x (Ico_subset_Icc_self hx)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))
    T ⟨hT.le, le_rfl⟩
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at hgr
  have hT0 : Φ T = 0 :=
    le_antisymm ((hkey T ⟨hT.le, le_rfl⟩).trans (by rw [hgr, mul_zero])) (hΦ0 T hT.le)
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
    (ae_of_all _ fun _ => by positivity) hint.intervalIntegrable] at hT0
  filter_upwards [hT0, ae_restrict_mem measurableSet_Ioc] with t ht htI
  simpa [E, indicator_of_mem htI, e, sub_eq_zero] using ht

/-- **Existence and uniqueness for second-order hyperbolic problems (Evans §7.2.2).** -/
theorem exists_unique_pointwiseSolution_secondOrder (G : GelfandTriple V H) (B : Basis G)
    (ha : SecondOrderForm G a₀ a₁ M K θ γ) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) (u₀ : V) (u₁ : H) :
    (∃ u, IsPointwiseSolutionSecondOrder G a₀ a₁ f u₀ u₁ T u) ∧
      ∀ u v, IsPointwiseSolutionSecondOrder G a₀ a₁ f u₀ u₁ T u →
        IsPointwiseSolutionSecondOrder G a₀ a₁ f u₀ u₁ T v →
        u =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] v :=
  ⟨exists_pointwiseSolution_secondOrder G B ha hT hf u₀ u₁,
    fun _ _ hu hv => pointwiseSolution_secondOrder_unique B ha hT hf hu hv⟩

end AbstractGalerkin
