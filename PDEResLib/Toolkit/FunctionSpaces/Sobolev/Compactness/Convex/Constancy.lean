import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Basic

/-!
# Functions with zero weak differential are constant

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` an
open set and `F` a real Banach space. A locally integrable function on `Ω` with zero weak
differential is a.e. constant on `Ω` when `Ω` is connected.

## Main results

* `PDEResLib.exists_ae_eq_const_of_hasWeakFDeriv_zero`: a locally integrable function on a connected
  open set with zero weak differential is a.e. constant there;
* `PDEResLib.WkpSpace.exists_ae_eq_const_of_derivLp_eq_zero`: the bundled form, for
  `u ∈ W^{k,p}(Ω; F)` with `Du = 0` on a connected open set.

## Implementation notes

The function is a.e. constant on small balls by the Poincaré–Wirtinger inequality
(`PDEResLib.MemWkp.eLpNorm_sub_average_le`), and the constants agree on a connected set
(`IsPreconnected.induction₂`).
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

/-! ### Functions with zero weak differential -/

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}

/-- A function with zero weak differential is a.e. constant on a ball around every point, by the
Poincaré–Wirtinger inequality on balls. -/
private theorem exists_ae_eq_const_ball {f : E → F} (hf : HasWeakFDeriv μ Ω f 0) (x : E)
    (hx : x ∈ (Ω : Set E)) :
    ∃ r > 0, ∃ c, ∀ᵐ y ∂μ.restrict (ball x r), f y = c := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
  · have := finrank_zero_iff.1 hn
    exact ⟨r, hr, f x, .of_forall fun y ↦ congrArg f (Subsingleton.elim y x)⟩
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  have hD : HasWeakFDeriv μ B f 0 := hf.mono (ball_subset_closedBall.trans hsub)
  have hi : IntegrableOn f (ball x r) μ := ((hf.2 0).1.integrableOn_compact_subset hsub
    (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have h00 : eLpNorm (0 : E → E →L[ℝ] F) 1 (μ.restrict (B : Set E)) = 0 := by
    have := eLpNorm_zero (ε := E →L[ℝ] F) (p := 1) (μ := μ.restrict (B : Set E)); exact this
  have h0 : MemLp (0 : E → E →L[ℝ] F) 1 (μ.restrict (B : Set E)) := by
    have := MemLp.zero (ε := E →L[ℝ] F) (p := 1) (μ := μ.restrict (B : Set E)); exact this
  have h : MemWkp μ B 1 1 f := memWkp_one_iff.2 ⟨memLp_one_iff_integrable.2 hi, _, hD, h0⟩
  have hP := h.eLpNorm_sub_average_le hn (convex_ball x r) ⟨x, mem_ball_self hr⟩ (D := 2 * r)
    (fun y hy z hz ↦ by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right y z x, mem_ball.1 hy, mem_ball.1 hz]) le_rfl
  rw [eLpNorm_congr_ae hD.weakFDeriv_ae_eq, h00, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff one_ne_zero] at hP
  exact ⟨r, hr, _, hP.mono fun y hy ↦ sub_eq_zero.1 hy⟩

/-- **Functions with zero weak differential on a connected set are constant**: if `Ω` is open and
preconnected and `Df = 0` weakly on `Ω` (`f` locally integrable on `Ω`, as part of the
definition), then `f` is a.e. equal on `Ω` to a constant. -/
theorem exists_ae_eq_const_of_hasWeakFDeriv_zero (hΩ : IsPreconnected (Ω : Set E)) {f : E → F}
    (hf : HasWeakFDeriv μ Ω f 0) : ∃ C : F, ∀ᵐ x ∂μ.restrict Ω, f x = C := by
  -- `Q x c`: `f = c` a.e. near `x`
  let Q (x : E) (c : F) : Prop := ∃ r > 0, ∀ᵐ y ∂μ.restrict (ball x r), f y = c
  have hQ {x y : E} {r : ℝ} {c : F} (hy : y ∈ ball x r)
      (h : ∀ᵐ z ∂μ.restrict (ball x r), f z = c) : Q y c :=
    ⟨r - dist y x, sub_pos.2 hy, ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball' (sub_add_cancel r _).le) h⟩
  have huniq {x : E} {c c' : F} : Q x c → Q x c' → c = c' := fun ⟨r, hr, h⟩ ⟨r', hr', h'⟩ ↦ by
    have : (ae (μ.restrict (ball x (min r r')))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos μ x (lt_min hr hr')).ne'
    obtain ⟨y, hy, hy'⟩ := ((ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (min_le_left _ _)) h).and (ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (min_le_right _ _)) h')).exists
    exact hy.symm.trans hy'
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp [hΩe]⟩
  obtain ⟨r₀, hr₀, C, hC⟩ := exists_ae_eq_const_ball hf x₀ hx₀
  have hall (x) (hx : x ∈ (Ω : Set E)) : Q x C := by
    refine hΩ.induction₂ (fun x y ↦ ∀ c, Q x c ↔ Q y c) (fun x hx ↦ ?_) (fun x y z _ _ _ h h' c ↦
      (h c).trans (h' c)) (fun x y _ _ h c ↦ (h c).symm) hx₀ hx C |>.1 ⟨r₀, hr₀, hC⟩
    obtain ⟨r, hr, c, hc⟩ := exists_ae_eq_const_ball hf x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy c'
    have hx := hQ (mem_ball_self hr) hc
    have hy := hQ hy hc
    exact ⟨fun h ↦ huniq h hx ▸ hy, fun h ↦ huniq h hy ▸ hx⟩
  refine ⟨C, (ae_restrict_iff' Ω.isOpen.measurableSet).2 (measure_null_of_locally_null _ ?_)⟩
  intro x hx
  obtain ⟨r, hr, h⟩ := hall x (by simpa using not_imp.1 hx |>.1)
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x hr), ?_⟩
  refine measure_mono_null ?_ ((ae_restrict_iff' measurableSet_ball).1 h)
  exact fun y hy hy' ↦ hy.1 fun _ ↦ hy' hy.2

end Constant

/-! ### Sobolev functions with zero differential -/

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

omit [Fact (1 ≤ p)] in
/-- **A Sobolev function with zero differential on a connected open set is constant**: if
`u ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, has `Du = 0` (`WkpSpace.derivLp 1 hk u = 0`) and `Ω` is
preconnected, then `u` is a.e. equal on `Ω` to a constant. -/
theorem WkpSpace.exists_ae_eq_const_of_derivLp_eq_zero (hΩ : IsPreconnected (Ω : Set E))
    (hk : 1 ≤ k) {u : WkpSpace μ Ω p k F} (hu : WkpSpace.derivLp 1 hk u = 0) :
    ∃ C : F, ∀ᵐ x ∂μ.restrict Ω, u x = C := by
  have hD : weakFDeriv μ Ω (u : E → F) =ᵐ[μ.restrict Ω] 0 := by
    filter_upwards [WkpSpace.coeFn_derivLp 1 hk u, Lp.coeFn_zero
      (FrobeniusMultilinear E F 1) p (μ.restrict Ω)] with x h1 h2
    rw [hu, h2] at h1
    have h3 : weakIteratedFDeriv μ Ω 1 (u : E → F) x = 0 := by
      rw [← FrobeniusMultilinear.ofFrobenius_toFrobenius (weakIteratedFDeriv μ Ω 1 _ x), ← h1]
      rfl
    simp [weakFDeriv, h3]
  exact exists_ae_eq_const_of_hasWeakFDeriv_zero hΩ
    ((u.memWkp.hasWeakFDeriv_weakFDeriv hk).congr_ae (ae_eq_refl _) hD)

end Space

end PDEResLib
