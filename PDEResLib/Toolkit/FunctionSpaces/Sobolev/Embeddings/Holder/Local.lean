import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# Local Hölder estimates for `W^{1,p}(Ω; F)`, `p > n`, on an arbitrary open set

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `Ω ⊆ E` open (no boundedness or regularity) and `F` a real Banach space. Every
`f ∈ W^{1,p}(Ω; F)` with `n < p ≤ ∞`, `1 ≤ p`, has a representative `g` which is continuous on `Ω`.
For `p < ∞`, every such representative satisfies Morrey's local estimates on balls inside `Ω`, with
the constants of the whole-space inequality:

* `μ(B(x, r))^{1/p} ‖g x‖ ≤ ‖f‖_{Lᵖ(B(x, r))} + r (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(B(x, r))}` if
  `B̄(x, r) ⊆ Ω`;
* `‖g x - g y‖ ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖x - y‖^{1 - n/p} ‖Df‖_{Lᵖ(B)}`, where `B` is the
  ball of radius `‖x - y‖` around the midpoint of `x` and `y`, if `B̄ ⊆ Ω`.

Here `Df = weakFDeriv μ Ω f` is measured pointwise in the operator norm.

## Main results

* `PDEResLib.MemWkp.exists_memWkp_top_eqOn`: localization. Near a compact `K ⊆ Ω`, `f` agrees
  with a function of `W^{1,p}(E; F)` whose weak differential agrees a.e. with that of `f`.
* `PDEResLib.MemWkp.exists_continuousOn_ae_eq`: the representative continuous on `Ω`
  (`n < p ≤ ∞`).
* `PDEResLib.MemWkp.enorm_sub_le_of_closedBall_subset`: the local Hölder estimate.
* `PDEResLib.MemWkp.measure_ball_rpow_mul_enorm_le_of_closedBall_subset`: the local sup bound.

## Implementation notes

The function `f` is multiplied by a smooth cutoff `χ` which equals `1` near the compact set
`K` and is supported in `Ω`; the extension by zero of `χ f` lies in `W^{1,p}(E; F)`
(`PDEResLib.MemWkp.memWkp_indicator_contDiffOn_smul`), and the whole-space Morrey inequality
(`PDEResLib.MemWkp.exists_continuous_ae_eq_estimates`) applies to it. Continuous functions which
agree a.e. on an open set agree everywhere on it (`MeasureTheory.Measure.eqOn_open_of_ae_eq`),
which patches the local representatives together and identifies them with any given
representative continuous on `Ω`. For `p = ∞` the exponent is first lowered to some finite
`q > n` on small balls (`PDEResLib.MemWkp.mono_exponent`).
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {f : E → F}

/-- **Localization of `W^{1,p}(Ω; F)`**: near a compact set `K ⊆ Ω`, `f ∈ W^{1,p}(Ω; F)` agrees
with a function `f'` of `W^{1,p}(E; F)` (the extension by zero of `χ f` for a cutoff `χ`), and the
weak differentials agree a.e. there. -/
theorem MemWkp.exists_memWkp_top_eqOn (hf : MemWkp μ Ω p 1 f) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ U : Opens E, K ⊆ U ∧ (U : Set E) ⊆ Ω ∧ ∃ f' : E → F, MemWkp μ ⊤ p 1 f' ∧
      EqOn f' f U ∧ weakFDeriv μ ⊤ f' =ᵐ[μ.restrict U] weakFDeriv μ Ω f := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset hK.cthickening Ω.isOpen hδΩ
  set U : Opens E := ⟨thickening δ K, isOpen_thickening⟩
  have hUΩ : (U : Set E) ⊆ Ω := (thickening_subset_cthickening δ K).trans hδΩ
  have hUle : U ≤ Ω := hUΩ
  set f' : E → F := (Ω : Set E).indicator fun x ↦ χ x • f x
  have hf' : MemWkp μ ⊤ p 1 f' :=
    hf.memWkp_indicator_contDiffOn_smul (hχ.of_le (by exact_mod_cast le_top)).contDiffOn hχc
      hχΩ ⊤
  have heq : EqOn f' f U := fun x hx ↦ by
    simp only [f', indicator_of_mem (hUΩ hx),
      hχ1 (thickening_subset_cthickening δ K hx), Pi.one_apply, one_smul]
  refine ⟨U, self_subset_thickening hδ K, hUΩ, f', hf', heq, ?_⟩
  have h1 : HasWeakFDeriv μ U f' (weakFDeriv μ ⊤ f') :=
    (hf'.hasWeakFDeriv_weakFDeriv le_rfl).mono le_top
  have h2 : HasWeakFDeriv μ U f' (weakFDeriv μ Ω f) :=
    ((hf.hasWeakFDeriv_weakFDeriv le_rfl).mono hUle).congr_ae
      ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦ (heq hx).symm)
      EventuallyEq.rfl
  exact h1.ae_eq h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The endpoints of a segment lie in the closed ball of radius `‖x - y‖` around its midpoint. -/
theorem mem_closedBall_midpoint_left (x y : E) : x ∈ closedBall (midpoint ℝ x y) ‖x - y‖ := by
  rw [mem_closedBall, dist_left_midpoint, Real.norm_two, dist_eq_norm]
  have := norm_nonneg (x - y)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The endpoints of a segment lie in the closed ball of radius `‖x - y‖` around its midpoint. -/
theorem mem_closedBall_midpoint_right (x y : E) : y ∈ closedBall (midpoint ℝ x y) ‖x - y‖ := by
  rw [midpoint_comm, norm_sub_rev]
  exact mem_closedBall_midpoint_left y x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
omit [μ.IsAddHaarMeasure] in
/-- A representative `g` continuous on `Ω` agrees on the localizing open set `U` with the
continuous representative `h` of the localized function. -/
private theorem eqOn_of_localize [μ.IsOpenPosMeasure]
    {g h f' : E → F} {U : Opens E} (hUΩ : (U : Set E) ⊆ Ω)
    (hgc : ContinuousOn g Ω) (hgf : g =ᵐ[μ.restrict Ω] f) (hhc : Continuous h)
    (hhf : h =ᵐ[μ] f') (heq : EqOn f' f U) : EqOn h g U := by
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ U.isOpen hhc.continuousOn (hgc.mono hUΩ)
  filter_upwards [ae_restrict_of_ae hhf, ae_restrict_mem U.isOpen.measurableSet,
    ae_restrict_of_ae_restrict_of_subset hUΩ hgf] with x hx hxU hgx
  rw [hx, heq hxU, hgx]

/-- **Local Morrey estimate on `W^{1,p}(Ω; F)`**, any open `Ω`, `n < p < ∞`, `1 ≤ p`: every
representative `g` continuous on `Ω` satisfies
`‖g x - g y‖ ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖x - y‖^{1 - n/p} ‖Df‖_{Lᵖ(B)}`,
`B = B(midpoint x y, ‖x - y‖)`, whenever `B̄ ⊆ Ω`. -/
theorem MemWkp.enorm_sub_le_of_closedBall_subset (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hpt : p ≠ ⊤) (hnp : (finrank ℝ E : ℝ≥0∞) < p) {g : E → F} (hgc : ContinuousOn g Ω)
    (hgf : g =ᵐ[μ.restrict Ω] f) {x y : E}
    (hxy : closedBall (midpoint ℝ x y) ‖x - y‖ ⊆ Ω) :
    ‖g x - g y‖ₑ ≤ 3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
      ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
        ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E / p.toReal)) *
          eLpNorm (weakFDeriv μ Ω f) p (μ.restrict (ball (midpoint ℝ x y) ‖x - y‖)) := by
  obtain ⟨U, hKU, hUΩ, f', hf', heq, hD⟩ :=
    hf.exists_memWkp_top_eqOn (isCompact_closedBall _ _) hxy
  obtain ⟨h, hhc, hhf, -, hhol⟩ := hf'.exists_continuous_ae_eq_estimates hp1 hpt hnp
  have hhg := eqOn_of_localize hUΩ hgc hgf hhc hhf heq
  have hB : ball (midpoint ℝ x y) ‖x - y‖ ⊆ U := ball_subset_closedBall.trans hKU
  rw [← hhg (hKU (mem_closedBall_midpoint_left x y)),
    ← hhg (hKU (mem_closedBall_midpoint_right x y)),
    ← eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hB hD)]
  exact hhol x y

/-- **Local sup bound on `W^{1,p}(Ω; F)`**, any open `Ω`, `n < p < ∞`, `1 ≤ p`: every
representative `g` continuous on `Ω` satisfies
`μ(B(x, r))^{1/p} ‖g x‖ ≤ ‖f‖_{Lᵖ(B(x, r))} + r (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(B(x, r))}` whenever
`B̄(x, r) ⊆ Ω`. -/
theorem MemWkp.measure_ball_rpow_mul_enorm_le_of_closedBall_subset (hf : MemWkp μ Ω p 1 f)
    (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) (hnp : (finrank ℝ E : ℝ≥0∞) < p) {g : E → F}
    (hgc : ContinuousOn g Ω) (hgf : g =ᵐ[μ.restrict Ω] f) {x : E} {r : ℝ} (hr : 0 < r)
    (hxr : closedBall x r ⊆ Ω) :
    μ (ball x r) ^ (1 / p.toReal) * ‖g x‖ₑ ≤ eLpNorm f p (μ.restrict (ball x r)) +
      ENNReal.ofReal r * ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
        eLpNorm (weakFDeriv μ Ω f) p (μ.restrict (ball x r)) := by
  obtain ⟨U, hKU, hUΩ, f', hf', heq, hD⟩ :=
    hf.exists_memWkp_top_eqOn (isCompact_closedBall _ _) hxr
  obtain ⟨h, hhc, hhf, hsup, -⟩ := hf'.exists_continuous_ae_eq_estimates hp1 hpt hnp
  have hhg := eqOn_of_localize hUΩ hgc hgf hhc hhf heq
  have hB : ball x r ⊆ U := ball_subset_closedBall.trans hKU
  have hf'f : f' =ᵐ[μ.restrict (ball x r)] f :=
    (ae_restrict_mem measurableSet_ball).mono fun z hz ↦ heq (hB hz)
  rw [← hhg (hKU (mem_closedBall_self hr.le)), ← eLpNorm_congr_ae hf'f,
    ← eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hB hD)]
  exact hsup x r hr

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Local-to-global for a.e. properties**: a property which holds a.e. on a ball around every
point of an open set `Ω` holds a.e. on `Ω` (Lindelöf). -/
theorem ae_restrict_of_forall_exists_ball {P : E → Prop}
    (h : ∀ z ∈ Ω, ∃ r > 0, ∀ᵐ x ∂μ.restrict (ball z r), P x) : ∀ᵐ x ∂μ.restrict Ω, P x := by
  choose! r hr hP using h
  obtain ⟨t, htΩ, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun z ↦ ball z (r z)) (s := (Ω : Set E))
    (fun z hz ↦ mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (hr z hz)))
  exact ae_restrict_of_ae_restrict_of_subset hcover
    ((ae_restrict_biUnion_iff _ htc _).2 fun z hz ↦ hP z (htΩ hz))

/-- Near every point of `Ω`, `f ∈ W^{1,p}(Ω; F)` (`n < p ≤ ∞`, `1 ≤ p`) agrees a.e. with a
continuous function. -/
private theorem MemWkp.exists_ball_continuous_ae_eq (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) {z : E} (hz : z ∈ Ω) :
    ∃ ρ > 0, ball z ρ ⊆ Ω ∧ ∃ h : E → F, Continuous h ∧ h =ᵐ[μ.restrict (ball z ρ)] f := by
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hz)
  set B : Opens E := ⟨ball z r, isOpen_ball⟩
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hrΩ
  -- a finite exponent `n < q ≤ p`
  obtain ⟨q, hq1, hqt, hnq, hqp⟩ : ∃ q : ℝ≥0∞, 1 ≤ q ∧ q ≠ ⊤ ∧
      (finrank ℝ E : ℝ≥0∞) < q ∧ q ≤ p := by
    by_cases hpt : p = ⊤
    · refine ⟨finrank ℝ E + 1, le_add_self, by simp, ?_, by simp [hpt]⟩
      exact ENNReal.lt_add_right (by simp) one_ne_zero
    · exact ⟨p, hp1, hpt, hnp, le_rfl⟩
  have hfB : MemWkp μ B q 1 f := (hf.mono_set hBΩ).mono_exponent hqp measure_ball_lt_top.ne
  obtain ⟨U, hKU, hUB, f', hf', heq, -⟩ :=
    hfB.exists_memWkp_top_eqOn (K := closedBall z (r / 2)) (isCompact_closedBall _ _)
      (closedBall_subset_ball (by linarith))
  obtain ⟨h, hhc, hhf, -⟩ := hf'.exists_continuous_ae_eq_estimates hq1 hqt hnq
  have hsub : ball z (r / 2) ⊆ U := ball_subset_closedBall.trans hKU
  refine ⟨r / 2, by positivity, hsub.trans (hUB.trans hBΩ), h, hhc, ?_⟩
  filter_upwards [ae_restrict_of_ae hhf, ae_restrict_mem measurableSet_ball] with x hx hxB
  rw [hx, heq (hsub hxB)]

/-- **Continuous representative on `Ω`**: every `f ∈ W^{1,p}(Ω; F)`, `n < p ≤ ∞`, `1 ≤ p`, any
open `Ω`, agrees a.e. on `Ω` with a function continuous on `Ω`. -/
theorem MemWkp.exists_continuousOn_ae_eq (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ g : E → F, ContinuousOn g Ω ∧ g =ᵐ[μ.restrict Ω] f := by
  have key : ∀ z : E, ∃ ρ : ℝ, ∃ h : E → F, z ∈ Ω → 0 < ρ ∧ ball z ρ ⊆ Ω ∧ Continuous h ∧
      h =ᵐ[μ.restrict (ball z ρ)] f := fun z ↦ by
    by_cases hz : z ∈ Ω
    · obtain ⟨ρ, hρ, hρΩ, h, hh, hhf⟩ := hf.exists_ball_continuous_ae_eq hp1 hnp hz
      exact ⟨ρ, h, fun _ ↦ ⟨hρ, hρΩ, hh, hhf⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hz⟩
  choose ρ h hρh using key
  set g : E → F := fun x ↦ h x x
  -- `g` agrees with `h z` on `B(z, ρ z)`
  have hgh : ∀ z ∈ Ω, EqOn g (h z) (ball z (ρ z)) := by
    intro z hz x hx
    obtain ⟨-, hzΩ, hzc, hzf⟩ := hρh z hz
    obtain ⟨hx0, -, hxc, hxf⟩ := hρh x (hzΩ hx)
    have hW : IsOpen (ball z (ρ z) ∩ ball x (ρ x)) := isOpen_ball.inter isOpen_ball
    refine (Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hW hxc.continuousOn hzc.continuousOn)
      ⟨hx, mem_ball_self hx0⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hzf,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hxf] with y hy1 hy2
    rw [hy1, hy2]
  refine ⟨g, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨hz0, -, hzc, -⟩ := hρh z hz
    refine (hzc.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hz0)] with x hx
    exact (hgh z hz hx).symm
  · refine ae_restrict_of_forall_exists_ball fun z hz ↦ ⟨ρ z, (hρh z hz).1, ?_⟩
    filter_upwards [(hρh z hz).2.2.2, ae_restrict_mem measurableSet_ball] with x hx hxB
    rw [hgh z hz hxB, hx]

end PDEResLib
