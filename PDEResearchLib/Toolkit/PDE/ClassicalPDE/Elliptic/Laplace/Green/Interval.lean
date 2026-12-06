import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.Examples
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic

/-!
# Green's first identity with Dirichlet data on a bounded interval

Let `E` be a one-dimensional real inner product space and `Δ` Mathlib's Laplacian. A bounded,
open, connected subset of `E` is a ball, so Green's first identity on balls
(`HasCkBoundary.setIntegral_mul_laplacian_add_inner_gradient_eq`) gives, for `w` of class `C²`
near `closure Ω` with `w = 0` on `∂Ω`,

    `∫_Ω w Δw = −∫_Ω ‖∇w‖²`

without any boundary-regularity hypothesis
(`integral_mul_laplacian_of_dirichlet_of_finrank_eq_one`).
This is the one-dimensional case of the energy identity behind the uniqueness of Dirichlet
problems.

## Main results

* `IsOpen.eq_Ioo_sInf_sSup`: a nonempty bounded open preconnected subset of `ℝ` is the open
  interval `(inf s, sup s)`;
* `PDEResLib.Laplace.exists_eq_ball_of_finrank_eq_one`: a nonempty bounded open connected subset of
  a one-dimensional space is a ball;
* `PDEResLib.Laplace.integral_mul_laplacian_of_dirichlet_of_finrank_eq_one`.
-/

open MeasureTheory Set Metric Module Bornology InnerProductSpace Filter
open scoped RealInnerProductSpace Laplacian

/-- A nonempty, bounded, open, preconnected subset of `ℝ` is the open interval
`(inf s, sup s)`. -/
theorem IsOpen.eq_Ioo_sInf_sSup {s : Set ℝ} (ho : IsOpen s) (hc : IsPreconnected s)
    (hb : IsBounded s) (hne : s.Nonempty) : s = Ioo (sInf s) (sSup s) := by
  refine Subset.antisymm (fun y hy => ?_) (IsConnected.Ioo_csInf_csSup_subset ⟨hne, hc⟩
    hb.bddBelow hb.bddAbove)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho y hy
  have h1 : y - ε / 2 ∈ s := hball (by
    rw [mem_ball, Real.dist_eq, show y - ε / 2 - y = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by positivity)]
    linarith)
  have h2 : y + ε / 2 ∈ s := hball (by
    rw [mem_ball, Real.dist_eq, show y + ε / 2 - y = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith)
  exact ⟨lt_of_le_of_lt (csInf_le hb.bddBelow h1) (by linarith),
    lt_of_lt_of_le (by linarith) (le_csSup hb.bddAbove h2)⟩

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bounded open connected subsets of a line are balls.** -/
theorem exists_eq_ball_of_finrank_eq_one (hE : finrank ℝ E = 1) {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hconn : IsConnected Ω) : ∃ c : E, ∃ r : ℝ, 0 < r ∧ Ω = ball c r := by
  let e : E ≃ₗᵢ[ℝ] ℝ := ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).repr.trans
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  have hΩ'o : IsOpen (e '' Ω) := e.toHomeomorph.isOpenMap Ω hΩ
  have hΩ'c : IsPreconnected (e '' Ω) := (hconn.image e e.continuous.continuousOn).isPreconnected
  have hΩ'b : IsBounded (e '' Ω) := e.isometry.lipschitz.isBounded_image hb
  have hΩ'ne : (e '' Ω).Nonempty := hconn.nonempty.image e
  have hΩ'eq := IsOpen.eq_Ioo_sInf_sSup hΩ'o hΩ'c hΩ'b hΩ'ne
  set a := sInf (e '' Ω)
  set b := sSup (e '' Ω)
  have hab : a < b := by
    obtain ⟨y, hy⟩ := hΩ'ne
    rw [hΩ'eq] at hy
    exact hy.1.trans hy.2
  refine ⟨e.symm ((a + b) / 2), (b - a) / 2, by linarith, ?_⟩
  have hball : e '' Ω = ball ((a + b) / 2) ((b - a) / 2) := by
    rw [hΩ'eq, Real.ball_eq_Ioo]
    congr 1 <;> ring
  calc Ω = e.symm '' (e '' Ω) := by simp [image_image]
    _ = e.symm '' ball ((a + b) / 2) ((b - a) / 2) := by rw [hball]
    _ = ball (e.symm ((a + b) / 2)) ((b - a) / 2) := e.symm.toIsometryEquiv.image_ball _ _

variable [MeasurableSpace E] [BorelSpace E]

/-- **Green's first identity with Dirichlet data on a bounded interval**: in a one-dimensional
space, for `Ω` bounded, open and connected, `w ∈ C²(O)` on an open `O ⊇ closure Ω` and `w = 0`
on `∂Ω`, `∫_Ω w Δw = −∫_Ω ‖∇w‖²`. -/
theorem integral_mul_laplacian_of_dirichlet_of_finrank_eq_one (hE : finrank ℝ E = 1)
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hconn : IsConnected Ω) {O : Set E}
    (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {w : E → ℝ} (hw : ContDiffOn ℝ 2 w O)
    (hbc : ∀ x ∈ frontier Ω, w x = 0) :
    ∫ x in Ω, w x * Δ w x = -∫ x in Ω, ‖gradient w x‖ ^ 2 := by
  obtain ⟨c, r, -, rfl⟩ := exists_eq_ball_of_finrank_eq_one hE hΩ hb hconn
  have hG := (hasCkBoundary_ball c r 1).setIntegral_mul_laplacian_add_inner_gradient_eq
    isBounded_ball hO hΩO (hw.of_le (by norm_num)) hw
  have hR : ∫ x, w x * ⟪gradient w x, outwardNormal (ball c r) x⟫
      ∂boundaryMeasure (ball c r) = 0 :=
    integral_eq_zero_of_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx => by
      simp only [Pi.zero_apply, hbc x hx, zero_mul])
  have hgrad : ContinuousOn (gradient w) O :=
    (toDual ℝ E).symm.continuous.comp_continuousOn
      (hw.continuousOn_fderiv_of_isOpen hO (by norm_num))
  have hint : ∀ {f : E → ℝ}, ContinuousOn f O → IntegrableOn f (ball c r) := fun hf =>
    ((hf.mono hΩO).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have h1 : IntegrableOn (fun x => w x * Δ w x) (ball c r) :=
    hint (hw.continuousOn.mul (hw.continuousOn_laplacian hO))
  rw [hR, integral_add h1 (hint (hgrad.inner hgrad))] at hG
  have hnorm : ∫ x in ball c r, ⟪gradient w x, gradient w x⟫ =
      ∫ x in ball c r, ‖gradient w x‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun x _ => real_inner_self_eq_norm_sq _
  rw [hnorm] at hG
  linarith

end PDEResLib.Laplace
