import Mathlib
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.Calculus.Library.BoundaryGeometry
import PDEResLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResLib.Toolkit.Calculus.Library.Divergence
import PDEResLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResLib.Toolkit.Calculus.Library.InteriorCutoffs
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus
import PDEResLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.Library.SphereSurfaceMeasure
import PDEResLib.Toolkit.Calculus.DivergenceTheorem.Library.C1DomainGeometry

/-! ## L48: The divergence theorem on bounded `C¹` domains -/

/-!
# The divergence theorem on bounded `C¹` domains

On the Library's model `EN m = ℝᵐ × ℝ` of `ℝᵐ⁺¹` (L4), for a bounded open set with `C¹` boundary
(`HasC1Boundary`, L4) and an outward unit normal field (`OutwardNormal.IsOutwardNormal`, L41), the
surface measure on `∂Ω` is Mathlib's Euclidean Hausdorff measure `μHE[m]` restricted to
`frontier Ω`.

On the canonical carrier `EuclideanSpace ℝ (Fin n)`, `n ≥ 2`, with Mathlib's `Δ`, `fderiv` and
`Library.divergence`: Gauss' theorem for the Laplacian on a ball
(`Library.integral_sphere_fderiv_eq_integral_laplacian`) and the divergence theorem on a spherical
annulus (`Library.integral_divergence_annulus`).
-/

namespace Library

section
open Set MeasureTheory
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

/-- [tbnode: ref:34aea2fec8da36eea4a05510] **The divergence theorem** (directional form): let `Ω ⊆ ℝᵐ⁺¹ = EN m` (`m ≥ 1`) be open and
bounded with `C¹` boundary and outward unit normal field `ν`, and let `u` be `C¹` on an open
`O ⊇ Ω̄`. Then for every direction `w`,
`∫_Ω Du(x)·w dx = ∫_{∂Ω} u ⟪ν, w⟫ dS` with `dS = μHE[m]` on `frontier Ω`.
Taking `u = Fᵢ`, `w = eᵢ` and summing gives the flux form `∫_Ω div F = ∫_{∂Ω} F·ν dS`.
Reuse rationale: Mathlib has no divergence theorem on curved domains; every Green identity,
representation formula and boundary-flux argument on `C¹`/smooth domains starts here (trace theorems
on smooth domains need it as well).
Reference: `GeneralizedDivergenceStandalone.divergence_theorem`
(`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`, lines
4386–4405).
[uses: Library.GeneralizedDivergenceStandalone.HasC1Boundary,
Library.OutwardNormal.IsOutwardNormal, Library.GeneralizedDivergenceStandalone.divergence_theorem_ref] -/
theorem divergence_theorem (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 1 u O) {ν : EN m → EN m}
    (hν : OutwardNormal.IsOutwardNormal Ω ν) (w : EN m) :
    ∫ x in Ω, fderiv ℝ u x w = ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m] :=
  divergence_theorem_ref hm hΩ hb hC1 hO hΩO hu hν w

end GeneralizedDivergenceStandalone

end

section
open Set MeasureTheory
open scoped RealInnerProductSpace Laplacian

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- [tbnode: ref:c06b1cca4759ece3f772c867] **Green's first identity**: let `Ω ⊆ ℝᵐ⁺¹ = EN m`
(`m ≥ 1`) be open and bounded with `C¹` boundary and outward unit normal field `ν`, `O ⊇ Ω̄` open,
`u ∈ C¹(O)` and `v ∈ C²(O)`. Then
`∫_Ω (u Δv + ⟪∇u, ∇v⟫) dx = ∫_{∂Ω} u ∂_νv dS`, with `dS = μHE[m]` on `frontier Ω`.
Reference: `GeneralizedDivergenceStandalone.green_first_identity`
(`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`, lines
4734–4761).
[uses: Library.GeneralizedDivergenceStandalone.green_first_identity,
Library.Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib] -/
theorem green_first_identity_of_isOutwardNormal (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u v : EN m → ℝ} (hu : ContDiffOn ℝ 1 u O) (hv : ContDiffOn ℝ 2 v O)
    (hν : OutwardNormal.IsOutwardNormal Ω ν) :
    ∫ x in Ω, (u x * Δ v x + ⟪gradient u x, gradient v x⟫)
      = ∫ x in frontier Ω, u x * ⟪gradient v x, ν x⟫ ∂μHE[m] := by
  simpa only [Library.Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib] using
    green_first_identity hm hΩ hb hC1 hO hΩO hu hv hν

end GeneralizedDivergenceStandalone

end

section
open Set MeasureTheory

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

/-- [tbnode: ref:4544de0d1b69c33ea2bb3e62] **The outward unit normal of a `C¹` domain is continuous on the boundary**: if `Ω ⊆ EN m` is
open with `C¹` boundary and `ν` is an outward unit normal field on `∂Ω`, then `ν` is continuous
on `frontier Ω`.
Reference: `GeneralizedDivergenceStandalone.continuousOn_of_isOutwardNormal`
(`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`,
lines 4062–4083).
[uses: Library.GeneralizedDivergenceStandalone.IsOutwardNormalAt_ref.eq_chart_normal,
Library.GeneralizedDivergenceStandalone.continuous_chartNormalField] -/
theorem continuousOn_of_isOutwardNormal {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (hC1 : HasC1Boundary Ω) {ν : EN m → EN m} (hν : OutwardNormal.IsOutwardNormal Ω ν) :
    ContinuousOn ν (frontier Ω) := by
  intro x hx
  obtain ⟨c, hc⟩ := hC1 x hx
  have h_eq_on : ∀ y ∈ frontier Ω ∩ c.U, ν y = chartNormalField c y := by
    rintro y ⟨hy_front, hyU⟩
    have hmem : y ∈ frontier Ω ∩ c.U := ⟨hy_front, hyU⟩
    rw [c.frontier_inter_U hΩ] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem
    obtain ⟨z, hz, rfl⟩ := hp
    have hcf : chartNormalField c (c.T (graphMap c.g z)) =
        c.T.linearIsometryEquiv (unitNormal c.g z) := by
      rw [chartNormalField, c.T.symm_apply_apply]
      simp
    rw [hcf, ← IsOutwardNormalAt_ref.eq_chart_normal c hz (hν _ hy_front)]
  have h_eq : ν =ᶠ[nhdsWithin x (frontier Ω)] chartNormalField c := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [c.isOpen_U.mem_nhds hc] with y hyU hy_front
    exact h_eq_on y ⟨hy_front, hyU⟩
  exact (continuous_chartNormalField c).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    h_eq (h_eq_on x ⟨hx, hc⟩)

end GeneralizedDivergenceStandalone

end

section
open Set MeasureTheory
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

namespace BallND

/-- [tbnode: ref:d9d31cb858447f1653e86ff4] **Divergence theorem on an annulus** in
`ℝⁿ = EN m`, `n = m + 1 ≥ 2`: if `0 < ε < R` and `F` is a `C¹` vector field on an open set
`O ⊇ B̄(x₀,R) ∖ B(x₀,ε)`, then
`∫_{B(x₀,R) ∖ B̄(x₀,ε)} div F = ∫_{∂B(x₀,R)} ⟪F, (y − x₀)/R⟫ dS − ∫_{∂B(x₀,ε)} ⟪F, (y − x₀)/ε⟫ dS`.
Source: `PDE/Basics/Laplace/GradientRepresentationND.lean`, lines 223–291.
[uses: Library.GeneralizedDivergenceStandalone.BallND.divergence_theorem_ball_vector_field,
Library.GeneralizedDivergenceStandalone.continuousOn_div] -/
theorem divergence_theorem_annulus (hm : 0 < m) (x₀ : EN m) {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {O : Set (EN m)} (hO : IsOpen O) (hO' : Metric.closedBall x₀ R \ Metric.ball x₀ ε ⊆ O)
    {F : EN m → EN m} (hF : ContDiffOn ℝ 1 F O) :
    ∫ y in Metric.ball x₀ R \ Metric.closedBall x₀ ε, div F y =
      (∫ y in Metric.sphere x₀ R, ⟪F y, (1 / R) • (y - x₀)⟫ ∂μHE[m]) -
        ∫ y in Metric.sphere x₀ ε, ⟪F y, (1 / ε) • (y - x₀)⟫ ∂μHE[m] := by
  -- Reference proof (`Laplace.GradientRepresentationND.divergence_theorem_annulus`): cut `F` off
  -- near the centre and subtract the ball divergence theorems for `B(x₀,R)` and `B(x₀,ε)`.
  have hR : 0 < R := hε.trans hεR
  obtain ⟨ε', hε', hε'ε, hO''⟩ : ∃ ε', 0 < ε' ∧ ε' < ε ∧
      Metric.closedBall x₀ R \ Metric.ball x₀ ε' ⊆ O := by
    have hK : IsCompact (Metric.closedBall x₀ R \ Metric.ball x₀ ε) :=
      (isCompact_closedBall x₀ R).diff Metric.isOpen_ball
    obtain ⟨δ, hδ, hδO⟩ := hK.exists_thickening_subset_open hO hO'
    refine ⟨ε - min δ ε / 2, by
      have := min_le_right δ ε; linarith, by
      have := lt_min hδ hε; linarith, ?_⟩
    intro y hy
    obtain ⟨hyR, hyε'⟩ := hy
    rw [Metric.mem_ball, not_lt] at hyε'
    by_cases hyε : ε ≤ dist y x₀
    · exact hO' ⟨hyR, by rw [Metric.mem_ball, not_lt]; exact hyε⟩
    · push_neg at hyε
      apply hδO
      rw [Metric.mem_thickening_iff]
      have hr : 0 < ‖y - x₀‖ := by
        rw [← dist_eq_norm]
        have := min_le_right δ ε
        linarith
      refine ⟨x₀ + (ε / ‖y - x₀‖) • (y - x₀), ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div,
          Real.norm_of_nonneg hε.le, norm_norm, div_mul_cancel₀ _ hr.ne']
        exact hεR.le
      · rw [Metric.mem_ball, not_lt, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div,
          Real.norm_of_nonneg hε.le, norm_norm, div_mul_cancel₀ _ hr.ne']
      · rw [dist_eq_norm]
        have : y - (x₀ + (ε / ‖y - x₀‖) • (y - x₀)) = (1 - ε / ‖y - x₀‖) • (y - x₀) := by
          rw [sub_smul, one_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos, neg_sub, sub_mul,
          div_mul_cancel₀ _ hr.ne', one_mul]
        · rw [dist_eq_norm] at hyε'
          have := min_le_left δ ε
          linarith
        · rw [sub_nonpos, le_div_iff₀ hr, one_mul, ← dist_eq_norm]
          exact hyε.le
  -- the cutoff
  let φ : ContDiffBump x₀ := ⟨ε', ε, hε', hε'ε⟩
  set G : EN m → EN m := fun y => (1 - φ y) • F y with hGdef
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff
  have hG_eq : ∀ y, ε ≤ dist y x₀ → G y = F y := by
    intro y hy
    have : φ y = 0 := φ.zero_of_le_dist hy
    simp only [hGdef, this, sub_zero, one_smul]
  set O' : Set (EN m) := O ∪ Metric.ball x₀ ε' with hO'def
  have hO'open : IsOpen O' := hO.union Metric.isOpen_ball
  have hclO' : Metric.closedBall x₀ R ⊆ O' := by
    intro y hy
    by_cases h : y ∈ Metric.ball x₀ ε'
    · exact Or.inr h
    · exact Or.inl (hO'' ⟨hy, h⟩)
  have hG : ContDiffOn ℝ 1 G O' := by
    refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨O, hO, hy, ((contDiff_const.sub hφ1).contDiffOn.smul hF).mono inter_subset_right⟩
    · refine ⟨Metric.ball x₀ ε', Metric.isOpen_ball, hy, ?_⟩
      refine (contDiffOn_const (c := (0 : EN m))).congr fun z hz => ?_
      have : φ z = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz.2)
      simp only [hGdef, this, sub_self, zero_smul]
  -- the two ball divergence theorems
  have hdivR := divergence_theorem_ball_vector_field hm x₀ hR hO'open hclO' hG
  have hdivε := divergence_theorem_ball_vector_field hm x₀ hε hO'open
    ((Metric.closedBall_subset_closedBall hεR.le).trans hclO') hG
  have hRflux : ∫ y in Metric.sphere x₀ R, ⟪G y, (1 / R) • (y - x₀)⟫ ∂μHE[m]
      = ∫ y in Metric.sphere x₀ R, ⟪F y, (1 / R) • (y - x₀)⟫ ∂μHE[m] := by
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun y hy => ?_
    rw [hG_eq y (by rw [Metric.mem_sphere.mp hy]; exact hεR.le)]
  have hεflux : ∫ y in Metric.sphere x₀ ε, ⟪G y, (1 / ε) • (y - x₀)⟫ ∂μHE[m]
      = ∫ y in Metric.sphere x₀ ε, ⟪F y, (1 / ε) • (y - x₀)⟫ ∂μHE[m] := by
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun y hy => ?_
    rw [hG_eq y (by rw [Metric.mem_sphere.mp hy])]
  -- integrability of `div G` on the big ball
  have hint : IntegrableOn (div G) (Metric.ball x₀ R) volume := by
    refine integrableOn_of_continuousOn Metric.isBounded_ball ?_ (continuousOn_div hO'open hG)
    rw [closure_ball x₀ hR.ne']
    exact hclO'
  have hae : (Metric.closedBall x₀ ε : Set (EN m)) =ᵐ[volume] Metric.ball x₀ ε := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Metric.closedBall_sdiff_ball]
      exact Measure.addHaar_sphere volume x₀ ε
    · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  -- `∫_{B_R \ B̄_ε} div G = ∫_{B_R} div G − ∫_{B_ε} div G`
  have hsplit : ∫ y in Metric.ball x₀ R \ Metric.closedBall x₀ ε, div G y
      = (∫ y in Metric.ball x₀ R, div G y) - ∫ y in Metric.ball x₀ ε, div G y := by
    rw [setIntegral_sdiff measurableSet_closedBall hint (Metric.closedBall_subset_ball hεR)]
    congr 1
    exact setIntegral_congr_set hae
  -- `div G = div F` on the open annulus
  have hdiv_eq : ∫ y in Metric.ball x₀ R \ Metric.closedBall x₀ ε, div G y
      = ∫ y in Metric.ball x₀ R \ Metric.closedBall x₀ ε, div F y := by
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun y hy => ?_
    have hy' : ε < dist y x₀ := by
      have := hy.2
      rw [Metric.mem_closedBall, not_le] at this
      exact this
    have hev : G =ᶠ[nhds y] F := by
      have hopen : IsOpen {z : EN m | ε < dist z x₀} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      exact Filter.eventually_of_mem (hopen.mem_nhds hy') fun z hz => hG_eq z (le_of_lt hz)
    unfold div
    rw [hev.fderiv_eq]
  rw [← hdiv_eq, hsplit, hdivR, hdivε, hRflux, hεflux]

end BallND

end GeneralizedDivergenceStandalone

end

section
open MeasureTheory Metric
open scoped RealInnerProductSpace Laplacian

/-- [tbnode: ref:6f643e0d886315c8bfc3dc94] **Gauss' theorem for the Laplacian on a ball** of
`ℝⁿ`, `n ≥ 2`: if `r > 0` and `u` is `C²` on an open set `O ⊇ B̄(x₀,r)`, then the outward flux of
`∇u` equals the integral of `Δu`:
`∫_{∂B(x₀,r)} Du(y)·(y − x₀)/r dS(y) = ∫_{B(x₀,r)} Δu dy`, `dS = μHE[n − 1]`.
The reference states `n = 3` with derivatives within the closed ball; since `u` is
differentiable on the open `O ⊇ B̄`, those are the full derivatives used here.
Reference: `divergence_theorem_ball` (`PDE/Basics/Laplace/LaplaceMeanValue.lean`, lines 35–46).
[uses: Library.GeneralizedDivergenceStandalone.BallND.integral_laplacian_ball_eq_flux,
Library.GeneralizedDivergenceStandalone.EuclideanModel.enEquiv,
Library.GeneralizedDivergenceStandalone.EuclideanModel.setIntegral_sphere_enEquiv_center,
Library.Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib,
Library.laplacian_comp_linearIsometryEquiv, Library.fderiv_comp_linearIsometryEquiv] -/
theorem integral_sphere_fderiv_eq_integral_laplacian {n : ℕ} (hn : 2 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) (hBO : Metric.closedBall x₀ r ⊆ O) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u O) :
    ∫ y in Metric.sphere x₀ r, fderiv ℝ u y ((1 / r) • (y - x₀))
        ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) =
      ∫ y in Metric.ball x₀ r, Δ u y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  simp only [Nat.add_sub_cancel]
  set e := GeneralizedDivergenceStandalone.EuclideanModel.enEquiv m with he
  set v : GeneralizedDivergenceStandalone.EN m → ℝ := u ∘ e with hv
  have hO' : IsOpen (e ⁻¹' O) := hO.preimage e.continuous
  have hvC : ContDiffOn ℝ 2 v (e ⁻¹' O) :=
    GeneralizedDivergenceStandalone.EuclideanModel.contDiffOn_comp_enEquiv hu
  have hB' : Metric.closedBall (e.symm x₀) r ⊆ e ⁻¹' O := by
    rw [← e.preimage_closedBall x₀ r]
    exact Set.preimage_mono hBO
  have h := GeneralizedDivergenceStandalone.BallND.integral_laplacian_ball_eq_flux hm (e.symm x₀) hr
    hO' hB' hvC
  have hmp : MeasurePreserving e := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hpre : e ⁻¹' Metric.ball x₀ r = Metric.ball (e.symm x₀) r := e.preimage_ball x₀ r
  have hL : ∫ x in Metric.ball (e.symm x₀) r, GeneralizedDivergenceStandalone.laplacian v x =
      ∫ y in Metric.ball x₀ r, Δ u y := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb hemb (fun y => Δ u y) (Metric.ball x₀ r)]
    refine setIntegral_congr_fun (hpre ▸ measurableSet_ball) fun x _ => ?_
    rw [Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib, hv,
      laplacian_comp_linearIsometryEquiv]
  rw [← hL, h, GeneralizedDivergenceStandalone.EuclideanModel.setIntegral_sphere_enEquiv_center]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x _ => ?_
  have hg : gradient v x = (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ v x) := rfl
  rw [hg, InnerProductSpace.toDual_symm_apply, hv, fderiv_comp_linearIsometryEquiv]
  congr 1
  rw [map_smul, map_sub, e.apply_symm_apply]

/-- [tbnode: ref:9d777a47315356cbf1f0ddd0] **Divergence theorem on a spherical annulus** of
`ℝⁿ`, `n ≥ 2`: for `0 < ε < R` and a vector field `F` that is `C¹` on an open set `O` containing
the closed annulus `{ε ≤ |y − x₀| ≤ R}`,
`∫_{ε<|y−x₀|<R} div F dy = ∫_{|y−x₀|=R} F·(y−x₀)/R dS − ∫_{|y−x₀|=ε} F·(y−x₀)/ε dS`,
`dS = μHE[n − 1]`, `div = Library.divergence` (trace of `DF`). The reference states `n = 3`.
Reference: `PDEDomain.divergence_theorem_annulus`
(`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/AnnulusDivergence3D.lean`, lines 38–133).
[uses: Library.GeneralizedDivergenceStandalone.BallND.divergence_theorem_annulus,
Library.divergence, Library.GeneralizedDivergenceStandalone.EuclideanModel.enEquiv,
Library.GeneralizedDivergenceStandalone.EuclideanModel.setIntegral_sphere_enEquiv_center] -/
theorem integral_divergence_annulus {n : ℕ} (hn : 2 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hO' : Metric.closedBall x₀ R \ Metric.ball x₀ ε ⊆ O)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiffOn ℝ 1 F O) :
    ∫ y in Metric.ball x₀ R \ Metric.closedBall x₀ ε, divergence F y =
      (∫ y in Metric.sphere x₀ R, ⟪F y, (1 / R) • (y - x₀)⟫
          ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n)))) -
        ∫ y in Metric.sphere x₀ ε, ⟪F y, (1 / ε) • (y - x₀)⟫
          ∂(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  simp only [Nat.add_sub_cancel]
  set e := GeneralizedDivergenceStandalone.EuclideanModel.enEquiv m with he
  set G : GeneralizedDivergenceStandalone.EN m → GeneralizedDivergenceStandalone.EN m :=
    fun y => e.symm (F (e y)) with hG
  have hOe : IsOpen (e ⁻¹' O) := hO.preimage e.continuous
  have hGC : ContDiffOn ℝ 1 G (e ⁻¹' O) :=
    e.symm.contDiff.comp_contDiffOn (hF.comp e.contDiff.contDiffOn (Set.mapsTo_preimage _ _))
  have hB' : Metric.closedBall (e.symm x₀) R \ Metric.ball (e.symm x₀) ε ⊆ e ⁻¹' O := by
    rw [← e.preimage_closedBall x₀ R, ← e.preimage_ball x₀ ε, ← Set.preimage_sdiff]
    exact Set.preimage_mono hO'
  have h := GeneralizedDivergenceStandalone.BallND.divergence_theorem_annulus hm (e.symm x₀) hε
    hεR hOe hB' hGC
  have hmp : MeasurePreserving e := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hpre : e ⁻¹' (Metric.ball x₀ R \ Metric.closedBall x₀ ε) =
      Metric.ball (e.symm x₀) R \ Metric.closedBall (e.symm x₀) ε := by
    rw [Set.preimage_sdiff, e.preimage_ball, e.preimage_closedBall]
  have hdiv : ∀ y, GeneralizedDivergenceStandalone.div G y = divergence F (e y) := by
    intro y
    have hfd : fderiv ℝ G y = (e.symm.toContinuousLinearEquiv : _ →L[ℝ] _).comp
        ((fderiv ℝ F (e y)).comp (e.toContinuousLinearEquiv : _ →L[ℝ] _)) := by
      have h1 : G = e.symm ∘ (F ∘ e.toContinuousLinearEquiv) := rfl
      rw [h1, LinearIsometryEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
      rfl
    have htr : GeneralizedDivergenceStandalone.div G y =
        LinearMap.trace ℝ (GeneralizedDivergenceStandalone.EN m) (fderiv ℝ G y : GeneralizedDivergenceStandalone.EN m →ₗ[ℝ] GeneralizedDivergenceStandalone.EN m) := by
      rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ _)]
      unfold GeneralizedDivergenceStandalone.div
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm]; rfl
    rw [htr, hfd]
    unfold divergence
    set T := fderiv ℝ F (e y)
    have hc : ((((e.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] _).comp
        (T.comp (e.toContinuousLinearEquiv : _ →L[ℝ] _))) :
          GeneralizedDivergenceStandalone.EN m →L[ℝ] GeneralizedDivergenceStandalone.EN m) :
          GeneralizedDivergenceStandalone.EN m →ₗ[ℝ] GeneralizedDivergenceStandalone.EN m) =
        (e.symm.toLinearEquiv).conj (T : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] _) := by
      ext z; rfl
    rw [hc, LinearMap.trace_conj']
  have hL : ∫ y in Metric.ball (e.symm x₀) R \ Metric.closedBall (e.symm x₀) ε,
      GeneralizedDivergenceStandalone.div G y =
      ∫ y in Metric.ball x₀ R \ Metric.closedBall x₀ ε, divergence F y := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb hemb (fun y => divergence F y)]
    exact setIntegral_congr_fun (hpre ▸ (measurableSet_ball.diff measurableSet_closedBall))
      fun y _ => hdiv y
  rw [← hL, h, GeneralizedDivergenceStandalone.EuclideanModel.setIntegral_sphere_enEquiv_center,
    GeneralizedDivergenceStandalone.EuclideanModel.setIntegral_sphere_enEquiv_center]
  congr 1 <;> refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x _ => ?_ <;>
  · simp only [hG]
    rw [← e.inner_map_map, e.apply_symm_apply, map_smul, map_sub, e.apply_symm_apply]

end

section
open Set MeasureTheory Bornology
open scoped RealInnerProductSpace Laplacian

namespace GeneralizedDivergenceStandalone

end GeneralizedDivergenceStandalone

end

/-! ### The divergence theorem for fields continuous up to the boundary

On a bounded `C¹` domain the divergence theorem holds for `F ∈ C⁰(Ω̄) ∩ C¹(Ω)` with `div F`
bounded on `Ω` (`divergence_theorem_vector_field_of_continuousOn`, by mollification of the field,
`ContinuousBoundary.mollify`), using that the inner boundary strip `{x ∈ Ω | dist(x, Ωᶜ) ≤ ε}` has
volume `O(ε)` (`volume_boundaryStrip_le`). Consequence: Green's first identity for `u ∈ C¹(Ω̄)`,
`v ∈ C¹(Ω̄) ∩ C²(Ω)` with `Δv` bounded (`green_first_identity_of_c1_closure`).
Ported from `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/DivergenceContinuousBoundary.lean`,
`.../DivergenceTheorem/BoundaryStripVolume.lean`, `.../DivergenceTheorem/C1BoundaryQuasiconvex.lean`
and `PDE/Basics/Laplace/RobinUniquenessC1Closure.lean`. -/

section
open MeasureTheory Set Filter Topology Metric Bornology
open scoped RealInnerProductSpace ENNReal Convolution ContDiff

-- instance search for `ContinuousSMul ℝ (EN m)` times out through the product topology
attribute [local instance 2000] IsBoundedSMul.continuousSMul

namespace GeneralizedDivergenceStandalone

/-- The graph function of a chart is Lipschitz on the closed disk of the chart. -/
theorem CylinderChart.exists_lipschitz_bound {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ closedBall (0 : EM m) c.r, ∀ w ∈ closedBall (0 : EM m) c.r,
      |c.g z - c.g w| ≤ L * ‖z - w‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EM m) c.r).exists_bound_of_continuousOn
    (c.hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz w hw => ?_⟩
  have := (convex_closedBall (0 : EM m) c.r).norm_image_sub_le_of_norm_fderiv_le (C := max C 0)
    (fun y _ => (c.hg.differentiable one_ne_zero).differentiableAt)
    (fun y hy => (hC y hy).trans (le_max_left _ _)) hw hz
  simpa [Real.norm_eq_abs] using this

section Strip

variable {m : ℕ} {Ω : Set (EN m)}

/-! ### Open bands below a graph -/

/-- The open band of depth `d` directly below the graph of `g` over the open
disk of radius `r`: `{ξ | ‖ξ'‖ < r ∧ g ξ' - d < ξₙ < g ξ'}`. -/
def graphBelowBand (g : EM m → ℝ) (r d : ℝ) : Set (EN m) :=
  {ξ | ‖horiz ξ‖ < r ∧ g (horiz ξ) - d < vert ξ ∧ vert ξ < g (horiz ξ)}

/-- Ported support lemma (`isOpen_graphBelowBand`). -/
lemma isOpen_graphBelowBand {g : EM m → ℝ} (hg : Continuous g) (r d : ℝ) :
    IsOpen (graphBelowBand g r d) := by
  have h1 : IsOpen {ξ : EN m | ‖horiz ξ‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_horiz) continuous_const
  have h2 : IsOpen {ξ : EN m | g (horiz ξ) - d < vert ξ} :=
    isOpen_lt ((hg.comp continuous_horiz).sub continuous_const) continuous_vert
  have h3 : IsOpen {ξ : EN m | vert ξ < g (horiz ξ)} :=
    isOpen_lt continuous_vert (hg.comp continuous_horiz)
  exact (h1.inter (h2.inter h3))

/-- In product coordinates the band is Mathlib's `regionBetween` of `g - d` and `g`
over the disk. -/
lemma preimage_toLp_graphBelowBand (g : EM m → ℝ) (r d : ℝ) :
    (WithLp.toLp 2 : EM m × ℝ → EN m) ⁻¹' graphBelowBand g r d
      = regionBetween (fun z => g z - d) g (ball (0 : EM m) r) := by
  ext ⟨z, t⟩
  simp [graphBelowBand, regionBetween]

/-- **Volume of a band below a graph** (Fubini): for `g` continuous and `0 ≤ d`,
`volume (graphBelowBand g r d) = d · volume (ball 0 r)`. -/
lemma volume_graphBelowBand {g : EM m → ℝ} (hg : Continuous g) (r : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    volume (graphBelowBand g r d)
      = ENNReal.ofReal (d * (volume (ball (0 : EM m) r)).toReal) := by
  have hmeas : NullMeasurableSet (graphBelowBand g r d) volume :=
    (isOpen_graphBelowBand hg r d).measurableSet.nullMeasurableSet
  rw [← measurePreserving_toLp.measure_preimage hmeas, preimage_toLp_graphBelowBand]
  have hgi : IntegrableOn g (ball (0 : EM m) r) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hfi : IntegrableOn (fun z => g z - d) (ball (0 : EM m) r) volume :=
    hgi.sub (integrableOn_const (measure_ball_lt_top).ne)
  rw [volume_regionBetween_eq_integral hfi hgi measurableSet_ball
    (fun z _ => by simp [hd])]
  congr 1
  have : (g - fun z => g z - d) = fun _ => d := by
    funext z; simp
  rw [this, setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]

/-! ### Rigid motions preserve volume of images -/

/-- Rigid motions preserve the volume of every set (image form). -/
lemma volume_image_rigidMotion (T : EN m ≃ᵃⁱ[ℝ] EN m) (s : Set (EN m)) :
    volume (T '' s) = volume s := by
  have hmp : MeasurePreserving (⇑T.toHomeomorph) volume volume := measurePreserving_rigidMotion T
  have h := T.toHomeomorph.measurableEmbedding.map_apply volume (T '' s)
  rw [hmp.map_eq] at h
  rw [h]
  congr 1
  exact T.injective.preimage_image s

/-! ### The chart-local inclusion -/

/-- **Chart-local band inclusion.**  If `ξ` lies in the chart's subgraph part of the
cylinder and within distance `ε` of a graph point `graphMap c.g z` with `‖z‖ < c.r`, and
`L` is a Lipschitz bound of `c.g` on the closed disk, then `ξ` lies in the open band of
depth `2 (L + 1) ε` below the graph. -/
lemma CylinderChart.mem_graphBelowBand_of_dist_le (c : CylinderChart Ω) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ z ∈ closedBall (0 : EM m) c.r, ∀ w ∈ closedBall (0 : EM m) c.r,
      |c.g z - c.g w| ≤ L * ‖z - w‖)
    {ξ : EN m} (hξ : ξ ∈ subgraphSet c.g ∩ cylinder c.g c.r c.ht)
    {z : EM m} (hz : z ∈ ball (0 : EM m) c.r) {ε : ℝ} (hε : 0 < ε)
    (hd : ‖ξ - graphMap c.g z‖ ≤ ε) :
    ξ ∈ graphBelowBand c.g c.r (2 * (L + 1) * ε) := by
  obtain ⟨hsub, hcyl⟩ := hξ
  have hr : ‖horiz ξ‖ < c.r := hcyl.1
  have hlt : vert ξ < c.g (horiz ξ) := hsub
  have h1 : ‖horiz ξ - z‖ ≤ ε := by
    have := Sobolev.norm_horiz_le (ξ - graphMap c.g z)
    rw [horiz_sub, horiz_graphMap] at this
    exact this.trans hd
  have h2 : |vert ξ - c.g z| ≤ ε := by
    have := Sobolev.abs_vert_le (ξ - graphMap c.g z)
    rw [vert_sub, vert_graphMap] at this
    exact this.trans hd
  have h3 : |c.g (horiz ξ) - c.g z| ≤ L * ε := by
    have := hL (horiz ξ) (ball_subset_closedBall (mem_ball_zero_iff.mpr hr)) z
      (ball_subset_closedBall hz)
    exact this.trans (mul_le_mul_of_nonneg_left h1 hL0)
  refine ⟨hr, ?_, hlt⟩
  have h3' := (abs_le.mp h3).2
  have h2' := (abs_le.mp h2).1
  have hpos : 0 < (L + 1) * ε := by positivity
  linarith

/-! ### The global strip estimate -/

/-- **Volume of the boundary strip of a bounded `C¹` domain is `O(ε)`** (Minkowski-content
bound): there are `C ≥ 0`, `ε₀ > 0` such that for `0 < ε ≤ ε₀`,
`volume {x ∈ Ω | infDist x Ωᶜ ≤ ε} ≤ ENNReal.ofReal (C * ε)`. -/
theorem volume_boundaryStrip_le (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hC1 : HasC1Boundary Ω) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      volume {x ∈ Ω | infDist x Ωᶜ ≤ ε} ≤ ENNReal.ofReal (C * ε) := by
  obtain ⟨N, c, hcover⟩ := exists_finite_chart_cover hb hC1
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_frontier hb)
    (fun i => (c i).isOpen_U) hcover
  choose L hL0 hL using fun i => (c i).exists_lipschitz_bound
  have hΩu : Ω ≠ univ := fun h => NormedSpace.unbounded_univ ℝ (EN m) (h ▸ hb)
  refine ⟨∑ i, 2 * (L i + 1) * (volume (ball (0 : EM m) (c i).r)).toReal, η / 2,
    Finset.sum_nonneg fun i _ => by have := hL0 i; positivity, by positivity, ?_⟩
  intro ε hε hεη
  -- Step 1: the strip is covered by the (moved) chart bands of depth `2 (L i + 1) ε`.
  have hsub : {x ∈ Ω | infDist x Ωᶜ ≤ ε}
      ⊆ ⋃ i, (c i).T '' graphBelowBand (c i).g (c i).r (2 * (L i + 1) * ε) := by
    rintro x ⟨hxΩ, hxd⟩
    obtain ⟨p, hp, hpd⟩ := exists_mem_frontier_infDist_compl_eq_dist hxΩ hΩu
    rw [hpd] at hxd
    obtain ⟨i, hi⟩ := hleb p hp
    have hxU : x ∈ (c i).U := hi (by rw [mem_ball]; linarith)
    have hpU : p ∈ (c i).U := hi (mem_ball_self hη)
    have hx' : x ∈ (c i).T '' (subgraphSet (c i).g ∩ cylinder (c i).g (c i).r (c i).ht) := by
      rw [← (c i).inter_U hΩ]; exact ⟨hxΩ, hxU⟩
    have hp' : p ∈ (c i).T '' graph (c i).g (ball (0 : EM m) (c i).r) := by
      rw [← (c i).frontier_inter_U hΩ]; exact ⟨hp, hpU⟩
    obtain ⟨ξ, hξ, rfl⟩ := hx'
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hp'
    refine mem_iUnion.mpr ⟨i, ξ, ?_, rfl⟩
    refine (c i).mem_graphBelowBand_of_dist_le (hL0 i) (hL i) hξ hz hε ?_
    rw [← dist_eq_norm, ← (c i).T.dist_map]
    exact hxd
  -- Step 2: sum the band volumes.
  calc volume {x ∈ Ω | infDist x Ωᶜ ≤ ε}
      ≤ volume (⋃ i, (c i).T '' graphBelowBand (c i).g (c i).r (2 * (L i + 1) * ε)) :=
        measure_mono hsub
    _ ≤ ∑ i, volume ((c i).T '' graphBelowBand (c i).g (c i).r (2 * (L i + 1) * ε)) :=
        measure_iUnion_fintype_le _ _
    _ = ∑ i, ENNReal.ofReal (2 * (L i + 1) * ε * (volume (ball (0 : EM m) (c i).r)).toReal) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [volume_image_rigidMotion,
          volume_graphBelowBand (c i).hg.continuous _ (by have := hL0 i; positivity)]
    _ = ENNReal.ofReal (∑ i, 2 * (L i + 1) * ε * (volume (ball (0 : EM m) (c i).r)).toReal) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hL0 i; positivity).symm
    _ = ENNReal.ofReal ((∑ i, 2 * (L i + 1) * (volume (ball (0 : EM m) (c i).r)).toReal) * ε) := by
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

end Strip

namespace ContinuousBoundary

variable {m : ℕ}

/-! ### The scaled mollifier -/

/-- The reference bump on `EN m`: `1` on `closedBall 0 (1/2)`, supported in `closedBall 0 1`. -/
noncomputable def baseBump (m : ℕ) : ContDiffBump (0 : EN m) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The normalized reference mollifier `ρ = baseBump / ∫ baseBump` (smooth, `≥ 0`,
supported in `closedBall 0 1`, integral `1`). -/
noncomputable def rho (m : ℕ) : EN m → ℝ := (baseBump m).normed volume

/-- Ported support lemma (`contDiff_rho`). -/
theorem contDiff_rho {n : ℕ∞} : ContDiff ℝ n (rho m) := (baseBump m).contDiff_normed

/-- Ported support lemma (`rho_nonneg`). -/
theorem rho_nonneg (z : EN m) : 0 ≤ rho m z := (baseBump m).nonneg_normed z

/-- Ported support lemma (`tsupport_rho`). -/
theorem tsupport_rho : tsupport (rho m) = closedBall 0 1 := by
  rw [rho, (baseBump m).tsupport_normed_eq]
  rfl

/-- Ported support lemma (`integral_rho`). -/
theorem integral_rho : ∫ z, rho m z = 1 := (baseBump m).integral_normed

/-- The scaled mollifier `ρ_ε(z) = ε^{-(m+1)} ρ(z/ε)` on `EN m = ℝ^{m+1}`. -/
noncomputable def rhoE (m : ℕ) (ε : ℝ) (z : EN m) : ℝ := (ε ^ (m + 1))⁻¹ * rho m (ε⁻¹ • z)

/-- Ported support lemma (`contDiff_rhoE`). -/
theorem contDiff_rhoE {n : ℕ∞} (ε : ℝ) : ContDiff ℝ n (rhoE m ε) :=
  contDiff_const.mul (contDiff_rho.comp (contDiff_const_smul ε⁻¹))

/-- Ported support lemma (`continuous_rhoE`). -/
theorem continuous_rhoE (ε : ℝ) : Continuous (rhoE m ε) := (contDiff_rhoE (n := 1) ε).continuous

/-- Ported support lemma (`rhoE_nonneg`). -/
theorem rhoE_nonneg {ε : ℝ} (hε : 0 < ε) (z : EN m) : 0 ≤ rhoE m ε z :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le _)) (rho_nonneg _)

/-- Ported support lemma (`support_rhoE_subset`). -/
theorem support_rhoE_subset {ε : ℝ} (hε : 0 < ε) :
    Function.support (rhoE m ε) ⊆ closedBall 0 ε := by
  intro z hz
  have h1 : rho m (ε⁻¹ • z) ≠ 0 := by
    intro h; apply hz; simp [rhoE, h]
  have h2 : ε⁻¹ • z ∈ closedBall (0 : EN m) 1 := by
    rw [← tsupport_rho]; exact subset_tsupport _ (Function.mem_support.2 h1)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε] at h2
  rw [mem_closedBall_zero_iff]
  rwa [inv_mul_le_iff₀ hε, mul_one] at h2

/-- Ported support lemma (`tsupport_rhoE_subset`). -/
theorem tsupport_rhoE_subset {ε : ℝ} (hε : 0 < ε) : tsupport (rhoE m ε) ⊆ closedBall 0 ε :=
  closure_minimal (support_rhoE_subset hε) isClosed_closedBall

/-- Ported support lemma (`hasCompactSupport_rhoE`). -/
theorem hasCompactSupport_rhoE {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (rhoE m ε) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_rhoE_subset hε)

/-- `ρ_ε` vanishes outside `closedBall 0 ε`. -/
theorem rhoE_eq_zero_of_lt {ε : ℝ} (hε : 0 < ε) {z : EN m} (hz : ε < ‖z‖) : rhoE m ε z = 0 := by
  by_contra h
  have := support_rhoE_subset hε (Function.mem_support.2 h)
  rw [mem_closedBall_zero_iff] at this
  linarith

/-- `Dρ_ε` vanishes outside `closedBall 0 ε`. -/
theorem fderiv_rhoE_eq_zero_of_lt {ε : ℝ} (hε : 0 < ε) {z : EN m} (hz : ε < ‖z‖) :
    fderiv ℝ (rhoE m ε) z = 0 := by
  by_contra h
  have := tsupport_rhoE_subset hε (support_fderiv_subset ℝ (Function.mem_support.2 h))
  rw [mem_closedBall_zero_iff] at this
  linarith

/-- `∫ ρ_ε = 1`. -/
theorem integral_rhoE {ε : ℝ} (hε : 0 < ε) : ∫ z, rhoE m ε z = 1 := by
  simp only [rhoE]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (rho m) hε.le,
    EuclideanModel.finrank_EN, integral_rho, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (pow_pos hε _).ne']

/-- Chain rule for the scaled mollifier. -/
theorem hasFDerivAt_rhoE (ε : ℝ) (z : EN m) :
    HasFDerivAt (rhoE m ε) ((ε ^ (m + 1))⁻¹ • ε⁻¹ • fderiv ℝ (rho m) (ε⁻¹ • z)) z := by
  have h1 : HasFDerivAt (fun w : EN m => ε⁻¹ • w) (ε⁻¹ • ContinuousLinearMap.id ℝ (EN m)) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have h2 : HasFDerivAt (rho m) (fderiv ℝ (rho m) (ε⁻¹ • z)) (ε⁻¹ • z) :=
    ((contDiff_rho (n := 1)).differentiable one_ne_zero (ε⁻¹ • z)).hasFDerivAt
  have h3 := (h2.comp z h1).const_smul (ε ^ (m + 1))⁻¹
  have h4 : HasFDerivAt (rhoE m ε) ((ε ^ (m + 1))⁻¹ •
      (fderiv ℝ (rho m) (ε⁻¹ • z)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (EN m))) z := h3
  refine h4.congr_fderiv ?_
  ext w
  simp

/-- Ported support lemma (`norm_fderiv_rhoE`). -/
theorem norm_fderiv_rhoE {ε : ℝ} (hε : 0 < ε) (z : EN m) :
    ‖fderiv ℝ (rhoE m ε) z‖ = (ε ^ (m + 1))⁻¹ * ε⁻¹ * ‖fderiv ℝ (rho m) (ε⁻¹ • z)‖ := by
  rw [(hasFDerivAt_rhoE ε z).fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (pow_pos hε _)), abs_of_pos (inv_pos.2 hε), mul_assoc]

/-- `K₁ = ∫ ‖∇ρ‖`, the `L¹` norm of the derivative of the reference mollifier. -/
noncomputable def K1 (m : ℕ) : ℝ := ∫ z, ‖fderiv ℝ (rho m) z‖

/-- Ported support lemma (`K1_nonneg`). -/
theorem K1_nonneg : 0 ≤ K1 m := integral_nonneg fun _ => norm_nonneg _

/-- The `L¹` norm of `Dρ_ε` scales like `1/ε`: `∫ ‖Dρ_ε‖ = K₁ / ε`. -/
theorem integral_norm_fderiv_rhoE {ε : ℝ} (hε : 0 < ε) :
    ∫ z, ‖fderiv ℝ (rhoE m ε) z‖ = ε⁻¹ * K1 m := by
  simp_rw [norm_fderiv_rhoE hε]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun z => ‖fderiv ℝ (rho m) z‖) hε.le,
    EuclideanModel.finrank_EN, smul_eq_mul, K1]
  field_simp

/-! ### The translated kernels `y ↦ ρ_ε(x − y)` -/

/-- Ported support lemma (`continuous_rhoE_sub`). -/
theorem continuous_rhoE_sub (ε : ℝ) (x : EN m) : Continuous fun y => rhoE m ε (x - y) :=
  (continuous_rhoE ε).comp (continuous_const.sub continuous_id)

/-- Ported support lemma (`continuous_fderiv_rhoE_sub`). -/
theorem continuous_fderiv_rhoE_sub (ε : ℝ) (x : EN m) :
    Continuous fun y => fderiv ℝ (rhoE m ε) (x - y) :=
  ((contDiff_rhoE (n := 1) ε).continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)

/-- Compact support is preserved by the reflection `y ↦ x − y`. -/
theorem hasCompactSupport_comp_sub {F : Type*} [Zero F] {f : EN m → F} (hf : HasCompactSupport f)
    (x : EN m) : HasCompactSupport fun y => f (x - y) := by
  have := hf.comp_homeomorph (Homeomorph.subLeft x)
  rwa [Homeomorph.coe_subLeft] at this

/-- Ported support lemma (`hasCompactSupport_rhoE_sub`). -/
theorem hasCompactSupport_rhoE_sub {ε : ℝ} (hε : 0 < ε) (x : EN m) :
    HasCompactSupport fun y => rhoE m ε (x - y) :=
  hasCompactSupport_comp_sub (hasCompactSupport_rhoE hε) x

/-- Ported support lemma (`hasCompactSupport_fderiv_rhoE_sub`). -/
theorem hasCompactSupport_fderiv_rhoE_sub {ε : ℝ} (hε : 0 < ε) (x : EN m) :
    HasCompactSupport fun y => fderiv ℝ (rhoE m ε) (x - y) :=
  hasCompactSupport_comp_sub ((hasCompactSupport_rhoE hε).fderiv ℝ) x

/-- Ported support lemma (`integral_rhoE_sub`). -/
theorem integral_rhoE_sub {ε : ℝ} (hε : 0 < ε) (x : EN m) : ∫ y, rhoE m ε (x - y) = 1 := by
  rw [integral_sub_left_eq_self (rhoE m ε) volume x]
  exact integral_rhoE hε

/-- Ported support lemma (`integral_fderiv_rhoE_sub`). -/
theorem integral_fderiv_rhoE_sub {ε : ℝ} (hε : 0 < ε) (x v : EN m) :
    ∫ y, fderiv ℝ (rhoE m ε) (x - y) v = 0 := by
  rw [integral_sub_left_eq_self (fun z => fderiv ℝ (rhoE m ε) z v) volume x]
  exact integral_fderiv_eq_zero' (contDiff_rhoE ε) (hasCompactSupport_rhoE hε) v

/-- Ported support lemma (`integral_norm_fderiv_rhoE_sub`). -/
theorem integral_norm_fderiv_rhoE_sub {ε : ℝ} (hε : 0 < ε) (x : EN m) :
    ∫ y, ‖fderiv ℝ (rhoE m ε) (x - y)‖ = ε⁻¹ * K1 m := by
  rw [integral_sub_left_eq_self (fun z => ‖fderiv ℝ (rhoE m ε) z‖) volume x]
  exact integral_norm_fderiv_rhoE hε

/-- Derivative of the reflected kernel: `D_y[ρ_ε(x − y)] w = −Dρ_ε(x − y) w`. -/
theorem fderiv_rhoE_sub_apply (ε : ℝ) (x y w : EN m) :
    fderiv ℝ (fun y => rhoE m ε (x - y)) y w = -(fderiv ℝ (rhoE m ε) (x - y) w) := by
  have h1 : HasFDerivAt (fun y : EN m => x - y) (-ContinuousLinearMap.id ℝ (EN m)) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 : HasFDerivAt (rhoE m ε) (fderiv ℝ (rhoE m ε) (x - y)) (x - y) :=
    ((contDiff_rhoE (n := 1) ε).differentiable one_ne_zero _).hasFDerivAt
  have h3 : HasFDerivAt (fun y => rhoE m ε (x - y))
      ((fderiv ℝ (rhoE m ε) (x - y)).comp (-ContinuousLinearMap.id ℝ (EN m))) y := h2.comp y h1
  rw [h3.fderiv]
  simp

/-- **Averaging estimate**: if `|g − c| ≤ η` on `closedBall x ε` then
`|∫ ρ_ε(x − y) g(y) dy − c| ≤ η`. -/
theorem abs_integral_rhoE_mul_sub_le {ε : ℝ} (hε : 0 < ε) {x : EN m} {g : EN m → ℝ} {c η : ℝ}
    (hint : Integrable fun y => rhoE m ε (x - y) * g y)
    (h : ∀ y, dist y x ≤ ε → |g y - c| ≤ η) :
    |(∫ y, rhoE m ε (x - y) * g y) - c| ≤ η := by
  have hc : ∫ y, rhoE m ε (x - y) * c = c := by
    rw [integral_mul_const, integral_rhoE_sub hε, one_mul]
  have hintc : Integrable fun y => rhoE m ε (x - y) * c :=
    ((continuous_rhoE_sub ε x).mul continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_rhoE_sub hε x).mul_right
  have hintη : Integrable fun y => rhoE m ε (x - y) * η :=
    ((continuous_rhoE_sub ε x).mul continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_rhoE_sub hε x).mul_right
  have hbound : ∀ y, ‖rhoE m ε (x - y) * g y - rhoE m ε (x - y) * c‖ ≤ rhoE m ε (x - y) * η := by
    intro y
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (rhoE_nonneg hε _)]
    by_cases hy : dist y x ≤ ε
    · exact mul_le_mul_of_nonneg_left (h y hy) (rhoE_nonneg hε _)
    · have h0 : rhoE m ε (x - y) = 0 :=
        rhoE_eq_zero_of_lt hε (by rw [← dist_eq_norm, dist_comm]; exact lt_of_not_ge hy)
      rw [h0]; simp
  calc |(∫ y, rhoE m ε (x - y) * g y) - c|
      = ‖∫ y, (rhoE m ε (x - y) * g y - rhoE m ε (x - y) * c)‖ := by
        rw [integral_sub hint hintc, hc, Real.norm_eq_abs]
    _ ≤ ∫ y, rhoE m ε (x - y) * η := norm_integral_le_of_norm_le hintη (ae_of_all _ hbound)
    _ = η := by rw [integral_mul_const, integral_rhoE_sub hε, one_mul]

/-! ### Mollification of a continuous compactly supported field -/

variable {G : EN m → EN m}

/-- The mollified field `G_ε(x) = ∫ ρ_ε(x − y) G(y) dy`. -/
noncomputable def mollify (ε : ℝ) (G : EN m → EN m) (x : EN m) : EN m :=
  ∫ y, rhoE m ε (x - y) • G y

/-- `G_ε` is the convolution `G ⋆ ρ_ε` (with the flipped scalar multiplication). -/
theorem mollify_eq_convolution (ε : ℝ) (G : EN m → EN m) :
    mollify ε G =
      G ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EN m →L[ℝ] EN m).flip, volume] rhoE m ε := by
  funext x
  simp only [mollify, convolution_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply]

/-- `G_ε ∈ C¹` for `G` continuous. -/
theorem contDiff_mollify (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (mollify ε G) := by
  rw [mollify_eq_convolution]
  exact (hasCompactSupport_rhoE hε).contDiff_convolution_right _
    (hG.locallyIntegrable (μ := volume)) (contDiff_rhoE ε)

/-- Derivative of the mollified field: `DG_ε(x) v = ∫ Dρ_ε(x − y) v • G(y) dy`. -/
theorem fderiv_mollify_apply (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) (x v : EN m) :
    fderiv ℝ (mollify ε G) x v = ∫ y, fderiv ℝ (rhoE m ε) (x - y) v • G y := by
  set L : ℝ →L[ℝ] EN m →L[ℝ] EN m := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have hli : LocallyIntegrable G (volume : Measure (EN m)) := hG.locallyIntegrable
  have h1 := (hasCompactSupport_rhoE hε).hasFDerivAt_convolution_right L.flip hli
    (contDiff_rhoE ε) x
  rw [mollify_eq_convolution, h1.fderiv,
    convolution_precompR_apply L.flip hli ((hasCompactSupport_rhoE hε).fderiv ℝ)
      ((contDiff_rhoE (n := 1) ε).continuous_fderiv one_ne_zero) x v]
  simp only [convolution_def, ContinuousLinearMap.flip_apply, hL, ContinuousLinearMap.lsmul_apply]

/-- **Uniform closeness**: if `‖G y − G x‖ ≤ η` on `closedBall x ε` then `‖G_ε x − G x‖ ≤ η`. -/
theorem norm_mollify_sub_le (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) {x : EN m} {η : ℝ}
    (h : ∀ y, dist y x ≤ ε → ‖G y - G x‖ ≤ η) : ‖mollify ε G x - G x‖ ≤ η := by
  have hc : ∫ y, rhoE m ε (x - y) • G x = G x := by
    rw [integral_smul_const, integral_rhoE_sub hε, one_smul]
  have hint : Integrable fun y => rhoE m ε (x - y) • G y :=
    ((continuous_rhoE_sub ε x).smul hG).integrable_of_hasCompactSupport
      (hasCompactSupport_rhoE_sub hε x).smul_right
  have hintc : Integrable fun y => rhoE m ε (x - y) • G x :=
    ((continuous_rhoE_sub ε x).smul continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_rhoE_sub hε x).smul_right
  have hintη : Integrable fun y => rhoE m ε (x - y) * η :=
    ((continuous_rhoE_sub ε x).mul continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_rhoE_sub hε x).mul_right
  have hbound : ∀ y, ‖rhoE m ε (x - y) • G y - rhoE m ε (x - y) • G x‖ ≤ rhoE m ε (x - y) * η := by
    intro y
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoE_nonneg hε _)]
    by_cases hy : dist y x ≤ ε
    · exact mul_le_mul_of_nonneg_left (h y hy) (rhoE_nonneg hε _)
    · have h0 : rhoE m ε (x - y) = 0 :=
        rhoE_eq_zero_of_lt hε (by rw [← dist_eq_norm, dist_comm]; exact lt_of_not_ge hy)
      rw [h0]; simp
  calc ‖mollify ε G x - G x‖
      = ‖∫ y, (rhoE m ε (x - y) • G y - rhoE m ε (x - y) • G x)‖ := by
        rw [integral_sub hint hintc, hc, mollify]
    _ ≤ ∫ y, rhoE m ε (x - y) * η := norm_integral_le_of_norm_le hintη (ae_of_all _ hbound)
    _ = η := by rw [integral_mul_const, integral_rhoE_sub hε, one_mul]

/-- The kernel-derivative integrands `y ↦ Dρ_ε(x − y) v · g y` have compact support. -/
theorem hasCompactSupport_fderiv_rhoE_sub_apply_mul {ε : ℝ} (hε : 0 < ε) (x v : EN m)
    (g : EN m → ℝ) : HasCompactSupport fun y => fderiv ℝ (rhoE m ε) (x - y) v * g y :=
  HasCompactSupport.intro (hasCompactSupport_fderiv_rhoE_sub hε x) fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy]; simp

/-- Ported support lemma (`integrable_fderiv_rhoE_sub_apply_mul_inner`). -/
theorem integrable_fderiv_rhoE_sub_apply_mul_inner (hG : Continuous G) {ε : ℝ} (hε : 0 < ε)
    (x v w : EN m) : Integrable fun y => fderiv ℝ (rhoE m ε) (x - y) v * ⟪G y, w⟫ :=
  (((continuous_fderiv_rhoE_sub ε x).clm_apply continuous_const).mul
    (hG.inner continuous_const)).integrable_of_hasCompactSupport
    (hasCompactSupport_fderiv_rhoE_sub_apply_mul hε x v _)

/-- **Divergence of the mollified field**, componentwise:
`div G_ε (x) = Σᵢ ∫ Dρ_ε(x − y) eᵢ · ⟪G y, eᵢ⟫ dy`. -/
theorem div_mollify_eq (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) (x : EN m) :
    div (mollify ε G) x = ∑ i, ∫ y, fderiv ℝ (rhoE m ε) (x - y) (stdOrthonormalBasis ℝ (EN m) i) *
      ⟪G y, stdOrthonormalBasis ℝ (EN m) i⟫ := by
  unfold div
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint : Integrable fun y => fderiv ℝ (rhoE m ε) (x - y) (stdOrthonormalBasis ℝ (EN m) i) • G y :=
    (((continuous_fderiv_rhoE_sub ε x).clm_apply continuous_const).smul hG).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hasCompactSupport_fderiv_rhoE_sub hε x) fun y hy => by
        show fderiv ℝ (rhoE m ε) (x - y) _ • G y = 0
        rw [image_eq_zero_of_notMem_tsupport hy]; simp)
  rw [fderiv_mollify_apply hG hε, real_inner_comm, ← integral_inner hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [real_inner_smul_right]
  rw [real_inner_comm]

/-- **Oscillation bound for the divergence**: if `‖G y − G x‖ ≤ η` on `closedBall x ε` then
`|div G_ε (x)| ≤ (m+1) η K₁ / ε`. -/
theorem abs_div_mollify_le (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) {x : EN m} {η : ℝ}
    (h : ∀ y, dist y x ≤ ε → ‖G y - G x‖ ≤ η) :
    |div (mollify ε G) x| ≤ (m + 1) * η * (ε⁻¹ * K1 m) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (h x (by simp [hε.le]))
  set e := stdOrthonormalBasis ℝ (EN m) with he
  rw [div_mollify_eq hG hε]
  have hterm : ∀ i, |∫ y, fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G y, e i⟫| ≤ η * (ε⁻¹ * K1 m) := by
    intro i
    have h0 : ∫ y, fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G x, e i⟫ = 0 := by
      rw [integral_mul_const, integral_fderiv_rhoE_sub hε, zero_mul]
    have hint1 := integrable_fderiv_rhoE_sub_apply_mul_inner hG hε x (e i) (e i)
    have hint2 : Integrable fun y => fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G x, e i⟫ :=
      (((continuous_fderiv_rhoE_sub ε x).clm_apply continuous_const).mul
        continuous_const).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_rhoE_sub_apply_mul hε x (e i) _)
    have hint3 : Integrable fun y => ‖fderiv ℝ (rhoE m ε) (x - y)‖ * η :=
      ((continuous_fderiv_rhoE_sub ε x).norm.mul continuous_const).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_rhoE_sub hε x).norm.mul_right
    have hbound : ∀ y, ‖fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G y, e i⟫ -
        fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G x, e i⟫‖ ≤ ‖fderiv ℝ (rhoE m ε) (x - y)‖ * η := by
      intro y
      rw [← mul_sub, ← inner_sub_left, Real.norm_eq_abs, abs_mul]
      by_cases hy : dist y x ≤ ε
      · refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
        · rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ (rhoE m ε) (x - y) (e i)‖
              ≤ ‖fderiv ℝ (rhoE m ε) (x - y)‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ (rhoE m ε) (x - y)‖ := by rw [e.orthonormal.norm_eq_one i, mul_one]
        · calc |⟪G y - G x, e i⟫| ≤ ‖G y - G x‖ * ‖e i‖ := abs_real_inner_le_norm _ _
            _ = ‖G y - G x‖ := by rw [e.orthonormal.norm_eq_one i, mul_one]
            _ ≤ η := h y hy
      · have h0 : fderiv ℝ (rhoE m ε) (x - y) = 0 :=
          fderiv_rhoE_eq_zero_of_lt hε (by rw [← dist_eq_norm, dist_comm]; exact lt_of_not_ge hy)
        rw [h0]; simp
    calc |∫ y, fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G y, e i⟫|
        = ‖∫ y, (fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G y, e i⟫ -
            fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G x, e i⟫)‖ := by
          rw [integral_sub hint1 hint2, h0, sub_zero, Real.norm_eq_abs]
      _ ≤ ∫ y, ‖fderiv ℝ (rhoE m ε) (x - y)‖ * η :=
          norm_integral_le_of_norm_le hint3 (ae_of_all _ hbound)
      _ = η * (ε⁻¹ * K1 m) := by
          rw [integral_mul_const, integral_norm_fderiv_rhoE_sub hε, mul_comm]
  calc |∑ i, ∫ y, fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G y, e i⟫|
      ≤ ∑ i, |∫ y, fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G y, e i⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (EN m)), η * (ε⁻¹ * K1 m) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (m + 1) * η * (ε⁻¹ * K1 m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, EuclideanModel.finrank_EN,
          nsmul_eq_mul]
        push_cast
        ring

/-! ### Compactly supported `C¹` fields -/

/-- Off the (closed) support of a vector field, its divergence vanishes. -/
theorem div_eq_zero_of_notMem_tsupport_field {F : EN m → EN m} {x : EN m}
    (hx : x ∉ tsupport F) : div F x = 0 := by
  have h : F =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  unfold div
  rw [h.fderiv_eq]
  simp

/-- The product `χ • F` of a `C¹` cutoff `χ` supported in an open set `O` with a field `F` that is
`C¹` on `O` is globally `C¹` with compact support. -/
theorem contDiff_smul_field_of_tsupport_subset {χ : EN m → ℝ} {F : EN m → EN m} {O : Set (EN m)}
    (hO : IsOpen O) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) (hF : ContDiffOn ℝ 1 F O) :
    ContDiff ℝ 1 (fun y => χ y • F y) ∧ HasCompactSupport (fun y => χ y • F y) := by
  constructor
  · rw [← contDiffOn_univ]
    refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
    by_cases hx : x ∈ O
    · exact ⟨O, hO, hx, (hχ.contDiffOn.smul hF).mono Set.inter_subset_right⟩
    · refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl, fun h => hx (hχO h), ?_⟩
      refine (contDiffOn_const (c := (0 : EN m))).congr fun y hy => ?_
      rw [image_eq_zero_of_notMem_tsupport hy.2, zero_smul]
  · exact hχc.smul_right

/-- The integral of the divergence of a compactly supported `C¹` field vanishes. -/
theorem integral_div_eq_zero_of_compactSupport {F : EN m → EN m}
    (hF : ContDiff ℝ 1 F) (hcs : HasCompactSupport F) : ∫ x, div F x = 0 := by
  set b := stdOrthonormalBasis ℝ (EN m) with hb
  have hcomp : ∀ i, ContDiff ℝ 1 (fun y => ⟪F y, b i⟫) := fun i =>
    hF.inner ℝ contDiff_const
  have hcs' : ∀ i, HasCompactSupport (fun y => ⟪F y, b i⟫) := fun i =>
    HasCompactSupport.intro hcs fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
  have hpt : ∀ x, div F x = ∑ i, fderiv ℝ (fun y => ⟪F y, b i⟫) x (b i) := by
    intro x
    unfold div
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_inner_apply ℝ (hF.differentiable one_ne_zero x) (differentiableAt_const _),
      fderiv_fun_const]
    simp only [Pi.zero_apply, zero_apply, inner_zero_right, zero_add]
    rfl
  have hint : ∀ i, Integrable (fun x => fderiv ℝ (fun y => ⟪F y, b i⟫) x (b i)) := fun i =>
    (((hcomp i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply (hcs' i) (b i))
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => hint i]
  exact Finset.sum_eq_zero fun i _ => integral_fderiv_eq_zero' (hcomp i) (hcs' i) (b i)

/-! ### The interior formula for the divergence of the mollified field -/

/-- **Interior formula**: if `G` is `C¹` on an open set `U ⊇ closedBall x ε`, then
`div G_ε (x) = ∫ ρ_ε(x − y) div G (y) dy` (and the integrand is integrable). -/
theorem div_mollify_interior (hG : Continuous G) {U : Set (EN m)} (hU : IsOpen U)
    (hGU : ContDiffOn ℝ 1 G U) {ε : ℝ} (hε : 0 < ε) {x : EN m} (hx : closedBall x ε ⊆ U) :
    Integrable (fun y => rhoE m ε (x - y) * div G y) ∧
      div (mollify ε G) x = ∫ y, rhoE m ε (x - y) * div G y := by
  set e := stdOrthonormalBasis ℝ (EN m) with he
  have hψC : ContDiff ℝ 1 fun y => rhoE m ε (x - y) :=
    (contDiff_rhoE ε).comp (contDiff_const.sub contDiff_id)
  have hψsupp : ∀ y, ε < dist y x → rhoE m ε (x - y) = 0 := fun y hy =>
    rhoE_eq_zero_of_lt hε (by rwa [← dist_eq_norm, dist_comm])
  have hψ'supp : ∀ y, ε < dist y x → fderiv ℝ (rhoE m ε) (x - y) = 0 := fun y hy =>
    fderiv_rhoE_eq_zero_of_lt hε (by rwa [← dist_eq_norm, dist_comm])
  have hψO : tsupport (fun y => rhoE m ε (x - y)) ⊆ U := by
    refine (closure_minimal ?_ isClosed_closedBall).trans hx
    intro y hy
    by_contra h
    exact hy (hψsupp y (lt_of_not_ge h))
  obtain ⟨hC, hcs⟩ :=
    contDiff_smul_field_of_tsupport_subset hU hψC (hasCompactSupport_rhoE_sub hε x) hψO hGU
  have hzero := integral_div_eq_zero_of_compactSupport hC hcs
  -- the pointwise product rule, valid everywhere
  have hpt : ∀ y, div (fun y => rhoE m ε (x - y) • G y) y
      = -(fderiv ℝ (rhoE m ε) (x - y) (G y)) + rhoE m ε (x - y) * div G y := by
    intro y
    by_cases hy : y ∈ U
    · rw [div_smul_eq (hψC.differentiable one_ne_zero y) (differentiableAt_of_contDiffOn' hU hGU hy),
        inner_gradient_apply, fderiv_rhoE_sub_apply]
    · have hyx : ε < dist y x := lt_of_not_ge fun h => hy (hx h)
      have h0 : (fun y => rhoE m ε (x - y) • G y) =ᶠ[𝓝 y] fun _ => (0 : EN m) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
          hyx] with z hz
        simp [hψsupp z hz]
      unfold div
      rw [h0.fderiv_eq, fderiv_fun_const]
      simp [hψsupp y hyx, hψ'supp y hyx]
  -- expansion of `Dρ_ε(x − y) (G y)` in the orthonormal basis
  have hexp : ∀ y, fderiv ℝ (rhoE m ε) (x - y) (G y)
      = ∑ i, fderiv ℝ (rhoE m ε) (x - y) (e i) * ⟪G y, e i⟫ := by
    intro y
    conv_lhs => rw [← e.sum_repr' (G y)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_comm, mul_comm]
  -- integrability of the pieces
  have hint1 : Integrable fun y => fderiv ℝ (rhoE m ε) (x - y) (G y) :=
    ((continuous_fderiv_rhoE_sub ε x).clm_apply hG).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hasCompactSupport_fderiv_rhoE_sub hε x) fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport hy]; simp)
  have hintdiv : Integrable (div fun y => rhoE m ε (x - y) • G y) :=
    (continuousOn_univ.1 (continuousOn_div isOpen_univ hC.contDiffOn)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hcs fun y hy => div_eq_zero_of_notMem_tsupport_field hy)
  have hint2 : Integrable fun y => rhoE m ε (x - y) * div G y :=
    (hintdiv.add hint1).congr (ae_of_all _ fun y => by
      show div (fun y => rhoE m ε (x - y) • G y) y + fderiv ℝ (rhoE m ε) (x - y) (G y)
        = rhoE m ε (x - y) * div G y
      rw [hpt y]; ring)
  refine ⟨hint2, ?_⟩
  have h1 : ∫ y, rhoE m ε (x - y) * div G y = ∫ y, fderiv ℝ (rhoE m ε) (x - y) (G y) := by
    have : ∫ y, (div (fun y => rhoE m ε (x - y) • G y) y + fderiv ℝ (rhoE m ε) (x - y) (G y))
        = ∫ y, rhoE m ε (x - y) * div G y :=
      integral_congr_ae (ae_of_all _ fun y => by
        show div (fun y => rhoE m ε (x - y) • G y) y + fderiv ℝ (rhoE m ε) (x - y) (G y)
          = rhoE m ε (x - y) * div G y
        rw [hpt y]; ring)
    rw [← this, integral_add hintdiv hint1, hzero, zero_add]
  rw [div_mollify_eq hG hε, h1]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_fderiv_rhoE_sub_apply_mul_inner hG hε x (e i) (e i)]

end ContinuousBoundary

open ContinuousBoundary

section Main

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- **Divergence theorem for fields continuous up to the boundary**: `F ∈ C⁰(Ω̄) ∩ C¹(Ω)` (continuous
on an open `O ⊇ Ω̄`, `C¹` on `Ω`) with `div F` bounded on `Ω`, assuming the boundary-strip volume
bound `volume {x ∈ Ω | infDist x Ωᶜ ≤ ε} ≤ C ε` for small `ε`. -/
theorem divergence_theorem_vector_field_of_continuousOn_of_strip (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {F : EN m → EN m} (hFc : ContinuousOn F O) (hF : ContDiffOn ℝ 1 F Ω)
    {M : ℝ} (hM : ∀ x ∈ Ω, |div F x| ≤ M)
    (hstrip : ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      volume {x ∈ Ω | Metric.infDist x Ωᶜ ≤ ε} ≤ ENNReal.ofReal (C * ε))
    {ν : EN m → EN m} (hν : OutwardNormal.IsOutwardNormal Ω ν) :
    ∫ x in Ω, div F x = ∫ x in frontier Ω, ⟪F x, ν x⟫ ∂μHE[m] := by
  obtain ⟨C, ε₀, hC, hε₀, hstrip⟩ := hstrip
  /- Step 0: cut off `F` to a continuous compactly supported field `G`, `C¹` on `Ω`, `G = F` on
  `Ω̄`. -/
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨φ, hφC, hφcs, hφO, hφ1, -⟩ := exists_cutoff hcl hO hΩO
  set G : EN m → EN m := fun y => φ y • F y with hGdef
  have hGcont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ O
    · exact (hφC.continuous.continuousOn.smul hFc).continuousAt (hO.mem_nhds hy)
    · have hy' : y ∈ (tsupport φ)ᶜ := fun h => hy (hφO h)
      refine ContinuousOn.continuousAt ?_ ((isClosed_tsupport φ).isOpen_compl.mem_nhds hy')
      refine (continuousOn_const (c := (0 : EN m))).congr fun z hz => ?_
      simp only [hGdef, image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hGcs : HasCompactSupport G := hφcs.smul_right
  have hGF : ∀ x ∈ closure Ω, G x = F x := fun x hx => by
    simp only [hGdef, hφ1 hx, Pi.one_apply, one_smul]
  have hGΩ : ContDiffOn ℝ 1 G Ω := hφC.contDiffOn.smul hF
  have hdivG : ∀ x ∈ Ω, div G x = div F x := by
    intro x hx
    have hev : G =ᶠ[𝓝 x] F := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hGF y (subset_closure hy)
    unfold div
    rw [hev.fderiv_eq]
  clear_value G
  have hGuc : UniformContinuous G := hGcs.uniformContinuous_of_continuous hGcont
  have hΩc : Ωᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ (EN m) hb
  /- The sequence of scales `ε k = ε₀ / (k + 1)`. -/
  set ε : ℕ → ℝ := fun k => ε₀ / (k + 1) with hεdef
  have hεpos : ∀ k, 0 < ε k := fun k => div_pos hε₀ (by positivity)
  have hεle : ∀ k, ε k ≤ ε₀ := fun k =>
    div_le_self hε₀.le (by simp only [le_add_iff_nonneg_left]; positivity)
  have hεtend : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε₀
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    simp only [hεdef, div_eq_mul_inv, one_mul]
  clear_value ε
  have hεlt : ∀ θ : ℝ, 0 < θ → ∃ N, ∀ k ≥ N, ε k < θ := by
    intro θ hθ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hεtend) θ hθ
    refine ⟨N, fun k hk => ?_⟩
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hεpos k)] at this
  /- The mollified fields are globally `C¹`: the library theorem applies to them. -/
  have hGkC : ∀ k, ContDiff ℝ 1 (ContinuousBoundary.mollify (ε k) G) := fun k => contDiff_mollify hGcont (hεpos k)
  have hdiv_k : ∀ k, ∫ x in Ω, div (ContinuousBoundary.mollify (ε k) G) x
      = ∫ x in frontier Ω, ⟪ContinuousBoundary.mollify (ε k) G x, ν x⟫ ∂μHE[m] := fun k =>
    divergence_theorem_vector_field hm hΩ hb hC1 isOpen_univ (subset_univ _)
      (hGkC k).contDiffOn hν
  /- Step 1: the boundary integrals converge (uniform convergence `G_ε → G = F`). -/
  have hνc : ContinuousOn ν (frontier Ω) := continuousOn_of_isOutwardNormal hΩ hC1 hν
  have hν1 : ∀ x ∈ frontier Ω, ‖ν x‖ = 1 := fun x hx => (hν x hx).1
  have hfr : μHE[m] (frontier Ω) < ⊤ := measure_frontier_lt_top hm hΩ hb hC1
  have hfrK : IsCompact (frontier Ω) := isCompact_frontier hb
  have hintFr : ∀ H : EN m → EN m, ContinuousOn H (frontier Ω) →
      IntegrableOn (fun x => ⟪H x, ν x⟫) (frontier Ω) μHE[m] := fun H hH =>
    (hH.inner (𝕜 := ℝ) hνc).integrableOn_of_subset_isCompact hfrK isClosed_frontier.measurableSet
      Subset.rfl hfr.ne
  have hbdry : Tendsto (fun k => ∫ x in frontier Ω, ⟪ContinuousBoundary.mollify (ε k) G x, ν x⟫ ∂μHE[m]) atTop
      (𝓝 (∫ x in frontier Ω, ⟪F x, ν x⟫ ∂μHE[m])) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set A := (μHE[m]).real (frontier Ω) with hA
    have hA0 : 0 ≤ A := measureReal_nonneg
    set η := δ / (2 * (A + 1)) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨θ, hθ, hθG⟩ := Metric.uniformContinuous_iff.1 hGuc η hηpos
    obtain ⟨N, hN⟩ := hεlt θ hθ
    refine ⟨N, fun k hk => ?_⟩
    have hclose : ∀ x ∈ frontier Ω, ‖ContinuousBoundary.mollify (ε k) G x - F x‖ ≤ η := by
      intro x hx
      rw [← hGF x (frontier_subset_closure hx)]
      refine norm_mollify_sub_le hGcont (hεpos k) fun y hy => le_of_lt ?_
      rw [← dist_eq_norm]
      exact hθG (hy.trans_lt (hN k hk))
    have hint1 := hintFr _ (hGkC k).continuous.continuousOn
    have hint2 := hintFr _ (hFc.mono (frontier_subset_closure.trans hΩO))
    rw [Real.dist_eq, ← integral_sub hint1 hint2]
    calc |∫ x in frontier Ω, (⟪ContinuousBoundary.mollify (ε k) G x, ν x⟫ - ⟪F x, ν x⟫) ∂μHE[m]|
        ≤ η * A := by
          rw [← Real.norm_eq_abs]
          refine norm_setIntegral_le_of_norm_le_const hfr fun x hx => ?_
          rw [← inner_sub_left, Real.norm_eq_abs]
          calc |⟪ContinuousBoundary.mollify (ε k) G x - F x, ν x⟫|
              ≤ ‖ContinuousBoundary.mollify (ε k) G x - F x‖ * ‖ν x‖ := abs_real_inner_le_norm _ _
            _ = ‖ContinuousBoundary.mollify (ε k) G x - F x‖ := by rw [hν1 x hx, mul_one]
            _ ≤ η := hclose x hx
      _ ≤ η * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) hηpos.le
      _ = δ / 2 := by rw [hη]; field_simp
      _ < δ := by linarith
  /- Step 2: the volume integrals converge.  Split `Ω` into the interior part `A k` and the strip
  `S k`. -/
  set S : ℕ → Set (EN m) := fun k => {x ∈ Ω | infDist x Ωᶜ ≤ ε k} with hSdef
  set A : ℕ → Set (EN m) := fun k => {x ∈ Ω | ε k < infDist x Ωᶜ} with hAdef
  have hSmeas : ∀ k, MeasurableSet (S k) := fun k =>
    hΩ.measurableSet.inter (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k =>
    hΩ.measurableSet.inter (isOpen_lt continuous_const (continuous_infDist_pt _)).measurableSet
  have hSvol : ∀ k, volume (S k) ≤ ENNReal.ofReal (C * ε k) := fun k =>
    hstrip (ε k) (hεpos k) (hεle k)
  have hSfin : ∀ k, volume (S k) < ⊤ := fun k => (hSvol k).trans_lt ENNReal.ofReal_lt_top
  have hSreal : ∀ k, volume.real (S k) ≤ C * ε k := fun k => by
    rw [measureReal_def]
    calc (volume (S k)).toReal ≤ (ENNReal.ofReal (C * ε k)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSvol k)
      _ = C * ε k := ENNReal.toReal_ofReal (mul_nonneg hC (hεpos k).le)
  have hAball : ∀ k, ∀ x ∈ A k, closedBall x (ε k) ⊆ Ω := by
    intro k x hx y hy
    by_contra hyΩ
    have h1 : infDist x Ωᶜ ≤ dist x y := infDist_le_dist_of_mem (s := Ωᶜ) hyΩ
    rw [mem_closedBall, dist_comm] at hy
    linarith [hx.2]
  have hdivGk_cont : ∀ k, Continuous (div (ContinuousBoundary.mollify (ε k) G)) := fun k =>
    continuousOn_univ.1 (continuousOn_div isOpen_univ (hGkC k).contDiffOn)
  have hdivF_cont : ContinuousOn (div F) Ω := continuousOn_div hΩ hF
  have hΩfin : volume Ω < ⊤ := hb.measure_lt_top
  have hMnn : ∀ x ∈ Ω, 0 ≤ M := fun x hx => (abs_nonneg _).trans (hM x hx)
  -- interior bound `|div G_ε| ≤ M` on `A k`
  have hbndA : ∀ k, ∀ x ∈ A k, |div (ContinuousBoundary.mollify (ε k) G) x| ≤ M := by
    intro k x hx
    obtain ⟨hint, heq⟩ := div_mollify_interior hGcont hΩ hGΩ (hεpos k) (hAball k x hx)
    rw [heq]
    have h := abs_integral_rhoE_mul_sub_le (hεpos k) (c := 0) (η := M) hint fun y hy => by
      have hyΩ : y ∈ Ω := hAball k x hx (mem_closedBall.2 hy)
      rw [sub_zero, hdivG y hyΩ]
      exact hM y hyΩ
    simpa using h
  -- pointwise convergence `div G_ε (x) → div F x` on `Ω`
  have hlim : ∀ x ∈ Ω, Tendsto (fun k => (A k).indicator (div (ContinuousBoundary.mollify (ε k) G)) x) atTop
      (𝓝 (div F x)) := by
    intro x hx
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    have hrinf : r ≤ infDist x Ωᶜ := by
      rw [le_infDist hΩc]
      intro y hy
      by_contra h
      exact hy (hrΩ (mem_ball'.2 (lt_of_not_ge h)))
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨θ, hθ, hθF⟩ := Metric.continuousAt_iff.1 (hdivF_cont.continuousAt (hΩ.mem_nhds hx))
      (δ / 2) (by positivity)
    obtain ⟨N, hN⟩ := hεlt (min r θ) (lt_min hr hθ)
    refine ⟨N, fun k hk => ?_⟩
    have hεk := hN k hk
    have hxA : x ∈ A k := ⟨hx, (hεk.trans_le (min_le_left _ _)).trans_le hrinf⟩
    rw [indicator_of_mem hxA, Real.dist_eq]
    obtain ⟨hint, heq⟩ := div_mollify_interior hGcont hΩ hGΩ (hεpos k) (hAball k x hxA)
    rw [heq]
    refine lt_of_le_of_lt (abs_integral_rhoE_mul_sub_le (hεpos k) hint fun y hy => ?_)
      (half_lt_self hδ)
    have hyr : dist y x < r := hy.trans_lt (hεk.trans_le (min_le_left _ _))
    have hyΩ : y ∈ Ω := hrΩ (mem_ball.2 hyr)
    rw [hdivG y hyΩ, ← Real.dist_eq]
    exact le_of_lt (hθF (hy.trans_lt (hεk.trans_le (min_le_right _ _))))
  -- dominated convergence on the interior parts
  have hmain : Tendsto (fun k => ∫ x in Ω, (A k).indicator (div (ContinuousBoundary.mollify (ε k) G)) x) atTop
      (𝓝 (∫ x in Ω, div F x)) := by
    haveI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin.ne
    refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
    · intro k
      exact (hdivGk_cont k).aestronglyMeasurable.indicator (hAmeas k)
    · exact integrable_const M
    · intro k
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      by_cases hxA : x ∈ A k
      · rw [indicator_of_mem hxA]; exact hbndA k x hxA
      · rw [indicator_of_notMem hxA, abs_zero]; exact hMnn x hx
    · filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      exact hlim x hx
  -- the strip contributions vanish
  have hstripT : Tendsto (fun k => ∫ x in S k, div (ContinuousBoundary.mollify (ε k) G) x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set B := (m + 1 : ℝ) * K1 m * C with hB
    have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) K1_nonneg) hC
    set η := δ / (2 * (B + 1)) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨θ, hθ, hθG⟩ := Metric.uniformContinuous_iff.1 hGuc η hηpos
    obtain ⟨N, hN⟩ := hεlt θ hθ
    refine ⟨N, fun k hk => ?_⟩
    have hbnd : ∀ x ∈ S k, ‖div (ContinuousBoundary.mollify (ε k) G) x‖ ≤ (m + 1) * η * ((ε k)⁻¹ * K1 m) := by
      intro x _
      rw [Real.norm_eq_abs]
      refine abs_div_mollify_le hGcont (hεpos k) fun y hy => le_of_lt ?_
      rw [← dist_eq_norm]
      exact hθG (hy.trans_lt (hN k hk))
    have hcoef : 0 ≤ (m + 1) * η * ((ε k)⁻¹ * K1 m) :=
      mul_nonneg (mul_nonneg (by positivity) hηpos.le)
        (mul_nonneg (inv_nonneg.2 (hεpos k).le) K1_nonneg)
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    calc ‖∫ x in S k, div (ContinuousBoundary.mollify (ε k) G) x‖
        ≤ ((m + 1) * η * ((ε k)⁻¹ * K1 m)) * volume.real (S k) :=
          norm_setIntegral_le_of_norm_le_const (hSfin k) hbnd
      _ ≤ ((m + 1) * η * ((ε k)⁻¹ * K1 m)) * (C * ε k) :=
          mul_le_mul_of_nonneg_left (hSreal k) hcoef
      _ = η * B := by
          rw [hB, show ((m : ℝ) + 1) * η * ((ε k)⁻¹ * K1 m) * (C * ε k)
            = η * ((m + 1) * K1 m * C) * ((ε k)⁻¹ * ε k) by ring,
            inv_mul_cancel₀ (hεpos k).ne', mul_one]
      _ ≤ η * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hηpos.le
      _ = δ / 2 := by rw [hη]; field_simp
      _ < δ := by linarith
  -- splitting `∫_Ω = ∫_{A k} + ∫_{S k}`
  have hsplit : ∀ k, ∫ x in Ω, div (ContinuousBoundary.mollify (ε k) G) x
      = (∫ x in Ω, (A k).indicator (div (ContinuousBoundary.mollify (ε k) G)) x)
        + ∫ x in S k, div (ContinuousBoundary.mollify (ε k) G) x := by
    intro k
    have hintΩ : IntegrableOn (div (ContinuousBoundary.mollify (ε k) G)) Ω :=
      ((hdivGk_cont k).continuousOn.integrableOn_compact hcl).mono_set subset_closure
    have h1 : EqOn (div (ContinuousBoundary.mollify (ε k) G))
        (fun x => (A k).indicator (div (ContinuousBoundary.mollify (ε k) G)) x
          + (S k).indicator (div (ContinuousBoundary.mollify (ε k) G)) x) Ω := by
      intro x hx
      by_cases h : ε k < infDist x Ωᶜ
      · have hxA : x ∈ A k := ⟨hx, h⟩
        have hxS : x ∉ S k := fun hS => absurd hS.2 (not_le.2 h)
        simp only [indicator_of_mem hxA, indicator_of_notMem hxS, add_zero]
      · have hxA : x ∉ A k := fun hA => h hA.2
        have hxS : x ∈ S k := ⟨hx, not_lt.1 h⟩
        simp only [indicator_of_notMem hxA, indicator_of_mem hxS, zero_add]
    rw [setIntegral_congr_fun hΩ.measurableSet h1,
      integral_add (hintΩ.indicator (hAmeas k)) (hintΩ.indicator (hSmeas k)),
      setIntegral_indicator (hSmeas k), inter_eq_right.2 (show S k ⊆ Ω from by
        intro x hx
        exact hx.1)]
  /- Step 3: conclude by uniqueness of limits. -/
  have hvol : Tendsto (fun k => ∫ x in Ω, div (ContinuousBoundary.mollify (ε k) G) x) atTop
      (𝓝 (∫ x in Ω, div F x)) := by
    have := hmain.add hstripT
    rw [add_zero] at this
    exact this.congr fun k => (hsplit k).symm
  have hbdry' : Tendsto (fun k => ∫ x in Ω, div (ContinuousBoundary.mollify (ε k) G) x) atTop
      (𝓝 (∫ x in frontier Ω, ⟪F x, ν x⟫ ∂μHE[m])) :=
    hbdry.congr fun k => (hdiv_k k).symm
  exact tendsto_nhds_unique hvol hbdry'

/-- **Divergence theorem for fields continuous up to the boundary** on a bounded `C¹` domain:
`F` continuous on an open `O ⊇ Ω̄`, `C¹` on `Ω`, with `|div F| ≤ M` on `Ω`; then
`∫_Ω div F = ∫_{∂Ω} ⟪F, ν⟫ dS`. -/
theorem divergence_theorem_vector_field_of_continuousOn (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {F : EN m → EN m} (hFc : ContinuousOn F O) (hF : ContDiffOn ℝ 1 F Ω)
    {M : ℝ} (hM : ∀ x ∈ Ω, |div F x| ≤ M) (hν : OutwardNormal.IsOutwardNormal Ω ν) :
    ∫ x in Ω, div F x = ∫ x in frontier Ω, ⟪F x, ν x⟫ ∂μHE[m] :=
  divergence_theorem_vector_field_of_continuousOn_of_strip hm hΩ hb hC1 hO hΩO hFc hF hM
    (volume_boundaryStrip_le hΩ hb hC1) hν




/-- A function continuous on an open set `O ⊇ Ω̄` is bounded on `Ω̄` (hence on `Ω`). -/
lemma exists_bound_closure_of_continuousOn (hb : IsBounded Ω) {O : Set (EN m)}
    (hΩO : closure Ω ⊆ O) {E : Type*} [NormedAddCommGroup E] {f : EN m → E}
    (hf : ContinuousOn f O) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closure Ω, ‖f x‖ ≤ B := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨B, hB⟩ := hcl.exists_bound_of_continuousOn (hf.mono hΩO)
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩

/-- **Green's first identity in the class `C¹(Ω̄)` / `C¹(Ω̄) ∩ C²(Ω)`**: for `u` `C¹` on an open
`O ⊇ Ω̄`, `v` `C¹` on `O` and `C²` on `Ω` with `|Δv| ≤ M` on `Ω`,

    ∫_Ω (u Δv + ⟪∇u, ∇v⟫) = ∫_{∂Ω} u ⟪∇v, ν⟫ dS.
-/
theorem green_first_identity_of_c1_closure (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u v : EN m → ℝ} (hu : ContDiffOn ℝ 1 u O) (hv : ContDiffOn ℝ 1 v O)
    (hv2 : ContDiffOn ℝ 2 v Ω) {M : ℝ} (hM : ∀ x ∈ Ω, |laplacian v x| ≤ M)
    (hν : OutwardNormal.IsOutwardNormal Ω ν) :
    ∫ x in Ω, (u x * laplacian v x + ⟪gradient u x, gradient v x⟫)
      = ∫ x in frontier Ω, u x * ⟪gradient v x, ν x⟫ ∂μHE[m] := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  set F : EN m → EN m := fun y => u y • gradient v y with hF_def
  have hgu : ContinuousOn (fun y => gradient u y) O := (InnerProductSpace.toDual ℝ (EN m)).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen hO le_rfl)
  have hgv : ContinuousOn (fun y => gradient v y) O := (InnerProductSpace.toDual ℝ (EN m)).symm.continuous.comp_continuousOn
    (hv.continuousOn_fderiv_of_isOpen hO le_rfl)
  -- `F` is continuous on `O` and `C¹` on `Ω`
  have hFc : ContinuousOn F O := hu.continuousOn.smul hgv
  have hF1 : ContDiffOn ℝ 1 F Ω := (hu.mono hΩsub).smul (contDiffOn_gradient hΩ hv2)
  -- the divergence of `F` on `Ω`
  have hdiv : ∀ x ∈ Ω, div F x = ⟪gradient u x, gradient v x⟫ + u x * laplacian v x := by
    intro x hx
    rw [hF_def, div_smul_eq (differentiableAt_of_contDiffOn hO hu (hΩsub hx))
      (differentiableAt_of_contDiffOn' hΩ (contDiffOn_gradient hΩ hv2) hx)]
    rfl
  -- boundedness of the divergence on `Ω`
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_bound_closure_of_continuousOn hb hΩO hgu
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_bound_closure_of_continuousOn hb hΩO hgv
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_bound_closure_of_continuousOn hb hΩO hu.continuousOn
  have hMb : ∀ x ∈ Ω, |div F x| ≤ B₁ * B₂ + B₃ * M := by
    intro x hx
    have hxc : x ∈ closure Ω := subset_closure hx
    rw [hdiv x hx]
    calc |⟪gradient u x, gradient v x⟫ + u x * laplacian v x|
        ≤ |⟪gradient u x, gradient v x⟫| + |u x * laplacian v x| := abs_add_le _ _
      _ ≤ ‖gradient u x‖ * ‖gradient v x‖ + |u x| * |laplacian v x| := by
          rw [abs_mul]
          exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
      _ ≤ B₁ * B₂ + B₃ * M := by
          gcongr
          · exact hB₁ x hxc
          · exact hB₂ x hxc
          · exact hB₃ x hxc
          · exact hM x hx
  have hG := divergence_theorem_vector_field_of_continuousOn hm hΩ hb hC1 hO hΩO hFc hF1 hMb hν
  have hL : ∫ x in Ω, div F x
      = ∫ x in Ω, (u x * laplacian v x + ⟪gradient u x, gradient v x⟫) := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    rw [hdiv x hx]
    ring
  have hR : ∫ x in frontier Ω, ⟪F x, ν x⟫ ∂μHE[m]
      = ∫ x in frontier Ω, u x * ⟪gradient v x, ν x⟫ ∂μHE[m] :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ => real_inner_smul_left _ _ _
  rw [hL, hR] at hG
  exact hG

end Main

end GeneralizedDivergenceStandalone

end


section
open MeasureTheory Metric
open scoped RealInnerProductSpace

end

/-! ### The divergence theorem and Green's second identity on a half-ball

The half-ball `Ω = B(c, a) ∩ {x | 0 < ⟪x − c, e⟫}` of `ℝⁿ` (`e` a unit vector) has frontier the open cap
`{|x − c| = a, ⟪x − c, e⟫ > 0}` (outward normal `(x − c)/a`) and the closed flat disc
`{|x − c| ≤ a, ⟪x − c, e⟫ = 0}` (outward normal `−e`). The surface measure is `μHE[n − 1]` on
`frontier Ω`; the normal is written inline as `if ⟪x − c, e⟫ = 0 then −e else a⁻¹ • (x − c)`. -/

section
open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace

end

section
open Set MeasureTheory Metric
open scoped RealInnerProductSpace Laplacian

end

section
open MeasureTheory
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

end GeneralizedDivergenceStandalone

end

/-! ### The divergence theorem and Green's first identity in every dimension `n = m + 1 ≥ 1`

Versions of `divergence_theorem` and `green_first_identity_of_isOutwardNormal` without the
hypothesis `0 < m` (for `m = 0`, `μHE[0]` is the counting measure on the finite frontier). -/

section
open Set MeasureTheory Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

variable {Ω : Set (EN m)} {ν : EN m → EN m}

end GeneralizedDivergenceStandalone

end

/-! ### The divergence theorem for fields continuous up to the boundary

* `divergence_theorem_vector_field_of_continuousOn_closure` — Gauss' flux identity
  for `F ∈ C(Ω̄) ∩ C¹(Ω)` with bounded divergence (`divergence_theorem_vector_field_of_continuousOn`
  asks continuity on an open `O ⊇ Ω̄`).

Reference: `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/DivergenceContinuousClosure.lean`.
-/

section

open MeasureTheory Set Bornology Metric
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

/-- [tbnode: ref:5e01a2c9170bcf480455f21d] **Divergence theorem for fields in `C⁰(Ω̄) ∩ C¹(Ω)`**:
let `Ω ⊆ ℝ^{m+1} = EN m`, `m ≥ 1`, be bounded and open with `C¹` boundary and outward unit normal
field `ν`. If `F` is continuous on `Ω̄`, `C¹` on `Ω`, and `|div F| ≤ M` on `Ω`, then
`∫_Ω div F = ∫_{∂Ω} ⟪F, ν⟫ dS` (`dS = μHE[m]`).
Reference: `GeneralizedDivergenceStandalone.divergence_theorem_vector_field_of_continuousOn_closure`
(`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/DivergenceContinuousClosure.lean`,
lines 55–75).
[uses: Library.GeneralizedDivergenceStandalone.divergence_theorem_vector_field_of_continuousOn] -/
theorem divergence_theorem_vector_field_of_continuousOn_closure (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {F : EN m → EN m}
    (hFc : ContinuousOn F (closure Ω)) (hF : ContDiffOn ℝ 1 F Ω) {M : ℝ}
    (hM : ∀ x ∈ Ω, |div F x| ≤ M) {ν : EN m → EN m} (hν : OutwardNormal.IsOutwardNormal Ω ν) :
    ∫ x in Ω, div F x = ∫ x in frontier Ω, ⟪F x, ν x⟫ ∂μHE[m] := by
  haveI : ContinuousSMul ℝ (EN m) := IsBoundedSMul.continuousSMul
  haveI : TietzeExtension.{0, 0} (EN m) := TietzeExtension.of_tvs ℝ
  obtain ⟨G, hGc, hGF⟩ : ∃ G : EN m → EN m, Continuous G ∧ EqOn G F (closure Ω) := by
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
      ⟨(closure Ω).restrict F, hFc.restrict⟩
    refine ⟨g, g.continuous, fun x hx => ?_⟩
    exact DFunLike.congr_fun hg ⟨x, hx⟩
  have hGΩ : ContDiffOn ℝ 1 G Ω := hF.congr fun x hx => hGF (subset_closure hx)
  have hdiv : ∀ x ∈ Ω, div G x = div F x := by
    intro x hx
    have hev : G =ᶠ[nhds x] F := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hGF (subset_closure hy)
    unfold div
    rw [hev.fderiv_eq]
  have hMG : ∀ x ∈ Ω, |div G x| ≤ M := fun x hx => by rw [hdiv x hx]; exact hM x hx
  have h := divergence_theorem_vector_field_of_continuousOn hm hΩ hb hC1 isOpen_univ
    (subset_univ _) hGc.continuousOn hGΩ hMG hν
  rw [setIntegral_congr_fun hΩ.measurableSet hdiv,
    setIntegral_congr_fun isClosed_frontier.measurableSet
      (fun x hx => by rw [hGF (frontier_subset_closure hx)])] at h
  exact h

end GeneralizedDivergenceStandalone

end

section
open Set MeasureTheory Metric
open scoped RealInnerProductSpace Laplacian

namespace GeneralizedDivergenceStandalone

end GeneralizedDivergenceStandalone

end

section
open Set MeasureTheory
open scoped RealInnerProductSpace Laplacian

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

end GeneralizedDivergenceStandalone

end

section
open Set MeasureTheory Metric
open scoped RealInnerProductSpace

end

section
open Set MeasureTheory Bornology
open scoped RealInnerProductSpace Laplacian

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

end GeneralizedDivergenceStandalone

end

section
open Set MeasureTheory Bornology
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

end GeneralizedDivergenceStandalone

end

section
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

end

/-! ## L64: Surface measure on `C¹` boundaries: the boundary fundamental lemma -/

section
open Set MeasureTheory
open scoped ContDiff

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

end GeneralizedDivergenceStandalone

end

section
open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal RealInnerProductSpace InnerProductSpace ContDiff Laplacian

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end

end Library
