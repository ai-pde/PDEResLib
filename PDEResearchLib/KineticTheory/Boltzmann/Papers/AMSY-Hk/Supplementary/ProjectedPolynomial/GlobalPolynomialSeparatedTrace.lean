import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialTrace

/-! # Recovering the polynomial time derivative from the separated equations -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace RealInnerProductSpace
  PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `W = (∑ n ∈ A, (b n - c n)) + ∑ n ∈ A, f n`, then `(∑ n ∈ A, (-(r' * m n + r * b n) + r * c
n))` equals `-(r' * (∑ n ∈ A, m n) + r * W) + ∑ n ∈ A, r * f n`. -/
private theorem sum_polynomialSeparatedResidual {ι : Type*} (A : Finset ι)
    (m b c f : ι → ℝ) (r r' W : ℝ) (hW : W = (∑ n ∈ A, (b n - c n)) + ∑ n ∈ A, f n) :
    (∑ n ∈ A, (-(r' * m n + r * b n) + r * c n)) =
      -(r' * (∑ n ∈ A, m n) + r * W) + ∑ n ∈ A, r * f n := by
  rw [hW]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

set_option maxHeartbeats 600000 in
/-- A separated polynomial weak equation gives the projected Gelfand derivative
once its physical moment identification and integrability are available. -/
theorem projected_memW_of_polynomial_moments {V H S J X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : V →L[ℝ] H) (hP : Function.Injective P) (T : ℝ) (hT : 0 < T)
    (u : ℝ → V) (W : ℝ → StrongDual ℝ V) (z : H)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hW : MemLp W 2 (volume.restrict (Ioo 0 T)))
    (A : Finset J) (j : X → V) (hj : DenseRange j) (ψ : X → J → S)
    (m b c f : ℝ → J → S → ℝ) (d : J → S → ℝ)
    (hp : ∀ x t, (∑ n ∈ A, m t n (ψ x n)) = ⟪P (j x), P (u t)⟫_ℝ)
    (h₀ : ∀ x, (∑ n ∈ A, d n (ψ x n)) = ⟪P (j x), z⟫_ℝ)
    (hD : ∀ x, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      W t (j x) = (∑ n ∈ A, (b t n (ψ x n) - c t n (ψ x n))) +
        ∑ n ∈ A, f t n (ψ x n)) :
    let G := projectedEnergyGelfand P hP
    letI : CompleteSpace (projectedEnergyRange P) := projectedEnergyRange_complete P
    (∀ n ∈ A, ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      let r (t : ℝ) := -(deriv η t * m t n φ + η t * b t n φ) + η t * c t n φ
      let q (t : ℝ) := η t * f t n φ
      IntegrableOn r (Ioo 0 T) ∧ IntegrableOn q (Ioo 0 T) ∧
        (∫ t in Ioo 0 T, r t) = η 0 * d n φ + ∫ t in Ioo 0 T, q t) →
    G.MemW 0 T 2 2 u W ∧ ‖G.continuousRep 0 T u 0‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  intro G hEq
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [ν, Real.volume_Ioo])
  apply projected_memW_of_separated_inner_tests P hP T hT u W z hu hW j hj
  intro x η hη hηT
  let e (t : ℝ) := deriv η t * ⟪P (j x), P (u t)⟫_ℝ
  let w (t : ℝ) := η t * W t (j x)
  let r (n : J) (t : ℝ) :=
    -(deriv η t * m t n (ψ x n) + η t * b t n (ψ x n)) + η t * c t n (ψ x n)
  let q (n : J) (t : ℝ) := η t * f t n (ψ x n)
  have hηb : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  let χ := SchwartzMap.derivCLM ℝ ℝ η
  have hη' : MemLp (deriv (η : ℝ → ℝ)) ⊤ ν :=
    (memLp_top_of_bound χ.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 χ) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ χ))).ae_eq
      (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
  let L := (innerSL ℝ (P (j x))).comp P
  let M := ContinuousLinearMap.apply ℝ ℝ (j x)
  have he : Integrable e ν := ((L.comp_memLp' hu).integrable (by norm_num)).mul_of_top_right hη'
  have hw : Integrable w ν := ((M.comp_memLp' hW).integrable (by norm_num)).mul_of_top_right hηb
  have hs (n : J) (hn : n ∈ A) := hEq n hn (ψ x n) η hη hηT
  refine time_tests_of_sum_residual A he hw (fun n hn => (hs n hn).1)
    (fun n hn => (hs n hn).2.1) (h₀ x) (fun n hn => (hs n hn).2.2) ?_
  filter_upwards [hD x] with t ht
  change (∑ n ∈ A, r n t) = -(e t + w t) + ∑ n ∈ A, q n t
  have he' : e t = deriv η t * ∑ n ∈ A, m t n (ψ x n) := congrArg (deriv η t * ·) (hp x t).symm
  rw [he']
  exact sum_polynomialSeparatedResidual A (fun n => m t n (ψ x n)) (fun n => b t n (ψ x n))
    (fun n => c t n (ψ x n)) (fun n => f t n (ψ x n)) (η t) (deriv η t) (W t (j x)) ht

end KineticTheory.Boltzmann.AMSY
