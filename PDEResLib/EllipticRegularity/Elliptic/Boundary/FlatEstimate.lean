import PDEResLib.EllipticRegularity.Elliptic.Boundary.AffineApprox

/-!
# The `C^{1,α}` estimate up to a flat boundary
Weak solutions of `−∇·(A ∇u) + b·∇u = f − ∇·F` in `B_R(x₀) ∩ H`, where `H` is a half-space, with
zero boundary values on `B_R(x₀) ∩ ∂H`, symmetric and Hölder continuous `A`, Hölder continuous `F`,
bounded `b` and `f ∈ L^q`, `α ≤ 1 − d/q`, are of class `C^{1,α}` in `B_{R/2}(x₀) ∩ H`, with bounds
which are uniform up to `∂H`.

## Main results

* `hasInteriorBalls_halfSpace`: half-spaces satisfy the condition on the domain for the comparison
  of affine functions.
* `exists_contDiffOn_halfSpace_of_isWeakSolution`: the `C^{1,α}` estimate.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 8.11.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Balls with the center in a half-space contain balls of half the radius in the half-space. -/
theorem hasInteriorBalls_halfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (c ρ : ℝ) {S : Set E}
    (hS : S ⊆ halfSpace ℓ c) : HasInteriorBalls (1 / 2) ρ (halfSpace ℓ c : Set E) S := by
  intro z hz r hr _
  set n := (InnerProductSpace.toDual ℝ E).symm ℓ with hn
  have hnn : ‖n‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ _
  have hℓ0 : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  have hℓn : ℓ n = ‖ℓ‖ ^ 2 := by
    rw [← hnn, ← real_inner_self_eq_norm_sq, hn, InnerProductSpace.toDual_symm_apply]
  have hz' : c < ℓ z := hS hz
  set e := (r / (2 * ‖ℓ‖)) • n with he
  have he1 : ‖e‖ = r / 2 := by
    rw [he, norm_smul, hnn, Real.norm_of_nonneg (by positivity)]
    field_simp
  have he2 : ℓ (z + e) = ℓ z + ‖ℓ‖ * (r / 2) := by
    rw [map_add, he, map_smul, hℓn, smul_eq_mul]
    field_simp
  refine ⟨z + e, subset_inter (ball_subset_ball' ?_) fun y hy ↦ ?_⟩
  · rw [dist_self_add_left, he1]
    linarith
  · change c < ℓ y
    have h3 : |ℓ (y - (z + e))| < ‖ℓ‖ * (r / 2) :=
      (ℓ.le_opNorm _).trans_lt (by gcongr; linarith [mem_ball_iff_norm.1 hy])
    rw [map_sub, he2] at h3
    linarith [neg_abs_le (ℓ y - (ℓ z + ‖ℓ‖ * (r / 2)))]

/-- **The `C^{1,α}` estimate up to a flat boundary.** Let `u` be a weak solution of `−∇·(A ∇u) +
b·∇u = f − ∇·F` in `B_R(x₀) ∩ H`, whose extension by zero is in `H¹(B_R(x₀))`, where `A` is elliptic
and symmetric, `A` and `F` are Hölder continuous with the exponent `α ∈ (0, 1)`, `b` is bounded, and
`f ∈ L^q` with `α ≤ 1 − d/q`. Then `u` has a representative `v` of class `C^1` in `B_{R/2}(x₀) ∩ H`,
and with `N` the sum of the square mean of `u` over `B_R(x₀) ∩ H`, of `[F]_α R^{1+α}` and of
`R^{2−d/q} ‖f‖_{L^q}`, `R |∇v| ≤ C N` and `R |∇v(x) − ∇v(y)| ≤ C N (|x − y|/R)^α` in `B_{R/2}(x₀) ∩
H`. -/
theorem exists_contDiffOn_halfSpace_of_isWeakSolution (d : ℕ+) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 1 < q) (hαq : (α : ℝ) ≤ 1 - d / q) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (c : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ) (KA KF : ℝ≥0) (B : ℝ),
      0 < R → ℓ ≠ 0 → IsWeakSolution (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c) A b f F u →
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 ((halfSpace ℓ c : Set (𝔼 d)).indicator u) →
      IsEllipticCoeff (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c) lam Lam A →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      HolderOnWith KA α A (ball x₀ R ∩ halfSpace ℓ c) → KA * R ^ (α : ℝ) ≤ κ →
      AEStronglyMeasurable b (volume.restrict (ball x₀ R ∩ halfSpace ℓ c)) →
      (∀ᵐ x ∂volume.restrict (ball x₀ R ∩ halfSpace ℓ c), ‖b x‖ ≤ B) → 0 ≤ B → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R ∩ halfSpace ℓ c)) →
      HolderOnWith KF α F (ball x₀ R ∩ halfSpace ℓ c) →
      ∀ N : ℝ, N = (eLpNorm u 2 (((euclidean d).avgMeasure x₀ R).restrict (halfSpace ℓ c))).toReal +
        (KF * R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) *
          (eLpNorm f q (volume.restrict (ball x₀ R ∩ halfSpace ℓ c))).toReal) →
      ∃ v : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (ball x₀ (R / 2) ∩ halfSpace ℓ c)] v ∧
        ContDiffOn ℝ 1 v (ball x₀ (R / 2) ∩ halfSpace ℓ c) ∧
        (∀ x ∈ ball x₀ (R / 2) ∩ halfSpace ℓ c, R * ‖fderiv ℝ v x‖ ≤ C * N) ∧
        ∀ x ∈ ball x₀ (R / 2) ∩ halfSpace ℓ c, ∀ y ∈ ball x₀ (R / 2) ∩ halfSpace ℓ c,
          R * ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ C * N * (dist x y / R) ^ (α : ℝ) := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  obtain ⟨σ, C₃, hσ, hσ1, hC₃, hpt⟩ := exists_affine_approx_halfSpace d hα' (by exact_mod_cast hα1)
    hq hαq hlam Lam κ
  obtain ⟨C, hC, hreg⟩ := exists_contDiffOn_half_ball_of_affine_approx d hα' one_half_pos
    one_half_lt_one.le hσ hσ1 (by positivity : 0 < C₃ * (2 ^ (d : ℕ) + 1))
  refine ⟨C, hC, fun x₀ R ℓ c A b F f u KA KF B hR hℓ hu hu0 hA hsym hAh hKA hb hB hB0 hBR hf hFh
    N hN ↦ ?_⟩
  set H : Set (𝔼 d) := ((halfSpace ℓ c : Opens (𝔼 d)) : Set (𝔼 d))
  have hHm : MeasurableSet H := (halfSpace ℓ c).isOpen.measurableSet
  set a := (eLpNorm u 2 (((euclidean d).avgMeasure x₀ R).restrict H)).toReal with ha
  set nf := (eLpNorm f q (volume.restrict (ball x₀ R ∩ H))).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hnf0 : 0 ≤ nf := ENNReal.toReal_nonneg
  have hG0 : 0 ≤ KF * R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) * nf := by positivity
  have hu2 : MemLp u 2 (volume.restrict (ball x₀ R ∩ H)) := hu.1.memLp
  have havg : eLpNorm u 2 (((euclidean d).avgMeasure x₀ R).restrict H) = ENNReal.ofReal a := by
    rw [ha, ENNReal.ofReal_toReal]
    rw [CylinderGeometry.avgMeasure, Measure.restrict_smul, Measure.restrict_restrict hHm,
      inter_comm]
    exact (hu2.smul_measure
      (ENNReal.inv_ne_top.2 (measure_ball_pos volume _ hR).ne')).eLpNorm_ne_top
  refine hreg x₀ R N (halfSpace ℓ c) u hR (by linarith) hu2
    (hasInteriorBalls_halfSpace hℓ c _ inter_subset_right)
    (havg.trans_le (ENNReal.ofReal_le_ofReal (by linarith))) fun z hz ↦ ?_
  have hR2 : 0 < R / 2 := by positivity
  have hsub : ball z (R / 2) ⊆ ball x₀ R := ball_subset_ball' (by linarith [mem_ball.1 hz.1])
  have hsubH : ball z (R / 2) ∩ H ⊆ ball x₀ R ∩ H := inter_subset_inter_left _ hsub
  have hzR : z ∈ ball x₀ R ∩ H := hsubH ⟨mem_ball_self hR2, hz.2⟩
  have hΩ : (⟨ball z (R / 2), isOpen_ball⟩ ⊓ halfSpace ℓ c : Opens (𝔼 d)) ≤
    ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c := hsubH
  have hm := Measure.restrict_mono hsubH (le_refl (volume : Measure (𝔼 d)))
  have hhol : ∀ {G : Type} [NormedAddCommGroup G] {K : ℝ≥0} {g : (𝔼 d) → G},
      HolderOnWith K α g (ball x₀ R ∩ H) →
      ∀ x ∈ ball z (R / 2) ∩ H, ‖g x - g z‖ ≤ K * dist x z ^ (α : ℝ) := fun hg x hx ↦ by
    rw [← dist_eq_norm]
    exact hg.dist_le (hsubH hx) hzR
  have hX : eLpNorm u 2 (((euclidean d).avgMeasure z (R / 2)).restrict H) ≤
      ENNReal.ofReal (2 ^ (d : ℕ) * a) := by
    have h1 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset (G := euclidean d)
      one_le_two hR2 (by linarith : R / 2 ≤ R) hsub H u
    rwa [havg, ← ENNReal.ofReal_mul (by positivity), div_div_cancel₀ hR.ne',
      show (euclidean d).dim = ((d : ℕ) : ℝ) from rfl, Real.rpow_natCast] at h1
  obtain ⟨c₀, l, hcl⟩ := hpt z (R / 2) ℓ c A b F f u KA KF B (2 ^ (d : ℕ) * a) hR2 hℓ hz.2
    (hu.mono hΩ) (hu0.mono_set hsub) (hA.mono hΩ) (hsym z hzR) (hhol hAh)
    (le_trans (by gcongr; linarith) hKA) (hb.mono_measure hm)
    (ae_restrict_of_ae_restrict_of_subset hsubH hB) hB0
    ((mul_le_mul_of_nonneg_left (by linarith) hB0).trans hBR) (hf.mono_measure hm)
    (((hFh.continuousOn hα).aestronglyMeasurable (measurableSet_ball.inter hHm)).mono_measure hm)
    (hhol hFh) (by positivity) hX
  have hρ2 : σ / 2 * R = σ * (R / 2) := by ring
  refine ⟨c₀, l, fun r hr hrρ ↦ (hcl r hr (hrρ.trans_eq hρ2)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [← hρ2, mul_assoc C₃ (2 ^ (d : ℕ) + 1)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₃.le) (by positivity)
  have h1 : (eLpNorm f q (volume.restrict (ball z (R / 2) ∩ H))).toReal ≤ nf :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hm)
  have h2 : 0 ≤ 2 - (d : ℝ) / q := by linarith
  have h3 : KF * (R / 2) ^ (1 + (α : ℝ)) + (R / 2) ^ (2 - (d : ℝ) / q) *
      (eLpNorm f q (volume.restrict (ball z (R / 2) ∩ H))).toReal ≤
        KF * R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) * nf := by
    gcongr <;> linarith
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (d : ℕ)) hG0
  rw [hN]
  linarith

end EllipticRegularity
