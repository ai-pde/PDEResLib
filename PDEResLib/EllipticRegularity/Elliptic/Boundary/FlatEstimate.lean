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
  have he2 : ℓ e = ‖ℓ‖ * (r / 2) := by
    rw [he, map_smul, hℓn, smul_eq_mul]
    field_simp
  refine ⟨z + e, fun y hy ↦ ?_⟩
  rw [mem_ball_iff_norm] at hy
  have h1 : y - z = (y - (z + e)) + e := by abel
  refine ⟨?_, ?_⟩
  · rw [mem_ball_iff_norm, h1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [he1]
    linarith
  · change c < ℓ y
    have h2 : ℓ y = ℓ z + ℓ e + ℓ (y - (z + e)) := by
      rw [← map_add, ← map_add]
      congr 1
      abel
    have h3 : |ℓ (y - (z + e))| < ‖ℓ‖ * (r / 2) :=
      (ℓ.le_opNorm _).trans_lt (by gcongr; linarith)
    have h4 := neg_abs_le (ℓ (y - (z + e)))
    rw [h2, he2]
    linarith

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
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  obtain ⟨σ, C₃, hσ, hσ1, hC₃, hpt⟩ := exists_affine_approx_halfSpace d hα' hα1' hq hαq hlam Lam κ
  obtain ⟨C₄, hC₄, hrep⟩ := exists_contDiffOn_of_affine_approx_within (d : ℕ) one_le_two hα'
    one_half_pos one_half_lt_one.le
  set D : ℝ := (2 / σ) ^ (d : ℕ) with hD
  have hD0 : 0 < D := by positivity
  set C₅ := C₃ * (2 ^ (d : ℕ) + 1) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  refine ⟨2 / σ * (C₄ * (D + C₅)) * (1 + (2 / σ) ^ (α : ℝ)), by positivity,
    fun x₀ R ℓ c A b F f u KA KF B hR hℓ hu hu0 hA hsym hAh hKA hb hB hB0 hBR hf hFh N hN ↦ ?_⟩
  set H : Set (𝔼 d) := ((halfSpace ℓ c : Opens (𝔼 d)) : Set (𝔼 d)) with hH
  have hHm : MeasurableSet H := (halfSpace ℓ c).isOpen.measurableSet
  set a := (eLpNorm u 2 (((euclidean d).avgMeasure x₀ R).restrict H)).toReal with ha
  set nf := (eLpNorm f q (volume.restrict (ball x₀ R ∩ H))).toReal with hnf
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hnf0 : 0 ≤ nf := ENNReal.toReal_nonneg
  set G := KF * R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) * nf with hG
  have hG0 : 0 ≤ G := by positivity
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  set S := ball x₀ (R / 2) ∩ H with hS
  have hSo : IsOpen S := isOpen_ball.inter (halfSpace ℓ c).isOpen
  have hR2 : 0 < R / 2 := by positivity
  have hSR : S ⊆ ball x₀ R ∩ H := inter_subset_inter_left _ (ball_subset_ball (by linarith))
  set ρ := σ * (R / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR2 : ρ ≤ R / 2 := mul_le_of_le_one_left hR2.le hσ1
  have hRρ : R = 2 / σ * ρ := by
    rw [hρ]
    field_simp
  have hsub : ∀ z ∈ S, ball z (R / 2) ⊆ ball x₀ R := fun z hz ↦ ball_subset_ball' (by
    linarith [mem_ball.1 hz.1])
  have hsubH : ∀ z ∈ S, ball z (R / 2) ∩ H ⊆ ball x₀ R ∩ H := fun z hz ↦
    inter_subset_inter_left _ (hsub z hz)
  -- the averages of `u`
  have hu2 : MemLp u 2 (volume.restrict (ball x₀ R ∩ H)) := hu.1.memLp
  have hμ : ((euclidean d).avgMeasure x₀ R).restrict H =
      (volume (ball x₀ R))⁻¹ • volume.restrict (ball x₀ R ∩ H) := by
    change ((volume (ball x₀ R))⁻¹ • volume.restrict (ball x₀ R)).restrict H = _
    rw [Measure.restrict_smul, Measure.restrict_restrict hHm, inter_comm]
  have havg : eLpNorm u 2 (((euclidean d).avgMeasure x₀ R).restrict H) = ENNReal.ofReal a := by
    rw [ha, ENNReal.ofReal_toReal]
    rw [hμ]
    exact (hu2.smul_measure
      (ENNReal.inv_ne_top.2 (measure_ball_pos volume _ hR).ne')).eLpNorm_ne_top
  have hXr : ∀ z ∈ S, ∀ r, 0 < r → r ≤ R / 2 →
      eLpNorm u 2 (((euclidean d).avgMeasure z r).restrict H) ≤
        ENNReal.ofReal ((R / r) ^ (d : ℕ) * a) := fun z hz r hr hrR ↦ by
    have h1 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset (G := euclidean d)
      one_le_two hr (by linarith : r ≤ R) ((ball_subset_ball hrR).trans (hsub z hz)) H u
    refine h1.trans_eq ?_
    rw [havg, ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast]
    rfl
  have hXz : ∀ z ∈ S, eLpNorm u 2 (((euclidean d).avgMeasure z ρ).restrict H) ≤
      ENNReal.ofReal (D * a) := fun z hz ↦ by
    have h1 := hXr z hz ρ hρ0 hρR2
    rwa [show R / ρ = 2 / σ by rw [hRρ, mul_div_cancel_right₀ _ hρ0.ne']] at h1
  -- approximation by affine functions at every point
  have happ : ∀ z ∈ S, ∃ (c₀ : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ ρ →
      eLpNorm (fun y ↦ u y - (c₀ + l (y - z))) 2 (((euclidean d).avgMeasure z r).restrict H) ≤
        ENNReal.ofReal (C₅ * N * (r / ρ) ^ (1 + (α : ℝ))) := fun z hz ↦ by
    have hΩ : (⟨ball z (R / 2), isOpen_ball⟩ ⊓ halfSpace ℓ c : Opens (𝔼 d)) ≤
      ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c := hsubH z hz
    have hm := Measure.restrict_mono (hsubH z hz) (le_refl (volume : Measure (𝔼 d)))
    have hRα : (R / 2) ^ (α : ℝ) ≤ R ^ (α : ℝ) :=
      Real.rpow_le_rpow hR2.le (by linarith) hα'.le
    obtain ⟨c₀, l, hcl⟩ := hpt z (R / 2) ℓ c A b F f u KA KF B (2 ^ (d : ℕ) * a) hR2 hℓ hz.2
      (hu.mono hΩ) (hu0.mono_set (hsub z hz)) (hA.mono hΩ) (hsym z (hSR hz))
      (fun x hx ↦ by
        rw [← dist_eq_norm]
        exact hAh.dist_le (hsubH z hz hx) (hSR hz))
      ((mul_le_mul_of_nonneg_left hRα KA.coe_nonneg).trans hKA)
      (hb.mono_measure hm) (ae_restrict_of_ae_restrict_of_subset (hsubH z hz) hB) hB0
      ((mul_le_mul_of_nonneg_left (by linarith) hB0).trans hBR) (hf.mono_measure hm)
      (((hFh.continuousOn hα).aestronglyMeasurable
        (measurableSet_ball.inter hHm)).mono_measure hm)
      (fun x hx ↦ by
        rw [← dist_eq_norm]
        exact hFh.dist_le (hsubH z hz hx) (hSR hz)) (by positivity) (by
          have h1 := hXr z hz (R / 2) hR2 le_rfl
          rwa [show R / (R / 2) = 2 by field_simp] at h1)
    refine ⟨c₀, l, fun r hr hrρ ↦ (hcl r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hC₅, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₃.le
    have h1 : (eLpNorm f q (volume.restrict (ball z (R / 2) ∩ H))).toReal ≤ nf :=
      ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hm)
    have h2 : 0 ≤ 2 - (d : ℝ) / q := by linarith
    have h3 : KF * (R / 2) ^ (1 + (α : ℝ)) + (R / 2) ^ (2 - (d : ℝ) / q) *
        (eLpNorm f q (volume.restrict (ball z (R / 2) ∩ H))).toReal ≤ G := by
      rw [hG]
      gcongr <;> linarith
    have h4 : 0 ≤ 2 ^ (d : ℕ) * G + a := by positivity
    rw [hN]
    linarith
  choose! v l hcl using happ
  have happrox : IsAffineApproxWithin 2 α ρ (C₅ * N) H S u v l := hcl
  obtain ⟨hc1, hfd, hb1, hb2⟩ := hrep H S ρ (C₅ * N) (D * a) u v l hSo hρ0 (by positivity)
    (by positivity) (hasInteriorBalls_halfSpace hℓ c ρ inter_subset_right) happrox hXz
  have hsum : C₄ * (D * a + C₅ * N) ≤ C₄ * (D + C₅) * N := by
    have h5 : a ≤ N := by linarith
    calc C₄ * (D * a + C₅ * N) ≤ C₄ * (D * N + C₅ * N) := by gcongr
      _ = _ := by ring
  have hu1 : IntegrableOn u (ball x₀ R ∩ H) := by
    have : IsFiniteMeasure (volume.restrict (ball x₀ R ∩ H)) := isFiniteMeasure_restrict.2
      (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
    exact hu2.integrable one_le_two
  have happrox' : IsAffineApproxWithin 2 α ρ (C₅ * N) (ball x₀ R ∩ H) S u v l :=
    fun z hz r hr hrρ ↦ (eLpNorm_mono_measure _
      (Measure.restrict_mono inter_subset_right le_rfl)).trans (hcl z hz r hr hrρ)
  refine ⟨v, (ae_restrict_iff' hSo.measurableSet).2 (ae_eq_of_affine_approx_within one_le_two hα'
    hρ0 (isOpen_ball.inter (halfSpace ℓ c).isOpen) hSR hu1 happrox'), hc1, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · rw [hfd x hx]
    calc R * ‖l x‖ = 2 / σ * (ρ * ‖l x‖) := by rw [← mul_assoc, ← hRρ]
      _ ≤ 2 / σ * (C₄ * (D + C₅) * N) :=
          mul_le_mul_of_nonneg_left ((hb1 x hx).trans hsum) (by positivity)
      _ = 2 / σ * (C₄ * (D + C₅)) * 1 * N := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · rw [hfd x hx, hfd y hy]
    have h2 : (dist x y / ρ) ^ (α : ℝ) = (2 / σ) ^ (α : ℝ) * (dist x y / R) ^ (α : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [hRρ]
      field_simp
    calc R * ‖l x - l y‖ = 2 / σ * (ρ * ‖l x - l y‖) := by rw [← mul_assoc, ← hRρ]
      _ ≤ 2 / σ * (C₄ * (D + C₅) * N * (dist x y / ρ) ^ (α : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ((hb2 x hx y hy).trans ?_) (by positivity)
          gcongr
      _ = 2 / σ * (C₄ * (D + C₅)) * (2 / σ) ^ (α : ℝ) * N * (dist x y / R) ^ (α : ℝ) := by
          rw [h2]
          ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left zero_le_one

end EllipticRegularity
