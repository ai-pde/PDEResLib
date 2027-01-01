import PDEResLib.EllipticRegularity.Elliptic.Boundary.AffineApprox
import PDEResLib.EllipticRegularity.Elliptic.Schauder.QuadraticDecay
import PDEResLib.Toolkit.Calculus.Cutoffs.ReluPowerKink

/-!
# Approximation by polynomials of degree two up to a flat boundary

A weak solution of `−∇·(A₀ ∇u) = f` in `B_ρ(z) ∩ H`, `z ∈ H`, with a constant symmetric matrix `A₀`,
zero boundary values on `B_ρ(z) ∩ ∂H` and `f` Hölder continuous at `z`, is approximated at `z` by
polynomials of degree two with the error `r^{2+α}`. The constants do not depend on the distance of
`z` to `∂H`.

Near the hyperplane `{ℓ = c}` a multiple of `(ℓ − c)²` is subtracted from `u`. It has zero boundary
values, and the right side of the difference vanishes at `z`, so that its odd extension is Hölder
continuous at `z`.

## Main results

* `exists_quadratic_approx_halfSpace`: the approximation by polynomials of degree two.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

section Square

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {c a : ℝ}

/-- The quadratic part of the polynomial `a (ℓ − c)²`. -/
def squareForm (ℓ : E →L[ℝ] ℝ) (a : ℝ) : E →L[ℝ] E →L[ℝ] ℝ := (2 * a) • ℓ.smulRight ℓ

/-- The value of the quadratic part. -/
theorem squareForm_apply (x y : E) : squareForm ℓ a x y = 2 * a * (ℓ x * ℓ y) := by
  simp [squareForm]

/-- The function `a (ℓ − c)²` as a polynomial of degree two with the center `z`. -/
theorem square_eq_quadPoly (z : E) : (fun x ↦ a * (ℓ x - c) ^ 2) =
    quadPoly z (a * (ℓ z - c) ^ 2) ((2 * a * (ℓ z - c)) • ℓ) (squareForm ℓ a) := by
  funext x
  simp only [quadPoly, squareForm_apply, smul_apply, smul_eq_mul]
  rw [map_sub]
  ring

/-- The second differential of the function `a (ℓ − c)²`. -/
theorem fderiv_fderiv_square (x : E) :
    fderiv ℝ (fderiv ℝ fun x ↦ a * (ℓ x - c) ^ 2) x = squareForm ℓ a := by
  have h1 : (fderiv ℝ fun x ↦ a * (ℓ x - c) ^ 2) = fun x ↦ (2 * a * (ℓ x - c)) • ℓ := by
    funext x
    have h2 := (((ℓ.hasFDerivAt (x := x)).sub_const c).pow 2).const_mul a
    refine (HasFDerivAt.congr_fderiv h2 ?_).fderiv
    ext y
    simp
    ring
  have h3 : HasFDerivAt (fun x ↦ (2 * a * (ℓ x - c)) • ℓ) (squareForm ℓ a) x := by
    have h4 := (((ℓ.hasFDerivAt (x := x)).sub_const c).const_mul (2 * a)).smul_const ℓ
    refine h4.congr_fderiv ?_
    ext y w
    simp [squareForm_apply]
    ring
  rw [h1, h3.fderiv]

/-- The trace of the quadratic part: `tr(A₀ ℓ ⊗ ℓ) = ℓ(A₀ n)`, where `n` represents `ℓ`. -/
theorem hessianTrace_squareForm [FiniteDimensional ℝ E] (A₀ : E →L[ℝ] E) {n : E}
    (hn : ∀ x, ℓ x = inner ℝ n x) : hessianTrace A₀ (squareForm ℓ a) =
      2 * a * inner ℝ (A₀ n) n := by
  set e := stdOrthonormalBasis ℝ E
  have h1 : A₀ n = ∑ i, inner ℝ (e i) n • A₀ (e i) := by
    conv_lhs => rw [← e.sum_repr' n]
    simp only [map_sum, map_smul]
  rw [h1, sum_inner, hessianTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [squareForm_apply, hn, hn, inner_smul_left, real_inner_comm (A₀ (e i)) n,
    real_inner_comm n (e i)]
  simp [e]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The extension by zero of `a (ℓ − c)²` from the half-space is in `H¹` of balls. -/
theorem memWkp_indicator_square (z : E) (r : ℝ) :
    MemWkp volume ⟨ball z r, isOpen_ball⟩ 2 1
      ((halfSpace ℓ c : Set E).indicator fun x ↦ a * (ℓ x - c) ^ 2) := by
  have h1 : (halfSpace ℓ c : Set E).indicator (fun x ↦ a * (ℓ x - c) ^ 2) =
      fun x ↦ a * ReluPower.reluPow 2 (ℓ x - c) := by
    funext x
    rcases lt_or_ge c (ℓ x) with h | h
    · rw [indicator_of_mem (show x ∈ (halfSpace ℓ c : Set E) from h),
        ReluPower.reluPow_of_nonneg (sub_nonneg.2 h.le)]
    · rw [indicator_of_notMem (fun h' : c < ℓ x ↦ h.not_gt h'),
        ReluPower.reluPow_of_nonpos two_ne_zero (sub_nonpos.2 h), mul_zero]
  have h2 : ContDiff ℝ 1 fun x ↦ a * ReluPower.reluPow 2 (ℓ x - c) :=
    contDiff_const.mul ((ReluPower.contDiff_reluPow_succ 1).comp (ℓ.contDiff.sub contDiff_const))
  rw [h1]
  exact memWkp_of_contDiffOn_of_isCompact (Ω := ⊤) h2.contDiffOn (isCompact_closedBall z r)
    ball_subset_closedBall (subset_univ _)

end Square

/-- **The odd extension of a solution with constant coefficients.** -/
theorem isWeakSolution_reflectGlue_of_const {z : 𝔼 d} {ρ ρ' c : ℝ} {ℓ : (𝔼 d) →L[ℝ] ℝ} {v : 𝔼 d}
    (hv : ℓ v = 1) {A₀ : (𝔼 d) →L[ℝ] 𝔼 d} (hrefl : reflectCoeff ℓ v A₀ = A₀) (hρ : ρ' ≤ ρ)
    (hB : ∀ x ∈ ball z ρ', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ ball z ρ) {f u : (𝔼 d) → ℝ}
    (hu : IsWeakSolution (⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ c) (fun _ ↦ A₀) 0 f 0 u)
    (hu0 : MemWkp volume ⟨ball z ρ, isOpen_ball⟩ 2 1 ((halfSpace ℓ c : Set (𝔼 d)).indicator u))
    (hf : IntegrableOn f (ball z ρ ∩ halfSpace ℓ c)) :
    IsWeakSolution ⟨ball z ρ', isOpen_ball⟩ (fun _ ↦ A₀) 0 (reflectGlue ℓ hv c f fun x ↦ -f x) 0
      (reflectGlue ℓ hv c u fun x ↦ -u x) := by
  set U : Opens (𝔼 d) := ⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ c with hU
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (𝔼 d))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  have hP : IntegrableOn (fun x ↦ A₀ (weakGrad U u x)) U :=
    (A₀.comp_memLp' ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp_memLp' (hu.1.memLp_weakFDeriv le_rfl))).integrable one_le_two
  have h1 := hu.reflectGlue (B' := ⟨ball z ρ', isOpen_ball⟩) hv hB (ball_subset_ball hρ)
    measure_ball_lt_top.ne hu0 hP (integrable_zero _ _ _) (by simp) hf
  have e1 : (reflectGlue ℓ hv c (fun _ ↦ A₀) fun _ ↦ reflectCoeff ℓ v A₀) = fun _ ↦ A₀ := by
    funext x
    rw [hrefl]
    exact ite_self _
  have e2 : (reflectGlue ℓ hv c (0 : (𝔼 d) → 𝔼 d) fun x ↦
      reflectionLinear ℓ v ((0 : (𝔼 d) → 𝔼 d) x)) = 0 := by
    funext x
    unfold reflectGlue
    simp
  have e3 : (reflectGlue ℓ hv c (0 : (𝔼 d) → 𝔼 d) fun x ↦
      -reflectionLinear ℓ v ((0 : (𝔼 d) → 𝔼 d) x)) = 0 := by
    funext x
    unfold reflectGlue
    simp
  rwa [e1, e2, e3] at h1

/-- **Subtracting the square.** The difference of `u` and the multiple of `(ℓ − c)²` with the same
value of the operator at `z`: the equation, the zero boundary values and the bound of the
average, if `z` is close to the hyperplane. -/
private theorem sub_square {z : 𝔼 d} {ρ c lam X : ℝ} (hρ : 0 < ρ) (hX : 0 ≤ X)
    {ℓ : (𝔼 d) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hzρ : |ℓ z - c| ≤ ‖ℓ‖ * ρ) {A₀ : (𝔼 d) →L[ℝ] 𝔼 d}
    (hlam : 0 < lam) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) {f u : (𝔼 d) → ℝ}
    (hu : IsWeakSolution (⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ c) (fun _ ↦ A₀) 0 f 0 u)
    (hu0 : MemWkp volume ⟨ball z ρ, isOpen_ball⟩ 2 1 ((halfSpace ℓ c : Set (𝔼 d)).indicator u))
    (hf : IntegrableOn f (ball z ρ ∩ halfSpace ℓ c)) (f₀ : ℝ)
    (huX : eLpNorm u 2 (((euclidean d).avgMeasure z ρ).restrict (halfSpace ℓ c)) ≤
      ENNReal.ofReal X) :
    ∃ a : ℝ, IsWeakSolution (⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ c) (fun _ ↦ A₀) 0
        (fun x ↦ f x - f₀) 0 (fun x ↦ u x - a * (ℓ x - c) ^ 2) ∧
      MemWkp volume ⟨ball z ρ, isOpen_ball⟩ 2 1
        ((halfSpace ℓ c : Set (𝔼 d)).indicator fun x ↦ u x - a * (ℓ x - c) ^ 2) ∧
      eLpNorm (fun x ↦ u x - a * (ℓ x - c) ^ 2) 2
        (((euclidean d).avgMeasure z ρ).restrict (halfSpace ℓ c)) ≤
          ENNReal.ofReal (X + 2 / lam * (ρ ^ 2 * |f₀|)) := by
  set U : Opens (𝔼 d) := ⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ c with hU
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (𝔼 d))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  set n := (InnerProductSpace.toDual ℝ (𝔼 d)).symm ℓ with hn
  have hnn : ‖n‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ _
  have hℓ0 : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  set t := inner ℝ (A₀ n) n with ht
  have ht1 : lam * ‖ℓ‖ ^ 2 ≤ t := hnn ▸ hlow n
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  set a := -(f₀ / (2 * t)) with ha
  set p : (𝔼 d) → ℝ := fun x ↦ a * (ℓ x - c) ^ 2 with hp
  have hpc : ContDiff ℝ 2 p := by fun_prop
  have hpm : MemWkp volume U 2 1 p := memWkp_of_contDiffOn_of_isCompact (Ω := ⊤)
    (hpc.of_le one_le_two).contDiffOn (isCompact_closedBall z ρ)
    (inter_subset_left.trans ball_subset_closedBall) (subset_univ _)
  have hps : IsWeakSolution U (fun _ ↦ A₀) 0 (fun _ ↦ f₀) 0 p := by
    have h1 := isWeakSolution_of_contDiffOn (Ω := U) A₀ hpc.contDiffOn hpm
    have h2 : (fun x ↦ -hessianTrace A₀ (fderiv ℝ (fderiv ℝ p) x)) = fun _ ↦ f₀ := by
      funext x
      rw [hp, fderiv_fderiv_square, hessianTrace_squareForm A₀
        fun x ↦ (InnerProductSpace.toDual_symm_apply).symm, ← hn, ← ht, ha]
      field_simp
    rwa [h2] at h1
  have hP : ∀ {w : (𝔼 d) → ℝ}, MemWkp volume U 2 1 w →
      IntegrableOn (fun x ↦ A₀ (weakGrad U w x)) U := fun hw ↦
    (A₀.comp_memLp' ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp_memLp' (hw.memLp_weakFDeriv le_rfl))).integrable one_le_two
  refine ⟨a, ?_, ?_, ?_⟩
  · have h1 := hu.sub hps (hP hu.1) (hP hpm) (integrable_zero _ _ _) (integrable_zero _ _ _)
      (by simp) (by simp) hf (integrable_const f₀)
    rw [sub_zero] at h1
    exact h1
  · have h1 : (halfSpace ℓ c : Set (𝔼 d)).indicator (fun x ↦ u x - a * (ℓ x - c) ^ 2) =
        (halfSpace ℓ c : Set (𝔼 d)).indicator u - (halfSpace ℓ c : Set (𝔼 d)).indicator p :=
      indicator_sub _ _ _
    rw [h1]
    exact hu0.sub (memWkp_indicator_square z ρ)
  · refine (eLpNorm_sub_le (f := u) (g := p) one_le_two).trans ?_
    rw [ENNReal.ofReal_add hX (by positivity)]
    refine add_le_add huX ?_
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hρ
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_le_of_ae_bound (C := 2 / lam * (ρ ^ 2 * |f₀|))
        hpc.continuous.aestronglyMeasurable ?_).trans_eq (by simp))
    rw [CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) z hρ]
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have h1 : |ℓ x - c| ≤ 2 * (‖ℓ‖ * ρ) := by
      have h2 : |ℓ (x - z)| ≤ ‖ℓ‖ * ρ :=
        (ℓ.le_opNorm _).trans (by gcongr; exact (mem_ball_iff_norm.1 hx).le)
      have h3 : ℓ x - c = ℓ (x - z) + (ℓ z - c) := by rw [map_sub]; ring
      rw [h3]
      exact (abs_add_le _ _).trans (by linarith)
    calc ‖p x‖ = |f₀| / (2 * t) * |ℓ x - c| ^ 2 := by
          rw [hp, Real.norm_eq_abs, abs_mul, ha, abs_neg, abs_div,
            abs_of_pos (by positivity : 0 < 2 * t), abs_pow]
      _ ≤ |f₀| / (2 * (lam * ‖ℓ‖ ^ 2)) * (2 * (‖ℓ‖ * ρ)) ^ 2 := by gcongr
      _ = _ := by field_simp

/-- **Approximation by polynomials of degree two up to a flat boundary.** Let `u` be a weak solution
of `−∇·(A₀ ∇u) = f` in `B_ρ(z) ∩ H`, `z ∈ H`, whose extension by zero is in `H¹(B_ρ(z))`, with a
constant symmetric matrix `A₀` and `|f(x) − f(z)| ≤ M (|x − z|/ρ)^α`. Then there is a polynomial of
degree two which approximates `u` with the error `C (X + ρ² |f(z)| + ρ² M) (r/ρ)^{2+α}` in the
square mean over `B_r(z) ∩ H` for all `r ≤ σ ρ`, where `X` is the square mean of `u` over
`B_ρ(z) ∩ H`. -/
theorem exists_quadratic_approx_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧ ∀ (z : 𝔼 d) (ρ M X : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (c : ℝ)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (f u : (𝔼 d) → ℝ), 0 < ρ → 0 ≤ M → 0 ≤ X → ℓ ≠ 0 → c < ℓ z →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ ξ η, inner ℝ (A₀ ξ) η = inner ℝ ξ (A₀ η)) →
      IsWeakSolution (⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ c) (fun _ ↦ A₀) 0 f 0 u →
      MemWkp volume ⟨ball z ρ, isOpen_ball⟩ 2 1 ((halfSpace ℓ c : Set (𝔼 d)).indicator u) →
      AEStronglyMeasurable f (volume.restrict (ball z ρ ∩ halfSpace ℓ c)) →
      (∀ x ∈ ball z ρ ∩ halfSpace ℓ c, |f x - f z| ≤ M * (‖x - z‖ / ρ) ^ α) →
      eLpNorm u 2 (((euclidean d).avgMeasure z ρ).restrict (halfSpace ℓ c)) ≤ ENNReal.ofReal X →
      ∃ c₀ l B, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ σ * ρ →
        eLpNorm (u - quadPoly z c₀ l B) 2
          (((euclidean d).avgMeasure z r).restrict (halfSpace ℓ c)) ≤
            ENNReal.ofReal (C * (X + ρ ^ 2 * |f z| + ρ ^ 2 * M) * (r / ρ) ^ (2 + α)) := by
  obtain ⟨C, hC, happ⟩ := exists_quadratic_approximation d hα hα1 hlam Lam
  set L : ℝ := 1 + 2 * (|Lam| / lam) with hL
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  set K : ℝ := 2 * L ^ (d : ℕ) * (1 + 2 / lam) + 1 + L with hK
  have hK0 : 0 < K := by positivity
  refine ⟨1 / L, C * K * L ^ (2 + α), by positivity, (div_le_one hL0).2 hL1, by positivity,
    fun z ρ M X ℓ c A₀ f u hρ hM hX hℓ hz hlow hup hsym hu hu0 hfm hf huX ↦ ?_⟩
  set ρ' := ρ / L with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρρ : ρ' ≤ ρ := div_le_self hρ.le hL1
  have hLρ : 1 / L * ρ = ρ' := by rw [hρ']; ring
  have hHm : MeasurableSet (halfSpace ℓ c : Set (𝔼 d)) := (halfSpace ℓ c).isOpen.measurableSet
  set Y := X + ρ ^ 2 * |f z| + ρ ^ 2 * M with hY
  have hY0 : 0 ≤ Y := by positivity
  have hfz := abs_nonneg (f z)
  have hscale : ∀ r, 0 < r → (r / ρ') ^ (2 + α) = L ^ (2 + α) * (r / ρ) ^ (2 + α) := fun r hr ↦ by
    rw [← Real.mul_rpow hL0.le (by positivity)]
    congr 1
    rw [hρ']
    field_simp
  -- it suffices to extend a multiple of the solution to the full ball
  suffices h : ∃ c₀ l B, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ ρ' →
      eLpNorm (u - quadPoly z c₀ l B) 2 (((euclidean d).avgMeasure z r).restrict (halfSpace ℓ c)) ≤
        ENNReal.ofReal (C * (K * Y) * (r / ρ') ^ (2 + α)) by
    obtain ⟨c₀, l, B, hB, h⟩ := h
    refine ⟨c₀, l, B, hB, fun r hr hrρ ↦ (h r hr (hrρ.trans_eq hLρ)).trans_eq ?_⟩
    rw [hscale r hr]
    congr 1
    ring
  have hMα : ∀ x, M * (‖x - z‖ / ρ) ^ α ≤ M * (‖x - z‖ / ρ') ^ α := fun x ↦ by gcongr
  have h2l : 0 ≤ 2 / lam := by positivity
  have hLd : 1 ≤ L ^ (d : ℕ) := one_le_pow₀ hL1
  by_cases hfar : ‖ℓ‖ * ρ' ≤ ℓ z - c
  · -- the ball is contained in the half-space
    have hsub : ball z ρ' ⊆ ball z ρ ∩ halfSpace ℓ c := fun x hx ↦ by
      refine ⟨ball_subset_ball hρρ hx, ?_⟩
      change c < ℓ x
      have hℓ0 : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
      have h1 : |ℓ (x - z)| < ‖ℓ‖ * ρ' :=
        (ℓ.le_opNorm _).trans_lt (by gcongr; exact mem_ball_iff_norm.1 hx)
      rw [map_sub] at h1
      linarith [neg_abs_le (ℓ x - ℓ z)]
    have hres : ((euclidean d).avgMeasure z ρ').restrict (halfSpace ℓ c) =
        (euclidean d).avgMeasure z ρ' := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [CylinderGeometry.ae_avgMeasure_iff _ hρ'0]
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using (hsub hx).2
    have hX' : eLpNorm u 2 ((euclidean d).avgMeasure z ρ') ≤ ENNReal.ofReal (L ^ (d : ℕ) * X) := by
      have h1 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset (G := euclidean d)
        (z := z) (z' := z) one_le_two hρ'0 hρρ (ball_subset_ball hρρ) (halfSpace ℓ c) u
      rw [hres] at h1
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) huX
      change (ρ / ρ') ^ ((d : ℕ) : ℝ) = _
      rw [show ρ / ρ' = L by rw [hρ']; field_simp]
    obtain ⟨c₀, l, B, hB, h⟩ := happ z ρ' (f z) M (L ^ (d : ℕ) * X) A₀ f u hρ'0 hM (by positivity)
      hlow hup (hu.mono hsub) (hfm.mono_measure (Measure.restrict_mono hsub le_rfl))
      ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun x hx ↦
        (hf x (hsub hx)).trans (hMα x))) hX'
    refine ⟨c₀, l, B, hB, fun r hr hrρ ↦ (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((h r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_))⟩
    gcongr
    have h1 : ρ' ^ 2 * |f z| ≤ ρ ^ 2 * |f z| := by gcongr
    have h2 : ρ' ^ 2 * M ≤ ρ ^ 2 * M := by gcongr
    have h3 : L ^ (d : ℕ) * X + ρ ^ 2 * |f z| + ρ ^ 2 * M ≤ L ^ (d : ℕ) * Y + Y := by
      have h4 : 0 ≤ L ^ (d : ℕ) * (ρ ^ 2 * |f z| + ρ ^ 2 * M) + X := by positivity
      rw [hY]
      linarith
    have h5 : L ^ (d : ℕ) * Y + Y ≤ K * Y := by
      have h6 : 0 ≤ (L ^ (d : ℕ) + 2 * L ^ (d : ℕ) * (2 / lam) + L) * Y := by positivity
      rw [hK]
      linarith
    linarith
  · -- the ball is close to the hyperplane
    have hzρ : |ℓ z - c| ≤ ‖ℓ‖ * ρ := by
      rw [abs_of_pos (sub_pos.2 hz)]
      exact (not_le.1 hfar).le.trans (by gcongr)
    obtain ⟨v, hv, hrefl, hvL⟩ := exists_conormal hℓ hlam hlow (hup.trans (le_abs_self _)) hsym
    have hfin : IsFiniteMeasure (volume.restrict (ball z ρ ∩ halfSpace ℓ c)) :=
      isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
    have hfi : IntegrableOn f (ball z ρ ∩ halfSpace ℓ c) := by
      refine (MemLp.of_bound hfm (|f z| + M) ?_ : MemLp f 1 _).integrable le_rfl
      filter_upwards [ae_restrict_mem (measurableSet_ball.inter hHm)] with x hx
      have h1 : (‖x - z‖ / ρ) ^ α ≤ 1 := Real.rpow_le_one (by positivity)
        ((div_le_one hρ).2 (mem_ball_iff_norm.1 hx.1).le) hα.le
      have h2 := (hf x hx).trans (mul_le_of_le_one_right hM h1)
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (f x) (f z)]
    obtain ⟨a, hw, hw0, hwX⟩ := sub_square hρ hX hℓ hzρ hlam hlow hu hu0 hfi (f z) huX
    have hSB : ∀ x ∈ ball z ρ', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ ball z ρ :=
      fun x hx hxc ↦ hyperplaneReflection_mem_ball hv hL0 hvL hz.le hx hxc
    set w := fun x ↦ u x - a * (ℓ x - c) ^ 2 with hwdef
    set g := fun x ↦ f x - f z with hg
    have hgi : IntegrableOn g (ball z ρ ∩ halfSpace ℓ c) := Integrable.sub hfi (integrable_const _)
    have hs := isWeakSolution_reflectGlue_of_const hv hrefl hρρ hSB hw hw0 hgi
    have hgz : reflectGlue ℓ hv c g (fun x ↦ -g x) z = 0 := by
      rw [reflectGlue_of_lt hv hz]
      exact sub_self (f z)
    have hgh := ae_norm_reflectGlue_sub_le (B := ⟨ball z ρ, isOpen_ball⟩)
      (B' := ⟨ball z ρ', isOpen_ball⟩) hv hα hα1 (by positivity : 0 ≤ M / ρ ^ α) hvL le_rfl hSB
      (ball_subset_ball hρρ) hz (g := g) (Φ := fun y ↦ -y) (fun y ↦ by simp [hg]) fun x hx ↦ by
        have h1 := hf x hx
        rw [Real.div_rpow (norm_nonneg _) hρ.le, ← dist_eq_norm] at h1
        simp only [hg, sub_self, sub_zero, Real.norm_eq_abs]
        refine h1.trans_eq (by ring)
    have hX' := eLpNorm_reflectGlue_avgMeasure_le hv hρ'0 hρρ hSB hw.1.memLp.aestronglyMeasurable
      hwX (by positivity)
    rw [show ρ / ρ' = L by rw [hρ']; field_simp] at hX'
    obtain ⟨c₀, l, B, hB, h⟩ := happ z ρ' 0 (L * M) _ A₀ _ _ hρ'0 (by positivity) (by positivity)
      hlow hup hs (aestronglyMeasurable_reflectGlue (B := ⟨ball z ρ, isOpen_ball⟩)
        (B' := ⟨ball z ρ', isOpen_ball⟩) hv hSB (ball_subset_ball hρρ) hgi.aestronglyMeasurable
          hgi.aestronglyMeasurable.neg) (by
        filter_upwards [hgh] with x hx
        rw [hgz, dist_eq_norm] at hx
        calc _ ≤ 1 * L * (M / ρ ^ α) * ‖x - z‖ ^ α := hx
          _ = L * (M * (‖x - z‖ / ρ) ^ α) := by rw [Real.div_rpow (norm_nonneg _) hρ.le]; ring
          _ ≤ L * (M * (‖x - z‖ / ρ') ^ α) := by gcongr
          _ = _ := by ring) hX'
    refine ⟨c₀ + a * (ℓ z - c) ^ 2, l + (2 * a * (ℓ z - c)) • ℓ, B + squareForm ℓ a, fun v v' ↦ ?_,
      fun r hr hrρ ↦ ?_⟩
    · simp only [add_apply, squareForm_apply, hB v v']
      ring
    have e1 : eLpNorm (u - quadPoly z (c₀ + a * (ℓ z - c) ^ 2) (l + (2 * a * (ℓ z - c)) • ℓ)
        (B + squareForm ℓ a)) 2 (((euclidean d).avgMeasure z r).restrict (halfSpace ℓ c)) =
        eLpNorm (reflectGlue ℓ hv c w (fun x ↦ -w x) - quadPoly z c₀ l B) 2
          (((euclidean d).avgMeasure z r).restrict (halfSpace ℓ c)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hHm] with x hx
      rw [← quadPoly_add, ← square_eq_quadPoly, Pi.sub_apply, Pi.sub_apply,
        reflectGlue_of_lt hv hx, hwdef, Pi.add_apply]
      ring
    rw [e1]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((h r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_))
    gcongr
    rw [abs_zero, mul_zero, add_zero]
    have h1 : ρ' ^ 2 * (L * M) ≤ L * (ρ ^ 2 * M) := by
      calc ρ' ^ 2 * (L * M) ≤ ρ ^ 2 * (L * M) := by gcongr
        _ = _ := by ring
    have h2 : X + 2 / lam * (ρ ^ 2 * |f z|) ≤ (1 + 2 / lam) * Y := by
      have h3 : 0 ≤ ρ ^ 2 * |f z| + ρ ^ 2 * M + 2 / lam * (X + ρ ^ 2 * M) := by positivity
      rw [hY]
      linarith
    have h3 : ρ ^ 2 * M ≤ Y := by
      have : 0 ≤ X + ρ ^ 2 * |f z| := by positivity
      linarith
    calc 2 * L ^ (d : ℕ) * (X + 2 / lam * (ρ ^ 2 * |f z|)) + ρ' ^ 2 * (L * M) ≤
          2 * L ^ (d : ℕ) * ((1 + 2 / lam) * Y) + L * Y := by
          refine add_le_add (by gcongr) (h1.trans (by gcongr))
      _ ≤ 2 * L ^ (d : ℕ) * ((1 + 2 / lam) * Y) + L * Y + Y := le_add_of_nonneg_right hY0
      _ = _ := by rw [hK]; ring

end EllipticRegularity
