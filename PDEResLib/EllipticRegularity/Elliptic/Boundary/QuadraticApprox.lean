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
  rw [square_eq_quadPoly x]
  refine fderiv_fderiv_quadPoly (fun v w ↦ ?_) x
  rw [squareForm_apply, squareForm_apply, mul_comm (ℓ v)]

/-- The trace of the quadratic part: `tr(A₀ ℓ ⊗ ℓ) = ℓ(A₀ n)`, where `n` represents `ℓ`. -/
theorem hessianTrace_squareForm [FiniteDimensional ℝ E] (A₀ : E →L[ℝ] E) {n : E}
    (hn : ∀ x, ℓ x = inner ℝ n x) : hessianTrace A₀ (squareForm ℓ a) =
      2 * a * inner ℝ (A₀ n) n := by
  have h1 : n = dualVector E ℓ := ext_inner_right ℝ fun y ↦ by
    rw [← hn, dualVector_apply, InnerProductSpace.toDual_symm_apply]
  rw [real_inner_comm, ← hn, h1, ← ContinuousLinearMap.comp_apply, apply_dualVector_eq_sum,
    hessianTrace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ squareForm_apply _ _

/-- **The square with a given value of the operator.** For every `g₀` there is a multiple `p` of
`(ℓ − c)²` with `−tr(A₀ D²p) = g₀`, which is at most `2 ρ² |g₀| / λ` at distances up to `ρ` from a
point that is close to the hyperplane. -/
theorem exists_square_of_hessianTrace_eq [FiniteDimensional ℝ E] (hℓ : ℓ ≠ 0) {A₀ : E →L[ℝ] E}
    {lam : ℝ} (hlam : 0 < lam) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) (c g₀ : ℝ) :
    ∃ a : ℝ, -hessianTrace A₀ (squareForm ℓ a) = g₀ ∧ ∀ (z y : E) (ρ : ℝ), 0 ≤ ρ →
      |ℓ z - c| ≤ ‖ℓ‖ * ρ → ‖y - z‖ ≤ ρ → |a * (ℓ y - c) ^ 2| ≤ 2 / lam * (ρ ^ 2 * |g₀|) := by
  set n := (InnerProductSpace.toDual ℝ E).symm ℓ with hn
  have hnn : ‖n‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ _
  have hℓ0 : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  set t := inner ℝ (A₀ n) n with ht
  have ht1 : lam * ‖ℓ‖ ^ 2 ≤ t := hnn ▸ hlow n
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  refine ⟨-(g₀ / (2 * t)), ?_, fun z y ρ hρ hz hy ↦ ?_⟩
  · rw [hessianTrace_squareForm A₀ fun x ↦ (InnerProductSpace.toDual_symm_apply).symm, ← hn, ← ht]
    field_simp
  · have h1 : |ℓ y - c| ≤ 2 * (‖ℓ‖ * ρ) := by
      have h2 : |ℓ (y - z)| ≤ ‖ℓ‖ * ρ := (ℓ.le_opNorm _).trans (by gcongr)
      rw [← sub_add_sub_cancel (ℓ y) (ℓ z) c, ← map_sub]
      exact (abs_add_le _ _).trans (by linarith)
    calc |-(g₀ / (2 * t)) * (ℓ y - c) ^ 2| = |g₀| / (2 * t) * |ℓ y - c| ^ 2 := by
          rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * t), abs_pow]
      _ ≤ |g₀| / (2 * (lam * ‖ℓ‖ ^ 2)) * (2 * (‖ℓ‖ * ρ)) ^ 2 := by gcongr
      _ = _ := by field_simp

/-- If the distance of `z` to the hyperplane is larger than `r`, then the closed ball `B̄_r(z)` is
contained in the half-space. -/
theorem closedBall_subset_halfSpace {z : E} {r : ℝ} (h : ‖ℓ‖ * r < ℓ z - c) :
    closedBall z r ⊆ (halfSpace ℓ c : Set E) := fun x hx ↦ by
  change c < ℓ x
  have h1 : |ℓ (x - z)| ≤ ‖ℓ‖ * r :=
    (ℓ.le_opNorm _).trans (by gcongr; exact mem_closedBall_iff_norm.1 hx)
  rw [map_sub] at h1
  linarith [neg_abs_le (ℓ x - ℓ z)]

/-- The change of the scale `(r/(ρ/L))^β = L^β (r/ρ)^β`. -/
theorem div_div_rpow_eq {r ρ L : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (β : ℝ) :
    (r / (ρ / L)) ^ β = L ^ β * (r / ρ) ^ β := by
  rw [← Real.mul_rpow hL (by positivity), div_div_eq_mul_div, mul_comm, mul_div_assoc]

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
  set U : Opens (𝔼 d) := ⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ c
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (𝔼 d))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  have hP : IntegrableOn (fun x ↦ A₀ (weakGrad U u x)) U :=
    ((A₀.comp (dualVector (𝔼 d))).comp_memLp' (hu.1.memLp_weakFDeriv le_rfl)).integrable one_le_two
  have h1 := hu.reflectGlue (B' := ⟨ball z ρ', isOpen_ball⟩) hv hB (ball_subset_ball hρ)
    measure_ball_lt_top.ne hu0 hP (integrable_zero _ _ _) (by simp) hf
  have e1 : (reflectGlue ℓ hv c (fun _ ↦ A₀) fun _ ↦ reflectCoeff ℓ v A₀) = fun _ ↦ A₀ := by
    funext x
    rw [hrefl]
    exact ite_self _
  have e2 : (reflectGlue ℓ hv c (0 : (𝔼 d) → 𝔼 d) fun x ↦
      reflectionLinear ℓ v ((0 : (𝔼 d) → 𝔼 d) x)) = 0 := by
    funext x
    simp [reflectGlue]
  have e3 : (reflectGlue ℓ hv c (0 : (𝔼 d) → 𝔼 d) fun x ↦
      -reflectionLinear ℓ v ((0 : (𝔼 d) → 𝔼 d) x)) = 0 := by
    funext x
    simp [reflectGlue]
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
  set U : Opens (𝔼 d) := ⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ c
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (𝔼 d))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  obtain ⟨a, hap, hab⟩ := exists_square_of_hessianTrace_eq hℓ hlam hlow c f₀
  set p : (𝔼 d) → ℝ := fun x ↦ a * (ℓ x - c) ^ 2 with hp
  have hpc : ContDiff ℝ 2 p := by fun_prop
  have hps : IsWeakSolution U (fun _ ↦ A₀) 0 (fun _ ↦ f₀) 0 p := by
    simpa only [hp, fderiv_fderiv_square, hap] using isWeakSolution_of_contDiffOn (Ω := U) A₀
      hpc.contDiffOn (memWkp_of_contDiffOn_of_isCompact (Ω := ⊤) (hpc.of_le one_le_two).contDiffOn
        (isCompact_closedBall z ρ) (inter_subset_left.trans ball_subset_closedBall)
          (subset_univ _))
  refine ⟨a, hu.sub_of_const hps hf.locallyIntegrableOn
    (continuous_const.locallyIntegrable.locallyIntegrableOn _), ?_, ?_⟩
  · rw [show (halfSpace ℓ c : Set (𝔼 d)).indicator (fun x ↦ u x - a * (ℓ x - c) ^ 2) =
      (halfSpace ℓ c : Set (𝔼 d)).indicator u - (halfSpace ℓ c : Set (𝔼 d)).indicator p from
        indicator_sub _ _ _]
    exact hu0.sub (memWkp_indicator_square z ρ)
  · rw [ENNReal.ofReal_add hX (by positivity)]
    exact (eLpNorm_sub_le (f := u) (g := p) one_le_two).trans (add_le_add huX
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := euclidean d) hρ
          hpc.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_ball
            fun x hx ↦ hab z x ρ hρ.le hzρ (mem_ball_iff_norm.1 hx).le))))

/-- **The extension near the hyperplane.** If `z ∈ H` is close to the hyperplane and the reflection
along `v` leaves `A₀` invariant and increases distances at most by the factor `L`, then the odd
extension of the difference of `u` and a multiple of `(ℓ − c)²` is a weak solution in `B_{ρ/L}(z)`
whose right side vanishes at `z` and satisfies the Hölder condition there. -/
private theorem exists_odd_extension_sub_square {z : 𝔼 d} {ρ c lam X α L M : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hρ : 0 < ρ) (hM : 0 ≤ M) (hX : 0 ≤ X) {ℓ : (𝔼 d) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hz : c < ℓ z) (hzρ : |ℓ z - c| ≤ ‖ℓ‖ * ρ) {v : 𝔼 d} (hv : ℓ v = 1)
    (hvL : reflectionBound ℓ v ≤ L) {A₀ : (𝔼 d) →L[ℝ] 𝔼 d} (hrefl : reflectCoeff ℓ v A₀ = A₀)
    (hlam : 0 < lam) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) {f u : (𝔼 d) → ℝ}
    (hu : IsWeakSolution (⟨ball z ρ, isOpen_ball⟩ ⊓ halfSpace ℓ c) (fun _ ↦ A₀) 0 f 0 u)
    (hu0 : MemWkp volume ⟨ball z ρ, isOpen_ball⟩ 2 1 ((halfSpace ℓ c : Set (𝔼 d)).indicator u))
    (hfm : AEStronglyMeasurable f (volume.restrict (ball z ρ ∩ halfSpace ℓ c)))
    (hf : ∀ x ∈ ball z ρ ∩ halfSpace ℓ c, |f x - f z| ≤ M * (‖x - z‖ / ρ) ^ α)
    (huX : eLpNorm u 2 (((euclidean d).avgMeasure z ρ).restrict (halfSpace ℓ c)) ≤
      ENNReal.ofReal X) :
    ∃ (a : ℝ) (g w : (𝔼 d) → ℝ),
      IsWeakSolution ⟨ball z (ρ / L), isOpen_ball⟩ (fun _ ↦ A₀) 0 g 0 w ∧
      AEStronglyMeasurable g (volume.restrict (ball z (ρ / L))) ∧
      (∀ᵐ x ∂volume.restrict (ball z (ρ / L)), |g x - 0| ≤ L * M * (‖x - z‖ / (ρ / L)) ^ α) ∧
      eLpNorm w 2 ((euclidean d).avgMeasure z (ρ / L)) ≤
        ENNReal.ofReal (2 * L ^ (d : ℕ) * (X + 2 / lam * (ρ ^ 2 * |f z|))) ∧
      EqOn w (fun x ↦ u x - a * (ℓ x - c) ^ 2) (halfSpace ℓ c) := by
  have hL1 : 1 ≤ L := (one_le_reflectionBound ℓ v).trans hvL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hρρ : ρ / L ≤ ρ := div_le_self hρ.le hL1
  have hBB : (⟨ball z (ρ / L), isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball z ρ, isOpen_ball⟩ :=
    ball_subset_ball hρρ
  have hfi : IntegrableOn f (ball z ρ ∩ halfSpace ℓ c) := by
    refine .of_bound (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne).lt_top hfm
      (|f z| + M) (ae_restrict_of_forall_mem
        (measurableSet_ball.inter (halfSpace ℓ c).isOpen.measurableSet) fun x hx ↦ ?_)
    have h1 : (‖x - z‖ / ρ) ^ α ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one hρ).2 (mem_ball_iff_norm.1 hx.1).le) hα.le
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (f x) (f z), hf x hx, mul_le_of_le_one_right hM h1]
  obtain ⟨a, hw, hw0, hwX⟩ := sub_square hρ hX hℓ hzρ hlam hlow hu hu0 hfi (f z) huX
  have hSB : ∀ x ∈ ball z (ρ / L), ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ ball z ρ :=
    fun x hx hxc ↦ hyperplaneReflection_mem_ball hv hL0 hvL hz.le hx hxc
  set g := fun x ↦ f x - f z with hg
  have hgm : AEStronglyMeasurable g (volume.restrict (ball z ρ ∩ halfSpace ℓ c)) :=
    hfm.sub aestronglyMeasurable_const
  have hgi : IntegrableOn g (ball z ρ ∩ halfSpace ℓ c) := Integrable.sub hfi
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne))
  have hgh := ae_norm_reflectGlue_sub_le (B' := ⟨ball z (ρ / L), isOpen_ball⟩) hv hα hα1
    (by positivity : 0 ≤ M / ρ ^ α) hvL le_rfl hSB hBB hz (g := g) (Φ := fun y ↦ -y)
      (fun y ↦ by simp [hg]) fun x hx ↦ by
        simp only [hg, sub_self, sub_zero, Real.norm_eq_abs]
        refine (hf x hx).trans_eq ?_
        rw [Real.div_rpow (norm_nonneg _) hρ.le, ← dist_eq_norm]
        ring
  have hwL := eLpNorm_reflectGlue_avgMeasure_le hv (by positivity) hρρ hSB
    hw.1.memLp.aestronglyMeasurable hwX (by positivity)
  rw [div_div_cancel₀ hρ.ne'] at hwL
  refine ⟨a, _, _, isWeakSolution_reflectGlue_of_const hv hrefl hρρ hSB hw hw0 hgi,
    aestronglyMeasurable_reflectGlue hv hSB hBB hgm hgm.neg, ?_, hwL,
    fun x hx ↦ reflectGlue_of_lt hv hx⟩
  filter_upwards [hgh] with x hx
  rw [reflectGlue_of_lt hv hz, show g z = 0 from sub_self _, dist_eq_norm] at hx
  refine hx.trans ?_
  calc 1 * L * (M / ρ ^ α) * ‖x - z‖ ^ α = L * M * (‖x - z‖ / ρ) ^ α := by
        rw [Real.div_rpow (norm_nonneg _) hρ.le]
        ring
    _ ≤ _ := by gcongr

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
  set L : ℝ := 1 + 2 * (|Lam| / lam)
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  set K : ℝ := 2 * L ^ (d : ℕ) * (1 + 2 / lam) + 1 + L with hK
  refine ⟨1 / L, C * K * L ^ (2 + α), by positivity, (div_le_one hL0).2 hL1, by positivity,
    fun z ρ M X ℓ c A₀ f u hρ hM hX hℓ hz hlow hup hsym hu hu0 hfm hf huX ↦ ?_⟩
  have hρ'0 : 0 < ρ / L := by positivity
  have hρρ : ρ / L ≤ ρ := div_le_self hρ.le hL1
  set Y := X + ρ ^ 2 * |f z| + ρ ^ 2 * M with hY
  have hY0 : 0 ≤ Y := by positivity
  have hfz := abs_nonneg (f z)
  have k1 : 0 ≤ L ^ (d : ℕ) * Y := by positivity
  have k2 : 0 ≤ L ^ (d : ℕ) * (2 / lam) * Y := by positivity
  have k3 : 0 ≤ L * Y := by positivity
  -- it suffices to extend a multiple of the solution to the full ball
  suffices h : ∃ c₀ l B, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ ρ / L →
      eLpNorm (u - quadPoly z c₀ l B) 2 (((euclidean d).avgMeasure z r).restrict (halfSpace ℓ c)) ≤
        ENNReal.ofReal (C * (K * Y) * (r / (ρ / L)) ^ (2 + α)) by
    obtain ⟨c₀, l, B, hB, h⟩ := h
    refine ⟨c₀, l, B, hB, fun r hr hrρ ↦ (h r hr (hrρ.trans_eq (by ring))).trans_eq ?_⟩
    rw [div_div_rpow_eq hr.le hρ.le hL0.le]
    congr 1
    ring
  by_cases hfar : ‖ℓ‖ * (ρ / L) < ℓ z - c
  · -- the ball is contained in the half-space
    have hH := ball_subset_closedBall.trans (closedBall_subset_halfSpace hfar)
    have hsub : ball z (ρ / L) ⊆ ball z ρ ∩ halfSpace ℓ c := subset_inter (ball_subset_ball hρρ) hH
    have hX' : eLpNorm u 2 ((euclidean d).avgMeasure z (ρ / L)) ≤
        ENNReal.ofReal (L ^ (d : ℕ) * X) := by
      have h1 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset (G := euclidean d)
        (z := z) (z' := z) one_le_two hρ'0 hρρ (ball_subset_ball hρρ) (halfSpace ℓ c) u
      rw [CylinderGeometry.restrict_avgMeasure_of_subset (G := euclidean d) hH,
        div_div_cancel₀ hρ.ne', show (euclidean d).dim = ((d : ℕ) : ℝ) from rfl,
        Real.rpow_natCast] at h1
      rw [ENNReal.ofReal_mul (by positivity)]
      exact h1.trans (by gcongr)
    obtain ⟨c₀, l, B, hB, h⟩ := happ z (ρ / L) (f z) M (L ^ (d : ℕ) * X) A₀ f u hρ'0 hM
      (by positivity) hlow hup (hu.mono hsub) (hfm.mono_measure (Measure.restrict_mono hsub le_rfl))
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
        (hf x (hsub hx)).trans (by gcongr)) hX'
    refine ⟨c₀, l, B, hB, fun r hr hrρ ↦ (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((h r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_))⟩
    gcongr
    have h1 : L ^ (d : ℕ) * X + (ρ / L) ^ 2 * |f z| + (ρ / L) ^ 2 * M ≤
        L ^ (d : ℕ) * X + ρ ^ 2 * |f z| + ρ ^ 2 * M := by gcongr
    have h2 : L ^ (d : ℕ) * X ≤ L ^ (d : ℕ) * Y := by
      gcongr
      linarith [mul_nonneg (sq_nonneg ρ) hfz, mul_nonneg (sq_nonneg ρ) hM]
    linarith
  · -- the ball is close to the hyperplane
    have hzρ : |ℓ z - c| ≤ ‖ℓ‖ * ρ := by
      rw [abs_of_pos (sub_pos.2 hz)]
      exact (not_lt.1 hfar).trans (by gcongr)
    obtain ⟨v, hv, hrefl, hvL⟩ := exists_conormal hℓ hlam hlow (hup.trans (le_abs_self _)) hsym
    obtain ⟨a, g, w, hs, hgm, hg, hwX, hwu⟩ := exists_odd_extension_sub_square hα hα1 hρ hM hX hℓ
      hz hzρ hv hvL hrefl hlam hlow hu hu0 hfm hf huX
    obtain ⟨c₀, l, B, hB, h⟩ := happ z (ρ / L) 0 (L * M) _ A₀ _ _ hρ'0 (by positivity)
      (by positivity) hlow hup hs hgm hg hwX
    refine ⟨c₀ + a * (ℓ z - c) ^ 2, l + (2 * a * (ℓ z - c)) • ℓ, B + squareForm ℓ a, fun v v' ↦ ?_,
      fun r hr hrρ ↦ ?_⟩
    · simp only [add_apply, squareForm_apply, hB v v']
      ring
    refine (eLpNorm_restrict_le_of_eqOn (halfSpace ℓ c).isOpen.measurableSet (g := w -
      quadPoly z c₀ l B) fun x hx ↦ ?_).trans ((h r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← quadPoly_add, ← square_eq_quadPoly, Pi.sub_apply, Pi.sub_apply, hwu hx, Pi.add_apply]
      ring
    gcongr
    have h1 : (ρ / L) ^ 2 * (L * M) ≤ L * Y := by
      calc (ρ / L) ^ 2 * (L * M) ≤ ρ ^ 2 * (L * M) := by gcongr
        _ = L * (ρ ^ 2 * M) := by ring
        _ ≤ L * Y := by
          gcongr
          linarith [mul_nonneg (sq_nonneg ρ) hfz]
    have h2 : X + 2 / lam * (ρ ^ 2 * |f z|) ≤ (1 + 2 / lam) * Y := by
      have h3 : 0 ≤ ρ ^ 2 * |f z| + ρ ^ 2 * M + 2 / lam * (X + ρ ^ 2 * M) := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * L ^ (d : ℕ))
    rw [abs_zero, mul_zero, add_zero]
    linarith

end EllipticRegularity
