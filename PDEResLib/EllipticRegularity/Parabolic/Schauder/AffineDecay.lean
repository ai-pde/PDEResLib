import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Regularity
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Decay
import PDEResLib.EllipticRegularity.Parabolic.Schauder.EnergyComparison

/-!
# One step of the decay towards affine functions

On a cylinder `Q_r(z)` on which the coefficients are nearly constant, a weak solution of
`∂ₜw − ∇·(A ∇w) + b·∇w = f − ∇·F` is close on the smaller cylinders `Q_{θr}(z)` to an affine
function of the space variable. The error is `θ²` times the size of the solution, plus a term which
is small with the oscillation of the coefficients and the data.

## Main results

* `eLpNorm_two_avgMeasure_cylinder`: averages in terms of `L²` norms.
* `exists_affine_approx_of_isWeakSolution`: solutions of the homogeneous equation.
* `IsWeakSolution.sub_spaceAffine`: the equation of `u − ℓ` for an affine function `ℓ`.
* `exists_parabolic_affine_decay`: one step of the decay.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996, Chapter
  IV.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The `L²` average in terms of the `L²` norm on the cylinder. -/
theorem eLpNorm_two_avgMeasure_cylinder {G : Type*} [NormedAddCommGroup G] (g : ℝ × (𝔼 d) → G)
    (z : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r) :
    eLpNorm g 2 ((parabolic d).avgMeasure z r) =
      volume (cylinder z r) ^ (-(1 / 2 : ℝ)) * eLpNorm g 2 (volume.restrict (cylinder z r)) := by
  change eLpNorm g 2 ((volume (cylinder z r))⁻¹ • volume.restrict (cylinder z r)) = _
  have h : volume (cylinder z r) ≠ ⊤ := by
    rw [volume_cylinder z hr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.2 h), smul_eq_mul, ENNReal.inv_rpow,
    ENNReal.rpow_neg]
  simp

/-- The volume of the cylinder with half the radius, to the power `−1/2`. -/
theorem volume_cylinder_half_rpow (z : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r) :
    volume (cylinder z (r / 2)) ^ (-(1 / 2 : ℝ)) =
      ENNReal.ofReal √(2 ^ ((d : ℕ) + 2)) * volume (cylinder z r) ^ (-(1 / 2 : ℝ)) := by
  have h1 : volume (cylinder z r) =
      ENNReal.ofReal (2 ^ ((d : ℕ) + 2)) * volume (cylinder z (r / 2)) := by
    rw [volume_cylinder z hr, volume_cylinder z (half_pos hr), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 3
    ring
  have h2 : (0 : ℝ) < 2 ^ ((d : ℕ) + 2) := by positivity
  have h3 : volume (cylinder z (r / 2)) ≠ ⊤ := by
    rw [volume_cylinder z (half_pos hr)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  rw [h1, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top h3, ← mul_assoc,
    ENNReal.ofReal_rpow_of_pos h2, ← ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_add h2, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- **Local boundedness** of solutions with constant coefficients, in terms of the `L²` average. -/
theorem exists_ae_abs_le_of_avgMeasure (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (z : ℝ × 𝔼 d) (ρ N : ℝ) (h : ℝ × (𝔼 d) → ℝ)
      (Dh : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      0 < ρ → 0 ≤ N → IsWeakSolution (z.1 - ρ ^ 2) z.1 (openBall z.2 ρ) (fun _ ↦ A₀) 0 0 0 h Dh →
      eLpNorm h 2 ((parabolic d).avgMeasure z ρ) ≤ ENNReal.ofReal N →
      ∀ᵐ y ∂volume.restrict (cylinder z (ρ / 2)), |h y| ≤ C * N := by
  obtain ⟨C, hC, hbd⟩ := exists_ae_abs_le_of_isWeakSolution d hlam Lam 0
  refine ⟨C, hC, fun A₀ z ρ N h Dh hlow hup hρ0 hN hh hhN ↦ ?_⟩
  have hA₀ : IsEllipticCoeff (timeCylinder (z.1 - ρ ^ 2) z.1 (openBall z.2 ρ)) lam Lam 0
      (fun _ ↦ A₀) 0 :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup,
      aestronglyMeasurable_const, ae_of_all _ fun _ ↦ by simp, le_rfl⟩
  have h1 := hbd _ _ _ _ _ h Dh 0 hh hA₀ z ρ hρ0 le_rfl le_rfl Subset.rfl (by simp)
  have h2 : ((⨍⁻ y' in cylinder z ρ, ENNReal.ofReal (h y' ^ 2)) ^ (1 / 2 : ℝ)).toReal ≤
      N := by
    refine ENNReal.toReal_le_of_le_ofReal hN (le_trans (le_of_eq ?_) hhN)
    have h3 := hh.1.memLp.aestronglyMeasurable
    rw [← restrict_cylinder] at h3
    have h4 : ⨍⁻ y' in cylinder z ρ, ENNReal.ofReal (h y' ^ 2) =
        eLpNorm h 2 ((parabolic d).avgMeasure z ρ) ^ 2 := by
      rw [eLpNorm_two_sq (ν := (parabolic d).avgMeasure z ρ) (h3.smul_measure _), setLAverage_eq']
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    rw [h4, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  filter_upwards [h1] with y hy
  exact hy.trans (by gcongr)

/-- **Approximation of solutions of the homogeneous equation by affine functions.** If `|h| ≤ N` on
`Q_r(z)`, then `h` differs on `Q_{θr}(z)`, `θ ≤ 1/32`, from an affine function of the space variable
by at most `C N θ²`. -/
theorem exists_affine_approx_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (z : ℝ × 𝔼 d) (r N : ℝ) (h : ℝ × (𝔼 d) → ℝ)
      (Dh : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      0 < r → 0 ≤ N → IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) (fun _ ↦ A₀) 0 0 0 h Dh →
      (∀ᵐ y ∂volume.restrict (cylinder z r), |h y| ≤ N) →
      ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ θ, 0 < θ → θ ≤ 1 / 32 →
        ∀ᵐ y ∂volume.restrict (cylinder z (θ * r)),
          |h y - (c + l (y.2 - z.2))| ≤ C * N * θ ^ 2 := by
  obtain ⟨C, hC, happ⟩ := exists_parabPoly_approx_of_isWeakSolution (E := 𝔼 d) hlam
    (le_max_right Lam 0)
  obtain ⟨K, hK, hcoef⟩ := exists_parabolic_coeff_le (d : ℕ) (s := ⊤) le_top
  refine ⟨C + 1536 * K * (1 + C), by positivity,
    fun A₀ z r N h Dh hlow hup hr hN hh hb ↦ ?_⟩
  obtain ⟨c, l, B, hB, hp⟩ := happ A₀ z r N h Dh hlow (hup.trans (le_max_left _ _)) hr hN hh hb
  set a := hessianTrace A₀ B with ha
  refine ⟨c, l, fun θ hθ hθ1 ↦ ?_⟩
  set ρ := 1 / 32 * r with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsub : cylinder z ρ ⊆ cylinder z r :=
    cylinder_subset_cylinder z hρ0.le (by rw [hρ]; linarith)
  -- the coefficients of degree two
  have h1 : ∀ᵐ y ∂volume.restrict (cylinder z ρ), |parabPoly z c l B a y| ≤ (1 + C) * N := by
    filter_upwards [hp (1 / 32) (by norm_num) le_rfl,
      ae_restrict_of_ae_restrict_of_subset hsub hb] with y h2 h3
    have h4 := abs_sub (h y) (h y - parabPoly z c l B a y)
    rw [sub_sub_cancel] at h4
    have h5 : C * N * (1 / 32) ^ 3 ≤ C * N * 1 := by gcongr; norm_num
    linarith
  have h2 := (hcoef z ρ c a l B hρ0 hB).trans (mul_le_mul_right
    ((eLpNorm_top_avgMeasure_le_iff hρ0 (by positivity)
      continuous_parabPoly.aestronglyMeasurable).2 h1) _)
  rw [← ENNReal.ofReal_mul hK.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have hB1 : ρ ^ 2 * ‖B‖ ≤ K * ((1 + C) * N) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans h2
  have ha1 : ρ ^ 2 * |a| ≤ K * ((1 + C) * N) := (le_max_right _ _).trans h2
  filter_upwards [hp θ hθ hθ1, ae_restrict_mem (measurableSet_cylinder z (θ * r))] with y h3 hy
  have h4 : ‖y.2 - z.2‖ ≤ θ * r := (mem_ball_iff_norm.1 hy.2).le
  have h5 : |y.1 - z.1| ≤ (θ * r) ^ 2 :=
    abs_le.2 ⟨by linarith [hy.1.1], by linarith [hy.1.2, sq_nonneg (θ * r)]⟩
  have hθr : (θ * r) ^ 2 = 1024 * θ ^ 2 * ρ ^ 2 := by rw [hρ]; ring
  have h6 : |1 / 2 * B (y.2 - z.2) (y.2 - z.2)| ≤ 512 * θ ^ 2 * (K * ((1 + C) * N)) := by
    have h7 : |B (y.2 - z.2) (y.2 - z.2)| ≤ ‖B‖ * (θ * r) ^ 2 := by
      refine (B.le_opNorm₂ _ _).trans ?_
      rw [mul_assoc, sq]
      gcongr
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc 1 / 2 * |B (y.2 - z.2) (y.2 - z.2)| ≤ 1 / 2 * (‖B‖ * (θ * r) ^ 2) := by gcongr
      _ = 512 * θ ^ 2 * (ρ ^ 2 * ‖B‖) := by rw [hθr]; ring
      _ ≤ _ := by gcongr
  have h7 : |a * (y.1 - z.1)| ≤ 1024 * θ ^ 2 * (K * ((1 + C) * N)) := by
    rw [abs_mul]
    calc |a| * |y.1 - z.1| ≤ |a| * (θ * r) ^ 2 := by gcongr
      _ = 1024 * θ ^ 2 * (ρ ^ 2 * |a|) := by rw [hθr]; ring
      _ ≤ _ := by gcongr
  have h8 : h y - (c + l (y.2 - z.2)) = (h y - parabPoly z c l B a y) +
      1 / 2 * B (y.2 - z.2) (y.2 - z.2) + a * (y.1 - z.1) := by
    simp only [parabPoly, quadPoly]
    ring
  have h9 : C * N * θ ^ 3 ≤ C * N * θ ^ 2 := by
    gcongr _ * ?_
    exact pow_le_pow_of_le_one hθ.le (by linarith) (by norm_num)
  rw [h8]
  refine (abs_add_three _ _ _).trans ((add_le_add_three (h3.trans h9) h6 h7).trans_eq ?_)
  ring

/-! ### Subtraction of affine functions -/

/-- **The difference of two solutions** with different square integrable data. -/
theorem IsWeakSolution.sub_of_memLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {T₀ T₁ : ℝ} {Ω : Opens E}
    {A : ℝ × E → E →L[ℝ] E} {b F F' : ℝ × E → E} {lam Lam B : ℝ} {f f' u v : ℝ × E → ℝ}
    {Du Dv : ℝ × E → E →L[ℝ] ℝ} (hu : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (hv : IsWeakSolution T₀ T₁ Ω A b f' F' v Dv)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hf : MemLp f 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hF : MemLp F 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hf' : MemLp f' 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hF' : MemLp F' 2 (volume.restrict (timeCylinder T₀ T₁ Ω))) :
    IsWeakSolution T₀ T₁ Ω A b (f - f') (F - F') (u - v) (Du - Dv) := by
  have e1 : u - v = fun z ↦ u z + -1 * v z := by
    ext z
    simp [sub_eq_add_neg]
  have e2 : Du - Dv = fun z ↦ Du z + (-1 : ℝ) • Dv z := by
    ext z : 1
    rw [Pi.sub_apply]
    module
  rw [e1, e2]
  refine ⟨hu.1.add_const_mul hv.1 (-1), fun φ ↦ ?_⟩
  rw [weakForm_add_const_mul hu.1 hv.1 hA, hu.2 φ, hv.2 φ, neg_one_mul, ← sub_eq_add_neg,
    dataForm, dataForm, dataForm, ← integral_sub (integrable_dataForm hf hF φ)
      (integrable_dataForm hf' hF' φ)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have e3 : ((0 : ℝ), F z - F' z) = (0, F z) - (0, F' z) := by simp
  simp only [Pi.sub_apply, e3, map_sub]
  ring

/-- **A constant vector does not change the equation** when it is subtracted from `F`. -/
theorem IsWeakSolution.sub_const_flux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {T₀ T₁ : ℝ} {Ω : Opens E}
    {A : ℝ × E → E →L[ℝ] E} {b F : ℝ × E → E} {f u : ℝ × E → ℝ} {Du : ℝ × E → E →L[ℝ] ℝ}
    (hu : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (hf : MemLp f 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hF : MemLp F 2 (volume.restrict (timeCylinder T₀ T₁ Ω))) (V : E) :
    IsWeakSolution T₀ T₁ Ω A b f (fun z ↦ F z - V) u Du := by
  refine ⟨hu.1, fun φ ↦ ?_⟩
  have h1 : ∫ z in timeCylinder T₀ T₁ Ω, fderiv ℝ φ z (0, V) = 0 := by
    have h := ((hasWeakFDeriv_const (μ := volume) (Ω := timeCylinder T₀ T₁ Ω) (1 : ℝ)).2
      (0, V)).2.2 φ
    simpa using h
  have h2 : Integrable (fun z ↦ fderiv ℝ φ z (0, V))
      (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.fderiv_apply ℝ _)).restrict
  have h3 := integral_sub (integrable_dataForm hf hF φ) h2
  rw [h1, sub_zero] at h3
  rw [hu.2 φ, dataForm, dataForm, ← h3]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have e3 : ((0 : ℝ), F z - V) = (0, F z) - (0, V) := by simp
  simp only [e3, map_sub]
  ring

/-- The spatial derivative of an affine function of the space variable. -/
theorem spaceFDeriv_spaceAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z y : ℝ × E)
    (c : ℝ) (l : E →L[ℝ] ℝ) : spaceFDeriv (fun y : ℝ × E ↦ c + l (y.2 - z.2)) y = l :=
  ((l.hasFDerivAt.comp y.2 ((hasFDerivAt_id y.2).sub_const z.2)).const_add c).fderiv

/-- **The equation of `u − ℓ`** for an affine function `ℓ = c + l (x − x₀)` of the space variable,
where `V` is an arbitrary constant vector. -/
theorem IsWeakSolution.sub_spaceAffine {z : ℝ × 𝔼 d} {r lam Lam B : ℝ}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b F : ℝ × (𝔼 d) → 𝔼 d} {f u : ℝ × (𝔼 d) → ℝ}
    {Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ}
    (hu : IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) A b f F u Du)
    (hA : IsEllipticCoeff (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r)) lam Lam B A b)
    (hf : MemLp f 2 (volume.restrict (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r))))
    (hF : MemLp F 2 (volume.restrict (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r))))
    (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ) (V : 𝔼 d) :
    IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) A b (fun y ↦ f y - l (b y))
      (fun y ↦ F y - A y (gradOf l) - V) (fun y ↦ u y - (c + l (y.2 - z.2)))
      (fun y ↦ Du y - l) := by
  set Q := timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r) with hQ
  have hfin : IsFiniteMeasure (volume.restrict (Q : Set (ℝ × 𝔼 d))) :=
    isFiniteMeasure_restrict.2 (volume_cylinder_ne_top _ _ _ _)
  have h1 : IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r)
      (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 0 0 (fun y ↦ c + l (y.2 - z.2)) fun _ ↦ l := by
    have h2 := isWeakSolution_parabPoly (ContinuousLinearMap.id ℝ (𝔼 d)) z z r c 0 l
      (B := 0) fun _ _ ↦ rfl
    have h3 : parabPoly z c l 0 0 = fun y ↦ c + l (y.2 - z.2) := by
      ext y
      simp [parabPoly, quadPoly]
    have h4 : spaceFDeriv (fun y : ℝ × 𝔼 d ↦ c + l (y.2 - z.2)) = fun _ ↦ l :=
      funext fun y ↦ spaceFDeriv_spaceAffine z y c l
    have h5 : (fun _ : ℝ × 𝔼 d ↦ (0 : ℝ) - hessianTrace (ContinuousLinearMap.id ℝ (𝔼 d)) 0) =
        0 := by
      ext y
      simp [hessianTrace]
    rwa [h3, h4, h5] at h2
  have hid : IsEllipticCoeff Q 1 1 0 (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 :=
    ⟨one_pos, aestronglyMeasurable_const, ae_of_all _ fun _ ξ ↦ by simp,
      ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le, aestronglyMeasurable_const,
      ae_of_all _ fun _ ↦ by simp, le_rfl⟩
  have h2 := h1.change_coeff hid hA MemLp.zero MemLp.zero
  have mb : MemLp (fun y ↦ l (b y)) 2 (volume.restrict (Q : Set (ℝ × 𝔼 d))) := h1.1.memLp_drift hA
  have mA : MemLp (fun y ↦ A y (gradOf l)) 2 (volume.restrict (Q : Set (ℝ × 𝔼 d))) :=
    h1.1.memLp_flux hA
  have mV : ∀ V : 𝔼 d, MemLp (fun _ ↦ V) 2 (volume.restrict (Q : Set (ℝ × 𝔼 d))) := fun V ↦
    memLp_const V
  have e1 : (fun y ↦ (0 : ℝ × (𝔼 d) → ℝ) y - l ((0 : ℝ × (𝔼 d) → 𝔼 d) y - b y)) =
      fun y ↦ l (b y) := by
    ext y
    simp
  have e2 : (fun y ↦ (0 : ℝ × (𝔼 d) → 𝔼 d) y -
      (ContinuousLinearMap.id ℝ (𝔼 d) - A y) (gradOf l)) = fun y ↦ A y (gradOf l) - gradOf l := by
    ext y : 1
    simp
  rw [e1, e2] at h2
  have h3 := (hu.sub_of_memLp h2 hA hf hF mb (mA.sub (mV _))).sub_const_flux (hf.sub mb)
    (hF.sub (mA.sub (mV _))) (gradOf l + V)
  have e3 : (fun y ↦ (F - fun y ↦ A y (gradOf l) - gradOf l) y - (gradOf l + V)) =
      fun y ↦ F y - A y (gradOf l) - V := by
    ext y : 1
    rw [Pi.sub_apply]
    abel
  rw [e3] at h3
  exact h3

/-! ### One step -/

/-- **One step of the decay.** Let `w` be a weak solution in `Q_r(z)` with `L²` average at most `X`
and data of size `δ`, and let `|A − A₀| ≤ ω`. Then there is an affine function `ℓ` of the space
variable such that the `L²` average of `w − ℓ` over `Q_{θr}(z)` is at most
`C (θ² X + θ^{-(d+2)} ((ω + B r) X + r δ))`, for all small `θ`. -/
theorem exists_parabolic_affine_decay (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C θ₁ : ℝ, 0 < C ∧ 0 < θ₁ ∧ θ₁ < 1 ∧
      ∀ (z : ℝ × 𝔼 d) (r : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d)
      (b F : ℝ × (𝔼 d) → 𝔼 d) (f w : ℝ × (𝔼 d) → ℝ) (Dw : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ)
      (B ω X δ : ℝ), 0 < r →
      IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) A b f F w Dw →
      IsEllipticCoeff (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r)) lam Lam B A b →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ y ∂volume.restrict (cylinder z r), ‖A y - A₀‖ ≤ ω) → 0 ≤ ω → ω + B * r ≤ κ →
      MemLp f 2 (volume.restrict (cylinder z r)) → MemLp F 2 (volume.restrict (cylinder z r)) →
      0 ≤ X → 0 ≤ δ → eLpNorm w 2 ((parabolic d).avgMeasure z r) ≤ ENNReal.ofReal X →
      eLpNorm F 2 ((parabolic d).avgMeasure z r) +
        ENNReal.ofReal r * eLpNorm f 2 ((parabolic d).avgMeasure z r) ≤ ENNReal.ofReal δ →
      ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ θ, 0 < θ → θ ≤ θ₁ →
        eLpNorm (fun y ↦ w y - (c + l (y.2 - z.2))) 2 ((parabolic d).avgMeasure z (θ * r)) ≤
          ENNReal.ofReal
            (C * (θ ^ 2 * X + (1 / θ) ^ ((d : ℕ) + 2) * ((ω + B * r) * X + r * δ))) := by
  obtain ⟨C₁, hC₁, hcacc⟩ := exists_eLpNorm_deriv_le d hlam Lam κ
  obtain ⟨C₂, hC₂, hcomp⟩ := exists_parabolic_comparison d hlam
  obtain ⟨C₄, hC₄, hbd⟩ := exists_ae_abs_le_of_avgMeasure d hlam Lam
  obtain ⟨C₅, hC₅, happ⟩ := exists_affine_approx_of_isWeakSolution d hlam Lam
  set E := √(2 ^ ((d : ℕ) + 2)) with hE
  have hE0 : 0 < E := by positivity
  set C₃ := C₂ * (1 + C₁ + C₁ * |κ|) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  set M := 16 * C₅ * C₄ * E with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M + (E + M) * C₃, 1 / 128, by positivity, by norm_num, by norm_num,
    fun z r A A₀ b F f w Dw B ω X δ hr hw hA hlow hup hω hω0 hκ hf hF hX hδ hwX hdata ↦ ?_⟩
  have hB0 := hA.bound_nonneg
  set τ := ω + B * r with hτ
  have hBr : 0 ≤ B * r := by positivity
  have hτ0 : 0 ≤ τ := by positivity
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ ≤ r := by rw [hρ]; linarith
  have hsub : cylinder z ρ ⊆ cylinder z r := cylinder_subset_cylinder z hρ0.le hρr
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure (ℝ × 𝔼 d)))
  have ht : z.1 - r ^ 2 ≤ z.1 - ρ ^ 2 := by gcongr
  have hΩ : openBall z.2 ρ ≤ openBall z.2 r := ball_subset_ball hρr
  have hQ := timeCylinder_mono ht (le_refl z.1) hΩ
  set k := volume (cylinder z r) ^ (-(1 / 2 : ℝ)) with hk
  rw [eLpNorm_two_avgMeasure_cylinder _ z hr] at hwX hdata
  rw [eLpNorm_two_avgMeasure_cylinder _ z hr] at hdata
  -- the gradient
  set nD := eLpNorm Dw 2 (volume.restrict (cylinder z ρ)) with hnD
  have hgrad : ENNReal.ofReal r * (k * nD) ≤ ENNReal.ofReal (C₁ * (X + r * δ)) := by
    have h1 := mul_le_mul_right (hcacc z r A b F f w Dw B hr hw hA (by linarith) hf hF) k
    calc _ = k * (ENNReal.ofReal r * nD) := by ring
      _ ≤ _ := h1
      _ = ENNReal.ofReal C₁ * (k * eLpNorm w 2 (volume.restrict (cylinder z r)) +
          ENNReal.ofReal r * (k * eLpNorm F 2 (volume.restrict (cylinder z r)) +
            ENNReal.ofReal r * (k * eLpNorm f 2 (volume.restrict (cylinder z r))))) := by ring
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal X + ENNReal.ofReal r * ENNReal.ofReal δ) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add hX (by positivity),
            ← ENNReal.ofReal_mul hC₁.le]
  -- the comparison on the half cylinder
  have hA₀ : IsEllipticCoeff (timeCylinder (z.1 - ρ ^ 2) z.1 (openBall z.2 ρ)) lam Lam 0
      (fun _ ↦ A₀) 0 :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup,
      aestronglyMeasurable_const, ae_of_all _ fun _ ↦ by simp, le_rfl⟩
  obtain ⟨h, Dh, hh, hwh, -⟩ := hcomp z ρ A A₀ b F f w Dw Lam B ω hρ0 (hw.mono ht le_rfl hΩ)
    (hA.mono hQ) hA₀ (ae_restrict_of_ae_restrict_of_subset hsub hω) hω0 (hf.mono_measure hm)
    (hF.mono_measure hm)
  set Y := C₃ * (τ * X + r * δ) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hg : k * eLpNorm (w - h) 2 (volume.restrict (cylinder z ρ)) ≤ ENNReal.ofReal Y := by
    refine (mul_le_mul_right hwh k).trans ?_
    have h1 : ω + B * ρ ≤ τ := by rw [hτ]; gcongr
    calc _ ≤ k * (ENNReal.ofReal (C₂ * r) * (eLpNorm F 2 (volume.restrict (cylinder z r)) +
          ENNReal.ofReal r * eLpNorm f 2 (volume.restrict (cylinder z r)) +
            ENNReal.ofReal τ * nD)) := by
          gcongr
      _ = ENNReal.ofReal C₂ * (ENNReal.ofReal r *
          (k * eLpNorm F 2 (volume.restrict (cylinder z r)) +
            ENNReal.ofReal r * (k * eLpNorm f 2 (volume.restrict (cylinder z r)))) +
              ENNReal.ofReal τ * (ENNReal.ofReal r * (k * nD))) := by
          rw [ENNReal.ofReal_mul hC₂.le]
          ring
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal r * ENNReal.ofReal δ +
          ENNReal.ofReal τ * ENNReal.ofReal (C₁ * (X + r * δ))) := by gcongr
      _ = ENNReal.ofReal (C₂ * (r * δ + τ * (C₁ * (X + r * δ)))) := by
          rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul hτ0,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC₂.le]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : 0 ≤ τ * X := by positivity
          have h3 : 0 ≤ r * δ := by positivity
          have h4 : τ * (r * δ) ≤ |κ| * (r * δ) := by
            gcongr
            exact hκ.trans (le_abs_self κ)
          have h5 : 0 ≤ C₁ * |κ| * (τ * X) := by positivity
          have h6 : 0 ≤ C₁ * (r * δ) := by positivity
          rw [hY, hC₃, mul_assoc C₂]
          gcongr C₂ * ?_
          nlinarith [mul_le_mul_of_nonneg_left h4 hC₁.le]
  -- averages on the half cylinder
  have havg : ∀ (g : ℝ × (𝔼 d) → ℝ), eLpNorm g 2 ((parabolic d).avgMeasure z ρ) =
      ENNReal.ofReal E * (k * eLpNorm g 2 (volume.restrict (cylinder z ρ))) := fun g ↦ by
    rw [eLpNorm_two_avgMeasure_cylinder g z hρ0, volume_cylinder_half_rpow z hr, mul_assoc]
  have hg' : eLpNorm (w - h) 2 ((parabolic d).avgMeasure z ρ) ≤ ENNReal.ofReal (E * Y) := by
    rw [havg, ENNReal.ofReal_mul hE0.le]
    gcongr
  have hhN : eLpNorm h 2 ((parabolic d).avgMeasure z ρ) ≤ ENNReal.ofReal (E * (X + Y)) := by
    have h1 : h = w - (w - h) := (sub_sub_cancel _ _).symm
    have h2 : eLpNorm h 2 (volume.restrict (cylinder z ρ)) ≤
        eLpNorm w 2 (volume.restrict (cylinder z r)) +
          eLpNorm (w - h) 2 (volume.restrict (cylinder z ρ)) := by
      conv_lhs => rw [h1]
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add (eLpNorm_mono_measure w hm) le_rfl)
    rw [havg, ENNReal.ofReal_mul hE0.le, ENNReal.ofReal_add hX hY0]
    gcongr
    refine (mul_le_mul_right h2 k).trans ?_
    rw [mul_add]
    exact add_le_add hwX hg
  -- the solution with constant coefficients
  set N := C₄ * (E * (X + Y)) with hN
  have hN0 : 0 ≤ N := by positivity
  set ρ' := ρ / 2 with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hhb : ∀ᵐ y ∂volume.restrict (cylinder z ρ'), |h y| ≤ N :=
    hbd A₀ z ρ _ h Dh hlow hup hρ0 (by positivity) hh hhN
  have ht' : z.1 - ρ ^ 2 ≤ z.1 - ρ' ^ 2 := by
    have : ρ' ≤ ρ := by rw [hρ']; linarith
    gcongr
  obtain ⟨c, l, hcl⟩ := happ A₀ z ρ' N h Dh hlow hup hρ'0 hN0 (hh.mono ht' le_rfl
    (ball_subset_ball (by rw [hρ']; linarith) : openBall z.2 ρ' ≤ openBall z.2 ρ)) hhb
  refine ⟨c, l, fun θ hθ hθ1 ↦ ?_⟩
  have hθr : 0 < θ * r := by positivity
  have hθρ : θ * r = 4 * θ * ρ' := by rw [hρ', hρ]; ring
  have hθ1' : θ ≤ 1 := by linarith
  have hθρ1 : θ * r ≤ ρ := by rw [hρ]; nlinarith
  have h1 : (fun y ↦ w y - (c + l (y.2 - z.2))) =
      (w - h) + fun y ↦ h y - (c + l (y.2 - z.2)) := by
    ext y
    simp
  have h2 : eLpNorm (w - h) 2 ((parabolic d).avgMeasure z (θ * r)) ≤
      ENNReal.ofReal ((1 / θ) ^ ((d : ℕ) + 2) * (E * Y)) := by
    refine (CylinderGeometry.eLpNorm_avgMeasure_le (G := parabolic d) one_le_two z hθr hθρ1
      (w - h)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hg'
    have h3 : (parabolic d).dim = (((d : ℕ) + 2 : ℕ) : ℝ) := by
      change ((d : ℕ) : ℝ) + 2 = _
      push_cast
      rfl
    rw [h3, Real.rpow_natCast]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_div_iff₀ hθr hθ, hρ]
    nlinarith
  have h4 : eLpNorm (fun y ↦ h y - (c + l (y.2 - z.2))) 2 ((parabolic d).avgMeasure z (θ * r)) ≤
      ENNReal.ofReal (C₅ * N * (4 * θ) ^ 2) := by
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := parabolic d) z hθr
    have h5 := hcl (4 * θ) (by positivity) (by linarith)
    rw [← hθρ] at h5
    have h6 : ∀ᵐ y ∂(parabolic d).avgMeasure z (θ * r),
        ‖h y - (c + l (y.2 - z.2))‖ ≤ C₅ * N * (4 * θ) ^ 2 :=
      (CylinderGeometry.ae_avgMeasure_iff (G := parabolic d) z hθr).2 h5
    have hhm : AEStronglyMeasurable (fun y ↦ h y - (c + l (y.2 - z.2)))
        ((parabolic d).avgMeasure z (θ * r)) := by
      have h7 := hh.1.memLp.aestronglyMeasurable
      rw [← restrict_cylinder] at h7
      have h8 : AEStronglyMeasurable h (volume.restrict (cylinder z (θ * r))) :=
        h7.mono_measure (Measure.restrict_mono (cylinder_subset_cylinder z hθr.le hθρ1) le_rfl)
      exact (h8.smul_measure _).sub (Continuous.aestronglyMeasurable (by fun_prop))
    simpa using eLpNorm_le_of_ae_bound (p := 2) hhm h6
  rw [h1]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add h2 h4).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set D := (1 / θ) ^ ((d : ℕ) + 2) with hD
  have hD1 : 1 ≤ D := one_le_pow₀ ((one_le_div hθ).2 hθ1')
  have h7 : θ ^ 2 ≤ D := (pow_le_one₀ hθ.le hθ1').trans hD1
  set P := τ * X + r * δ with hP
  have hP0 : 0 ≤ P := by positivity
  have h8 : 0 ≤ D * P := by positivity
  have h9 : 0 ≤ θ ^ 2 * X := by positivity
  have h10 : θ ^ 2 * P ≤ D * P := by gcongr
  calc D * (E * Y) + C₅ * N * (4 * θ) ^ 2 =
        M * (θ ^ 2 * X) + E * C₃ * (D * P) + M * C₃ * (θ ^ 2 * P) := by rw [hN, hY, hM]; ring
    _ ≤ M * (θ ^ 2 * X + D * P) + E * C₃ * (θ ^ 2 * X + D * P) +
        M * C₃ * (θ ^ 2 * X + D * P) := by
        gcongr
        · linarith
        · linarith
        · linarith
    _ = _ := by ring

end EllipticRegularity.Parabolic
