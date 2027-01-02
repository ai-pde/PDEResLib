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
      volume (cylinder z r) ^ (-(1 / 2 : ℝ)) * eLpNorm g 2 (volume.restrict (cylinder z r)) :=
  CylinderGeometry.eLpNorm_two_avgMeasure_eq g z hr

/-- The volume of the cylinder with half the radius, to the power `−1/2`. -/
theorem volume_cylinder_half_rpow (z : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r) :
    volume (cylinder z (r / 2)) ^ (-(1 / 2 : ℝ)) =
      ENNReal.ofReal √(2 ^ ((d : ℕ) + 2)) * volume (cylinder z r) ^ (-(1 / 2 : ℝ)) := by
  have h := CylinderGeometry.measure_cyl_half_rpow (G := parabolic d) z hr
  change _ = ENNReal.ofReal √(2 ^ (((d : ℕ) : ℝ) + 2)) * _ at h
  have h1 : (2 : ℝ) ^ (((d : ℕ) : ℝ) + 2) = 2 ^ ((d : ℕ) + 2) := by
    exact_mod_cast Real.rpow_natCast 2 ((d : ℕ) + 2)
  rwa [h1] at h

/-- **Local boundedness** of solutions with constant coefficients, in terms of the `L²` average. -/
theorem exists_ae_abs_le_of_avgMeasure (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (z : ℝ × 𝔼 d) (ρ N : ℝ) (h : ℝ × (𝔼 d) → ℝ)
      (Dh : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      0 < ρ → 0 ≤ N → IsWeakSolution (z.1 - ρ ^ 2) z.1 (openBall z.2 ρ) (fun _ ↦ A₀) 0 0 0 h Dh →
      eLpNorm h 2 ((parabolic d).avgMeasure z ρ) ≤ ENNReal.ofReal N →
      ∀ᵐ y ∂volume.restrict (cylinder z (ρ / 2)), |h y| ≤ C * N := by
  obtain ⟨C, hC, hbd⟩ := exists_ae_abs_le_of_isWeakSolution d hlam Lam 0
  refine ⟨C, hC, fun A₀ z ρ N h Dh hlow hup hρ0 hN hh hhN ↦ ?_⟩
  have h1 := hbd _ _ _ _ _ h Dh 0 hh (isEllipticCoeff_const hlam hlow hup _) z ρ hρ0 le_rfl le_rfl
    Subset.rfl (by simp)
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
  obtain ⟨K, hK, hcoef⟩ := exists_parabPoly_coeff_le_of_ae_abs_le d
  refine ⟨C + 1536 * K * (1 + C), by positivity,
    fun A₀ z r N h Dh hlow hup hr hN hh hb ↦ ?_⟩
  obtain ⟨c, l, B, hB, hp⟩ := happ A₀ z r N h Dh hlow (hup.trans (le_max_left _ _)) hr hN hh hb
  set a := hessianTrace A₀ B
  refine ⟨c, l, fun θ hθ hθ1 ↦ ?_⟩
  -- the coefficients of degree two
  obtain ⟨-, -, hB1, ha1⟩ := hcoef z (1 / 32 * r) ((1 + C) * N) c a l B (by positivity)
    (by positivity) hB (by
      filter_upwards [hp (1 / 32) (by norm_num) le_rfl, ae_restrict_of_ae_restrict_of_subset
        (cylinder_subset_cylinder z (by positivity) (by linarith)) hb] with y h2 h3
      have h4 := abs_sub (h y) (h y - parabPoly z c l B a y)
      rw [sub_sub_cancel] at h4
      linarith [mul_nonneg hC.le hN])
  filter_upwards [hp θ hθ hθ1, ae_restrict_mem (measurableSet_cylinder z (θ * r))] with y h3 hy
  have h4 : ‖y.2 - z.2‖ ≤ θ * r := (mem_ball_iff_norm.1 hy.2).le
  have h5 : |y.1 - z.1| ≤ (θ * r) ^ 2 :=
    abs_le.2 ⟨by linarith [hy.1.1], by linarith [hy.1.2, sq_nonneg (θ * r)]⟩
  have h6 : |1 / 2 * B (y.2 - z.2) (y.2 - z.2)| ≤ 512 * θ ^ 2 * (K * ((1 + C) * N)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc 1 / 2 * |B (y.2 - z.2) (y.2 - z.2)| ≤ 1 / 2 * (‖B‖ * (θ * r) * (θ * r)) := by
          gcongr
          exact (B.le_opNorm₂ _ _).trans (by gcongr)
      _ = 512 * θ ^ 2 * ((1 / 32 * r) ^ 2 * ‖B‖) := by ring
      _ ≤ _ := by gcongr
  have h7 : |a * (y.1 - z.1)| ≤ 1024 * θ ^ 2 * (K * ((1 + C) * N)) := by
    rw [abs_mul]
    calc |a| * |y.1 - z.1| ≤ |a| * (θ * r) ^ 2 := by gcongr
      _ = 1024 * θ ^ 2 * ((1 / 32 * r) ^ 2 * |a|) := by ring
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
    IsWeakSolution T₀ T₁ Ω A b (f - f') (F - F') (u - v) (Du - Dv) :=
  hu.sub_of_integrable hv hA (integrable_dataForm hf hF) (integrable_dataForm hf' hF')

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
  have hfin : IsFiniteMeasure (volume.restrict
      (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r) : Set (ℝ × 𝔼 d))) :=
    isFiniteMeasure_restrict.2 (volume_cylinder_ne_top _ _ _ _)
  have h1 : IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r)
      (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 0 0 (fun y ↦ c + l (y.2 - z.2)) fun _ ↦ l := by
    have h2 := isWeakSolution_parabPoly (ContinuousLinearMap.id ℝ (𝔼 d)) z z r c 0 l
      (B := 0) fun _ _ ↦ rfl
    have h3 : parabPoly z c l 0 0 = fun y ↦ c + l (y.2 - z.2) := by
      ext y
      simp [parabPoly, quadPoly]
    rw [h3, funext fun y ↦ spaceFDeriv_spaceAffine z y c l] at h2
    convert h2 using 1
    ext y
    simp [hessianTrace]
  have h2 := h1.change_coeff (isEllipticCoeff_const one_pos (by simp)
    ContinuousLinearMap.norm_id_le _) hA MemLp.zero MemLp.zero
  have h3 : IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) A b (fun y ↦ l (b y))
      (fun y ↦ A y (gradOf l) - gradOf l) (fun y ↦ c + l (y.2 - z.2)) fun _ ↦ l := by
    simpa using h2
  have mb := h1.1.memLp_drift hA
  have mF := (h1.1.memLp_flux hA).sub (memLp_const (gradOf l))
  convert (hu.sub_of_memLp h3 hA hf hF mb mF).sub_const_flux (hf.sub mb) (hF.sub mF)
    (gradOf l + V) using 1
  ext y : 1
  simp only [Pi.sub_apply]
  abel

/-! ### One step -/

/-- **Comparison on the half cylinder**: if `|A − A₀| ≤ ω` in `Q_r(z)`, then the average over
`Q_{r/2}(z)` of the distance of a weak solution `w` to a solution of `∂ₜh = ∇·(A₀ ∇h)` is at most
`C ((ω + B r) ‖w‖ + r (‖F‖ + r ‖f‖))`, with the averages over `Q_r(z)`. -/
private theorem exists_comparison_half (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ × 𝔼 d) (r : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (b F : ℝ × (𝔼 d) → 𝔼 d) (f w : ℝ × (𝔼 d) → ℝ)
      (Dw : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) (B ω : ℝ), 0 < r →
      IsWeakSolution (z.1 - r ^ 2) z.1 (openBall z.2 r) A b f F w Dw →
      IsEllipticCoeff (timeCylinder (z.1 - r ^ 2) z.1 (openBall z.2 r)) lam Lam B A b →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ y ∂volume.restrict (cylinder z r), ‖A y - A₀‖ ≤ ω) → 0 ≤ ω → ω + B * r ≤ κ →
      MemLp f 2 (volume.restrict (cylinder z r)) → MemLp F 2 (volume.restrict (cylinder z r)) →
      ∃ h Dh, IsWeakSolution (z.1 - (r / 2) ^ 2) z.1 (openBall z.2 (r / 2)) (fun _ ↦ A₀) 0 0 0 h
          Dh ∧ eLpNorm (w - h) 2 ((parabolic d).avgMeasure z (r / 2)) ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (ω + B * r) * eLpNorm w 2 ((parabolic d).avgMeasure z r) +
          ENNReal.ofReal r * (eLpNorm F 2 ((parabolic d).avgMeasure z r) +
            ENNReal.ofReal r * eLpNorm f 2 ((parabolic d).avgMeasure z r))) := by
  obtain ⟨C₁, hC₁, hcacc⟩ := exists_eLpNorm_deriv_le d hlam Lam κ
  obtain ⟨C₂, hC₂, hcomp⟩ := exists_parabolic_comparison d hlam
  set C := C₂ * (1 + C₁ + C₁ * |κ|)
  have hC : 0 < C := by positivity
  refine ⟨√(2 ^ ((d : ℕ) + 2)) * C, by positivity,
    fun z r A A₀ b F f w Dw B ω hr hw hA hlow hup hω hω0 hκ hf hF ↦ ?_⟩
  have hB0 := hA.bound_nonneg
  have hρr : r / 2 ≤ r := half_le_self hr.le
  have hsub := cylinder_subset_cylinder z (half_pos hr).le hρr
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure (ℝ × 𝔼 d)))
  have ht : z.1 - r ^ 2 ≤ z.1 - (r / 2) ^ 2 := by gcongr
  have hΩ : openBall z.2 (r / 2) ≤ openBall z.2 r := ball_subset_ball hρr
  obtain ⟨h, Dh, hh, hwh, -⟩ := hcomp z (r / 2) A A₀ b F f w Dw Lam B ω (half_pos hr)
    (hw.mono ht le_rfl hΩ) (hA.mono (timeCylinder_mono ht le_rfl hΩ))
    (isEllipticCoeff_const hlam hlow hup _) (ae_restrict_of_ae_restrict_of_subset hsub hω) hω0
    (hf.mono_measure hm) (hF.mono_measure hm)
  have hgrad := hcacc z r A b F f w Dw B hr hw hA (by linarith) hf hF
  have n1 := eLpNorm_mono_measure (p := 2) F hm
  have n2 := eLpNorm_mono_measure (p := 2) f hm
  refine ⟨h, Dh, hh, ?_⟩
  rw [ENNReal.ofReal_mul (p := √_) (by positivity)]
  simp only [eLpNorm_two_avgMeasure_cylinder _ z hr, volume_cylinder_half_rpow z hr,
    eLpNorm_two_avgMeasure_cylinder _ z (half_pos hr)]
  set W := eLpNorm w 2 (volume.restrict (cylinder z r))
  set N := eLpNorm F 2 (volume.restrict (cylinder z r)) +
    ENNReal.ofReal r * eLpNorm f 2 (volume.restrict (cylinder z r)) with hN
  set D := eLpNorm Dw 2 (volume.restrict (cylinder z (r / 2)))
  set τ := ENNReal.ofReal (ω + B * r)
  set T := τ * W + ENNReal.ofReal r * N with hT
  have hτ : τ ≤ ENNReal.ofReal |κ| := ENNReal.ofReal_le_ofReal (hκ.trans (le_abs_self κ))
  have key : eLpNorm (w - h) 2 (volume.restrict (cylinder z (r / 2))) ≤ ENNReal.ofReal C * T := by
    calc _ ≤ ENNReal.ofReal (C₂ * r) * (N + τ * D) :=
          hwh.trans (by rw [hN]; gcongr; exact ENNReal.ofReal_le_ofReal (by gcongr))
      _ = ENNReal.ofReal C₂ * (ENNReal.ofReal r * N + τ * (ENNReal.ofReal r * D)) := by
          rw [ENNReal.ofReal_mul hC₂.le]
          ring
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal r * N +
            τ * (ENNReal.ofReal C₁ * (W + ENNReal.ofReal r * N))) := by gcongr
      _ = ENNReal.ofReal C₂ * (ENNReal.ofReal r * N + ENNReal.ofReal C₁ * (τ * W) +
            ENNReal.ofReal C₁ * τ * (ENNReal.ofReal r * N)) := by ring
      _ ≤ ENNReal.ofReal C₂ * (T + ENNReal.ofReal C₁ * T +
            ENNReal.ofReal C₁ * ENNReal.ofReal |κ| * T) := by gcongr <;> simp [hT]
      _ = _ := by
          rw [ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add one_pos.le hC₁.le, ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_one]
          ring
  refine (mul_le_mul_right key _).trans_eq ?_
  rw [hT, hN]
  ring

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
  obtain ⟨C₃, hC₃, hcomp⟩ := exists_comparison_half d hlam Lam κ
  obtain ⟨C₄, hC₄, hbd⟩ := exists_ae_abs_le_of_avgMeasure d hlam Lam
  obtain ⟨C₅, hC₅, happ⟩ := exists_affine_approx_of_isWeakSolution d hlam Lam
  set m : ℝ := 2 ^ (((d : ℕ) : ℝ) + 2)
  refine ⟨16 * C₅ * C₄ * m + (1 + 16 * C₅ * C₄) * C₃, 1 / 128, by positivity, by norm_num,
    by norm_num, fun z r A A₀ b F f w Dw B ω X δ hr hw hA hlow hup hω hω0 hκ hf hF hX hδ hwX hdata ↦
      ?_⟩
  have hB0 := hA.bound_nonneg
  obtain ⟨h, Dh, hh, hwh⟩ := hcomp z r A A₀ b F f w Dw B ω hr hw hA hlow hup hω hω0 hκ hf hF
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hr
  set P := (ω + B * r) * X + r * δ with hP
  have hP0 : 0 ≤ P := by positivity
  have hg : eLpNorm (w - h) 2 ((parabolic d).avgMeasure z ρ) ≤ ENNReal.ofReal (C₃ * P) := by
    rw [ENNReal.ofReal_mul hC₃.le, hP, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := ω + B * r) (by positivity), ENNReal.ofReal_mul hr.le]
    exact hwh.trans (by gcongr)
  have hhN : eLpNorm h 2 ((parabolic d).avgMeasure z ρ) ≤ ENNReal.ofReal (m * X + C₃ * P) := by
    rw [← sub_sub_cancel w h, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add
      ((CylinderGeometry.eLpNorm_avgMeasure_half_le (G := parabolic d) one_le_two w z hr).trans
        (mul_le_mul_right hwX _)) hg)
  -- the solution with constant coefficients
  have hρ' : ρ / 2 ≤ ρ := half_le_self hρ0.le
  obtain ⟨c, l, hcl⟩ := happ A₀ z (ρ / 2) (C₄ * (m * X + C₃ * P)) h Dh hlow hup (half_pos hρ0)
    (by positivity) (hh.mono (by gcongr) le_rfl
      (ball_subset_ball hρ' : openBall z.2 (ρ / 2) ≤ openBall z.2 ρ))
    (hbd A₀ z ρ _ h Dh hlow hup hρ0 (by positivity) hh hhN)
  refine ⟨c, l, fun θ hθ hθ1 ↦ ?_⟩
  have hθr : 0 < θ * r := by positivity
  have hθ1' : θ ≤ 1 := by linarith
  have hθρ1 : θ * r ≤ ρ := by linarith [mul_le_mul_of_nonneg_right hθ1 hr.le]
  have h5 := hcl (4 * θ) (by positivity) (by linarith)
  rw [show 4 * θ * (ρ / 2) = θ * r by rw [hρ]; ring] at h5
  have hhm : AEStronglyMeasurable (h - fun y ↦ c + l (y.2 - z.2))
      (volume.restrict (cylinder z (θ * r))) :=
    (hh.1.memLp.aestronglyMeasurable.mono_measure (restrict_cylinder_le (by gcongr) le_rfl
      (ball_subset_ball hθρ1))).sub (Continuous.aestronglyMeasurable (by fun_prop))
  refine (CylinderGeometry.eLpNorm_sub_avgMeasure_le_of_ae_bound (G := parabolic d) one_le_two hθr
    hθρ1 (by positivity) (by positivity) hhm hg h5).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (decay_combination_le (c := m) (sq_nonneg θ) ((pow_le_one₀ hθ.le hθ1').trans
    (one_le_pow₀ ((one_le_div hθ).2 hθ1'))) hC₃.le (by positivity) (by positivity) hX hP0)
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) (le_of_eq (by ring))
  rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_ofNat]
  refine Real.rpow_le_rpow (by positivity) ?_ (add_nonneg (Nat.cast_nonneg _) zero_le_two)
  rw [div_le_div_iff₀ hθr hθ, hρ]
  linarith

end EllipticRegularity.Parabolic
