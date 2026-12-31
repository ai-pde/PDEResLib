import PDEResLib.EllipticRegularity.Elliptic.Schauder.Decay
import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageNorms
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Basic

/-!
# Comparison of gradients

The gradient of a solution of an equation with constant coefficients is bounded by its `L²` average
on a larger ball. For an equation with a right side the gradient is, up to an error which is
controlled in `L²` by the data, bounded in the same way. These are the hypotheses of the
integrability by comparison.

## Main results

* `exists_eLpNorm_sub_average_ball_le`: Poincaré's inequality on balls, in the scaled form.
* `exists_ae_enorm_weakFDeriv_sq_le_of_const`: the bound of the gradient for constant coefficients.
* `IsWeakSolution.freeze`: the equation with frozen coefficients.
* `exists_gradient_comparison`: the comparison for equations with a right side.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **Poincaré's inequality on balls**: `‖u − ū‖₂ ≤ C r ‖∇u‖₂` on `B_r(z)`. -/
theorem exists_eLpNorm_sub_average_ball_le (d : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : 𝔼 d) (r : ℝ) (u : (𝔼 d) → ℝ), 0 < r →
      MemWkp volume ⟨ball z r, isOpen_ball⟩ 2 1 u →
      eLpNorm (fun x ↦ u x - ⨍ y in ball z r, u y) 2 (volume.restrict (ball z r)) ≤
        ENNReal.ofReal (C * r) *
          eLpNorm (weakFDeriv volume ⟨ball z r, isOpen_ball⟩ u) 2 (volume.restrict (ball z r)) := by
  have hd : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.pos
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sub_setAverage_le (volume : Measure (𝔼 d)) ℝ (by simp)
  rw [finrank_euclideanSpace_fin] at h
  set v := volume.real (ball (0 : 𝔼 d) 1) with hv
  have hv0 : 0 < v := volume_real_ball_pos (d := (d : ℕ))
  refine ⟨C * 2 ^ (d : ℕ) * v ^ (-(1 - 1 / ((d : ℕ) : ℝ))), by positivity, fun z r u hr hu ↦ ?_⟩
  have hdiam : ∀ x ∈ ball z r, ∀ y ∈ ball z r, ‖x - y‖ ≤ 2 * r := fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    linarith [mem_ball.1 hx, mem_ball.1 hy, dist_triangle_right x y z]
  refine (h ⟨ball z r, isOpen_ball⟩ (convex_ball z r) _ hdiam (ball z r) subset_rfl
    (measure_ball_pos volume z hr).ne' 2 one_le_two u hu).trans_eq ?_
  congr 1
  rw [volume_ball_eq z hr, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hv0.le,
    ← Real.rpow_natCast r, ← Real.rpow_mul hr.le]
  congr 1
  have h1 : r ^ (((d : ℕ) : ℝ) * -(1 - 1 / ((d : ℕ) : ℝ))) = r * (r ^ (d : ℕ))⁻¹ := by
    rw [show ((d : ℕ) : ℝ) * -(1 - 1 / ((d : ℕ) : ℝ)) = 1 + -((d : ℕ) : ℝ) by field_simp; ring,
      Real.rpow_add hr, Real.rpow_one, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [h1, mul_pow]
  field_simp

/-- **The gradient for constant coefficients.** A solution of `∇·(A₀ ∇h) = 0` in `B_{2r}(z)`
satisfies `|∇h|² ≤ C ⨍_{B_{2r}(z)} |∇h|²` in `B_r(z)`. -/
theorem exists_ae_enorm_weakFDeriv_sq_le_of_const (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (z : 𝔼 d) (r : ℝ) (h : (𝔼 d) → ℝ), 0 < r →
      IsWeakSolution ⟨ball z (2 * r), isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 h →
      ∀ᵐ x ∂volume.restrict (ball z r),
        ‖weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ h x‖ₑ ^ 2 ≤
          C * ((volume (ball z (2 * r)))⁻¹ * ∫⁻ y in ball z (2 * r),
            ‖weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ h y‖ₑ ^ 2) := by
  obtain ⟨C₁, θ, hC₁, hθ, hθ1, hrep⟩ := exists_smooth_representative_of_const d hlam Lam
  obtain ⟨C₂, hC₂, hpoin⟩ := exists_eLpNorm_sub_average_ball_le d
  refine ⟨Real.toNNReal ((C₁ 1 * (C₂ * 2)) ^ 2 * 2 ^ (d : ℕ)), fun A₀ hlow hup z r h hr hh ↦ ?_⟩
  set Ω : Opens (𝔼 d) := ⟨ball z (2 * r), isOpen_ball⟩ with hΩ
  have hΩt : volume (Ω : Set (𝔼 d)) ≠ ∞ := measure_ball_lt_top.ne
  set g := weakFDeriv volume Ω h with hg
  have mg : MemLp g 2 (volume.restrict (ball z (2 * r))) := hh.1.memLp_weakFDeriv le_rfl
  set c := ⨍ y in ball z (2 * r), h y with hc
  set V := volume (ball z r) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ hr).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  set I := eLpNorm g 2 (volume.restrict (ball z (2 * r))) with hI
  set N := (V ^ (-(1 / 2 : ℝ)) * (ENNReal.ofReal (C₂ * (2 * r)) * I)).toReal with hN
  have hNt : V ^ (-(1 / 2 : ℝ)) * (ENNReal.ofReal (C₂ * (2 * r)) * I) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hV0 hVt)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top mg.eLpNorm_ne_top)
  have hbound : ∀ y ∈ ball z r, ∀ᵐ x ∂volume.restrict (ball y (θ * r)),
      ‖g x‖ ≤ C₁ 1 * N / r := by
    intro y hy
    have hsub : ball y r ⊆ ball z (2 * r) :=
      ball_subset_ball' (by linarith [mem_ball.1 hy])
    have hle : (⟨ball y r, isOpen_ball⟩ : Opens (𝔼 d)) ≤ Ω := hsub
    have h1 : IsWeakSolution ⟨ball y r, isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 fun x ↦ h x - c :=
      (hh.sub_const hΩt c).mono hle
    have h2 : eLpNorm (fun x ↦ h x - c) 2 ((euclidean d).avgMeasure y r) ≤ ENNReal.ofReal N := by
      rw [eLpNorm_two_avgMeasure, hN, ENNReal.ofReal_toReal hNt,
        volume_ball_eq y hr, ← volume_ball_eq z hr]
      gcongr
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans
        (hpoin z (2 * r) h (by positivity) hh.1)
    obtain ⟨W, hW, hWeq, -, hWb⟩ := hrep A₀ hlow hup y r N _ hr ENNReal.toReal_nonneg h1 h2
    have hθr : ball y (θ * r) ⊆ ball y r := ball_subset_ball (by nlinarith)
    set U : Opens (𝔼 d) := ⟨ball y (θ * r), isOpen_ball⟩ with hU
    have h3 : weakFDeriv volume U (fun x ↦ h x - c) =ᵐ[volume.restrict (U : Set (𝔼 d))]
        fderiv ℝ W :=
      (weakFDeriv_congr_ae (Ω := U) ((ae_restrict_iff' measurableSet_ball).2 hWeq)).trans
        (weakFDeriv_ae_eq_fderiv (hW.of_le (by exact_mod_cast le_top)))
    have h4 := weakFDeriv_ae_eq_of_le (hh.sub_const hΩt c).1
      (show U ≤ Ω from hθr.trans hsub)
    have h5 : weakFDeriv volume Ω (fun x ↦ h x - c) =ᵐ[volume.restrict (Ω : Set (𝔼 d))] g := by
      have h6 := memWkp_affine hΩt isBounded_ball c 0 0
      filter_upwards [((hh.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
        (h6.1.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq, h6.2] with x hx hx2
      have h7 : (h - fun x ↦ c + (0 : (𝔼 d) →L[ℝ] ℝ) (x - 0)) = fun x ↦ h x - c := by
        ext x
        simp
      rw [h7] at hx
      rw [hx, Pi.sub_apply, hx2, sub_zero]
    filter_upwards [h3, h4, ae_restrict_of_ae_restrict_of_subset (hθr.trans hsub) h5,
      ae_restrict_mem measurableSet_ball] with x h6 h7 h8 h9
    rw [← h8, ← h7, h6, ← norm_iteratedFDeriv_one]
    simpa using hWb 1 x h9
  have hall : ∀ᵐ x ∂volume.restrict (ball z r), ‖g x‖ ≤ C₁ 1 * N / r := by
    rw [ae_restrict_iff' measurableSet_ball, ae_iff]
    refine measure_null_of_locally_null _ fun y hy ↦ ?_
    have hy' : y ∈ ball z r := by
      by_contra h1
      exact hy fun h2 ↦ absurd h2 h1
    refine ⟨ball y (θ * r) ∩ {x | ¬(x ∈ ball z r → ‖g x‖ ≤ C₁ 1 * N / r)},
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y (by positivity))) self_mem_nhdsWithin,
      ?_⟩
    have h1 := hbound y hy'
    rw [ae_restrict_iff' measurableSet_ball, ae_iff] at h1
    refine measure_mono_null (fun x hx ↦ ?_) h1
    exact fun h2 ↦ hx.2 fun _ ↦ h2 hx.1
  filter_upwards [hall] with x hx
  have h1 : ‖g x‖ₑ ≤ ENNReal.ofReal (C₁ 1 * (C₂ * 2)) * (V ^ (-(1 / 2 : ℝ)) * I) := by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hx).trans (le_of_eq ?_)
    rw [mul_div_right_comm, ENNReal.ofReal_mul (by have := hC₁ 1; positivity), hN,
      ENNReal.ofReal_toReal hNt, mul_left_comm (V ^ _), ← mul_assoc,
      ← ENNReal.ofReal_mul (by have := hC₁ 1; positivity)]
    congr 2
    field_simp
  have h2 : (V ^ (-(1 / 2 : ℝ))) ^ 2 =
      ENNReal.ofReal (2 ^ (d : ℕ)) * (volume (ball z (2 * r)))⁻¹ := by
    have hv0 : 0 < volume.real (ball (0 : 𝔼 d) 1) := volume_real_ball_pos (d := (d : ℕ))
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hV, volume_ball_eq z hr,
      volume_ball_eq z (by positivity : 0 < 2 * r), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    norm_num [Real.rpow_neg_one]
    rw [mul_pow]
    field_simp
  calc ‖g x‖ₑ ^ 2 ≤ (ENNReal.ofReal (C₁ 1 * (C₂ * 2)) * (V ^ (-(1 / 2 : ℝ)) * I)) ^ 2 := by gcongr
    _ = ENNReal.ofReal (C₁ 1 * (C₂ * 2)) ^ 2 * ((V ^ (-(1 / 2 : ℝ))) ^ 2 * I ^ 2) := by ring
    _ = _ := by
      rw [h2, hI, eLpNorm_two_sq_eq_lintegral mg.aestronglyMeasurable,
        ← ENNReal.ofReal_pow (by have := hC₁ 1; positivity), ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.ofReal]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {u : E → ℝ} {lam Lam B : ℝ}

/-- **Freezing the coefficients.** A solution of `−∇·(A ∇u) + b·∇u = f − ∇·F` solves
`−∇·(A₀ ∇u) = (f − b·∇u) − ∇·(F + (A₀ − A) ∇u)`. -/
theorem IsWeakSolution.freeze (hu : IsWeakSolution Ω A b f F u) (hA : IsEllipticCoeff Ω lam Lam A)
    {A₀ : E →L[ℝ] E} (hA₀ : IsEllipticCoeff Ω lam Lam fun _ ↦ A₀)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f 2 (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) :
    IsWeakSolution Ω (fun _ ↦ A₀) 0 (fun x ↦ f x - weakFDeriv volume Ω u x (b x))
      (fun x ↦ F x + (A₀ - A x) (weakGrad Ω u x)) u := by
  refine ⟨hu.1, fun φ ↦ ?_⟩
  have hφ : MemLp φ 2 (volume.restrict (Ω : Set E)) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hDφ : MemLp (fderiv ℝ φ) 2 (volume.restrict (Ω : Set E)) :=
    ((φ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)).restrict _
  have hpair {G : E → E} (hG : MemLp G 2 (volume.restrict (Ω : Set E))) :
      Integrable (fun x ↦ fderiv ℝ φ x (G x)) (volume.restrict (Ω : Set E)) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDφ hG)
  have i1 := hpair (hA.memLp_flux hu.1)
  have i2 := hpair (hA₀.memLp_flux hu.1)
  have i3 := (memLp_drift hb hB hu.1).integrable_mul hφ
  have i4 := hf.integrable_mul hφ
  have i5 := hpair hF
  have h1 := hu.2 φ
  have h2 := (integral_sub (i1.add i3) (i4.add i5)).trans (sub_eq_zero.2 h1)
  rw [weakForm, dataForm, ← sub_eq_zero, ← integral_sub (by simpa using i2) ?_, ← h2]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.zero_apply, Pi.add_apply, Pi.mul_apply, map_zero, map_add, sub_apply, map_sub]
    ring
  · refine ((i4.sub i3).add ((i5.add i2).sub i1)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, map_add, sub_apply, map_sub]
    ring

/-- **Comparison with a solution without right side.** Let `w` solve `−∇·(A₀ ∇w) = f − ∇·F` in
`B_{2r}(z)` with a constant matrix `A₀`. The solution `h` of `∇·(A₀ ∇h) = 0` with the same boundary
values satisfies `‖∇(w − h)‖₂ ≤ lam⁻¹ (‖F‖₂ + 4 r ‖f‖₂)` and `‖w − h‖₂ ≤ 4 r ‖∇(w − h)‖₂`. -/
theorem exists_comparison_of_const {A₀ : (𝔼 d) →L[ℝ] 𝔼 d} {z : 𝔼 d} {r : ℝ} {F : (𝔼 d) → 𝔼 d}
    {f w : (𝔼 d) → ℝ} (hlam : 0 < lam) (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ)
    (hup : ‖A₀‖ ≤ Lam) (hr : 0 < r)
    (hw : IsWeakSolution ⟨ball z (2 * r), isOpen_ball⟩ (fun _ ↦ A₀) 0 f F w)
    (hf : MemLp f 2 (volume.restrict (ball z (2 * r))))
    (hF : MemLp F 2 (volume.restrict (ball z (2 * r)))) :
    ∃ h : (𝔼 d) → ℝ, IsWeakSolution ⟨ball z (2 * r), isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 h ∧
      MemWkp volume ⟨ball z (2 * r), isOpen_ball⟩ 2 1 (fun x ↦ w x - h x) ∧
      eLpNorm (weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ fun x ↦ w x - h x) 2
        (volume.restrict (ball z (2 * r))) ≤ ENNReal.ofReal lam⁻¹ *
          (eLpNorm F 2 (volume.restrict (ball z (2 * r))) +
            ENNReal.ofReal (4 * r) * eLpNorm f 2 (volume.restrict (ball z (2 * r)))) ∧
      eLpNorm (fun x ↦ w x - h x) 2 (volume.restrict (ball z (2 * r))) ≤ ENNReal.ofReal (4 * r) *
        eLpNorm (weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ fun x ↦ w x - h x) 2
          (volume.restrict (ball z (2 * r))) := by
  have : Nontrivial (𝔼 d) := by
    have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
    infer_instance
  set Ω : Opens (𝔼 d) := ⟨ball z (2 * r), isOpen_ball⟩ with hΩ
  have hA₀ : IsEllipticCoeff Ω lam Lam fun _ ↦ A₀ :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup⟩
  have hP : ∀ v : (𝔼 d) → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v 2 (volume.restrict Ω) ≤
      (Real.toNNReal (2 * (2 * r)) : ℝ≥0) * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω) :=
    fun v hv ↦ by
      rw [eLpNorm_weakFDeriv]
      exact hv.eLpNorm_le_of_subset_closedBall one_le_two ball_subset_closedBall
  obtain ⟨h, hh, hz⟩ := exists_isWeakSolution_sub_memWkpZero (r := 2) (q := 2) (S := 1) (B := 0)
    (fun v _ ↦ by simp) isBounded_ball hA₀ (b := 0) aestronglyMeasurable_zero
    (ae_of_all _ fun _ ↦ by simp) (f := 0) MemLp.zero (F := 0) MemLp.zero hw.1
  have hz' : MemWkpZero volume Ω 2 1 fun x ↦ w x - h x := by
    refine hz.neg.congr_ae (ae_of_all _ fun x ↦ ?_)
    simp
  have hmain := hw.toReal_eLpNorm_weakFDeriv_sub_le (r := 2) (q := 2) (B := 0) (ω := 0) hP hP hh hA₀
    hA₀ (ae_of_all _ fun _ ↦ by simp) le_rfl aestronglyMeasurable_zero
    (ae_of_all _ fun _ ↦ by simp) le_rfl hf hF hz'
  set Dg := weakFDeriv volume Ω fun x ↦ w x - h x with hDg
  have mDg : MemLp Dg 2 (volume.restrict (ball z (2 * r))) := hz'.memWkp.memLp_weakFDeriv le_rfl
  refine ⟨h, hh, hz'.memWkp, ?_, ?_⟩
  · set nF := eLpNorm F 2 (volume.restrict (ball z (2 * r))) with hnF
    set nf := eLpNorm f 2 (volume.restrict (ball z (2 * r))) with hnf
    have h2 : (eLpNorm Dg 2 (volume.restrict (ball z (2 * r)))).toReal ≤
        lam⁻¹ * (nF.toReal + 4 * r * nf.toReal) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlam, mul_comm]
      rw [Real.coe_toNNReal _ (by positivity)] at hmain
      refine hmain.trans (le_of_eq ?_)
      simp only [zero_mul, add_zero, hnF, hnf]
      change _ = (eLpNorm F 2 (volume.restrict (Ω : Set (𝔼 d)))).toReal +
        4 * r * (eLpNorm f 2 (volume.restrict (Ω : Set (𝔼 d)))).toReal
      ring
    have h3 := ENNReal.ofReal_le_ofReal h2
    rwa [ENNReal.ofReal_toReal mDg.eLpNorm_ne_top, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_toReal hF.eLpNorm_ne_top, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at h3
  · refine (hP _ hz').trans (le_of_eq ?_)
    rw [← ENNReal.ofReal, show 2 * (2 * r) = 4 * r by ring]
    rfl

/-- **Comparison of gradients.** Let `w` solve `−∇·(A₀ ∇w) = f − ∇·F` in `B_{2r}(z)` with a constant
matrix `A₀`, and let `H = |F|² + r² |f|²`. There is `W` with `|∇w|² ≤ C ⨍_{B_{2r}} (|∇w|² + H) + W`
in `B_r(z)` and `∫_{B_{2r}} W ≤ C ∫_{B_{2r}} H`. -/
theorem exists_gradient_comparison (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) →
      ‖A₀‖ ≤ Lam → ∀ (z : 𝔼 d) (r : ℝ) (F : (𝔼 d) → 𝔼 d) (f w : (𝔼 d) → ℝ), 0 < r →
      IsWeakSolution ⟨ball z (2 * r), isOpen_ball⟩ (fun _ ↦ A₀) 0 f F w →
      MemLp f 2 (volume.restrict (ball z (2 * r))) →
      MemLp F 2 (volume.restrict (ball z (2 * r))) → ∃ W : (𝔼 d) → ℝ≥0∞,
      AEMeasurable W (volume.restrict (ball z (2 * r))) ∧
      (∀ᵐ x ∂volume.restrict (ball z r),
        ‖weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ w x‖ₑ ^ 2 ≤
          C * ((volume (ball z (2 * r)))⁻¹ * ∫⁻ y in ball z (2 * r),
            (‖weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ w y‖ₑ ^ 2 +
              (‖F y‖ₑ ^ 2 + ENNReal.ofReal r ^ 2 * ‖f y‖ₑ ^ 2))) + W x) ∧
      ∫⁻ x in ball z (2 * r), W x ≤
        C * ∫⁻ y in ball z (2 * r), (‖F y‖ₑ ^ 2 + ENNReal.ofReal r ^ 2 * ‖f y‖ₑ ^ 2) := by
  obtain ⟨C₁, hgrad⟩ := exists_ae_enorm_weakFDeriv_sq_le_of_const d hlam Lam
  set C₂ : ℝ≥0 := 2 * lam⁻¹.toNNReal ^ 2 * 4 ^ 2 with hC₂
  refine ⟨1 + (4 * C₁ + 4 * C₁ * C₂ + 2 * C₂), le_self_add,
    fun A₀ hlow hup z r F f w hr hw hf hF ↦ ?_⟩
  obtain ⟨h, hh, hz', hle, -⟩ := exists_comparison_of_const hlam hlow hup hr hw hf hF
  have mDg := hz'.memLp_weakFDeriv le_rfl
  have mDw := hw.1.memLp_weakFDeriv le_rfl
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc 4] at hle
  have hen := lintegral_sq_le_of_eLpNorm_le mDg.aestronglyMeasurable hF.aestronglyMeasurable
    hf.aestronglyMeasurable ENNReal.ofReal_ne_top (by norm_num) hle
  refine exists_enorm_sq_le_average_add (ball_subset_ball (by linarith))
    mDw.aestronglyMeasurable mDg.aestronglyMeasurable ?_ (hgrad A₀ hlow hup z r h hr hh)
    (C₂ := C₂) ?_ le_add_self
  · filter_upwards [((hw.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (hh.1.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq] with x hx
    have h1 : weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ (fun x ↦ w x - h x) x =
        weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ w x -
          weakFDeriv volume ⟨ball z (2 * r), isOpen_ball⟩ h x := hx
    rw [h1]
    abel
  · rw [hC₂]
    push_cast
    exact hen

end EllipticRegularity
