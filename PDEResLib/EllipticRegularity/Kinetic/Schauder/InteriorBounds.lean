import PDEResLib.EllipticRegularity.Kinetic.Equation.Scaling
import PDEResLib.EllipticRegularity.Kinetic.Schauder.GradientBound

/-!
# Scaling and interior bounds for the Kolmogorov equation

The operator commutes with left translations, and the dilation `(r² t, r³ x, r v)` multiplies it by
`r²`. With these maps, the gradient bound at the origin gives bounds on all cylinders. The bound of
the second-order derivatives in `v` comes from the bound for the solution `(∂ᵥ + (t − t₀) ∂ₓ) h`.

## Main results

* `flowDeriv_comp_map`, `vFDeriv_comp_map`, `kolmogorovOp_comp_map`: the derivatives of a function
  composed with a Galilean scaling.
* `exists_gradient_le_cyl`: the gradient bound on cylinders.
* `exists_norm_fderiv_le`: the bound of the full differential.
-/

open Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {h : Phase d → ℝ}
  {U : Set (Phase d)}

/-- The differential in the velocity of a function composed with the Galilean scaling. -/
theorem vFDeriv_comp_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Phase d → F)
    (z : Phase d) (r : ℝ) (y : Phase d) :
    vFDeriv (f ∘ (kinetic d).map z r) y = r • vFDeriv f ((kinetic d).map z r y) := by
  refine (fderiv_comp_smul (𝕜 := ℝ) (f := fun w ↦ f (z.1 + r ^ 2 * y.1,
    z.2.1 + r ^ 3 • y.2.1 + (r ^ 2 * y.1) • z.2.2, z.2.2 + w)) r (x := y.2.2)).trans ?_
  exact congrArg (r • ·) (fderiv_comp_add_left (𝕜 := ℝ) (f := fun w ↦ f (z.1 + r ^ 2 * y.1,
    z.2.1 + r ^ 3 • y.2.1 + (r ^ 2 * y.1) • z.2.2, w)) z.2.2)

/-- The free flow in the coordinates of a Galilean scaling. -/
theorem kinetic_map_freeFlow (z : Phase d) (r : ℝ) (y : Phase d) (s : ℝ) :
    (kinetic d).map z r (freeFlow y s) = freeFlow ((kinetic d).map z r y) (r ^ 2 * s) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [kinetic, freeFlow]
  exacts [by ring, by module]

/-- The derivative along the free flow of a function composed with the Galilean scaling. -/
theorem flowDeriv_comp_map (f : Phase d → ℝ) (z : Phase d) (r : ℝ) (y : Phase d) :
    flowDeriv (f ∘ (kinetic d).map z r) y = r ^ 2 * flowDeriv f ((kinetic d).map z r y) := by
  simp only [flowDeriv, Function.comp_apply, kinetic_map_freeFlow]
  rw [deriv_comp_mul_left (r ^ 2) fun s ↦ f (freeFlow ((kinetic d).map z r y) s), mul_zero,
    smul_eq_mul]

/-- The second differential in the velocity of a function composed with the Galilean scaling. -/
theorem vFDeriv_vFDeriv_comp_map (f : Phase d → ℝ) (z : Phase d) (r : ℝ) (y : Phase d) :
    vFDeriv (vFDeriv (f ∘ (kinetic d).map z r)) y =
      r ^ 2 • vFDeriv (vFDeriv f) ((kinetic d).map z r y) := by
  have h : vFDeriv (f ∘ (kinetic d).map z r) = r • (vFDeriv f ∘ (kinetic d).map z r) :=
    funext (vFDeriv_comp_map f z r)
  rw [h, sq, mul_smul, ← vFDeriv_comp_map]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ)
    (f := fun w ↦ vFDeriv f ((kinetic d).map z r (y.1, y.2.1, w))) r) y.2.2

/-- The operator of a function composed with the Galilean scaling. -/
theorem kolmogorovOp_comp_map (f : Phase d → ℝ) (z : Phase d) (r : ℝ) (y : Phase d) :
    kolmogorovOp A (f ∘ (kinetic d).map z r) y =
      r ^ 2 * kolmogorovOp A f ((kinetic d).map z r y) := by
  rw [kolmogorovOp, flowDeriv_comp_map, vFDeriv_vFDeriv_comp_map, hessianTrace_smul, kolmogorovOp,
    mul_sub]

/-- The Galilean scaling maps solutions to solutions. -/
theorem IsKolmogorov.comp_map (hh : IsKolmogorov A h U) (z : Phase d) (r : ℝ) :
    IsKolmogorov A (h ∘ (kinetic d).map z r) ((kinetic d).map z r ⁻¹' U) :=
  ⟨hh.contDiffOn.comp (contDiff_kinetic_map z r).contDiffOn (mapsTo_preimage _ _),
    fun y hy ↦ by rw [kolmogorovOp_comp_map, hh.eq_zero _ hy, mul_zero]⟩

/-- The positions in cylinders around the points `w` and `z` with the same radius. -/
theorem norm_position_sub_lt {z w q : Phase d} {r : ℝ} (h1 : |q.1 - w.1| ≤ r ^ 2)
    (h2 : ‖q.2.1 - w.2.1 - (q.1 - w.1) • w.2.2‖ < r ^ 3)
    (h3 : ‖w.2.1 - z.2.1 - (w.1 - z.1) • z.2.2‖ < r ^ 3) (h4 : ‖w.2.2 - z.2.2‖ < r) :
    ‖q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2‖ < (2 * r) ^ 3 := by
  have hr : 0 < r := (norm_nonneg _).trans_lt h4
  have h5 : ‖(q.1 - w.1) • (w.2.2 - z.2.2)‖ ≤ r ^ 2 * r := by rw [norm_smul]; gcongr; exact h1
  rw [show q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2 = (q.2.1 - w.2.1 - (q.1 - w.1) • w.2.2) +
    (w.2.1 - z.2.1 - (w.1 - z.1) • z.2.2) + (q.1 - w.1) • (w.2.2 - z.2.2) by module]
  exact norm_add₃_le.trans_lt (by nlinarith [pow_pos hr 3])

/-- A cylinder around a point of a cylinder with the same radius lies in the cylinder with twice the
radius. -/
theorem cyl_subset_cyl_two_mul {z y : Phase d} {r : ℝ} (hy : y ∈ cyl z r) :
    cyl y r ⊆ cyl z (2 * r) := by
  intro w hw
  obtain ⟨a1, a2, a3, a4⟩ := mem_cyl.1 hy
  obtain ⟨b1, b2, b3, b4⟩ := mem_cyl.1 hw
  exact mem_cyl.2 ⟨by nlinarith, b2.trans a2, norm_position_sub_lt
    (abs_le.2 ⟨by linarith, by nlinarith⟩) b3 a3 a4,
    (norm_sub_le_norm_sub_add_norm_sub _ y.2.2 _).trans_lt (by linarith)⟩

/-- The closure of the set of the points with earlier times. -/
theorem closure_setOf_fst_lt (t : ℝ) : closure {q : Phase d | q.1 < t} = {q | q.1 ≤ t} := by
  change closure (Prod.fst ⁻¹' Iio t) = Prod.fst ⁻¹' Iic t
  rw [← isOpenMap_fst.preimage_closure_eq_closure_preimage continuous_fst, closure_Iio]

/-- **The interior gradient bound on cylinders**, for radii at most one. -/
theorem exists_gradient_le_cyl (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (U : Set (Phase d)) (h : Phase d → ℝ) (z : Phase d) (r N : ℝ), IsOpen U →
      IsKolmogorov A h U → 0 < r → r ≤ 1 → cyl z (2 * r) ⊆ U → (∀ y ∈ cyl z (2 * r), |h y| ≤ N) →
      ∀ y ∈ cyl z r, ∀ e, |fderiv ℝ h y (0, 0, e)| ≤ C * N / r ^ 3 * ‖e‖ ∧
        |fderiv ℝ h y (0, e, 0)| ≤ C * N / r ^ 3 * ‖e‖ := by
  obtain ⟨C, hC, h1⟩ := exists_gradient_le_of_isKolmogorov d hlam Lam
  refine ⟨8 * C, by positivity, fun A hlow hup U h z r N hU hh hr hr1 hsub hN y hy e ↦ ?_⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = 2 * ρ := ⟨r / 2, by ring⟩
  have hρ : 0 < ρ := by linarith
  have hbox : MapsTo ((kinetic d).map y ρ) (unitBox d) (cyl z (2 * (2 * ρ))) := by
    rintro q ⟨⟨h4, h4'⟩, h5, h6⟩
    have h3 : (kinetic d).map y ρ '' cyl 0 2 = cyl y (ρ * 2) := (kinetic d).map_cyl y _ 2 hρ two_pos
    refine cyl_subset_cyl_two_mul hy (mul_comm ρ 2 ▸ h3 ▸ mem_image_of_mem _ (mem_cyl.2 ?_))
    rw [mem_closedBall_zero_iff] at h5 h6
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero]
    exact ⟨by linarith, h4', by linarith, by linarith⟩
  have hy0 : (kinetic d).map y ρ 0 = y := by simp [kinetic]
  have hy2 : y ∈ cyl z (2 * (2 * ρ)) := (kinetic d).cyl_mono z (by linarith) hy
  have h2 := h1 A hlow hup _ _ N (hU.preimage (contDiff_kinetic_map y _).continuous)
    (hh.comp_map y ρ) (fun q hq ↦ hsub (hbox hq)) (fun q hq ↦ hN _ (hbox hq)) e
  have hd : DifferentiableAt ℝ h ((kinetic d).map y ρ 0) := by
    rw [hy0]
    exact (hh.contDiffAt hU (hsub hy2) 1).differentiableAt one_ne_zero
  have h3 (q : Phase d) : fderiv ℝ (h ∘ (kinetic d).map y ρ) 0 q = _ := fderiv_comp_map hd q
  have hN0 : 0 ≤ C * N := mul_nonneg hC.le ((abs_nonneg _).trans (hN y hy2))
  have h4 : ((0, 0, ρ • e) : Phase d) = ρ • (0, 0, e) := by simp
  have h5 : ((0, ρ ^ 3 • e, 0) : Phase d) = ρ ^ 3 • (0, e, 0) := by simp
  simp only [h3, hy0, mul_zero, smul_zero, zero_smul, add_zero, h4, h5, map_smul, smul_eq_mul,
    abs_mul, abs_of_pos hρ, abs_of_pos (pow_pos hρ 3)] at h2
  have h6 : 8 * C * N / (2 * ρ) ^ 3 * ‖e‖ = C * N * ‖e‖ / ρ ^ 3 := by
    field_simp
    ring
  rw [h6, le_div_iff₀' (by positivity), le_div_iff₀' (by positivity)]
  refine ⟨le_trans ?_ h2.1, h2.2⟩
  gcongr
  exact pow_le_of_le_one hρ.le (by linarith) three_ne_zero

/-- The norm of a linear form on the phase space from its values in the directions of the free flow,
of the position and of the velocity. -/
private theorem opNorm_le_of_directions {D : Phase d →L[ℝ] ℝ} {v : EuclideanSpace ℝ (Fin d)}
    {K₁ K₂ : ℝ} (hv : ‖v‖ ≤ 1) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (h1 : |D (1, v, 0)| ≤ K₁)
    (h2 : ∀ e, |D (0, 0, e)| ≤ K₂ * ‖e‖ ∧ |D (0, e, 0)| ≤ K₂ * ‖e‖) : ‖D‖ ≤ K₁ + 3 * K₂ := by
  refine D.opNorm_le_bound (by positivity) fun q ↦ ?_
  obtain ⟨hq1, hq2, hq3⟩ := norm_phase_le_iff.1 (le_refl ‖q‖)
  have h3 : D q = q.1 * D (1, v, 0) + D (0, q.2.1 - q.1 • v, 0) + D (0, 0, q.2.2) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add, ← map_add]
    simp
  have h4 : ‖q.2.1 - q.1 • v‖ ≤ ‖q‖ + ‖q‖ * 1 := (norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr)
  calc ‖D q‖ ≤ |q.1| * |D (1, v, 0)| + |D (0, q.2.1 - q.1 • v, 0)| + |D (0, 0, q.2.2)| := by
        rw [h3, ← abs_mul]
        exact abs_add_three _ _ _
    _ ≤ ‖q‖ * K₁ + K₂ * (‖q‖ + ‖q‖ * 1) + K₂ * ‖q‖ := by
        gcongr
        exacts [(h2 _).2.trans (by gcongr), (h2 _).1.trans (by gcongr)]
    _ = (K₁ + 3 * K₂) * ‖q‖ := by ring

/-- **The interior bound of the differential** on cylinders around the origin. -/
theorem exists_norm_fderiv_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (U : Set (Phase d)) (h : Phase d → ℝ) (N : ℝ), IsOpen U → IsKolmogorov A h U →
      cyl 0 R ⊆ U → (∀ y ∈ cyl 0 R, |h y| ≤ N) → ∀ y ∈ cyl 0 (R / 4),
        ‖fderiv ℝ h y‖ ≤ C * N := by
  obtain ⟨C, hC, h1⟩ := exists_gradient_le_cyl d hlam Lam
  obtain ⟨r, rfl⟩ : ∃ r, R = 2 * (2 * r) := ⟨R / 4, by ring⟩
  have hr : 0 < r := by linarith
  set C₁ := C / (2 * r) ^ 3
  set C₂ := C * (2 * C₁) / r ^ 3
  refine ⟨d * (|Lam| * C₂) + 3 * C₁, by positivity,
    fun A hlow hup U h N hU hh hsub hN y hy ↦ ?_⟩
  rw [show 2 * (2 * r) / 4 = r by ring] at hy
  have hy2 : y ∈ cyl 0 (2 * r) := (kinetic d).cyl_mono _ (by linarith) hy
  have hsub2 : cyl 0 (2 * r) ⊆ cyl (0 : Phase d) (2 * (2 * r)) :=
    (kinetic d).cyl_mono _ (by linarith)
  have hyU : y ∈ U := hsub (hsub2 hy2)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN y (hsub2 hy2))
  have h2 : ∀ w ∈ cyl 0 (2 * r), ∀ e, |fderiv ℝ h w (0, 0, e)| ≤ C₁ * N * ‖e‖ ∧
      |fderiv ℝ h w (0, e, 0)| ≤ C₁ * N * ‖e‖ := by
    simpa only [mul_div_right_comm] using
      h1 A hlow hup U h 0 (2 * r) N hU hh (by positivity) (by linarith) hsub hN
  obtain ⟨hy1, hy1', -, hyv⟩ := mem_cyl.1 hy
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hy1 hy1' hyv
  -- the second differential in the velocity
  have h4 : ‖vFDeriv (vFDeriv h) y‖ ≤ C₂ * N := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun a b ↦ ?_
    have h5 := (h1 A hlow hup U _ 0 r (2 * C₁ * N * ‖b‖) hU (hh.galileanDeriv hU y.1 b) hr
      (by linarith) (hsub2.trans hsub) (fun w hw ↦ ?_) y hy a).1
    · rw [fderiv_galileanDeriv (hh.contDiffAt hU hyU 2) _ _ rfl, sub_self, zero_smul,
        ← vFDeriv_vFDeriv_apply (hh.contDiffAt hU hyU 2)] at h5
      exact h5.trans_eq (by ring)
    · obtain ⟨hw1, hw2, -⟩ := mem_cyl.1 hw
      simp only [Prod.fst_zero] at hw1 hw2
      have h6 : |w.1 - y.1| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      rw [show ((0, (w.1 - y.1) • b, b) : Phase d) = (w.1 - y.1) • (0, b, 0) + (0, 0, b) by simp,
        map_add, map_smul, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [(h2 w hw b).1, mul_le_mul h6 (h2 w hw b).2 (abs_nonneg _) zero_le_one]
  -- the derivative along the free flow, from the equation
  have h5 : |fderiv ℝ h y (1, y.2.2, 0)| ≤ d * (|Lam| * (C₂ * N)) := by
    rw [← flowDeriv_eq_fderiv ((hh.contDiffAt hU hyU 1).differentiableAt one_ne_zero),
      sub_eq_zero.1 (hh.eq_zero y hyU)]
    refine (abs_hessianTrace_le _ _).trans ?_
    rw [finrank_euclideanSpace_fin]
    gcongr
    exact hup.trans (le_abs_self _)
  exact (opNorm_le_of_directions (by linarith) (by positivity) (by positivity) h5
    (h2 y hy2)).trans_eq (by ring)

end EllipticRegularity.Kinetic
