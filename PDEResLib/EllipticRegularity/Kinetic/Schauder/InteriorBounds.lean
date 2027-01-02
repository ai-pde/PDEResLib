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

/-- A cylinder around a point of a cylinder with the same radius lies in the cylinder with twice the
radius. -/
theorem cyl_subset_cyl_two_mul {z y : Phase d} {r : ℝ} (hy : y ∈ cyl z r) :
    cyl y r ⊆ cyl z (2 * r) := by
  intro w hw
  rw [mem_cyl] at hy hw ⊢
  obtain ⟨a1, a2, a3, a4⟩ := hy
  obtain ⟨b1, b2, b3, b4⟩ := hw
  have hr : 0 < r := (norm_nonneg _).trans_lt a4
  have h1 : |w.1 - y.1| ≤ r ^ 2 := abs_le.2 ⟨by linarith, by nlinarith⟩
  have h2 : ‖(w.1 - y.1) • (y.2.2 - z.2.2)‖ ≤ r ^ 2 * r := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  refine ⟨by nlinarith, b2.trans a2, ?_, ?_⟩
  · rw [show w.2.1 - z.2.1 - (w.1 - z.1) • z.2.2 = (w.2.1 - y.2.1 - (w.1 - y.1) • y.2.2) +
      (y.2.1 - z.2.1 - (y.1 - z.1) • z.2.2) + (w.1 - y.1) • (y.2.2 - z.2.2) by module]
    refine (norm_add₃_le).trans_lt ?_
    nlinarith [pow_pos hr 3]
  · rw [← sub_add_sub_cancel w.2.2 y.2.2 z.2.2]
    exact (norm_add_le _ _).trans_lt (by linarith)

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
  have hbox : MapsTo ((kinetic d).map y (r / 2)) (unitBox d) (cyl z (2 * r)) := fun q hq ↦ by
    refine cyl_subset_cyl_two_mul hy ?_
    have h3 : (kinetic d).map y (r / 2) '' cyl 0 2 = cyl y r :=
      ((kinetic d).map_cyl y _ 2 (by positivity) two_pos).trans
        (by rw [div_mul_cancel₀ _ two_ne_zero])
    rw [← h3]
    refine mem_image_of_mem _ (mem_cyl.2 ?_)
    obtain ⟨⟨h4, h4'⟩, h5, h6⟩ := hq
    rw [mem_closedBall_zero_iff] at h5 h6
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero]
    exact ⟨by linarith, h4', by linarith, by linarith⟩
  have hy0 : (kinetic d).map y (r / 2) 0 = y := by simp [kinetic]
  have hyU : y ∈ U := hsub ((kinetic d).cyl_mono z (by linarith) hy)
  have h2 := h1 A hlow hup _ _ N (hU.preimage (contDiff_kinetic_map y _).continuous)
    (hh.comp_map y (r / 2)) (fun q hq ↦ hsub (hbox hq)) (fun q hq ↦ hN _ (hbox hq)) e
  have hd : DifferentiableAt ℝ h ((kinetic d).map y (r / 2) 0) := by
    rw [hy0]
    exact (hh.contDiffAt hU hyU 1).differentiableAt one_ne_zero
  have h3 : ∀ q, fderiv ℝ (h ∘ (kinetic d).map y (r / 2)) 0 q = fderiv ℝ h y
      ((r / 2) ^ 2 * q.1, (r / 2) ^ 3 • q.2.1 + ((r / 2) ^ 2 * q.1) • y.2.2, (r / 2) • q.2.2) :=
    fun q ↦ (fderiv_comp_map hd q).trans (by rw [hy0])
  have hN0 : 0 ≤ C * N := mul_nonneg hC.le ((abs_nonneg _).trans
    (hN y ((kinetic d).cyl_mono z (by linarith) hy)))
  have h4 : ((0, 0, (r / 2) • e) : Phase d) = (r / 2) • (0, 0, e) := by simp
  have h5 : ((0, (r / 2) ^ 3 • e, 0) : Phase d) = (r / 2) ^ 3 • (0, e, 0) := by simp
  simp only [h3, mul_zero, smul_zero, zero_smul, add_zero, h4, h5, map_smul, smul_eq_mul, abs_mul,
    abs_of_pos (half_pos hr), abs_of_pos (pow_pos (half_pos hr) 3)] at h2
  have h6 : 8 * C * N / r ^ 3 * ‖e‖ = C * N * ‖e‖ / (r / 2) ^ 3 := by
    field_simp
    ring
  rw [h6, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  refine ⟨le_trans ?_ h2.1, by linarith [h2.2]⟩
  rw [mul_comm]
  gcongr
  exact pow_le_of_le_one (by positivity) (by linarith) three_ne_zero

/-- The norm of a linear form on the phase space from its values in the directions of the free flow,
of the position and of the velocity. -/
private theorem opNorm_le_of_directions {D : Phase d →L[ℝ] ℝ} {v : EuclideanSpace ℝ (Fin d)}
    {K₁ K₂ : ℝ} (hv : ‖v‖ ≤ 1) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (h1 : |D (1, v, 0)| ≤ K₁)
    (h2 : ∀ e, |D (0, 0, e)| ≤ K₂ * ‖e‖ ∧ |D (0, e, 0)| ≤ K₂ * ‖e‖) : ‖D‖ ≤ K₁ + 3 * K₂ := by
  refine D.opNorm_le_bound (by positivity) fun q ↦ ?_
  obtain ⟨hq1, hq2, hq3⟩ := norm_phase_le_iff.1 (le_refl ‖q‖)
  have h6 : q = q.1 • (1, v, 0) - q.1 • (0, v, 0) + (0, q.2.1, 0) + (0, 0, q.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  rw [h6, map_add, map_add, map_sub, map_smul, map_smul, ← h6, Real.norm_eq_abs, smul_eq_mul,
    smul_eq_mul]
  have h7 : |q.1 * D (1, v, 0)| ≤ ‖q‖ * K₁ := by
    rw [abs_mul]
    gcongr
  have h8 : |q.1 * D (0, v, 0)| ≤ ‖q‖ * (K₂ * 1) := by
    rw [abs_mul]
    gcongr
    exact (h2 v).2.trans (by gcongr)
  have h9 := (h2 q.2.1).2.trans (mul_le_mul_of_nonneg_left hq2 hK₂)
  have h10 := (h2 q.2.2).1.trans (mul_le_mul_of_nonneg_left hq3 hK₂)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add h7 h8)) h9)) h10).trans_eq ?_)
  ring

/-- **The interior bound of the differential** on cylinders around the origin. -/
theorem exists_norm_fderiv_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (U : Set (Phase d)) (h : Phase d → ℝ) (N : ℝ), IsOpen U → IsKolmogorov A h U →
      cyl 0 R ⊆ U → (∀ y ∈ cyl 0 R, |h y| ≤ N) → ∀ y ∈ cyl 0 (R / 4),
        ‖fderiv ℝ h y‖ ≤ C * N := by
  obtain ⟨C, hC, h1⟩ := exists_gradient_le_cyl d hlam Lam
  obtain ⟨r, rfl⟩ : ∃ r, R = 4 * r := ⟨R / 4, by ring⟩
  simp only [mul_div_cancel_left₀ r four_ne_zero]
  have hr : 0 < r := by linarith
  set C₁ := C / (2 * r) ^ 3
  set C₂ := C * (2 * C₁) / r ^ 3
  refine ⟨d * (|Lam| * C₂) + 3 * C₁, by positivity,
    fun A hlow hup U h N hU hh hsub hN y hy ↦ ?_⟩
  have hy2 : y ∈ cyl 0 (2 * r) := (kinetic d).cyl_mono _ (by linarith) hy
  have hyU : y ∈ U := hsub ((kinetic d).cyl_mono _ (by linarith) hy)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN y ((kinetic d).cyl_mono _ (by linarith) hy))
  have hr4 : (4 : ℝ) * r = 2 * (2 * r) := by ring
  have h2 : ∀ w ∈ cyl 0 (2 * r), ∀ e, |fderiv ℝ h w (0, 0, e)| ≤ C₁ * N * ‖e‖ ∧
      |fderiv ℝ h w (0, e, 0)| ≤ C₁ * N * ‖e‖ := fun w hw e ↦ by
    have h3 := h1 A hlow hup U h 0 (2 * r) N hU hh (by positivity) (by linarith) (hr4 ▸ hsub)
      (hr4 ▸ hN) w hw e
    rwa [mul_div_right_comm] at h3
  obtain ⟨⟨hy1, hy1'⟩, -, hyv⟩ : (-(r ^ 2) < y.1 ∧ y.1 ≤ 0) ∧ _ ∧ ‖y.2.2‖ < r := by
    have := mem_cyl.1 hy
    simpa [and_assoc] using this
  -- the second differential in the velocity
  have h4 : ‖vFDeriv (vFDeriv h) y‖ ≤ C₂ * N := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun a b ↦ ?_
    have h5 := (h1 A hlow hup U _ 0 r (2 * C₁ * N * ‖b‖) hU (hh.galileanDeriv hU y.1 b) hr
      (by linarith) (((kinetic d).cyl_mono _ (by linarith)).trans hsub) (fun w hw ↦ ?_) y hy a).1
    · rw [fderiv_galileanDeriv (hh.contDiffAt hU hyU 2) _ _ rfl, sub_self, zero_smul,
        ← vFDeriv_vFDeriv_apply (hh.contDiffAt hU hyU 2)] at h5
      refine h5.trans_eq ?_
      simp only [C₂]
      ring
    · have h6 : |w.1 - y.1| ≤ 1 := by
        have := mem_cyl.1 hw
        simp only [Prod.fst_zero] at this
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have h7 : ((0, (w.1 - y.1) • b, b) : Phase d) = (w.1 - y.1) • (0, b, 0) + (0, 0, b) := by
        simp
      rw [h7, map_add, map_smul, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h8 := mul_le_mul h6 (h2 w hw b).2 (abs_nonneg _) zero_le_one
      linarith [(h2 w hw b).1]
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
