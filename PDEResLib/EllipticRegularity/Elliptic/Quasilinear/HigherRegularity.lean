import PDEResLib.EllipticRegularity.Elliptic.Quasilinear.Bootstrap
import PDEResLib.EllipticRegularity.Elliptic.Quasilinear.HolderGradient
import PDEResLib.EllipticRegularity.Elliptic.Schauder.DivergenceFormRegularity

/-!
# Higher regularity for quasilinear equations in divergence form

Weak solutions of `−∇·a(∇u) = f` are as smooth as the flux `a` and the function `f` permit. Once the
gradient is Hölder continuous, the difference quotients of the solution solve linear equations with
coefficients bounded in a Hölder space, so that the linear theory gives `u ∈ C²`. The equation then
holds in the form `tr(Da(∇u) D²u) = −f`, and the coefficients gain regularity with the solution.

## Main results

* `IsQuasilinearSolution.exists_contDiffHolderOn_add_two`: for `a ∈ C^{k+1,α}_loc` and
  `f ∈ C^{k,α}_loc`, weak solutions have a representative in `C^{k+2,α}_loc`, which solves the
  equation at every point.
* `IsQuasilinearSolution.exists_contDiffOn_infty`: for smooth `a` and `f`, weak solutions are
  smooth.

## References

* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {d k : ℕ} {Ω : Opens (𝔼 d)} {α β lam Lam : ℝ} {a : (𝔼 d) → 𝔼 d} {f u : (𝔼 d) → ℝ}

/-- The flux of a `C¹` representative of a weak solution. -/
theorem IsQuasilinearSolution.isWeakNegDiv_of_contDiffOn (h : IsQuasilinearSolution Ω a f u)
    (hu : ContDiffOn ℝ 1 u Ω) : IsWeakNegDiv Ω (fun x ↦ a (dualVector _ (fderiv ℝ u x))) f := by
  refine h.2.congr_ae ?_
  filter_upwards [(hasWeakFDeriv_of_contDiffOn (μ := volume) hu).weakFDeriv_ae_eq] with x hx
  simp only [weakGrad, hx, dualVector_apply]

/-- The linear equation for the difference quotients of a `C¹` solution. -/
private theorem isWeakNegDiv_diffQuot {T : Opens (𝔼 d)}
    (h : IsWeakNegDiv Ω (fun x ↦ a (dualVector _ (fderiv ℝ u x))) f)
    (ha : IsEllipticFlux lam Lam a) (hu : ContDiffOn ℝ 1 u Ω) (hf : ContinuousOn f Ω) {t : ℝ}
    {v : 𝔼 d} (ht : t ≠ 0) (hT : ∀ x ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • v ∈ Ω) :
    IsWeakNegDiv T (fun x ↦ averagedFDeriv a (dualVector _ (fderiv ℝ u x))
      (dualVector _ (fderiv ℝ u (x + t • v))) (dualVector _ (fderiv ℝ (diffQuot t v u) x)) -
        -(segmentAverage (t • v) f x • v)) 0 := by
  have hP : ContinuousOn (fun x ↦ a (dualVector _ (fderiv ℝ u x))) Ω :=
    ha.contDiff.continuous.comp_continuousOn ((dualVector _).continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl))
  refine (h.diffQuot hP hf ht hT).congr_ae ((ae_restrict_iff' T.isOpen.measurableSet).2
    (ae_of_all _ fun x hx ↦ ?_))
  have hd : ∀ y ∈ Ω, DifferentiableAt ℝ u y := fun y hy ↦
    (hu.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
  have h0 : x ∈ Ω := by simpa using hT x hx 0 (by simp)
  have h1 : x + t • v ∈ Ω := by simpa using hT x hx 1 (by simp)
  simp only [fderiv_diffQuot (hd _ h1) (hd _ h0), sub_neg_eq_add]
  simp only [diffQuot, map_smul, map_sub]
  rw [← map_sub, ha.averagedFDeriv_apply_sub]

/-- The directional derivatives of a `C^{1,α}_loc` solution are in `C^{1,αβ}` near every point, if
`Da` and `f` are locally `β`-Hölder. -/
private theorem exists_fderiv_apply_quasilinear
    (h : IsWeakNegDiv Ω (fun x ↦ a (dualVector _ (fderiv ℝ u x))) f)
    (ha : IsEllipticFlux lam Lam a) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hu : ContDiffHolderOn 1 α u Ω) (hDa : LocHolderOn β (fderiv ℝ a) univ)
    (hf : LocHolderOn β f Ω) (v : 𝔼 d) {x₀ : 𝔼 d} (hx₀ : x₀ ∈ Ω) :
    ∃ V, IsOpen V ∧ x₀ ∈ V ∧ ContDiffHolderOn 1 (α * β) (fun x ↦ fderiv ℝ u x v) V := by
  have hU := Ω.isOpen
  have hγ : 0 < α * β := by positivity
  have hγβ : α * β ≤ β := mul_le_of_le_one_left hβ.le hα1.le
  have hu' := (contDiffHolderOn_one_iff hU hα).1 hu
  have hfc : ContinuousOn f Ω := fun x hx ↦ (hf.continuousAt hβ hx).continuousWithinAt
  set p : (𝔼 d) → 𝔼 d := fun x ↦ dualVector _ (fderiv ℝ u x) with hp
  have hpH : LocHolderOn α p Ω := hu'.2.clm_comp (dualVector _)
  obtain ⟨ρ, hρ, M, hM⟩ := hDa.exists_holderBound hβ (mem_univ (p x₀))
  have hpρ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r, p x ∈ ball (p x₀) ρ := by
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1
      ((hpH.continuousAt hα hx₀).eventually_mem (ball_mem_nhds _ hρ))
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs x hx
    exact h1 x (ball_subset_ball hs.2.le hx)
  obtain ⟨R, ⟨hR, hR1, hRU⟩, hpρ, ⟨N, hu1⟩, ⟨N₁, hp1⟩, ⟨N₂, hf1⟩⟩ :=
    ((eventually_ball_subset hU hx₀).and (hpρ.and ((hu'.2.eventually_holderBound hα hx₀).and
      ((hpH.eventually_holderBound hα hx₀).and (hf.eventually_holderBound hβ hx₀))))).exists
  have hTR : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  have hdiff : ∀ x ∈ ball x₀ R, DifferentiableAt ℝ u x := fun x hx ↦
    (hu'.1.contDiffAt (hU.mem_nhds (hRU hx))).differentiableAt one_ne_zero
  have hdist : ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2), dist x y ≤ 1 := fun x hx y hy ↦ by
    linarith [dist_triangle_right x y x₀, mem_ball.1 hx, mem_ball.1 hy]
  -- the uniform estimate
  set M' := max Lam (M * N₁ ^ β)
  set K := ‖ContinuousLinearMap.toSpanSingleton ℝ v‖ * N₂
  obtain ⟨C, -, hC⟩ := exists_fderiv_holderBound d (M := M') hγ
    (hγβ.trans_lt hβ1) ha.lam_pos (half_pos hR) ((half_le_self hR.le).trans hR1)
  refine ⟨ball x₀ (R / 8), isOpen_ball, mem_ball_self (by positivity),
    contDiffHolderOn_fderiv_apply_of_diffQuot (K := C * max K (N * ‖v‖)) hR hα hγ
      (hu'.1.mono hRU) hu1 fun t ht hseg ↦ ?_⟩
  have hend : ∀ x ∈ ball x₀ (R / 2), x + t • v ∈ ball x₀ R := fun x hx ↦ by
    simpa only [one_smul] using hseg x hx 1 (by simp)
  have hA : HolderBound (α * β) M' (fun x ↦ averagedFDeriv a (p x) (p (x + t • v)))
      (ball x₀ (R / 2)) := by
    refine ⟨ha.Lam_nonneg.trans (le_max_left _ _), fun x _ ↦
      (ha.norm_averagedFDeriv_le _ _).trans (le_max_left _ _), fun x hx y hy ↦ ?_⟩
    refine (ha.norm_averagedFDeriv_sub_le (convex_ball (p x₀) ρ) hβ.le hM.nonneg hM.norm_sub_le
      (hpρ _ (hTR hx)) (hpρ _ (hend x hx)) (hpρ _ (hTR hy)) (hpρ _ (hend y hy))
      (hp1.norm_sub_le _ (hTR hx) _ (hTR hy))
      (by simpa using hp1.norm_sub_le _ (hend x hx) _ (hend y hy))).trans ?_
    rw [Real.mul_rpow hp1.nonneg (by positivity), ← Real.rpow_mul dist_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hH : HolderBound (α * β) K (fun x ↦ -(segmentAverage (t • v) f x • v)) (ball x₀ (R / 2)) :=
    (((hf1.segmentAverage (hfc.mono hRU) hseg).of_exponent_le hγ.le hγβ hdist).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ v)).neg
  rw [show R / 4 = R / 2 / 2 by ring]
  exact hC x₀ _ _ _ _ (|t|⁻¹ * (N + N)) (fun x _ ξ ↦ ha.lower_averagedFDeriv _ _ ξ) hA
    (isWeakNegDiv_diffQuot (T := ⟨ball x₀ (R / 2), isOpen_ball⟩) h ha hu'.1 hfc ht
      fun x hx s hs ↦ hRU (hseg x hx s hs))
    (contDiffOn_diffQuot (hu'.1.mono hRU) hTR hend) (hH.mono subset_rfl (le_max_left _ _))
    (fun x hx ↦ ((hu1.diffQuot ht hdiff hseg).norm_le x hx).trans (le_max_right _ _))
    fun x hx ↦ by
      rw [fderiv_diffQuot (hdiff _ (hend x hx)) (hdiff _ (hTR hx)), diffQuot, norm_smul, norm_inv,
        Real.norm_eq_abs]
      gcongr
      exact (norm_sub_le _ _).trans
        (add_le_add (hu1.norm_le _ (hend x hx)) (hu1.norm_le _ (hTR hx)))

/-- **`C²` regularity.** A `C^{1,α}_loc` solution of `−∇·a(∇u) = f` is in `C^{2,αβ}_loc` if `Da` and
`f` are locally `β`-Hölder. -/
theorem contDiffHolderOn_two_of_isWeakNegDiv_flux
    (h : IsWeakNegDiv Ω (fun x ↦ a (dualVector _ (fderiv ℝ u x))) f)
    (ha : IsEllipticFlux lam Lam a) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hu : ContDiffHolderOn 1 α u Ω) (hDa : LocHolderOn β (fderiv ℝ a) univ)
    (hf : LocHolderOn β f Ω) : ContDiffHolderOn 2 (α * β) u Ω :=
  (contDiffHolderOn_succ_iff Ω.isOpen).2 ⟨hu.1.differentiableOn (by simp),
    ContDiffHolderOn.of_clm_apply Ω.isOpen fun v ↦ ContDiffHolderOn.of_locally fun _ hx ↦
      exists_fderiv_apply_quasilinear h ha hα hα1 hβ hβ1 hu hDa hf v hx⟩

/-- **From divergence form to non-divergence form.** A `C²` solution of `−∇·a(∇u) = f` solves
`tr(Da(∇u) D²u) = −f` at every point. -/
theorem hessianTrace_eq_of_isWeakNegDiv_flux
    (h : IsWeakNegDiv Ω (fun x ↦ a (dualVector _ (fderiv ℝ u x))) f) (ha : ContDiff ℝ 1 a)
    (hu : ContDiffOn ℝ 2 u Ω) (hf : ContinuousOn f Ω) : ∀ x ∈ Ω,
      hessianTrace (fderiv ℝ a (dualVector _ (fderiv ℝ u x))) (fderiv ℝ (fderiv ℝ u) x) = -f x := by
  intro x hx
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen Ω.isOpen (by norm_num)
  have h1 := h.neg_vectorDiv_eq (ha.comp_contDiffOn ((dualVector _).contDiff.comp_contDiffOn hDu))
    hf x hx
  have hu2 := hu.contDiffAt (Ω.isOpen.mem_nhds hx)
  have h2 : HasFDerivAt (fun x ↦ a (dualVector _ (fderiv ℝ u x)))
      ((fderiv ℝ a (dualVector _ (fderiv ℝ u x))).comp
        ((dualVector (𝔼 d)).comp (fderiv ℝ (fderiv ℝ u) x))) x :=
    (ha.differentiable one_ne_zero _).hasFDerivAt.comp x ((dualVector _).hasFDerivAt.comp x
      ((hDu.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt)
  rw [vectorDiv, h2.fderiv] at h1
  rw [← h1, neg_neg, ← sum_inner_dualVector_eq_hessianTrace _ fun v w ↦
    (hu2.isSymmSndFDerivAt (by simp)) v w]
  rfl

/-- **Higher regularity for solutions in `C^{1,α}_loc`.** If `a` is in `C^{k+1,β}_loc` and `f` is in
`C^{k,β}_loc`, then the solution is in `C^{k+2,β}_loc`. -/
theorem contDiffHolderOn_add_two_of_isWeakNegDiv_flux
    (h : IsWeakNegDiv Ω (fun x ↦ a (dualVector _ (fderiv ℝ u x))) f)
    (ha : IsEllipticFlux lam Lam a) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hu : ContDiffHolderOn 1 α u Ω) (haβ : ContDiffHolderOn (k + 1) β a univ)
    (hf : ContDiffHolderOn k β f Ω) : ContDiffHolderOn (k + 2) β u Ω := by
  have hDa := ((contDiffHolderOn_succ_iff isOpen_univ).1 haβ).2
  have hu2 := (contDiffHolderOn_two_of_isWeakNegDiv_flux h ha hα hα1 hβ hβ1 hu
    ((contDiffHolderOn_zero_iff hβ).1 (hDa.of_le isOpen_univ hβ1.le k.zero_le))
    ((contDiffHolderOn_zero_iff hβ).1 (hf.of_le Ω.isOpen hβ1.le k.zero_le))).1
  have hV : IsOpen ((Ω : Set (𝔼 d)) ×ˢ (univ : Set (ℝ × 𝔼 d))) := Ω.isOpen.prod isOpen_univ
  have hsnd : ContDiffOn ℝ (k + 1 : ℕ) (fun z : (𝔼 d) × ℝ × 𝔼 d ↦ z.2.2) (↑Ω ×ˢ univ) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hfst : ContDiffOn ℝ (k + 1 : ℕ) (fun z : (𝔼 d) × ℝ × 𝔼 d ↦ z.1) (↑Ω ×ˢ univ) :=
    contDiff_fst.contDiffOn
  refine contDiffHolderOn_add_two_of_quasilinear Ω.isOpen hV hβ hβ1 hu2
    (A := fun z ↦ fderiv ℝ a z.2.2) (B := fun z ↦ -f z.1)
    (hessianTrace_eq_of_isWeakNegDiv_flux h ha.contDiff hu2 hf.1.continuousOn)
    (fun x hx ↦ ⟨hx, mem_univ _⟩) (fun z _ ↦ ⟨lam, ha.lam_pos, ha.lower _⟩) ?_ ?_
  · exact ContDiffHolderOn.comp hV isOpen_univ hβ hβ1.le
      (hsnd.of_le (by exact_mod_cast Nat.le_add_left 1 k)) (mapsTo_univ _ _) k hDa
      (hsnd.contDiffHolderOn hV hβ1.le)
  · exact (ContDiffHolderOn.comp hV Ω.isOpen hβ hβ1.le
      (hfst.of_le (by exact_mod_cast Nat.le_add_left 1 k)) (fun z hz ↦ hz.1) k hf
      (hfst.contDiffHolderOn hV hβ1.le)).clm_comp (-ContinuousLinearMap.id ℝ ℝ) hV

/-! ### Weak solutions -/

/-- For continuous `f`, weak solutions have a representative in `C^{1,α}_loc` for some `α`. -/
theorem IsQuasilinearSolution.exists_contDiffHolderOn_one (h : IsQuasilinearSolution Ω a f u)
    (ha : IsEllipticFlux lam Lam a) (hf : ContinuousOn f Ω) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ w : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (Ω : Set (𝔼 d))] w ∧
      ContDiffHolderOn 1 α w Ω := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : ContDiffOn ℝ (1 + 1 : ℕ) u Ω :=
      (contDiff_const (c := u 0)).contDiffOn.congr fun x _ ↦ congrArg u (Subsingleton.elim x 0)
    exact ⟨1 / 2, by norm_num, by norm_num, u, ae_eq_refl u,
      h1.contDiffHolderOn Ω.isOpen (by norm_num)⟩
  obtain ⟨d, rfl⟩ : ∃ d' : ℕ+, (d' : ℕ) = d := ⟨⟨d, hd⟩, rfl⟩
  obtain ⟨α, hα, hα1, hreg⟩ := exists_locally_contDiffHolderOn_one_of_isQuasilinearSolution d
    (s := (d : ℝ≥0) + 2) (le_add_of_nonneg_left (by positivity)) (by push_cast; linarith)
    ha.lam_pos Lam
  refine ⟨α, hα, hα1, hreg Ω a f u h ha fun x hx ↦ ?_⟩
  obtain ⟨r, ⟨hr, -, hrΩ⟩, hb⟩ := ((eventually_ball_subset Ω.isOpen hx).and
    (eventually_norm_le (hf.continuousAt (Ω.isOpen.mem_nhds hx)))).exists
  have : IsFiniteMeasure (volume.restrict (ball x r)) := ⟨by simp [measure_ball_lt_top]⟩
  exact ⟨r, hr, MemLp.of_bound ((hf.mono hrΩ).aestronglyMeasurable measurableSet_ball) _
    ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hb))⟩

/-- **Higher regularity of weak solutions of quasilinear equations.** If the flux `a` is in
`C^{k+1,α}_loc` and `f` is in `C^{k,α}_loc(Ω)`, then every weak solution of `−∇·a(∇u) = f` in `Ω`
has a representative in `C^{k+2,α}_loc(Ω)`, which solves `tr(Da(∇w) D²w) = −f` at every point. -/
theorem IsQuasilinearSolution.exists_contDiffHolderOn_add_two (h : IsQuasilinearSolution Ω a f u)
    (ha : IsEllipticFlux lam Lam a) (hα : 0 < α) (hα1 : α < 1)
    (haα : ContDiffHolderOn (k + 1) α a univ) (hf : ContDiffHolderOn k α f Ω) :
    ∃ w : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (Ω : Set (𝔼 d))] w ∧ ContDiffHolderOn (k + 2) α w Ω ∧
      ∀ x ∈ Ω, hessianTrace (fderiv ℝ a (dualVector _ (fderiv ℝ w x)))
        (fderiv ℝ (fderiv ℝ w) x) = -f x := by
  obtain ⟨γ, hγ, hγ1, w, huw, hw⟩ := h.exists_contDiffHolderOn_one ha hf.1.continuousOn
  have h1 := (h.congr_ae huw).isWeakNegDiv_of_contDiffOn hw.1
  have h2 := contDiffHolderOn_add_two_of_isWeakNegDiv_flux h1 ha hγ hγ1 hα hα1 hw haα hf
  exact ⟨w, huw, h2, hessianTrace_eq_of_isWeakNegDiv_flux h1 ha.contDiff
    (h2.of_le Ω.isOpen hα1.le (by omega : 2 ≤ k + 2)).1 hf.1.continuousOn⟩

/-- **Smoothness of weak solutions of quasilinear equations.** If the flux `a` and the function `f`
are smooth, then every weak solution of `−∇·a(∇u) = f` has a smooth representative. -/
theorem IsQuasilinearSolution.exists_contDiffOn_infty (h : IsQuasilinearSolution Ω a f u)
    (ha : IsEllipticFlux lam Lam a) (haS : ContDiff ℝ ∞ a) (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ w : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (Ω : Set (𝔼 d))] w ∧ ContDiffOn ℝ ∞ w Ω := by
  obtain ⟨γ, hγ, hγ1, w, huw, hw⟩ := h.exists_contDiffHolderOn_one ha hf.continuousOn
  have h1 := (h.congr_ae huw).isWeakNegDiv_of_contDiffOn hw.1
  refine ⟨w, huw, _root_.contDiffOn_infty.2 fun k ↦ ?_⟩
  exact ((contDiffHolderOn_add_two_of_isWeakNegDiv_flux (k := k) h1 ha hγ hγ1 one_half_pos
    one_half_lt_one hw
    ((_root_.contDiffOn_infty.1 haS.contDiffOn (k + 1 + 1)).contDiffHolderOn isOpen_univ
      one_half_lt_one.le)
    ((_root_.contDiffOn_infty.1 hf (k + 1)).contDiffHolderOn Ω.isOpen one_half_lt_one.le)).of_le
      Ω.isOpen one_half_lt_one.le (by omega : k ≤ k + 2)).1

end EllipticRegularity
