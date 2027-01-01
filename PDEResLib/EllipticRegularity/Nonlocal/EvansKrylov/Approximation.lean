import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.ApproximatingProblem
import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.AprioriEstimate

/-!
# Approximation of viscosity solutions of the concave equation

A viscosity solution `u` of the concave nonlocal equation in `B_1` is a uniform limit of regular
solutions of equations with kernels which are regular near the origin. The solutions `v` of the
approximating problems in `B_R`, `R < 1`, have the exterior data `u`, up to a small error. By the a
priori estimate their second differences are bounded inside, uniformly in the truncation; so `v`
solves the original equation up to a small error, away from the boundary. Near the boundary `u` and
`v` are close by their Hölder continuity. The comparison principle gives the convergence, without
any compactness argument.

## Main results

* `exists_abs_integral_truncatedKernel_sub_le`: the error of the truncation.
* `exists_approximation`: the approximating solutions.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), Lemma 2.1.
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), §4.
-/

open MeasureTheory Metric Set Filter Topology
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ lam Lam F A B α R : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {u v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **The error of the truncation is small**, uniformly for functions whose second differences are
bounded by `M min(|y|^γ, 1)` with `γ > σ`. -/
theorem exists_abs_integral_truncatedKernel_sub_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) {γ M e : ℝ} (hγ : σ < γ) (he : 0 < e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : E → ℝ) (v : E → ℝ) (x : E), IsJumpKernel σ lam Lam k → Continuous v →
      (∀ y, |secondDiff v x y| ≤ M * min (‖y‖ ^ γ) (‖y‖ ^ (0 : ℝ))) →
      |(∫ y, secondDiff v x y * k y) -
        ∫ y, secondDiff v x y * truncatedKernel σ lam ε k y| ≤ e := by
  have hi := (integrable_min_rpow_mul_nlKernel (d := d) hd hσ0 hγ).const_mul ((2 - σ) * Lam * M)
  obtain ⟨ε, h1, hε⟩ := (((tendsto_setIntegral_ball_zero hd hi).eventually (ge_mem_nhds he)).and
    self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun k v x hk hv hM ↦ ?_⟩
  have hvi : Integrable fun y ↦ secondDiff v x y * nlKernel d σ y := by
    refine ((integrable_min_rpow_mul_nlKernel hd hσ0 hγ).const_mul M).mono'
      ((aestronglyMeasurable_secondDiff hv.aestronglyMeasurable x).mul
        (measurable_nlKernel σ).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM y) (nlKernel_nonneg σ y)
  rw [← integral_sub (hk.integrable_secondDiff_mul hσ.le hl hv.aestronglyMeasurable hvi)
    ((hk.truncatedKernel hσ.le hlL ε).integrable_secondDiff_mul hσ.le hl hv.aestronglyMeasurable
      hvi), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_ball).2
    hi.integrableOn) (.of_forall fun y ↦ ?_)).trans
      ((integral_indicator measurableSet_ball).le.trans h1)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hy : ‖y‖ < ε
  · rw [indicator_of_mem (mem_ball_zero_iff.2 hy)]
    have h2 : |k y - truncatedKernel σ lam ε k y| ≤ (2 - σ) * Lam * nlKernel d σ y := by
      rw [truncatedKernel, ite_eq_left hy, abs_of_nonneg (sub_nonneg.2 (hk.lower y))]
      have : 0 ≤ (2 - σ) * lam * nlKernel d σ y :=
        mul_nonneg (mul_nonneg (by linarith) hl) (nlKernel_nonneg σ y)
      linarith [hk.upper y]
    calc _ ≤ M * min (‖y‖ ^ γ) (‖y‖ ^ (0 : ℝ)) * ((2 - σ) * Lam * nlKernel d σ y) :=
          mul_le_mul (hM y) h2 (abs_nonneg _) ((abs_nonneg _).trans (hM y))
      _ = _ := by ring
  · rw [indicator_of_notMem (by simpa using hy), truncatedKernel, ite_eq_right hy, sub_self,
      abs_zero, mul_zero]

/-- **Comparison with an approximate solution**: if `v` solves the concave equation up to the error
`e` in `B_ρ`, and `|v − u| ≤ s` outside `B_ρ`, then `|v − u| ≤ s + C e`. -/
theorem exists_abs_sub_le_of_approximate_solution [Nonempty ι] (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : σ < 2) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k f : ι → E → ℝ) (u v : E → ℝ) (A F ρ e s : ℝ), ρ ≤ 1 → 0 ≤ e →
      (∀ i, IsJumpKernel σ lam Lam (k i)) →
      (∀ i, ∀ x ∈ ball (0 : E) ρ, ∀ x' ∈ ball (0 : E) ρ, |f i x - f i x'| ≤ F * ‖x - x'‖) →
      (∀ x ∈ ball (0 : E) ρ, BddBelow (range fun i ↦ f i x)) → Continuous u → Continuous v →
      (∀ x, |v x| ≤ A) → IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) (ball 0 ρ) u →
      (∀ x ∈ ball (0 : E) ρ, Integrable fun y ↦ secondDiff v x y * nlKernel d σ y) →
      (∀ x ∈ ball (0 : E) ρ, ∀ i, -e ≤ (∫ y, secondDiff v x y * k i y) + f i x) →
      (∀ x ∈ ball (0 : E) ρ, ∀ η : ℝ, 0 < η →
        ∃ i, (∫ y, secondDiff v x y * k i y) + f i x ≤ e + η) →
      (∀ x ∉ ball (0 : E) ρ, |v x - u x| ≤ s) → 0 ≤ s → ∀ x, |v x - u x| ≤ s + C * e := by
  obtain ⟨C, hC, hcmp⟩ :=
    exists_le_add_of_isNonlocalUpperSub_of_modulus (d := d) hd hσ0 hσ hl hlL one_pos
  refine ⟨C, hC, fun k f u v A F ρ e s hρ he hk hf hb hu hv hvA hsol hi hlow hup hout hs x ↦ ?_⟩
  have hvw : IntegrableWeighted σ v := integrableWeighted_of_abs_le hσ0 hv.aestronglyMeasurable hvA
  have hI := isNonlocalElliptic_concaveNonlocal hd hσ0 hσ hl.le hlL hk hb
  have hT : HasTranslationModulus σ (concaveNonlocal k f) (ball 0 ρ) fun t ↦ F * t :=
    hasTranslationModulus_concaveNonlocal hf
  have hρ1 : ball (0 : E) ρ ⊆ ball 0 1 := ball_subset_ball hρ
  obtain ⟨u1, u2⟩ := isNonlocalViscSol_iff.1 hsol
  have v1 := isNonlocalUpperSub_concaveNonlocal (g := fun _ ↦ -e) hd hσ0 hσ hl.le hk hvw
    hv.continuousOn hi hlow
  have v2 := isNonlocalLowerSuper_concaveNonlocal (g := fun _ ↦ e) hd hσ0 hσ hl.le hk hb hvw
    hv.continuousOn hi hup
  have hconst := concaveNonlocal_add_const k f
  have c1 := hcmp 0 (ball 0 ρ) _ _ (fun _ ↦ -e) (fun _ ↦ 0) (fun x ↦ v x + -s) u e he isOpen_ball
    hρ1 hI hT continuousOn_const continuousOn_const (fun _ _ ↦ by simp) (v1.add_const hσ0 hconst _)
    u2 ((hv.add continuous_const).upperSemicontinuous.upperSemicontinuousOn _)
    (hu.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun x hx ↦ by linarith [(abs_le.1 (hout x hx)).2]) x
  have c2 := hcmp 0 (ball 0 ρ) _ _ (fun _ ↦ 0) (fun _ ↦ e) (fun x ↦ u x + -s) v e he isOpen_ball
    hρ1 hI hT continuousOn_const continuousOn_const (fun _ _ ↦ by simp) (u1.add_const hσ0 hconst _)
    v2 ((hu.add continuous_const).upperSemicontinuous.upperSemicontinuousOn _)
    (hv.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun x hx ↦ by linarith [(abs_le.1 (hout x hx)).1]) x
  rw [abs_le]
  constructor <;> linarith

/-- **Approximation of viscosity solutions by regular solutions.** Let `u` be a viscosity solution
of `inf_i (∫ δ(u, x, y) k_i(y) dy + f_i(x)) = 0` in `B_1`, bounded and Hölder continuous on `ℝᵈ`.
For `R < 1` there are functions `v`, uniformly close to `u`, with uniform bounds and Hölder
constants, which solve equations of the same class in `B_R` pointwise and have Hölder continuous
increments of the second differences inside `B_R`. -/
theorem exists_approximation [Nonempty ι] (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 → ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A B₀ F R : ℝ), 0 < R → R < 1 → 0 ≤ F → 0 ≤ B₀ →
        (∀ i, IsJumpKernel σ lam Lam (k i)) →
        IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) (ball 0 1) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        (∀ x ∈ ball (0 : E) 1, BddBelow (range fun i ↦ f i x)) →
        (∀ x ∈ ball (0 : E) 1, |⨅ i, f i x| ≤ B₀) →
        ∃ M : ℝ, ∀ τ : ℝ, 0 < τ → ∃ (k' : ι → E → ℝ) (v : E → ℝ),
          (∀ i, IsJumpKernel σ lam Lam (k' i)) ∧ IsPointwiseConcaveSol σ k' f (ball 0 R) v ∧
          (∀ x, |v x| ≤ M) ∧ (∀ x y, |v x - v y| ≤ M * ‖x - y‖ ^ α) ∧
          (∀ R' : ℝ, R' < R → ∃ T : ℝ, ∀ x ∈ ball (0 : E) R', ∀ x' ∈ ball (0 : E) R',
            incrementSize σ v x x' ≤ T * ‖x - x'‖ ^ α) ∧ ∀ x, |v x - u x| ≤ τ := by
  obtain ⟨γ₁, hγ₁, htr⟩ := exists_truncated_solution (ι := ι) (d := d) hd hσ₀ hl hlL
  obtain ⟨γ₂, hγ₂, hap⟩ := exists_evansKrylov_apriori_ball (ι := ι) (d := d) hd hl hlL hσ₀
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun α hα hα1 hαγ hασ₀ σ hσσ₀ hσ k f u A B₀ F R hR hR1 hF hB₀
    hk hsol huA huh hf1 hf2 hb hfB ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hu : Continuous u := continuous_of_abs_sub_le_rpow hα huh
  have hsubR : ball (0 : E) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  obtain ⟨C₁, hC₁, htr⟩ := htr α hα (hαγ.le.trans (min_le_left _ _)) σ hσσ₀ hσ R hR hR1.le
  obtain ⟨Cc, hCc, hcmp⟩ :=
    exists_abs_sub_le_of_approximate_solution (ι := ι) (d := d) hd hσ0 hσ hl hlL
  set M : ℝ := C₁ * (A + B₀ + F)
  have hM : 0 ≤ M := by positivity
  refine ⟨M, fun τ hτ ↦ ?_⟩
  -- the exterior data, and the distance `η` to the boundary
  obtain ⟨g, L, hL, hgA, hgh, hgL, hgu⟩ :=
    exists_lipschitz_approximation hα huA huh (by positivity : 0 < τ / 3)
  obtain ⟨η, hη, hηR, hητ⟩ : ∃ η : ℝ, 0 < η ∧ 4 * η < R ∧ (M + A) * (2 * η) ^ α ≤ τ / 3 := by
    have h1 : Tendsto (fun η : ℝ ↦ (M + A) * (2 * η) ^ α) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun η : ℝ ↦ (M + A) * (2 * η) ^ α :=
        continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ ↦ .inr hα.le)
      simpa [Real.zero_rpow hα.ne'] using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨η, h3, h4, h5⟩ := ((h1.eventually (ge_mem_nhds (by positivity : 0 < τ / 3))).and
      (Ioo_mem_nhdsGT (by positivity : 0 < R / 4))).exists
    exact ⟨η, h4, by linarith, h3⟩
  -- the bound of the second differences and the choice of the truncation
  obtain ⟨C₂, hC₂, hap⟩ := hap α hα hα1 (hαγ.trans_le (min_le_right _ _)) hασ₀ η hη (by linarith)
  obtain ⟨γ, hγ, -, C₃, hC₃, hsd⟩ := exists_abs_secondDiff_le_mul_min (d := d) hσ0 hσ hα hα1
    (by positivity : 0 < η / 2) (by linarith)
  have he : 0 < τ / 3 / Cc := by positivity
  obtain ⟨ε, hε, herr⟩ := exists_abs_integral_truncatedKernel_sub_le (d := d)
    (M := C₃ * (M + C₂ * (M + F))) hd hσ0 hσ hl.le hlL hγ he
  obtain ⟨v, hpt, hvA, hvh, hvg, hinc⟩ := htr k f g A B₀ F L hF hB₀ hL hk
    (fun i x hx x' hx' ↦ hf1 i x (hsubR hx) x' (hsubR hx')) (fun x hx ↦ hb x (hsubR hx))
    (fun x hx ↦ hfB x (hsubR hx)) hgA hgh hgL ε hε
  have hv : Continuous v := continuous_of_abs_sub_le_rpow hα hvh
  have hk' := fun i ↦ (hk i).truncatedKernel hσ.le hlL ε
  refine ⟨_, v, hk', hpt, hvA, hvh, hinc, ?_⟩
  have hball : ∀ a : E, ‖a‖ < R - η → ∀ s ≤ η, ball a s ⊆ ball (0 : E) R := fun a ha s hs z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    linarith [norm_sub_norm_le z a]
  have h3 : ∀ a : E, ‖a‖ < R - η → ∀ h : E,
      |Δ_[h]^[3] v a| ≤ C₂ * (M + F) * ‖h‖ ^ (σ + α) := fun a ha ↦ by
    have hs := hball a ha η le_rfl
    refine (hap σ hσσ₀ hσ _ f v M F a hF hk' ?_ hvA hvh
      (fun i x hx x' hx' ↦ hf1 i x (hsubR (hs hx)) x' (hsubR (hs hx')))
      (fun i x hx y hy hy' ↦ hf2 i x (hsubR (hs hx)) y (hsubR (hs hy)) (hsubR (hs hy'))) ?_).2.2
    · exact ⟨fun x hx ↦ hpt.integrable x (hs hx), fun x hx ↦ hpt.nonneg x (hs hx),
        fun x hx ↦ hpt.exists_le x (hs hx)⟩
    · obtain ⟨T, hT⟩ := hinc (R - η / 4) (by linarith)
      have hs' : ball a (3 / 4 * η) ⊆ ball (0 : E) (R - η / 4) := fun z hz ↦ by
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_ball_zero_iff]
        linarith [norm_sub_norm_le z a]
      exact ⟨T, fun x hx x' hx' ↦ hT x (hs' hx) x' (hs' hx')⟩
  have hsd' : ∀ x ∈ ball (0 : E) (R - 2 * η), ∀ y, |secondDiff v x y| ≤
      C₃ * (M + C₂ * (M + F)) * min (‖y‖ ^ γ) (‖y‖ ^ (0 : ℝ)) := fun x hx ↦ by
    refine hsd v x M (C₂ * (M + F)) hM (by positivity) hvA fun y _ z hz ↦ h3 z ?_ y
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff] at hx
    linarith [norm_sub_norm_le z x]
  -- comparison in the smaller ball
  have hsubρ : ball (0 : E) (R - 2 * η) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hsubρ1 := hsubρ.trans hsubR
  have hfin := hcmp k f u v M F (R - 2 * η) (τ / 3 / Cc) (τ / 3 + τ / 3) (by linarith) he.le hk
    (fun i x hx x' hx' ↦ hf1 i x (hsubρ1 hx) x' (hsubρ1 hx')) (fun x hx ↦ hb x (hsubρ1 hx)) hu hv
    hvA ⟨⟨hsol.1.1, hsol.1.2.1.mono hsubρ1, fun x hx N hN hxN hNΩ ↦
      hsol.1.2.2 x (hsubρ1 hx) N hN hxN (hNΩ.trans hsubρ1)⟩, hsol.2.1, hsol.2.2.1.mono hsubρ1,
      fun x hx N hN hxN hNΩ ↦ hsol.2.2.2 x (hsubρ1 hx) N hN hxN (hNΩ.trans hsubρ1)⟩
    (fun x hx ↦ hpt.integrable x (hsubρ hx)) (fun x hx i ↦ ?_) (fun x hx ζ hζ ↦ ?_) (fun x hx ↦ ?_)
    (by positivity)
  · intro x
    have h4 : Cc * (τ / 3 / Cc) = τ / 3 := mul_div_cancel₀ _ hCc.ne'
    linarith [hfin x]
  · linarith [hpt.nonneg x (hsubρ hx) i, (abs_le.1 (herr (k i) v x (hk i) hv (hsd' x hx))).1]
  · obtain ⟨i, hi⟩ := hpt.exists_le x (hsubρ hx) ζ hζ
    exact ⟨i, by linarith [(abs_le.1 (herr (k i) v x (hk i) hv (hsd' x hx))).2]⟩
  · by_cases hxR : x ∈ ball (0 : E) R
    · rw [mem_ball_zero_iff, not_lt] at hx
      rw [mem_ball_zero_iff] at hxR
      have hx0 : 0 < ‖x‖ := by linarith
      set b : E := (R / ‖x‖) • x
      have hb' : ‖b‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx0.ne']
      have hbR : b ∉ ball (0 : E) R := by simp [hb']
      have hxb : ‖x - b‖ ≤ 2 * η := by
        have h4 : x - b = (1 - R / ‖x‖) • x := by simp only [b]; module
        have h5 : 1 - R / ‖x‖ ≤ 0 := by
          rw [sub_nonpos, one_le_div hx0]
          exact hxR.le
        rw [h4, norm_smul, Real.norm_of_nonpos h5, neg_sub, sub_mul, div_mul_cancel₀ _ hx0.ne']
        linarith
      have h4 : (M + A) * ‖x - b‖ ^ α ≤ (M + A) * (2 * η) ^ α := by gcongr
      have h5 := hvh x b
      have h6 := huh x b
      have h7 := hgu b
      rw [hvg b hbR] at h5
      rw [abs_le] at h5 h6 h7 ⊢
      constructor <;> linarith
    · rw [hvg x hxR]
      linarith [hgu x]

end EllipticRegularity
