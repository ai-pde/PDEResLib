import PDEResLib.EllipticRegularity.Elliptic.Schauder.DivergenceFormRegularity
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.InteriorRegularity
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.SpaceTimeDivergence

/-!
# Higher interior regularity of parabolic equations in divergence form

Weak solutions of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` are as smooth as the coefficients and the data
permit. They have a representative in the parabolic Hölder class of the order `1 + α` if `A` and `F`
are locally Hölder and `b` and `f` are continuous, and this representative is in the class of the
order `k + 2 + α` if `A` and `F` are in the class of the order `k + 1 + α` and `b` and `f` are in
the class of the order `k + α`. The second derivatives in space come from difference quotients,
which solve equations in divergence form with data bounded in `C^α`. The equation then gives the
derivative in time, and the solution is a classical solution of an equation in non-divergence form,
whose theory gives the rest.

## Main results

* `IsWeakNegDiv.parabolicHolderOn_spaceFDeriv`: the second derivatives in space.
* `IsWeakNegDiv.isClassicalSolution_parabolic`: the equation in non-divergence form.
* `IsWeakSolution.exists_parabolicHolderOn_one`: weak solutions are in the class `1 + α`.
* `IsWeakSolution.exists_parabolicHolderOn_add_two`: weak solutions are in the class `k + 2 + α`.
* `IsWeakSolution.exists_contDiffOn_infty`: for smooth coefficients and data, weak solutions are
  smooth in space-time.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapters IV and VI.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-! ### Functions of the order `1 + α` -/

section FirstOrder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {α M : ℝ} {S T : Set (ℝ × E)}

/-- The average along a segment in space-time has the Hölder bound of the function. -/
theorem ParabolicHolderBound.segmentAverage {g : ℝ × E → F} {w : ℝ × E}
    (hg : ParabolicHolderBound α M g S) (hgc : ContinuousOn g S)
    (hT : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, z + t • w ∈ S) :
    ParabolicHolderBound α M (segmentAverage w g) T := by
  have hI : ∀ {t : ℝ}, t ∈ uIoc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  have hint : ∀ z ∈ T, IntervalIntegrable (fun t : ℝ ↦ g (z + t • w)) volume 0 1 := fun z hz ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hgc.comp (by fun_prop) fun t ht ↦ hT z hz t ht
  refine ⟨hg.nonneg, fun z hz ↦ ?_, fun (y : ℝ × E) hy (z : ℝ × E) hz ↦ ?_⟩
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      hg.norm_le _ (hT z hz t (hI ht))).trans_eq ?_
    simp
  · change ‖(∫ t in (0 : ℝ)..1, g (y + t • w)) - ∫ t in (0 : ℝ)..1, g (z + t • w)‖ ≤ _
    rw [← intervalIntegral.integral_sub (hint y hy) (hint z hz)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * parabolicDist y z ^ α)
      fun t ht ↦ ?_).trans_eq ?_
    · have h1 : parabolicDist (y + t • w) (z + t • w) = parabolicDist y z := by
        simp [parabolicDist]
      exact (hg.norm_sub_le _ (hT y hy t (hI ht)) _ (hT z hz t (hI ht))).trans_eq
        (congrArg (fun r ↦ M * r ^ α) h1)
    · rw [sub_zero, abs_one, mul_one]
      rfl

/-- The Lipschitz bound `|v(y) − v(w)| ≤ 2 K ρ(y, w)` for points with the parabolic distance
`ρ(y, w) ≤ 1`, from the expansion `|v(w) − v(y) − Dv(y)(w − y)| ≤ K ρ(y, w)^{1+α}` and the bound
`|Dv(y)| ≤ K`. -/
private theorem norm_sub_le_of_expansion {v : ℝ × E → F} {K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    {y w : ℝ × E} (h1 : ‖spaceFDeriv v y‖ ≤ K)
    (h2 : ‖v w - v y - spaceFDeriv v y (w.2 - y.2)‖ ≤ K * parabolicDist y w ^ (1 + α))
    (hyw : parabolicDist y w ≤ 1) : ‖v y - v w‖ ≤ 2 * K * parabolicDist y w := by
  have h4 := parabolicDist_nonneg y w
  have h5 : parabolicDist y w ^ (1 + α) ≤ parabolicDist y w :=
    Real.rpow_le_self_of_le_one h4 hyw (by linarith)
  have h6 : ‖w.2 - y.2‖ ≤ parabolicDist y w := by
    rw [← dist_eq_norm, dist_comm]
    exact le_max_right _ _
  calc ‖v y - v w‖ = ‖(v w - v y - spaceFDeriv v y (w.2 - y.2)) +
        spaceFDeriv v y (w.2 - y.2)‖ := by rw [sub_add_cancel, norm_sub_rev]
    _ ≤ K * parabolicDist y w + K * parabolicDist y w :=
        (norm_add_le _ _).trans (add_le_add (h2.trans (mul_le_mul_of_nonneg_left h5 hK))
          ((spaceFDeriv v y).le_of_opNorm_le_of_le h1 h6))
    _ = _ := by ring

/-- **The class of the order `1 + α` from first-order expansions.** -/
theorem parabolicHolderOn_one_of_expansion {v : ℝ × E → F} (hS : IsOpen S) (hα : 0 < α)
    (hα1 : α ≤ 1) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 < R) (hR1 : R ≤ 1)
    (hd : ∀ y ∈ S, DifferentiableAt ℝ (fun x ↦ v (y.1, x)) y.2)
    (h1 : ∀ y ∈ S, R * ‖spaceFDeriv v y‖ ≤ D)
    (h2 : ∀ y ∈ S, ∀ w ∈ S,
      R * ‖spaceFDeriv v y - spaceFDeriv v w‖ ≤ D * (parabolicDist y w / R) ^ α)
    (h3 : ∀ y ∈ S, ∀ w ∈ S,
      ‖v w - v y - spaceFDeriv v y (w.2 - y.2)‖ ≤ D * (parabolicDist y w / R) ^ (1 + α)) :
    ParabolicHolderOn α 1 v S ∧
      ParabolicHolderBound α (D * (1 / R) ^ (1 + α) / R) (spaceFDeriv v) S := by
  have hT : 1 ≤ 1 / R := (one_le_div hR).2 hR1
  have hT1 : 1 ≤ (1 / R) ^ (1 + α) := Real.one_le_rpow hT (by positivity)
  have hTα : (1 / R) ^ α ≤ (1 / R) ^ (1 + α) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  set K := D * (1 / R) ^ (1 + α) / R with hK
  have hK0 : 0 ≤ K := by positivity
  have hdist : ∀ (y w : ℝ × E) (β : ℝ), (parabolicDist y w / R) ^ β =
      (1 / R) ^ β * parabolicDist y w ^ β := fun y w β ↦ by
    rw [← Real.mul_rpow (by positivity) (parabolicDist_nonneg y w), one_div, inv_mul_eq_div]
  have hB : ParabolicHolderBound α K (spaceFDeriv v) S := by
    refine ⟨hK0, fun y hy ↦ ?_, fun (y : ℝ × E) hy (w : ℝ × E) hw ↦ ?_⟩
    · rw [hK, le_div_iff₀ hR, mul_comm]
      exact (h1 y hy).trans (le_mul_of_one_le_right hD hT1)
    · change _ ≤ K * parabolicDist y w ^ α
      have h4 := parabolicDist_nonneg y w
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ hR, mul_comm]
      refine (h2 y hy w hw).trans ?_
      rw [hdist, ← mul_assoc]
      gcongr
  have hB3 : ∀ y ∈ S, ∀ w ∈ S, ‖v w - v y - spaceFDeriv v y (w.2 - y.2)‖ ≤
      K * parabolicDist y w ^ (1 + α) := fun y hy w hw ↦ by
    have h4 := parabolicDist_nonneg y w
    refine (h3 y hy w hw).trans ?_
    rw [hdist, ← mul_assoc]
    gcongr
    rw [hK, le_div_iff₀ hR]
    exact mul_le_of_le_one_right (by positivity) hR1
  -- Lipschitz bounds on small balls
  have hL : ∀ y ∈ S, ∀ w ∈ S, parabolicDist y w ≤ 1 → ‖v y - v w‖ ≤ 2 * K * parabolicDist y w :=
    fun y hy w hw ↦ norm_sub_le_of_expansion hα.le hK0 (hB.norm_le y hy) (hB3 y hy w hw)
  refine ⟨⟨locParabolicHolderOn_of_bound fun z hz ↦ ?_, hd, fun a ↦ ?_⟩, hB⟩
  · obtain ⟨r, ⟨hr, -, hrS⟩, hr1⟩ := ((eventually_parabolicBall_subset hS hz).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hclose : ∀ y ∈ parabolicBall z r, ∀ w ∈ parabolicBall z r, parabolicDist y w ≤ 1 :=
      fun y hy w hw ↦ by linarith [parabolicDist_lt_of_mem_parabolicBall hr hy hw, hr1.2]
    refine ⟨_, isOpen_parabolicBall z r, mem_parabolicBall_self z hr, _,
      parabolicHolderBound_of_lipschitz (N := ‖v z‖ + 2 * K) hr hr1.2.le
        (by positivity : 0 ≤ 2 * K) hα1 (fun w hw ↦ ?_)
        fun y hy w hw ↦ hL y (hrS hy) w (hrS hw) (hclose y hy w hw)⟩
    have hzr := mem_parabolicBall_self z hr
    have h4 := hL w (hrS hw) z hz (hclose w hw z hzr)
    have h5 : 2 * K * parabolicDist w z ≤ 2 * K :=
      mul_le_of_le_one_right (by positivity) (hclose w hw z hzr)
    linarith [norm_le_norm_add_norm_sub' (v w) (v z)]
  · exact LocHolderOn.clm_comp (X := ParabolicSpace E) (ContinuousLinearMap.apply ℝ F a)
      (hB.locHolderOn hS)

/-- The slices of a function with a continuous spatial differential are of class `C¹`. -/
theorem contDiffOn_one_slice {u : ℝ × E → F} (hS : IsOpen S)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ (fun x ↦ u (z.1, x)) z.2)
    (hDu : ContinuousOn (spaceFDeriv u) S) (t : ℝ) :
    ContDiffOn ℝ 1 (fun x ↦ u (t, x)) ((fun x ↦ (t, x)) ⁻¹' S) :=
  (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (hS.preimage (by fun_prop))).2
    ⟨fun x hx ↦ (hd (t, x) hx).differentiableWithinAt, by simp, contDiffOn_zero.2
      (hDu.comp (f := fun x ↦ (t, x)) (by fun_prop) fun _ hx ↦ hx)⟩

/-- **Uniform limits of functions with a Hölder bound of the spatial differential.** -/
theorem spaceFDeriv_of_tendstoUniformlyOn [CompleteSpace F] {K R : ℝ} (hα : 0 < α) (hR : 0 < R)
    {z₀ : ℝ × E} {g : ℕ → ℝ × E → F} {g₀ : ℝ × E → F}
    (hd : ∀ n, ∀ z ∈ parabolicBall z₀ R, DifferentiableAt ℝ (fun x ↦ g n (z.1, x)) z.2)
    (hK : ∀ n, ParabolicHolderBound α K (spaceFDeriv (g n)) (parabolicBall z₀ R))
    (hlim : TendstoUniformlyOn g g₀ atTop (parabolicBall z₀ R)) :
    (∀ z ∈ parabolicBall z₀ (R / 2), DifferentiableAt ℝ (fun x ↦ g₀ (z.1, x)) z.2) ∧
      ParabolicHolderBound α K (spaceFDeriv g₀) (parabolicBall z₀ (R / 2)) := by
  have hs := parabolicBall_subset z₀ (half_pos hR).le (half_le_self hR.le)
  have hc : ∀ n, ContinuousOn (spaceFDeriv (g n)) (parabolicBall z₀ R) := fun n ↦
    LocParabolicHolderOn.continuousOn ((hK n).locHolderOn (isOpen_parabolicBall _ _)) hα
  have h1 : ∀ z ∈ parabolicBall z₀ (R / 2), DifferentiableAt ℝ (fun x ↦ g₀ (z.1, x)) z.2 ∧
      Tendsto (fun n ↦ spaceFDeriv (g n) z) atTop (𝓝 (spaceFDeriv g₀ z)) := fun z hz ↦ by
    have hmaps : ∀ x ∈ ball z₀.2 R, (z.1, x) ∈ parabolicBall z₀ R := fun x hx ↦ ⟨(hs hz).1, hx⟩
    obtain ⟨h3, -, h4⟩ := contDiffOn_one_of_tendstoUniformlyOn hα (hK 0).nonneg (half_pos hR)
      (isOpen_ball (x := z₀.2) (ε := R)) (isOpen_ball (x := z₀.2) (ε := R / 2))
      (fun x hx ↦ closedBall_subset_ball' (by linarith [mem_ball.1 hx]))
      (g := fun n x ↦ g n (z.1, x)) (g₀ := fun x ↦ g₀ (z.1, x))
      (fun n ↦ (contDiffOn_one_slice (isOpen_parabolicBall _ _) (hd n)
        (hc n) z.1).mono hmaps)
      (fun n y hy w hw ↦ by
        rw [← dist_eq_norm y w]
        exact ((hK n).slice z.1).norm_sub_le y (hmaps y hy) w (hmaps w hw))
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
        (Metric.tendstoUniformlyOn_iff.1 hlim ε hε).mono fun n hn x hx ↦ hn _ (hmaps x hx))
    exact ⟨(h3.contDiffAt (isOpen_ball.mem_nhds hz.2)).differentiableAt one_ne_zero,
      h4.tendsto_at hz.2⟩
  exact ⟨fun z hz ↦ (h1 z hz).1, HolderBound.of_tendsto (X := ParabolicSpace E)
    (l := atTop) (fun n ↦ (hK n).mono hs le_rfl) fun z hz ↦ (h1 z hz).2⟩

end FirstOrder

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {α : ℝ} {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b F : ℝ × (𝔼 d) → 𝔼 d}
  {f g u : ℝ × (𝔼 d) → ℝ} {k : ℕ}

/-! ### The uniform estimate -/

/-- An exponent of integrability in space-time which is large enough for a given Hölder
exponent. -/
theorem exists_parabolic_exponent (d : ℕ+) (hα : 0 < α) (hα1 : α < 1) :
    ∃ q : ℝ≥0, 2 ≤ q ∧ α ≤ 1 - ((d : ℝ) + 2) / q := by
  obtain ⟨q, hq, h⟩ := exists_exponent_le (d + 2) hα1
  have h1 : (((d + 2 : ℕ+) : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; rfl
  rw [h1] at h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast one_pos.trans hq
  refine ⟨q, ?_, h⟩
  have h2 : ((d : ℝ) + 2) / q < 1 := by linarith
  rw [div_lt_one hq0] at h2
  rw [← NNReal.coe_le_coe, NNReal.coe_ofNat]
  linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℕ))]

/-- The open cylinder with a slightly later top is contained in the ball. -/
theorem timeCylinder_subset_parabolicBall (z : ℝ × 𝔼 d) {R : ℝ} (hR : 0 < R) :
    (timeCylinder (z.1 + (R / 4) ^ 2 - R ^ 2) (z.1 + (R / 4) ^ 2) (openBall z.2 R) :
      Set (ℝ × 𝔼 d)) ⊆ parabolicBall z R :=
  (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl).trans (cylinder_subset_parabolicBall z hR)

/-- **Representatives of the order `1 + α` on balls.** Let `u` solve
`∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` in the backward cylinder `Q_R(z₁)` with the slightly later vertex
`z₁ = (t₀ + R²/16, x₀)`, `R ≤ 1`, where `A` and `F` have `C^α` bounds on the ball `B_R(z₀)`. Then
`u` has a representative of the order `1 + α` on `B_{R/4}(z₀)`, and the `C^α` norm of its
differential is bounded by the averages of `u` and the data. -/
private theorem exists_parabolicHolderOn_one_ball (d : ℕ+) (hα : 0 < α) (hα1 : α < 1) {q : ℝ≥0}
    (hq : 2 ≤ q) (hαq : α ≤ 1 - ((d : ℝ) + 2) / q) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z₀ : ℝ × 𝔼 d) (R : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b F : ℝ × (𝔼 d) → 𝔼 d) (f u : ℝ × (𝔼 d) → ℝ) (Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ)
      (M N B : ℝ), 0 < R → R ≤ 1 →
      IsWeakSolution (z₀.1 + (R / 4) ^ 2 - R ^ 2) (z₀.1 + (R / 4) ^ 2) (openBall z₀.2 R) A b f F u
        Du →
      IsEllipticCoeff (timeCylinder (z₀.1 + (R / 4) ^ 2 - R ^ 2) (z₀.1 + (R / 4) ^ 2)
        (openBall z₀.2 R)) lam Lam B A b →
      ParabolicHolderBound α M A (parabolicBall z₀ R) → M ≤ κ → B ≤ κ →
      MemLp f q (volume.restrict (cylinder (z₀.1 + (R / 4) ^ 2, z₀.2) R)) →
      ParabolicHolderBound α N F (parabolicBall z₀ R) → ∃ v : ℝ × (𝔼 d) → ℝ,
        u =ᵐ[volume.restrict (parabolicBall z₀ (R / 4))] v ∧
        Du =ᵐ[volume.restrict (parabolicBall z₀ (R / 4))] spaceFDeriv v ∧
        ParabolicHolderOn α 1 v (parabolicBall z₀ (R / 4)) ∧
        ParabolicHolderBound α (C * (√(⨍ y in cylinder (z₀.1 + (R / 4) ^ 2, z₀.2) R, u y ^ 2) +
          parabolicHolderDataNorm α N f q (z₀.1 + (R / 4) ^ 2, z₀.2) R) * (1 / R) ^ (1 + α) / R)
          (spaceFDeriv v) (parabolicBall z₀ (R / 4)) := by
  obtain ⟨C, hC, hest⟩ := exists_firstOrder_estimate_of_isWeakSolution d hα hα1 hq hαq hlam Lam κ
  refine ⟨C, hC, fun z₀ R A b F f u Du M N B hR hR1 hu hell hA hM hB hf hF ↦ ?_⟩
  have hcyl := cylinder_subset_parabolicBall z₀ hR
  have hs : parabolicBall z₀ (R / 4) ⊆ cylinder (z₀.1 + (R / 4) ^ 2, z₀.2) (R / 2) :=
    parabolicBall_subset_cylinder z₀ hR
  obtain ⟨v, huv, hDv, h1, h2⟩ := hest (z₀.1 + (R / 4) ^ 2, z₀.2) R A b F f u Du M N B hR hu hell
    (fun y hy w hw ↦ hA.norm_sub_le y (hcyl hy) w (hcyl hw)) hA.nonneg
    ((mul_le_of_le_one_right hA.nonneg (Real.rpow_le_one hR.le hR1 hα.le)).trans hM)
    ((mul_le_of_le_one_right hell.bound_nonneg hR1).trans hB) hf
    (fun y hy w hw ↦ hF.norm_sub_le y (hcyl hy) w (hcyl hw)) hF.nonneg
  exact ⟨v, ae_restrict_of_ae_restrict_of_subset hs huv,
    ae_restrict_of_ae_restrict_of_subset hs hDv,
    parabolicHolderOn_one_of_expansion (isOpen_parabolicBall _ _) hα hα1.le
      (mul_nonneg hC.le (add_nonneg (Real.sqrt_nonneg _)
        (parabolicHolderDataNorm_nonneg hF.nonneg _ _ _ hR.le))) hR hR1
      (fun y hy ↦ (h1 y (hs hy)).1) (fun y hy ↦ (h1 y (hs hy)).2)
      (fun y hy w hw ↦ (h2 y (hs hy) w (hs hw)).1) fun y hy w hw ↦ (h2 y (hs hy) w (hs hw)).2⟩

/-- **The interior estimate in the form used for difference quotients.** With fixed coefficients on
a ball, the `C^α` norm of the spatial differential on a smaller ball is bounded by the sup norm of
the solution and the `C^α` norm of the field `H` on the right side. -/
theorem exists_spaceFDeriv_holderBound {z₀ : ℝ × 𝔼 d} {lam M R : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hR : 0 < R) (hR1 : R ≤ 1)
    (hlow : ∀ z ∈ parabolicBall z₀ R, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ParabolicHolderBound α M A (parabolicBall z₀ R)) :
    ∃ C, 0 ≤ C ∧ ∀ (H : ℝ × (𝔼 d) → 𝔼 d) (w : ℝ × (𝔼 d) → ℝ) (N N' : ℝ),
      IsWeakNegDiv ⟨parabolicBall z₀ R, isOpen_parabolicBall z₀ R⟩ (parabolicFlux A H w) 0 →
      ContinuousOn w (parabolicBall z₀ R) →
      (∀ z ∈ parabolicBall z₀ R, DifferentiableAt ℝ (fun x ↦ w (z.1, x)) z.2) →
      ContinuousOn (spaceFDeriv w) (parabolicBall z₀ R) →
      ParabolicHolderBound α N H (parabolicBall z₀ R) → (∀ z ∈ parabolicBall z₀ R, |w z| ≤ N) →
      (∀ z ∈ parabolicBall z₀ R, ‖spaceFDeriv w z‖ ≤ N') →
      ParabolicHolderBound α (C * N) (spaceFDeriv w) (parabolicBall z₀ (R / 4)) := by
  obtain ⟨q, hq, hαq⟩ := exists_parabolic_exponent d hα hα1
  obtain ⟨C, hC, hest⟩ := exists_parabolicHolderOn_one_ball d hα hα1 hq hαq hlam M M
  refine ⟨C * 2 * (1 / R) ^ (1 + α) / R, by positivity, fun H w N N' h hw hd hDw hH hwN hwN' ↦ ?_⟩
  have hN : 0 ≤ N := hH.nonneg
  have hO := isOpen_parabolicBall z₀ R
  have hAc : ContinuousOn A (parabolicBall z₀ R) :=
    LocParabolicHolderOn.continuousOn (HolderBound.locHolderOn (X := ParabolicSpace _) hA hO) hα
  have hHc : ContinuousOn H (parabolicBall z₀ R) :=
    LocParabolicHolderOn.continuousOn (HolderBound.locHolderOn (X := ParabolicSpace _) hH hO) hα
  set z₁ : ℝ × 𝔼 d := (z₀.1 + (R / 4) ^ 2, z₀.2) with hz₁
  set Q := timeCylinder (z₀.1 + (R / 4) ^ 2 - R ^ 2) (z₀.1 + (R / 4) ^ 2) (openBall z₀.2 R) with hQ
  have hQB : (Q : Set (ℝ × 𝔼 d)) ⊆ parabolicBall z₀ R := timeCylinder_subset_parabolicBall z₀ hR
  have hm := Q.isOpen.measurableSet
  have hsol : IsWeakSolution (z₀.1 + (R / 4) ^ 2 - R ^ 2) (z₀.1 + (R / 4) ^ 2) (openBall z₀.2 R) A
      0 0 H w (spaceFDeriv w) :=
    isWeakSolution_of_isWeakNegDiv (memL2H1_of_bound isBounded_ball (hw.mono hQB)
      (fun z hz ↦ hd z (hQB hz)) (hDw.mono hQB) (fun z hz ↦ hwN z (hQB hz))
      fun z hz ↦ hwN' z (hQB hz)) (hw.mono hQB) (hDw.mono hQB) (hAc.mono hQB) (hHc.mono hQB)
      continuousOn_const (h.mono hQB)
  have hell : IsEllipticCoeff Q lam M 0 A 0 :=
    ⟨hlam, (hAc.mono hQB).aestronglyMeasurable hm,
      (ae_restrict_iff' hm).2 (ae_of_all _ fun z hz ↦ hlow z (hQB hz)),
      (ae_restrict_iff' hm).2 (ae_of_all _ fun z hz ↦ hA.norm_le z (hQB hz)),
      aestronglyMeasurable_zero, ae_of_all _ fun z ↦ by simp, le_rfl⟩
  obtain ⟨v, hwv, -, h3, h4⟩ := hest z₀ R A 0 H 0 w (spaceFDeriv w) M N 0 hR hR1 hsol hell hA le_rfl
    hA.nonneg MemLp.zero hH
  have hdata0 : parabolicHolderDataNorm α N (0 : ℝ × (𝔼 d) → ℝ) q z₁ R ≤ N := by
    simp only [parabolicHolderDataNorm, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero]
    exact mul_le_of_le_one_right hN (Real.rpow_le_one hR.le hR1 (by positivity))
  have h5 : √(⨍ y in cylinder z₁ R, w y ^ 2) ≤ N := sqrt_setAverage_sq_le
    (CylinderGeometry.measure_cyl_ne_top (G := parabolic d) z₁ hR).lt_top hN
    fun z hz ↦ hwN z (cylinder_subset_parabolicBall z₀ hR hz)
  -- the representative is the function itself
  have hO' := isOpen_parabolicBall z₀ (R / 4)
  have heq : EqOn v w (parabolicBall z₀ (R / 4)) := Measure.eqOn_open_of_ae_eq (μ := volume)
    (ae_eq_symm hwv) hO' (h3.locHolder.continuousOn hα)
    (hw.mono (parabolicBall_subset z₀ (by positivity) (by linarith)))
  refine HolderBound.congr (X := ParabolicSpace _) (h4.mono subset_rfl ?_)
    (spaceFDeriv_congr hO' heq).symm
  calc _ ≤ C * (N + N) * (1 / R) ^ (1 + α) / R := by gcongr
    _ = _ := by ring

/-! ### The second derivatives in space -/

/-- The fields on the right side of the equations for the difference quotients are bounded in `C^α`,
uniformly in the steps for which the segments from the points of `T` are in `S`. -/
private theorem exists_holderBound_spaceDiffQuot_field {S T : Set (ℝ × 𝔼 d)} {v : 𝔼 d}
    {N₁ N₂ N₃ N₄ : ℝ} (hdA : ∀ z ∈ S, DifferentiableAt ℝ (fun x ↦ A (z.1, x)) z.2)
    (hdF : ∀ z ∈ S, DifferentiableAt ℝ (fun x ↦ F (z.1, x)) z.2) (hgc : ContinuousOn g S)
    (hA : ParabolicHolderBound α N₁ (spaceFDeriv A) S)
    (hF : ParabolicHolderBound α N₂ (spaceFDeriv F) S)
    (hu : ParabolicHolderBound α N₃ (spaceFDeriv u) S) (hg : ParabolicHolderBound α N₄ g S) :
    ∃ K, ∀ t : ℝ, t ≠ 0 → (∀ z ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, (z.1, z.2 + s • t • v) ∈ S) →
      ParabolicHolderBound α K (fun z ↦ spaceDiffQuot t v F z -
        spaceDiffQuot t v A z (dualVector _ (spaceFDeriv u (z.1, z.2 + t • v))) -
          segmentAverage (t • ((0 : ℝ), v)) g z • v) T := by
  refine ⟨N₂ * ‖v‖ + 2 * (‖ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] 𝔼 d)‖ * (N₁ * ‖v‖) *
    (‖dualVector (𝔼 d)‖ * N₃)) + ‖ContinuousLinearMap.toSpanSingleton ℝ v‖ * N₄,
    fun t ht hseg ↦ ?_⟩
  have h1 : ParabolicHolderBound α N₄ (segmentAverage (t • ((0 : ℝ), v)) g) T :=
    hg.segmentAverage hgc fun z hz s hs ↦ by
      have h2 : z + s • t • ((0 : ℝ), v) = (z.1, z.2 + s • t • v) := by ext <;> simp
      rw [h2]
      exact hseg z hz s hs
  have h2 : ParabolicHolderBound α (‖dualVector (𝔼 d)‖ * N₃)
      (fun z ↦ dualVector (𝔼 d) (spaceFDeriv u z)) S :=
    HolderBound.clm_comp (X := ParabolicSpace _) (dualVector _) hu
  exact HolderBound.sub (X := ParabolicSpace _) (HolderBound.sub (X := ParabolicSpace _)
    (hF.spaceDiffQuot ht hdF hseg)
    (HolderBound.bilin (X := ParabolicSpace _) (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] 𝔼 d))
      (hA.spaceDiffQuot ht hdA hseg)
      (h2.comp_add_space _ fun z hz ↦ by simpa using hseg z hz 1 (by simp))))
    (HolderBound.clm_comp (X := ParabolicSpace _) (ContinuousLinearMap.toSpanSingleton ℝ v) h1)

/-- The directional derivatives in space of a solution of an equation in divergence form are of the
order `1 + α` near every point, if the solution, the coefficients and the field `F` are of the order
`1 + α` and `g` is locally Hölder. -/
theorem _root_.EllipticRegularity.IsWeakNegDiv.exists_spaceFDeriv_apply {U : Opens (ℝ × 𝔼 d)}
    (h : IsWeakNegDiv U (parabolicFlux A F u) g) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hu : ParabolicHolderOn α 1 u U) (hA : ParabolicHolderOn α 1 A U)
    (hF : ParabolicHolderOn α 1 F U) (hg : LocParabolicHolderOn α g U) (v : 𝔼 d) {z₀ : ℝ × 𝔼 d}
    (hz₀ : z₀ ∈ U) :
    ∃ V, IsOpen V ∧ z₀ ∈ V ∧ (∀ z ∈ V, DifferentiableAt ℝ (fun x ↦ spaceFDeriv u (z.1, x) v) z.2) ∧
      LocParabolicHolderOn α (spaceFDeriv fun z ↦ spaceFDeriv u z v) V := by
  have hU := U.isOpen
  obtain ⟨lam, hlam, hlow⟩ := hell z₀ hz₀
  have hu' := (hu.spaceFDeriv hU).locHolder
  have hgc := hg.continuousOn hα
  obtain ⟨R, ⟨hR, hR1, hRU⟩, hlow, ⟨M, hA0⟩, ⟨N₁, hA1⟩, ⟨N₂, hF1⟩, ⟨N₃, hu1⟩, ⟨N₅, hg1⟩⟩ :=
    ((eventually_parabolicBall_subset hU hz₀).and
      ((eventually_lower_bound_parabolicBall hU (hA.1.continuousOn hα) hz₀ hlam hlow).and
      ((hA.1.eventually_bound hα hz₀).and
      (((hA.spaceFDeriv hU).locHolder.eventually_bound hα hz₀).and
      (((hF.spaceFDeriv hU).locHolder.eventually_bound hα hz₀).and
      ((hu'.eventually_bound hα hz₀).and (hg.eventually_bound hα hz₀))))))).exists
  have hTR := parabolicBall_subset z₀ (half_pos hR).le (half_le_self hR.le)
  have hdu : ∀ z ∈ parabolicBall z₀ R, DifferentiableAt ℝ (fun x ↦ u (z.1, x)) z.2 :=
    fun z hz ↦ hu.differentiableAt_space z (hRU hz)
  obtain ⟨a, ha1, ha0, hseg⟩ := exists_space_steps hR z₀ v
  have hend : ∀ n, ∀ z ∈ parabolicBall z₀ (R / 2), (z.1, z.2 + a n • v) ∈ parabolicBall z₀ R :=
    fun n z hz ↦ by simpa using hseg n z hz 1 (by simp)
  -- the uniform estimate
  obtain ⟨K, hH⟩ := exists_holderBound_spaceDiffQuot_field (T := parabolicBall z₀ (R / 2)) (v := v)
    (fun z hz ↦ hA.differentiableAt_space z (hRU hz))
    (fun z hz ↦ hF.differentiableAt_space z (hRU hz)) (hgc.mono hRU) hA1 hF1 hu1 hg1
  obtain ⟨C, hC0, hC⟩ := exists_spaceFDeriv_holderBound hα hα1 (half_pos hlam) (half_pos hR)
    ((half_le_self hR.le).trans hR1) (fun z hz ↦ hlow z (hTR hz)) (hA0.mono hTR le_rfl)
  have hdw : ∀ n, ∀ z ∈ parabolicBall z₀ (R / 2),
      DifferentiableAt ℝ (fun x ↦ spaceDiffQuot (a n) v u (z.1, x)) z.2 := fun n z hz ↦
    differentiableAt_spaceDiffQuot (hdu _ (hend n z hz)) (hdu z (hTR hz))
  have hDw : ∀ n, EqOn (spaceFDeriv (spaceDiffQuot (a n) v u))
      (spaceDiffQuot (a n) v (spaceFDeriv u)) (parabolicBall z₀ (R / 2)) := fun n z hz ↦
    spaceFDeriv_spaceDiffQuot (hdu _ (hend n z hz)) (hdu z (hTR hz))
  have huc := (hu.1.continuousOn hα).mono hRU
  have hu1c := (hu'.continuousOn hα).mono hRU
  have hest : ∀ n, ParabolicHolderBound α (C * max K (N₃ * ‖v‖))
      (spaceFDeriv (spaceDiffQuot (a n) v u)) (parabolicBall z₀ (R / 2 / 4)) := fun n ↦
    hC _ _ _ (|a n|⁻¹ * (N₃ + N₃))
      ((h.mono (T := ⟨parabolicBall z₀ R, isOpen_parabolicBall z₀ R⟩) hRU).spaceDiffQuot_flux
        (T := ⟨parabolicBall z₀ (R / 2), isOpen_parabolicBall z₀ (R / 2)⟩) huc hdu hu1c
        ((hA.1.continuousOn hα).mono hRU) ((hF.1.continuousOn hα).mono hRU) (hgc.mono hRU) (ha1 n)
        (hseg n))
      (continuousOn_spaceDiffQuot huc hTR (hend n)) (hdw n)
      ((continuousOn_spaceDiffQuot hu1c hTR (hend n)).congr (hDw n))
      ((hH (a n) (ha1 n) (hseg n)).mono subset_rfl (le_max_left _ _))
      (fun z hz ↦ ((hu1.spaceDiffQuot (ha1 n) hdu (hseg n)).norm_le z hz).trans
        (le_max_right _ _)) fun z hz ↦ by
        rw [hDw n hz, spaceDiffQuot, diffQuot, norm_smul, norm_inv, Real.norm_eq_abs]
        gcongr
        exact norm_sub_le_of_le (hu1.norm_le _ (hend n z hz)) (hu1.norm_le _ (hTR hz))
  -- the limit
  have hq := parabolicBall_subset z₀ (by positivity) (by linarith : R / 2 / 4 ≤ R / 2)
  obtain ⟨h1, h2⟩ := spaceFDeriv_of_tendstoUniformlyOn hα (by positivity : 0 < R / 2 / 4)
    (fun n z hz ↦ hdw n z (hq hz)) hest
    ((tendstoUniformlyOn_spaceDiffQuot hα hdu hu1 ha1 ha0 hseg).mono hq)
  exact ⟨_, isOpen_parabolicBall z₀ _, mem_parabolicBall_self z₀ (by positivity), h1,
    HolderBound.locHolderOn (X := ParabolicSpace _) h2 (isOpen_parabolicBall _ _)⟩

/-- **The second derivatives in space.** If a solution of `∂ₜu − ∇·(A ∇u − F) = g`, the matrix `A`
and the field `F` are of the order `1 + α`, and `g` is locally Hölder, then the spatial differential
of the solution is of the order `1 + α`. -/
theorem _root_.EllipticRegularity.IsWeakNegDiv.parabolicHolderOn_spaceFDeriv
    {U : Opens (ℝ × 𝔼 d)} (h : IsWeakNegDiv U (parabolicFlux A F u) g) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hu : ParabolicHolderOn α 1 u U) (hA : ParabolicHolderOn α 1 A U)
    (hF : ParabolicHolderOn α 1 F U) (hg : LocParabolicHolderOn α g U) :
    ParabolicHolderOn α 1 (spaceFDeriv u) U := by
  refine ParabolicHolderOn.of_clm_apply U.isOpen fun v ↦ ⟨hu.2.2 v, fun z hz ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨V, -, hzV, h1, -⟩ := h.exists_spaceFDeriv_apply hα hα1 hell hu hA hF hg v hz
    exact h1 z hzV
  · refine LocHolderOn.clm_comp (X := ParabolicSpace _) (ContinuousLinearMap.apply ℝ ℝ a)
      fun z hz ↦ ?_
    obtain ⟨V, -, hzV, -, h2⟩ := h.exists_spaceFDeriv_apply hα hα1 hell hu hA hF hg v hz
    exact h2 z hzV

/-! ### The equation in non-divergence form -/

/-- The **divergence of a matrix in the space variables**. -/
def spaceMatrixDiv (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (z : ℝ × 𝔼 d) : 𝔼 d :=
  matrixDiv (fun x ↦ A (z.1, x)) z.2

/-- The divergence of a matrix lowers the order by one. -/
theorem parabolicHolderOn_spaceMatrixDiv {U : Set (ℝ × 𝔼 d)} (hU : IsOpen U)
    (hA : ParabolicHolderOn α (k + 1) A U) : ParabolicHolderOn α k (spaceMatrixDiv A) U := by
  refine ParabolicHolderOn.clm_comp hU (dualVector _) (ParabolicHolderOn.sum hU _ fun i ↦ ?_)
  exact (hA.spaceFDeriv_apply (stdOrthonormalBasis ℝ (𝔼 d) i)).clm_comp hU
    (ContinuousLinearMap.compL ℝ (𝔼 d) (𝔼 d) ℝ (innerSL ℝ (stdOrthonormalBasis ℝ (𝔼 d) i)))

/-- The divergence in the space variables lowers the order by one. -/
theorem parabolicHolderOn_spaceDiv {U : Set (ℝ × 𝔼 d)} (hU : IsOpen U)
    (hF : ParabolicHolderOn α (k + 1) F U) : ParabolicHolderOn α k (spaceDiv F) U :=
  ParabolicHolderOn.sum hU Finset.univ fun i ↦
    (hF.spaceFDeriv_apply (stdOrthonormalBasis ℝ (𝔼 d) i)).clm_comp hU
      (innerSL ℝ (stdOrthonormalBasis ℝ (𝔼 d) i))

/-- **From divergence form to non-divergence form.** If a solution of
`∂ₜu − ∇·(A ∇u − F) = f − b·∇u`, its spatial differential, `A` and `F` are of the order `1 + α`,
then the solution is of class `C^{2,1}`, and
`∂ₜu = tr(A D²u) + (spaceMatrixDiv A − b)·∇u + f − ∇·F` at every point. -/
theorem _root_.EllipticRegularity.IsWeakNegDiv.isClassicalSolution_parabolic
    {U : Opens (ℝ × 𝔼 d)}
    (h : IsWeakNegDiv U (parabolicFlux A F u) (fun z ↦ f z - spaceFDeriv u z (b z))) (hα : 0 < α)
    (hu : ParabolicHolderOn α 1 u U) (hu1 : ParabolicHolderOn α 1 (spaceFDeriv u) U)
    (hA : ParabolicHolderOn α 1 A U) (hF : ParabolicHolderOn α 1 F U)
    (hb : ContinuousOn b U) (hf : ContinuousOn f U) :
    IsClassicalSolution U A (fun z ↦ spaceMatrixDiv A z - b z) 0 (fun z ↦ f z - spaceDiv F z)
      u := by
  have hU := U.isOpen
  have hP : ParabolicHolderOn α 1 (fun z ↦ A z (dualVector _ (spaceFDeriv u z))) U :=
    ParabolicHolderOn.bilin hU hα (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] 𝔼 d)) hA
      (hu1.clm_comp hU (dualVector _))
  have hG := hP.sub hU hF
  have huc := hu.1.continuousOn hα
  have hu1c := hu1.1.continuousOn hα
  have hgc : ContinuousOn (fun z ↦ f z - spaceFDeriv u z (b z)) U := hf.sub (hu1c.clm_apply hb)
  have ht := fun z hz ↦ hasDerivAt_time_of_isWeakNegDiv h huc (hG.1.continuousOn hα)
    hG.differentiableAt_space ((hG.spaceFDeriv hU).locHolder.continuousOn hα) hgc (z := z) hz
  have htc : ContinuousOn (timeDeriv u) U := by
    refine ContinuousOn.congr ?_ fun z hz ↦ (ht z hz).deriv
    exact ((parabolicHolderOn_spaceDiv (k := 0) hU hG).locHolder.continuousOn hα).add hgc
  have hC : IsC21On u U := ⟨fun z hz ↦ (ht z hz).differentiableAt, hu.differentiableAt_space,
    hu1.differentiableAt_space, huc, htc, hu1c, (hu1.spaceFDeriv hU).locHolder.continuousOn hα⟩
  refine ⟨hC, fun z hz ↦ (ht z hz).deriv.trans ?_⟩
  have h1 : spaceDiv (fun z ↦ A z (dualVector _ (spaceFDeriv u z)) - F z) z =
      spaceDiv (fun z ↦ A z (dualVector _ (spaceFDeriv u z))) z - spaceDiv F z := by
    simp only [spaceDiv, vectorDiv]
    rw [fderiv_fun_sub (hP.differentiableAt_space z hz) (hF.differentiableAt_space z hz),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [inner_sub_right]
  have h2 : spaceDiv (fun z ↦ A z (dualVector _ (spaceFDeriv u z))) z =
      hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z) + spaceFDeriv u z (spaceMatrixDiv A z) :=
    vectorDiv_flux (A := fun x ↦ A (z.1, x)) (u := fun x ↦ u (z.1, x))
      (hA.differentiableAt_space z hz) (hC.contDiffAt_slice hU hz)
  rw [h1, h2]
  simp only [map_sub, Pi.zero_apply, zero_mul, add_zero]
  ring

/-- **Higher regularity in divergence form**, for solutions of the order `1 + α`. -/
theorem _root_.EllipticRegularity.IsWeakNegDiv.parabolicHolderOn_add_two {U : Opens (ℝ × 𝔼 d)}
    (h : IsWeakNegDiv U (parabolicFlux A F u) (fun z ↦ f z - spaceFDeriv u z (b z)))
    (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hu : ParabolicHolderOn α 1 u U) (hA : ParabolicHolderOn α (k + 1) A U)
    (hF : ParabolicHolderOn α (k + 1) F U) (hb : ParabolicHolderOn α k b U)
    (hf : ParabolicHolderOn α k f U) :
    ParabolicHolderOn α (k + 2) u U ∧ IsClassicalSolution U A
      (fun z ↦ spaceMatrixDiv A z - b z) 0 (fun z ↦ f z - spaceDiv F z) u := by
  have hU := U.isOpen
  have hA1 := hA.of_le (by omega : 1 ≤ k + 1)
  have hF1 := hF.of_le (by omega : 1 ≤ k + 1)
  have hg : ParabolicHolderOn α 0 (fun z ↦ f z - spaceFDeriv u z (b z)) U :=
    (hf.of_le k.zero_le).sub hU (ParabolicHolderOn.bilin hU hα
      (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ)) (hu.spaceFDeriv hU) (hb.of_le k.zero_le))
  have hu1 := h.parabolicHolderOn_spaceFDeriv hα hα1 hell hu hA1 hF1 hg.locHolder
  have h1 := h.isClassicalSolution_parabolic hα hu hu1 hA1 hF1 (hb.locHolder.continuousOn hα)
    (hf.locHolder.continuousOn hα)
  exact ⟨h1.parabolicHolderOn_add_two hU hα hα1 hell hA.of_succ
    ((parabolicHolderOn_spaceMatrixDiv hU hA).sub hU hb) (parabolicHolderOn_const 0 k)
    (hf.sub hU (parabolicHolderOn_spaceDiv hU hF)), h1⟩

/-! ### Weak solutions -/

variable {T₀ T₁ : ℝ} {Ω : Opens (𝔼 d)} {Du : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ}

/-- The local form of the regularity of the order `1 + α`. -/
private theorem IsWeakSolution.exists_local (h : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ timeCylinder T₀ T₁ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : LocParabolicHolderOn α A (timeCylinder T₀ T₁ Ω))
    (hF : LocParabolicHolderOn α F (timeCylinder T₀ T₁ Ω))
    (hb : ContinuousOn b (timeCylinder T₀ T₁ Ω)) (hf : ContinuousOn f (timeCylinder T₀ T₁ Ω))
    {z₀ : ℝ × 𝔼 d} (hz₀ : z₀ ∈ timeCylinder T₀ T₁ Ω) :
    ∃ V ⊆ (timeCylinder T₀ T₁ Ω : Set (ℝ × 𝔼 d)), IsOpen V ∧ z₀ ∈ V ∧ ∃ v : ℝ × (𝔼 d) → ℝ,
      ParabolicHolderOn α 1 v V ∧ u =ᵐ[volume.restrict V] v ∧
        Du =ᵐ[volume.restrict V] spaceFDeriv v := by
  have hU := (timeCylinder T₀ T₁ Ω).isOpen
  obtain ⟨lam, hlam, hlow⟩ := hell z₀ hz₀
  obtain ⟨R, ⟨hR, hR1, hRU⟩, hlow, ⟨M, hA0⟩, ⟨N, hF0⟩, hbB, hfB⟩ :=
    ((eventually_parabolicBall_subset hU hz₀).and
      ((eventually_lower_bound_parabolicBall hU (hA.continuousOn hα) hz₀ hlam hlow).and
      ((hA.eventually_bound hα hz₀).and ((hF.eventually_bound hα hz₀).and
      ((eventually_norm_le_parabolicBall hU hb hz₀).and
        (eventually_norm_le_parabolicBall hU hf hz₀)))))).exists
  obtain ⟨q, hq, hαq⟩ := exists_parabolic_exponent d hα hα1
  set B := ‖b z₀‖ + 1
  obtain ⟨C, -, hest⟩ := exists_parabolicHolderOn_one_ball d hα hα1 hq hαq (half_pos hlam) M
    (max M B)
  set z₁ : ℝ × 𝔼 d := (z₀.1 + (R / 4) ^ 2, z₀.2) with hz₁
  have hcyl : cylinder z₁ R ⊆ parabolicBall z₀ R := cylinder_subset_parabolicBall z₀ hR
  set Q := timeCylinder (z₀.1 + (R / 4) ^ 2 - R ^ 2) (z₀.1 + (R / 4) ^ 2) (openBall z₀.2 R) with hQ
  have hQB : (Q : Set (ℝ × 𝔼 d)) ⊆ parabolicBall z₀ R := timeCylinder_subset_parabolicBall z₀ hR
  have hm := Q.isOpen.measurableSet
  have hae : ∀ {p : ℝ × (𝔼 d) → Prop}, (∀ z ∈ parabolicBall z₀ R, p z) →
      ∀ᵐ z ∂volume.restrict (Q : Set (ℝ × 𝔼 d)), p z := fun hp ↦
    (ae_restrict_iff' hm).2 (ae_of_all _ fun z hz ↦ hp z (hQB hz))
  have hz₁Ω : ball z₀.2 R ⊆ Ω := fun x hx ↦
    (hRU (⟨(mem_parabolicBall_self z₀ hR).1, hx⟩ : (z₀.1, x) ∈ parabolicBall z₀ R)).2
  have hmc := measurableSet_cylinder z₁ R
  have hball : parabolicBall z₀ R ⊆ Ioo T₀ T₁ ×ˢ (Ω : Set (𝔼 d)) := hRU
  have hx₀ : z₀.2 ∈ ball z₀.2 R := mem_ball_self hR
  have hIoo : Ioo (z₀.1 - R ^ 2) (z₀.1 + R ^ 2) ⊆ Ioo T₀ T₁ := fun t ht ↦
    (hball (⟨ht, hx₀⟩ : (t, z₀.2) ∈ parabolicBall z₀ R)).1
  have hends := (Ioo_subset_Ioo_iff (by nlinarith : z₀.1 - R ^ 2 < z₀.1 + R ^ 2)).1 hIoo
  obtain ⟨v, huv, hDv, hv, -⟩ := hest z₀ R A b F f u Du M N B hR hR1
    (h.mono (by nlinarith [hends.1]) (by nlinarith [hends.2]) hz₁Ω)
    ⟨half_pos hlam, ((hA.continuousOn hα).mono (hQB.trans hRU)).aestronglyMeasurable hm,
      hae hlow, hae hA0.norm_le, (hb.mono (hQB.trans hRU)).aestronglyMeasurable hm, hae hbB,
      by positivity⟩ hA0 (le_max_left _ _) (le_max_right _ _)
    (MemLp.of_bound ((hf.mono (hcyl.trans hRU)).aestronglyMeasurable hmc) _
      ((ae_restrict_iff' hmc).2 (ae_of_all _ fun z hz ↦ hfB z (hcyl hz)))) hF0
  exact ⟨parabolicBall z₀ (R / 4),
    (parabolicBall_subset z₀ (by positivity) (by linarith)).trans hRU, isOpen_parabolicBall _ _,
    mem_parabolicBall_self z₀ (by positivity), v, hv, huv, hDv⟩

/-- **Weak solutions are of the order `1 + α`.** If `A` and `F` are locally Hölder with the exponent
`α` for the parabolic distance and `b` and `f` are continuous, then every weak solution has a
representative in the class of the order `1 + α`, whose spatial differential is the weak
differential. -/
theorem IsWeakSolution.exists_parabolicHolderOn_one (h : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ timeCylinder T₀ T₁ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : LocParabolicHolderOn α A (timeCylinder T₀ T₁ Ω))
    (hF : LocParabolicHolderOn α F (timeCylinder T₀ T₁ Ω))
    (hb : ContinuousOn b (timeCylinder T₀ T₁ Ω)) (hf : ContinuousOn f (timeCylinder T₀ T₁ Ω)) :
    ∃ v : ℝ × (𝔼 d) → ℝ, u =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × 𝔼 d))] v ∧
      Du =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × 𝔼 d))] spaceFDeriv v ∧
        ParabolicHolderOn α 1 v (timeCylinder T₀ T₁ Ω) := by
  have hU := (timeCylinder T₀ T₁ Ω).isOpen
  have hloc := fun z hz ↦ h.exists_local hα hα1 hell hA hF hb hf (z₀ := z) hz
  obtain ⟨v, huv, hv⟩ := exists_ae_eq_forall_eqOn hU fun z hz ↦ by
    obtain ⟨V, hVU, hV, hzV, g, hg, hug, -⟩ := hloc z hz
    exact ⟨V, hVU, hV, hzV, g, hg.1.continuousOn hα, hug⟩
  have hv1 : ParabolicHolderOn α 1 v (timeCylinder T₀ T₁ Ω) :=
    ParabolicHolderOn.of_locally fun z hz ↦ by
      obtain ⟨V, hVU, hV, hzV, g, hg, hug, -⟩ := hloc z hz
      exact ⟨V, hV, hzV, hg.congr hV (hv V hVU hV g (hg.1.continuousOn hα) hug)⟩
  have hDc := (hv1.spaceFDeriv hU).locHolder.continuousOn hα
  exact ⟨v, huv, h.1.ae_eq_spaceFDeriv huv (fun t ht ↦ (contDiffOn_one_slice hU
    hv1.differentiableAt_space hDc t).mono fun x hx ↦ ⟨ht, hx⟩)
    (hDc.aestronglyMeasurable hU.measurableSet), hv1⟩

/-- **Higher interior regularity of weak solutions.** If `A` and `F` are in the parabolic Hölder
class of the order `k + 1 + α` and `b` and `f` are in the class of the order `k + α`, then every
weak solution of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` has a representative in the class of the order
`k + 2 + α`, which solves the equation in non-divergence form at every point. -/
theorem IsWeakSolution.exists_parabolicHolderOn_add_two (h : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ z ∈ timeCylinder T₀ T₁ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ParabolicHolderOn α (k + 1) A (timeCylinder T₀ T₁ Ω))
    (hF : ParabolicHolderOn α (k + 1) F (timeCylinder T₀ T₁ Ω))
    (hb : ParabolicHolderOn α k b (timeCylinder T₀ T₁ Ω))
    (hf : ParabolicHolderOn α k f (timeCylinder T₀ T₁ Ω)) :
    ∃ v : ℝ × (𝔼 d) → ℝ, u =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × 𝔼 d))] v ∧
      ParabolicHolderOn α (k + 2) v (timeCylinder T₀ T₁ Ω) ∧
        IsClassicalSolution (timeCylinder T₀ T₁ Ω) A (fun z ↦ spaceMatrixDiv A z - b z) 0
          (fun z ↦ f z - spaceDiv F z) v := by
  have hU := (timeCylinder T₀ T₁ Ω).isOpen
  have hbc := hb.locHolder.continuousOn hα
  have hfc := hf.locHolder.continuousOn hα
  obtain ⟨v, huv, hDv, hv⟩ := h.exists_parabolicHolderOn_one hα hα1 hell hA.locHolder hF.locHolder
    hbc hfc
  have h1 := h.isWeakNegDiv huv hDv (hA.locHolder.continuousOn hα) hbc hfc
    (hF.locHolder.continuousOn hα) (hv.1.continuousOn hα)
    ((hv.spaceFDeriv hU).locHolder.continuousOn hα)
  exact ⟨v, huv, h1.parabolicHolderOn_add_two hα hα1 hell hv hA hF hb hf⟩

/-- **Smoothness of weak solutions.** Weak solutions of a parabolic equation in divergence form with
smooth coefficients and smooth data have a representative which is smooth in space-time. -/
theorem IsWeakSolution.exists_contDiffOn_infty (h : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (hell : ∀ z ∈ timeCylinder T₀ T₁ Ω, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ContDiffOn ℝ ∞ A (timeCylinder T₀ T₁ Ω)) (hF : ContDiffOn ℝ ∞ F (timeCylinder T₀ T₁ Ω))
    (hb : ContDiffOn ℝ ∞ b (timeCylinder T₀ T₁ Ω))
    (hf : ContDiffOn ℝ ∞ f (timeCylinder T₀ T₁ Ω)) :
    ∃ v : ℝ × (𝔼 d) → ℝ, u =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × 𝔼 d))] v ∧
      ContDiffOn ℝ ∞ v (timeCylinder T₀ T₁ Ω) := by
  have hU := (timeCylinder T₀ T₁ Ω).isOpen
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℝ × (𝔼 d) → G} (m : ℕ),
      ContDiffOn ℝ ∞ k (timeCylinder T₀ T₁ Ω) →
        ParabolicHolderOn (1 / 2) m k (timeCylinder T₀ T₁ Ω) := fun m hk ↦
    (_root_.contDiffOn_infty.1 hk (m + 1)).parabolicHolderOn hU (by norm_num)
  obtain ⟨v, huv, hDv, hv⟩ := h.exists_parabolicHolderOn_one hα (by norm_num) hell
    (h1 0 hA).locHolder (h1 0 hF).locHolder hb.continuousOn hf.continuousOn
  have h2 := h.isWeakNegDiv huv hDv hA.continuousOn hb.continuousOn hf.continuousOn hF.continuousOn
    (hv.1.continuousOn hα) ((hv.spaceFDeriv hU).locHolder.continuousOn hα)
  refine ⟨v, huv, _root_.contDiffOn_infty.2 fun n ↦ ?_⟩
  exact ((h2.parabolicHolderOn_add_two hα (by norm_num) hell hv (h1 (2 * n + 1) hA)
    (h1 (2 * n + 1) hF) (h1 (2 * n) hb) (h1 (2 * n) hf)).1.of_le
      (by omega : 2 * n ≤ 2 * n + 2)).contDiffOn hU hα

end EllipticRegularity.Parabolic
