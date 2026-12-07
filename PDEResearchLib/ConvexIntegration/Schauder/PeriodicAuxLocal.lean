import PDEResearchLib.ConvexIntegration.Schauder.PeriodicAux

/-!
# Auxiliary lemmas for the periodic Schauder estimate, II: localization

Transfer between `Fin d → ℝ` (sup norm) and `EuclideanSpace ℝ (Fin d)`, a fixed smooth cutoff
`χ = 1` near `[-1, 2]^d`, the Laplacian of `χ u`, and the local estimate
`[∂ᵢ∂ⱼ u]_α ≤ C₀ ([Δu]_α + ‖Δu‖₀ + Σₖ([∂ₖu]_α + ‖∂ₖu‖₀) + [u]_α + ‖u‖₀)`
deduced from the whole-space estimate.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal NNReal ContDiff

namespace Schauder

namespace PeriodicAux

section transfer

variable {d : ℕ}

/-- The coordinate identification of `ℝ^d` (Euclidean) with `Fin d → ℝ` (sup norm). -/
noncomputable abbrev T (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  EuclideanSpace.equiv (Fin d) ℝ

/-- The underlying function of `T d` equals `WithLp.ofLp`. -/
theorem coe_T : ⇑(T d) = WithLp.ofLp := rfl

/-- `fderiv ℝ (W ∘ T d) y (EuclideanSpace.single j 1)` equals `pd j W (T d y)`. -/
theorem fderiv_comp_T_single (W : (Fin d → ℝ) → ℝ) (j : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (W ∘ T d) y (EuclideanSpace.single j 1) = pd j W (T d y) := by
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply, pd]
  rw [coe_T, PiLp.ofLp_single]

/-- `CZLaplacian.coordHessian (W ∘ T d) i j` equals `pd i (pd j W) ∘ T d`. -/
theorem coordHessian_comp_T (W : (Fin d → ℝ) → ℝ) (i j : Fin d) :
    CZLaplacian.coordHessian (W ∘ T d) i j = pd i (pd j W) ∘ T d := by
  funext x
  unfold CZLaplacian.coordHessian
  have : (fun y => fderiv ℝ (W ∘ T d) y (EuclideanSpace.single j 1)) = pd j W ∘ T d := by
    funext y; exact fderiv_comp_T_single W j y
  rw [this, fderiv_comp_T_single]
  rfl

/-- `CZLaplacian.laplacianCoord (W ∘ T d)` equals `lap W ∘ T d`. -/
theorem laplacianCoord_comp_T (W : (Fin d → ℝ) → ℝ) :
    CZLaplacian.laplacianCoord (W ∘ T d) = lap W ∘ T d := by
  funext x
  simp [CZLaplacian.laplacianCoord, coordHessian_comp_T, lap]

/-- `dist (T d x) (T d y)` is bounded above by `dist x y`. -/
theorem dist_T_le (x y : EuclideanSpace ℝ (Fin d)) : dist (T d x) (T d y) ≤ dist x y := by
  have := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).dist_le_mul x y
  rw [coe_T]; simpa using this

/-- There exists `K : ℝ` such that `K` is nonnegative and for every `x y : EuclideanSpace ℝ (Fin
d)`, `dist x y` is bounded above by `K * dist (T d x) (T d y)`. -/
theorem exists_dist_le_T : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    dist x y ≤ K * dist (T d x) (T d y) := by
  exact ⟨_, NNReal.coe_nonneg _, fun x y =>
    (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).le_mul_dist x y⟩

end transfer

section cutoff

variable {d : ℕ}

/-- Smooth compactly supported functions. -/
def IsNice (φ : (Fin d → ℝ) → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- Coordinate derivatives of a smooth compactly supported function are smooth and compactly
supported. -/
theorem IsNice.pd {φ : (Fin d → ℝ) → ℝ} (h : IsNice φ) (i : Fin d) : IsNice (pd i φ) :=
  ⟨contDiff_pd_smooth h.1 i, (h.2.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) (by simp)⟩

/-- If `IsNice φ`, then `range fun x => ‖φ x‖` is bounded above. -/
theorem IsNice.bddAbove {φ : (Fin d → ℝ) → ℝ} (h : IsNice φ) :
    BddAbove (range fun x => ‖φ x‖) := by
  obtain ⟨C, hC⟩ := h.1.continuous.bounded_above_of_compact_support h.2
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

/-- If `IsNice φ`, then the absolute value of `φ x` is bounded above by the supremum norm of `φ`.
-/
theorem IsNice.abs_le {φ : (Fin d → ℝ) → ℝ} (h : IsNice φ) (x : Fin d → ℝ) :
    |φ x| ≤ supNorm φ := by
  rw [← Real.norm_eq_abs]; exact norm_le_supNorm h.bddAbove x

/-- A smooth compactly supported function belongs to the indicated Hölder class. -/
theorem IsNice.memHolder {φ : (Fin d → ℝ) → ℝ} (h : IsNice φ) {r : ℝ≥0} (hr : r ≤ 1) :
    MemHolder r φ := by
  obtain ⟨L, hL⟩ := h.1.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) h.2 (by simp) |>.imp
    fun _ h => h
  exact memHolder_of_bdd_lip h.abs_le L.coe_nonneg (fun x y => hL.dist_le_mul x y) hr

/-- The centre `(1/2, …, 1/2)` of the cube. -/
noncomputable def ctr (d : ℕ) : Fin d → ℝ := fun _ => 1 / 2

/-- A fixed cutoff, equal to `1` on the sup-ball of radius `2` around `ctr d`. -/
noncomputable def cutoff (d : ℕ) : ContDiffBump (ctr d) := ⟨2, 3, two_pos, by norm_num⟩

/-- The chosen cutoff is smooth and compactly supported. -/
theorem isNice_cutoff : IsNice (cutoff d : (Fin d → ℝ) → ℝ) :=
  ⟨(cutoff d).contDiff, (cutoff d).hasCompactSupport⟩

/-- `χ u = u` near the ball of radius `2`, hence the derivatives agree there. -/
theorem pd_pd_cutoff_mul {u : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hx : x ∈ Metric.ball (ctr d) 2)
    (i j : Fin d) : pd i (pd j ((cutoff d : (Fin d → ℝ) → ℝ) * u)) x = pd i (pd j u) x := by
  have hW : ∀ z ∈ Metric.ball (ctr d) 2, ((cutoff d : (Fin d → ℝ) → ℝ) * u) =ᶠ[𝓝 z] u :=
    fun z hz => by
      filter_upwards [(cutoff d).eventuallyEq_one_of_mem_ball (x := z) hz] with w hw
      simp [hw]
  have hpd : pd j ((cutoff d : (Fin d → ℝ) → ℝ) * u) =ᶠ[𝓝 x] pd j u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    simp only [Torus.pd]; rw [(hW z hz).fderiv_eq]
  simp only [Torus.pd] at hpd ⊢
  rw [hpd.fderiv_eq]

/-- Points at sup-distance `≤ 1` can be translated by a lattice vector into the ball of
radius `2` around the centre of the cube. -/
theorem exists_translate_mem_ball (x y : Fin d → ℝ) (hxy : dist x y ≤ 1) :
    x - latticePt (floor x) ∈ Metric.ball (ctr d) 2 ∧
      y - latticePt (floor x) ∈ Metric.ball (ctr d) 2 := by
  have hx : x - latticePt (floor x) = fract x := by rw [← sub_fract x]; abel
  have hfr : ∀ i, 0 ≤ fract x i ∧ fract x i < 1 := mem_cube_iff.1 (fract_mem_cube x)
  have hd : dist (x - latticePt (floor x)) (y - latticePt (floor x)) ≤ 1 := by
    rwa [dist_sub_right]
  rw [hx] at hd ⊢
  constructor
  · rw [Metric.mem_ball, dist_pi_lt_iff two_pos]
    intro i
    rw [Real.dist_eq, abs_lt]
    have := hfr i; simp only [ctr]; constructor <;> linarith
  · rw [Metric.mem_ball, dist_pi_lt_iff two_pos]
    intro i
    have hi := (dist_le_pi_dist _ _ i).trans hd
    rw [Real.dist_eq, abs_le] at hi
    rw [Real.dist_eq, abs_lt]
    have := hfr i; simp only [ctr]; constructor <;> linarith

/-- The Laplacian of a product with a smooth function. -/
theorem lap_mul_apply {φ u : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u)
    (x : Fin d → ℝ) :
    lap (φ * u) x = φ x * lap u x
      + ∑ i, (2 * (pd i φ x * pd i u x) + pd i (pd i φ) x * u x) := by
  have hd : ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ f :=
    fun hf => hf.differentiable (by simp)
  have key : ∀ i, pd i (pd i (φ * u)) x
      = φ x * pd i (pd i u) x + (2 * (pd i φ x * pd i u x) + pd i (pd i φ) x * u x) := by
    intro i
    have hφi := contDiff_pd_smooth hφ i
    have hui := contDiff_pd_smooth hu i
    rw [pd_mul (hd hφ) (hd hu), pd_add ((hd hφi).mul (hd hu)) ((hd hφ).mul (hd hui)),
      pd_mul (hd hφi) (hd hu), pd_mul (hd hφ) (hd hui)]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  simp only [lap, key, Finset.sum_add_distrib, Finset.mul_sum]

end cutoff

section localEstimate

variable {n : ℕ} {α : ℝ≥0}

/-- The lower-order quantity `[Δu]_α + ‖Δu‖₀ + Σₖ([∂ₖu]_α + ‖∂ₖu‖₀) + [u]_α + ‖u‖₀`. -/
noncomputable def lowQ (α : ℝ≥0) (u : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  (eHolderNorm α (lap u)).toReal + supNorm (lap u)
    + ∑ k, ((eHolderNorm α (pd k u)).toReal + supNorm (pd k u))
    + (eHolderNorm α u).toReal + supNorm u

/-- `lowQ α u` is nonnegative. -/
theorem lowQ_nonneg (u : (Fin (n + 1) → ℝ) → ℝ) : 0 ≤ lowQ α u := by
  unfold lowQ
  have : 0 ≤ ∑ k, ((eHolderNorm α (pd k u)).toReal + supNorm (pd k u)) :=
    Finset.sum_nonneg fun k _ => add_nonneg ENNReal.toReal_nonneg (supNorm_nonneg _)
  have := supNorm_nonneg (lap u)
  have := supNorm_nonneg u
  have : 0 ≤ (eHolderNorm α (lap u)).toReal := ENNReal.toReal_nonneg
  have : 0 ≤ (eHolderNorm α u).toReal := ENNReal.toReal_nonneg
  linarith

/-- Product bound with a factor controlled by `A`. -/
theorem dist_mul_le_of_le {X : Type*} [MetricSpace X] {φ g : X → ℝ} (hφ : MemHolder α φ)
    (hg : MemHolder α g) {A G : ℝ} (hφA : ∀ x, |φ x| ≤ A) (hφh : (eHolderNorm α φ).toReal ≤ A)
    (hgG : ∀ x, |g x| ≤ G) (x y : X) :
    dist (φ x * g x) (φ y * g y) ≤ A * ((eHolderNorm α g).toReal + G) * dist x y ^ (α : ℝ) := by
  have h := dist_mul_le hφ hg hφA hgG x y
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hgG x)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have : (eHolderNorm α φ).toReal * G ≤ A * G := mul_le_mul_of_nonneg_right hφh hG0
  nlinarith

/-- Assume `u` is smooth, `u` is periodic, and `α ≤ 1`. Then `MemHolder α u` and for every `x`,
the absolute value of `u x` is bounded above by the supremum norm of `u`. -/
theorem periodic_data {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (hp : IsPeriodic u)
    (hα1 : α ≤ 1) : MemHolder α u ∧ ∀ x, |u x| ≤ supNorm u :=
  ⟨Schauder.IsPeriodic.memHolder hp (contDiff_one_of_smooth hu) hα1, fun x => by
    rw [← Real.norm_eq_abs]; exact hp.norm_le_supNorm hu.continuous x⟩

/-- Hölder bound for the Laplacian of `χ u`. -/
theorem exists_dist_lap_cutoff_mul_le (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ u → IsPeriodic u → ∀ x y,
      dist (lap ((cutoff (n + 1) : (Fin (n + 1) → ℝ) → ℝ) * u) x)
          (lap ((cutoff (n + 1) : (Fin (n + 1) → ℝ) → ℝ) * u) y)
        ≤ ((n + 3) * A * lowQ α u) * dist x y ^ (α : ℝ) := by
  set χ : (Fin (n + 1) → ℝ) → ℝ := ⇑(cutoff (n + 1)) with hχ
  have hχn : IsNice χ := isNice_cutoff
  have hn1 : ∀ i, IsNice (pd i χ) := fun i => hχn.pd i
  have hn2 : ∀ i, IsNice (pd i (pd i χ)) := fun i => (hχn.pd i).pd i
  set hn : ((Fin (n + 1) → ℝ) → ℝ) → ℝ := fun f => (eHolderNorm α f).toReal with hhn
  set A := (supNorm χ + hn χ)
    + ∑ i, (supNorm (pd i χ) + hn (pd i χ) + supNorm (pd i (pd i χ)) + hn (pd i (pd i χ)))
    with hA
  have hterm0 : ∀ i, 0 ≤ supNorm (pd i χ) + hn (pd i χ) + supNorm (pd i (pd i χ))
      + hn (pd i (pd i χ)) := fun i => by
    have := supNorm_nonneg (pd i χ); have := supNorm_nonneg (pd i (pd i χ))
    have : 0 ≤ hn (pd i χ) := ENNReal.toReal_nonneg
    have : 0 ≤ hn (pd i (pd i χ)) := ENNReal.toReal_nonneg
    linarith
  have hS0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm0 i
  have hsingle : ∀ i, supNorm (pd i χ) + hn (pd i χ) + supNorm (pd i (pd i χ))
      + hn (pd i (pd i χ)) ≤ ∑ i, (supNorm (pd i χ) + hn (pd i χ) + supNorm (pd i (pd i χ))
      + hn (pd i (pd i χ))) := fun i =>
    Finset.single_le_sum (f := fun i => supNorm (pd i χ) + hn (pd i χ) + supNorm (pd i (pd i χ))
      + hn (pd i (pd i χ))) (fun i _ => hterm0 i) (Finset.mem_univ i)
  have hχ0 : 0 ≤ supNorm χ := supNorm_nonneg _
  have hχh0 : 0 ≤ hn χ := ENNReal.toReal_nonneg
  have hA0 : 0 ≤ A := by linarith
  have hAχ : supNorm χ ≤ A := by linarith
  have hAχh : hn χ ≤ A := by linarith
  have hA1 : ∀ i, supNorm (pd i χ) ≤ A ∧ hn (pd i χ) ≤ A ∧ supNorm (pd i (pd i χ)) ≤ A ∧
      hn (pd i (pd i χ)) ≤ A := fun i => by
    have := hsingle i; have := hterm0 i
    have := supNorm_nonneg (pd i χ); have := supNorm_nonneg (pd i (pd i χ))
    have : 0 ≤ hn (pd i χ) := ENNReal.toReal_nonneg
    have : 0 ≤ hn (pd i (pd i χ)) := ENNReal.toReal_nonneg
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨A, hA0, fun u hu hp x y => ?_⟩
  have hα1' := hα1
  obtain ⟨hum, hub⟩ := periodic_data hu hp hα1
  obtain ⟨hlm, hlb⟩ := periodic_data (Schauder.contDiff_lap hu) (Schauder.IsPeriodic.lap hp) hα1
  have hpd : ∀ i, MemHolder α (pd i u) ∧ ∀ x, |pd i u x| ≤ supNorm (pd i u) := fun i =>
    periodic_data (contDiff_pd_smooth hu i) (hp.pd i) hα1
  set D := dist x y ^ (α : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  rw [lap_mul_apply hχn.1 hu, lap_mul_apply hχn.1 hu, Real.dist_eq]
  have h0 : |χ x * lap u x - χ y * lap u y|
      ≤ A * (hn (lap u) + supNorm (lap u)) * D := by
    rw [← Real.dist_eq]
    exact dist_mul_le_of_le (hχn.memHolder hα1) hlm (fun z => (hχn.abs_le z).trans hAχ) hAχh
      hlb x y
  have h1 : ∀ i, |(2 * (pd i χ x * pd i u x) + pd i (pd i χ) x * u x)
      - (2 * (pd i χ y * pd i u y) + pd i (pd i χ) y * u y)|
      ≤ 2 * (A * (hn (pd i u) + supNorm (pd i u)) * D) + A * (hn u + supNorm u) * D := by
    intro i
    obtain ⟨a1, a2, a3, a4⟩ := hA1 i
    have e1 := dist_mul_le_of_le ((hn1 i).memHolder hα1) (hpd i).1
      (fun z => ((hn1 i).abs_le z).trans a1) a2 (hpd i).2 x y
    have e2 := dist_mul_le_of_le ((hn2 i).memHolder hα1) hum
      (fun z => ((hn2 i).abs_le z).trans a3) a4 hub x y
    rw [Real.dist_eq] at e1 e2
    calc _ = |2 * (pd i χ x * pd i u x - pd i χ y * pd i u y)
          + (pd i (pd i χ) x * u x - pd i (pd i χ) y * u y)| := by ring_nf
      _ ≤ |2 * (pd i χ x * pd i u x - pd i χ y * pd i u y)|
          + |pd i (pd i χ) x * u x - pd i (pd i χ) y * u y| := abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_two]
          linarith
  have hsum : |(χ x * lap u x + ∑ i, (2 * (pd i χ x * pd i u x) + pd i (pd i χ) x * u x))
      - (χ y * lap u y + ∑ i, (2 * (pd i χ y * pd i u y) + pd i (pd i χ) y * u y))|
      ≤ A * (hn (lap u) + supNorm (lap u)) * D
        + ∑ i, (2 * (A * (hn (pd i u) + supNorm (pd i u)) * D) + A * (hn u + supNorm u) * D) := by
    calc _ = |(χ x * lap u x - χ y * lap u y)
          + ∑ i, ((2 * (pd i χ x * pd i u x) + pd i (pd i χ) x * u x)
            - (2 * (pd i χ y * pd i u y) + pd i (pd i χ) y * u y))| := by
          rw [Finset.sum_sub_distrib]; congr 1; ring
      _ ≤ |χ x * lap u x - χ y * lap u y| + ∑ i, |(2 * (pd i χ x * pd i u x)
            + pd i (pd i χ) x * u x) - (2 * (pd i χ y * pd i u y) + pd i (pd i χ) y * u y)| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ _ := add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i)
  refine hsum.trans ?_
  -- arithmetic
  set X0 := hn (lap u) + supNorm (lap u)
  set SX := ∑ i, (hn (pd i u) + supNorm (pd i u)) with hSX
  set Y := hn u + supNorm u
  have hX0 : 0 ≤ X0 := add_nonneg ENNReal.toReal_nonneg (supNorm_nonneg _)
  have hSX0 : 0 ≤ SX := Finset.sum_nonneg fun i _ => add_nonneg ENNReal.toReal_nonneg
    (supNorm_nonneg _)
  have hY0 : 0 ≤ Y := add_nonneg ENNReal.toReal_nonneg (supNorm_nonneg _)
  have hQ : lowQ α u = X0 + SX + Y := by simp only [lowQ, hhn, X0, SX, Y]; ring
  have hsum' : ∑ i : Fin (n + 1), (2 * (A * (hn (pd i u) + supNorm (pd i u)) * D) + A * Y * D)
      = 2 * A * D * SX + (n + 1) * (A * Y * D) := by
    calc ∑ i : Fin (n + 1), (2 * (A * (hn (pd i u) + supNorm (pd i u)) * D) + A * Y * D)
        = ∑ i : Fin (n + 1), ((2 * A * D) * (hn (pd i u) + supNorm (pd i u)) + A * Y * D) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = 2 * A * D * SX + (n + 1) * (A * Y * D) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  rw [hsum', hQ]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have := mul_nonneg (mul_nonneg hA0 hX0) hD0
  have := mul_nonneg (mul_nonneg hA0 hSX0) hD0
  have := mul_nonneg (mul_nonneg hA0 hY0) hD0
  nlinarith [mul_nonneg hn0 (mul_nonneg (mul_nonneg hA0 hX0) hD0),
    mul_nonneg hn0 (mul_nonneg (mul_nonneg hA0 hSX0) hD0)]

/-- **Local estimate**: `[∂ᵢ∂ⱼ u]_α ≤ C₀ · lowQ α u` for smooth periodic `u`, from the
whole-space estimate applied to `χ u`. -/
theorem exists_local_estimate (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ u → IsPeriodic u → ∀ i j,
      (eHolderNorm α (pd i (pd j u))).toReal ≤ C₀ * lowQ α u := by
  obtain ⟨CW, hCW⟩ := exists_wholeSpace_estimate (n := n + 1) (by omega) hα0 hα1
  obtain ⟨KT, hKT0, hKT⟩ := exists_dist_le_T (d := n + 1)
  obtain ⟨A, hA0, hlap⟩ := exists_dist_lap_cutoff_mul_le (n := n) hα1.le
  have hα0' : (0 : ℝ) ≤ α := α.coe_nonneg
  refine ⟨2 * (CW * KT ^ (α : ℝ) * ((n + 3) * A)), by positivity, fun u hu hp i j => ?_⟩
  set χ : (Fin (n + 1) → ℝ) → ℝ := ⇑(cutoff (n + 1)) with hχ
  set W := χ * u with hW
  set K := (n + 3) * A * lowQ α u with hK
  have hK0 : 0 ≤ K := by have := lowQ_nonneg (α := α) u; positivity
  have hWs : ContDiff ℝ ∞ W := isNice_cutoff.1.mul hu
  have hWc : HasCompactSupport W := isNice_cutoff.2.mul_right
  have hws : ContDiff ℝ ∞ (W ∘ T (n + 1)) := hWs.comp (T (n + 1)).contDiff
  have hwc : HasCompactSupport (W ∘ T (n + 1)) := hWc.comp_homeomorph (T (n + 1)).toHomeomorph
  have hest := hCW _ hws hwc i j
  rw [coordHessian_comp_T, laplacianCoord_comp_T] at hest
  have hlapT : eHolderNorm α (lap W ∘ T (n + 1)) ≤ ENNReal.ofReal K := by
    refine eHolderNorm_le_ofReal hK0 fun x y => (hlap u hu hp _ _).trans ?_
    gcongr
    exact dist_T_le x y
  have hH : eHolderNorm α (pd i (pd j W) ∘ T (n + 1)) ≤ ENNReal.ofReal (CW * K) := by
    refine hest.trans ?_
    rw [ENNReal.ofReal_mul CW.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
  have hHm : MemHolder α (pd i (pd j W) ∘ T (n + 1)) := by
    rw [← eHolderNorm_lt_top]; exact hH.trans_lt ENNReal.ofReal_lt_top
  have hHt : (eHolderNorm α (pd i (pd j W) ∘ T (n + 1))).toReal ≤ CW * K :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hH
  have hpt : ∀ a b : Fin (n + 1) → ℝ, dist (pd i (pd j W) a) (pd i (pd j W) b)
      ≤ CW * K * KT ^ (α : ℝ) * dist a b ^ (α : ℝ) := by
    intro a b
    have h1 := dist_le_of_memHolder hHm ((T (n + 1)).symm a) ((T (n + 1)).symm b)
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
    have h2 := hKT ((T (n + 1)).symm a) ((T (n + 1)).symm b)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h2
    calc _ ≤ _ := h1
      _ ≤ (CW * K) * (KT * dist a b) ^ (α : ℝ) := by
          gcongr
      _ = CW * K * KT ^ (α : ℝ) * dist a b ^ (α : ℝ) := by
          rw [Real.mul_rpow hKT0 dist_nonneg]; ring
  have hper : IsPeriodic (pd i (pd j u)) := (hp.pd j).pd i
  have hloc : ∀ x y, dist x y ≤ 1 → dist (pd i (pd j u) x) (pd i (pd j u) y)
      ≤ (CW * K * KT ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by
    intro x y hxy
    obtain ⟨hx, hy⟩ := exists_translate_mem_ball x y hxy
    rw [← hper.sub_latticePt (floor x) x, ← hper.sub_latticePt (floor x) y,
      ← pd_pd_cutoff_mul hx, ← pd_pd_cutoff_mul hy]
    calc _ ≤ _ := hpt _ _
      _ = _ := by rw [dist_sub_right]
  have hpjc : ContDiff ℝ ∞ (pd j u) := contDiff_pd_smooth hu j
  obtain ⟨x₀, hx₀⟩ := exists_eq_zero_of_integral_eq_zero
    (contDiff_pd_smooth hpjc i).continuous
    (Torus.integral_pd_eq_zero (contDiff_one_of_smooth hpjc) (hp.pd j) i)
  have hglob := dist_le_of_local hper hx₀ (by positivity) hα0' hloc
  calc _ ≤ 2 * (CW * K * KT ^ (α : ℝ)) := toReal_eHolderNorm_le (by positivity) hglob
    _ = _ := by rw [hK]; ring

end localEstimate

end PeriodicAux

end Schauder
