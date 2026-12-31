import PDEResLib.EllipticRegularity.Parabolic.Schauder.Interpolation
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound

/-!
# The space-time with the parabolic distance

The space-time `ℝ × E` is a metric space with the parabolic distance `max (√|t − s|, |x − y|)`, with
the usual topology. The general theory of Hölder functions on metric spaces applies to it. The type
`ParabolicSpace E` is a copy of `ℝ × E` that carries this distance.

## Main definitions

* `ParabolicSpace E`: the space-time with the parabolic distance.
* `parabolicBall z r`: the ball `(t₀ − r², t₀ + r²) × B_r(x₀)` of the parabolic distance.
* `ParabolicHolderBound α M f S`: the function `f` is bounded by `M` and Hölder continuous with the
  exponent `α` and the factor `M` for the parabolic distance on `S`.
* `LocParabolicHolderOn α f U`: the function `f` is locally Hölder continuous on `U` for the
  parabolic distance.
* `spaceDiffQuot h v f`: the difference quotient in the space direction `v`.

## Main results

* `ParabolicHolderBound.spaceDiffQuot`: difference quotients inherit the bound of the spatial
  differential.
* `norm_spaceDiffQuot_sub_le`: the error of the difference quotient.
* `IsC21On.locParabolicHolderOn`, `IsC21On.locParabolicHolderOn_spaceFDeriv`: functions of class
  `C^{2,1}` and their spatial differentials are locally Hölder continuous with every exponent
  `α ≤ 1`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-! ### The metric space -/

section Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- The **space-time with the parabolic distance**. It is a copy of `ℝ × E`. -/
def ParabolicSpace (E : Type*) : Type _ := ℝ × E

/-- The topology is the product topology. -/
instance : TopologicalSpace (ParabolicSpace E) := inferInstanceAs (TopologicalSpace (ℝ × E))

/-- The parabolic distance is continuous. -/
theorem continuous_parabolicDist (z : ℝ × E) : Continuous (parabolicDist z) := by
  unfold parabolicDist
  fun_prop

/-- The parabolic distance induces the product topology. -/
theorem isOpen_iff_parabolicDist {s : Set (ℝ × E)} :
    IsOpen s ↔ ∀ z ∈ s, ∃ ε > 0, ∀ w, parabolicDist z w < ε → w ∈ s := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.2 fun z hz ↦ ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 h z hz
    refine ⟨min δ 1, lt_min hδ one_pos, fun w hw ↦ h1 ?_⟩
    have h2 := hw.trans_le (min_le_left _ _)
    have h3 := hw.trans_le (min_le_right _ _)
    have h4 := abs_sub_le_sq_parabolicDist z w
    rw [mem_ball, dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨by nlinarith [parabolicDist_nonneg z w], (le_max_right _ _).trans_lt h2⟩
  · obtain ⟨ε, hε, h1⟩ := h z hz
    refine mem_of_superset ((continuous_parabolicDist z).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by rwa [parabolicDist_self]))) h1

/-- The space-time with the parabolic distance is a metric space. -/
instance : MetricSpace (ParabolicSpace E) :=
  .ofDistTopology (parabolicDist (E := E)) parabolicDist_self parabolicDist_comm
    parabolicDist_triangle (fun _ ↦ isOpen_iff_parabolicDist)
    fun _ _ ↦ eq_of_parabolicDist_eq_zero

/-- The **ball of the parabolic distance**, `(t₀ − r², t₀ + r²) × B_r(x₀)`, `z = (t₀, x₀)`. -/
def parabolicBall (z : ℝ × E) (r : ℝ) : Set (ℝ × E) :=
  Ioo (z.1 - r ^ 2) (z.1 + r ^ 2) ×ˢ ball z.2 r

/-- Membership in the ball. -/
theorem mem_parabolicBall {z w : ℝ × E} {r : ℝ} (hr : 0 < r) :
    w ∈ parabolicBall z r ↔ parabolicDist w z < r := by
  rw [parabolicBall, mem_prod, mem_ball, parabolicDist, max_lt_iff, Real.sqrt_lt' hr, abs_lt,
    mem_Ioo]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]

/-- The ball is the ball of the metric space. -/
theorem parabolicBall_eq_ball (z : ℝ × E) {r : ℝ} (hr : 0 < r) :
    parabolicBall z r = ball (α := ParabolicSpace E) z r :=
  Set.ext fun _ ↦ mem_parabolicBall hr

/-- The ball is open. -/
theorem isOpen_parabolicBall (z : ℝ × E) (r : ℝ) : IsOpen (parabolicBall z r) :=
  isOpen_Ioo.prod isOpen_ball

/-- The center belongs to the ball. -/
theorem mem_parabolicBall_self (z : ℝ × E) {r : ℝ} (hr : 0 < r) : z ∈ parabolicBall z r := by
  rwa [mem_parabolicBall hr, parabolicDist_self]

/-- Concentric balls are nested. -/
theorem parabolicBall_subset (z : ℝ × E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    parabolicBall z r ⊆ parabolicBall z R := by
  have h1 : r ^ 2 ≤ R ^ 2 := by gcongr
  exact prod_mono (Ioo_subset_Ioo (by linarith) (by linarith)) (ball_subset_ball hrR)

/-- Small balls are contained in an open set. -/
theorem eventually_parabolicBall_subset {U : Set (ℝ × E)} (hU : IsOpen U) {z : ℝ × E}
    (hz : z ∈ U) : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ 1 ∧ parabolicBall z r ⊆ U := by
  obtain ⟨ε, hε, h⟩ := isOpen_iff_parabolicDist.1 hU z hz
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with r hr
  refine ⟨hr.1, (hr.2.trans_le (min_le_right _ _)).le, fun w hw ↦ h w ?_⟩
  rw [parabolicDist_comm]
  exact ((mem_parabolicBall hr.1).1 hw).trans (hr.2.trans_le (min_le_left _ _))

/-- The backward cylinder with a slightly later top is contained in the ball. -/
theorem cylinder_subset_parabolicBall (z : ℝ × E) {R : ℝ} (hR : 0 < R) :
    cylinder (z.1 + (R / 4) ^ 2, z.2) R ⊆ parabolicBall z R := by
  refine prod_mono (fun t ht ↦ ⟨?_, ?_⟩) subset_rfl
  · have h1 := ht.1
    dsimp only at h1
    nlinarith
  · have h1 := ht.2
    dsimp only at h1
    nlinarith

/-- The backward cylinder with a slightly later top contains a neighbourhood of the center. -/
theorem parabolicBall_subset_cylinder (z : ℝ × E) {R : ℝ} (hR : 0 < R) :
    parabolicBall z (R / 4) ⊆ cylinder (z.1 + (R / 4) ^ 2, z.2) (R / 2) := by
  refine prod_mono (fun t ht ↦ ⟨?_, ht.2.le⟩) (ball_subset_ball (by linarith))
  have h1 := ht.1
  dsimp only
  nlinarith

end Metric

/-! ### Hölder functions -/

section Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {α M N : ℝ}
  {f : ℝ × E → F} {S T U V : Set (ℝ × E)}

/-- The function `f` is bounded by `M` and `α`-Hölder with the factor `M` on `S`, for the parabolic
distance. -/
abbrev ParabolicHolderBound (α M : ℝ) (f : ℝ × E → F) (S : Set (ℝ × E)) : Prop :=
  HolderBound (X := ParabolicSpace E) α M f S

/-- The function `f` is **locally `α`-Hölder for the parabolic distance** on `U`. -/
abbrev LocParabolicHolderOn (α : ℝ) (f : ℝ × E → F) (U : Set (ℝ × E)) : Prop :=
  LocHolderOn (X := ParabolicSpace E) α f U

/-- A Hölder bound on a neighbourhood of every point gives the local Hölder property. -/
theorem locParabolicHolderOn_of_bound (h : ∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧
    ∃ M, ParabolicHolderBound α M f V) : LocParabolicHolderOn α f U := fun z hz ↦ by
  obtain ⟨V, hV, hzV, M, hM⟩ := h z hz
  exact hM.locHolderOn (X := ParabolicSpace E) hV z hzV

/-- Locally Hölder functions are continuous. -/
theorem LocParabolicHolderOn.continuousOn (h : LocParabolicHolderOn α f U) (hα : 0 < α) :
    ContinuousOn f U := fun _ hz ↦
  ContinuousAt.continuousWithinAt (LocHolderOn.continuousAt (X := ParabolicSpace E) h hα hz)

/-- Locally Hölder functions satisfy a Hölder bound on small balls. -/
theorem LocParabolicHolderOn.eventually_bound (h : LocParabolicHolderOn α f U) (hα : 0 < α)
    {z : ℝ × E} (hz : z ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ M, ParabolicHolderBound α M f (parabolicBall z r) := by
  filter_upwards [LocHolderOn.eventually_holderBound (X := ParabolicSpace E) h hα hz,
    self_mem_nhdsWithin] with r hr hr0
  rwa [parabolicBall_eq_ball z hr0]

/-- The Hölder bound on a time slice. -/
theorem ParabolicHolderBound.slice (h : ParabolicHolderBound α M f S) (t : ℝ) :
    HolderBound α M (fun x ↦ f (t, x)) {x | (t, x) ∈ S} := by
  refine ⟨h.nonneg, fun x hx ↦ h.norm_le (t, x) hx, fun x hx y hy ↦ ?_⟩
  have h1 : parabolicDist (t, x) (t, y) = dist x y := by simp [parabolicDist]
  rw [← h1]
  exact h.norm_sub_le (t, x) hx (t, y) hy

end Holder

/-! ### Difference quotients in space -/

section DifferenceQuotients

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {α M h : ℝ} {f : ℝ × E → F} {v : E} {S T : Set (ℝ × E)}

/-- The **difference quotient in space** `(f(t, x + h v) − f(t, x)) / h`. -/
def spaceDiffQuot (h : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  diffQuot h v (fun x ↦ f (z.1, x)) z.2

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The bound of a translate in space. -/
theorem ParabolicHolderBound.comp_add_space (hf : ParabolicHolderBound α M f S) (w : E)
    (hT : ∀ z ∈ T, (z.1, z.2 + w) ∈ S) :
    ParabolicHolderBound α M (fun z ↦ f (z.1, z.2 + w)) T := by
  refine ⟨hf.nonneg, fun z hz ↦ hf.norm_le _ (hT z hz), fun y hy z hz ↦ ?_⟩
  have h1 : parabolicDist (y.1, y.2 + w) (z.1, z.2 + w) = parabolicDist y z := by
    simp [parabolicDist]
  exact (hf.norm_sub_le _ (hT y hy) _ (hT z hz)).trans_eq (congrArg (fun r ↦ M * r ^ α) h1)

/-- **Difference quotients in space inherit the Hölder bound of the spatial differential.** -/
theorem ParabolicHolderBound.spaceDiffQuot (hh : h ≠ 0)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ (fun x ↦ f (z.1, x)) z.2)
    (hf : ParabolicHolderBound α M (spaceFDeriv f) S)
    (hT : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1, z.2 + t • h • v) ∈ S) :
    ParabolicHolderBound α (M * ‖v‖) (spaceDiffQuot h v f) T := by
  have hM := hf.nonneg
  refine ⟨by positivity, fun z hz ↦ ?_, fun y hy z hz ↦ ?_⟩
  · have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖spaceFDeriv f (z.1, z.2 + t • h • v) v‖ ≤ M * ‖v‖ :=
      fun t ht ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hf.norm_le _ (hT z hz t ht)) (norm_nonneg v))
    exact norm_diffQuot_le_of_segment (k := fun x ↦ f (z.1, x)) (x := z.2) hh
      (fun t ht ↦ hd (z.1, z.2 + t • h • v) (hT z hz t ht)) h1
  · have h1 : Parabolic.spaceDiffQuot h v f y - Parabolic.spaceDiffQuot h v f z =
        diffQuot h v (fun w ↦ f (y.1, w + y.2) - f (z.1, w + z.2)) 0 := by
      simp only [Parabolic.spaceDiffQuot, diffQuot, ← smul_sub, zero_add, add_comm (h • v)]
      congr 1
      abel
    have h2 : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun w ↦ f (z.1, w + z.2))
        (spaceFDeriv f (z.1, z.2 + t • h • v)) (0 + t • h • v) := fun z hz t ht ↦ by
      have h3 := (hd _ (hT z hz t ht)).hasFDerivAt
      dsimp only at h3
      refine (hasFDerivAt_comp_add_right (f := fun x ↦ f (z.1, x)) z.2).2 ?_
      rw [show 0 + t • h • v + z.2 = z.2 + t • h • v by abel]
      exact h3
    have h5 := fun t ht ↦ (h2 y hy t ht).sub (h2 z hz t ht)
    rw [h1]
    refine norm_diffQuot_le_of_segment hh (fun t ht ↦ (h5 t ht).differentiableAt) fun t ht ↦ ?_
    have h6 := (h5 t ht).fderiv
    refine (congrArg (fun L : E →L[ℝ] F ↦ ‖L v‖) h6).trans_le ?_
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h4 := hf.norm_sub_le _ (hT y hy t ht) _ (hT z hz t ht)
    have h7 : parabolicDist (y.1, y.2 + t • h • v) (z.1, z.2 + t • h • v) = parabolicDist y z := by
      simp [parabolicDist]
    calc _ ≤ M * parabolicDist (y.1, y.2 + t • h • v) (z.1, z.2 + t • h • v) ^ α * ‖v‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg v)
      _ = M * ‖v‖ * parabolicDist y z ^ α := by rw [h7]; ring

/-- **The error of the difference quotient in space.** -/
theorem norm_spaceDiffQuot_sub_le (hα : 0 ≤ α) (hh : h ≠ 0)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ (fun x ↦ f (z.1, x)) z.2)
    (hf : ParabolicHolderBound α M (spaceFDeriv f) S) {z : ℝ × E}
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, (z.1, z.2 + t • h • v) ∈ S) :
    ‖spaceDiffQuot h v f z - spaceFDeriv f z v‖ ≤ M * (|h| * ‖v‖) ^ α * ‖v‖ :=
  norm_diffQuot_sub_le (S := {x | (z.1, x) ∈ S}) hα hh (fun x hx ↦ hd (z.1, x) hx)
    (hf.slice z.1) hz

/-- Difference quotients in space converge uniformly to the directional derivative. -/
theorem tendstoUniformlyOn_spaceDiffQuot (hα : 0 < α)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ (fun x ↦ f (z.1, x)) z.2)
    (hf : ParabolicHolderBound α M (spaceFDeriv f) S) {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hT : ∀ n, ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1, z.2 + t • a n • v) ∈ S) :
    TendstoUniformlyOn (fun n ↦ spaceDiffQuot (a n) v f) (fun z ↦ spaceFDeriv f z v) atTop T := by
  have h1 : Tendsto (fun n ↦ M * (|a n| * ‖v‖) ^ α * ‖v‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ |a n| * ‖v‖) atTop (𝓝 0) := by
      simpa using ha0.abs.mul_const ‖v‖
    simpa using ((h2.rpow_const_nhds_zero hα).const_mul M).mul_const ‖v‖
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [h1.eventually_lt_const hε] with n hn z hz
  rw [dist_comm, dist_eq_norm]
  exact (norm_spaceDiffQuot_sub_le hα.le (ha n) hd hf (hT n z hz)).trans_lt hn

end DifferenceQuotients

/-! ### Functions of class `C^{2,1}` -/

section Class

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {α : ℝ} {u : ℝ × E → F} {U : Set (ℝ × E)}

omit [NormedSpace ℝ E] in
/-- A function that is continuous on an open set is bounded on small balls. -/
theorem eventually_norm_le_parabolicBall {G : Type*} [NormedAddCommGroup G] {g : ℝ × E → G}
    (hU : IsOpen U) (hg : ContinuousOn g U) {z : ℝ × E} (hz : z ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w ∈ parabolicBall z r, ‖g w‖ ≤ ‖g z‖ + 1 := by
  have h1 : {w | ‖g w‖ < ‖g z‖ + 1} ∈ 𝓝 z :=
    (hg.continuousAt (hU.mem_nhds hz)).norm.eventually_lt_const (lt_add_one _)
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1 h1
  filter_upwards [eventually_parabolicBall_subset hVo hzV] with r hr w hw using (hV (hr.2.2 hw)).le

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Lipschitz bounds for the parabolic distance on small balls give Hölder bounds. -/
theorem parabolicHolderBound_of_lipschitz {z : ℝ × E} {r K N : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (hK : 0 ≤ K) (hα1 : α ≤ 1) (h0 : ∀ w ∈ parabolicBall z r, ‖u w‖ ≤ N)
    (h1 : ∀ y ∈ parabolicBall z r, ∀ w ∈ parabolicBall z r, ‖u y - u w‖ ≤ K * parabolicDist y w) :
    ParabolicHolderBound α (max K N) u (parabolicBall z r) := by
  refine ⟨hK.trans (le_max_left _ _), fun w hw ↦ (h0 w hw).trans (le_max_right _ _),
    fun y hy w hw ↦ (h1 y hy w hw).trans ?_⟩
  have h2 : parabolicDist y w ≤ 1 := by
    have h3 := (mem_parabolicBall hr).1 hy
    have h4 := (mem_parabolicBall hr).1 hw
    linarith [parabolicDist_triangle y z w, parabolicDist_comm w z]
  have h5 : parabolicDist y w ≤ parabolicDist y w ^ α := by
    calc parabolicDist y w = parabolicDist y w ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge_of_imp (parabolicDist_nonneg _ _) h2 hα1
          fun _ h ↦ absurd h one_ne_zero
  exact mul_le_mul (le_max_left _ _) h5 (parabolicDist_nonneg _ _) (hK.trans (le_max_left _ _))

/-- Functions of class `C^{2,1}` are locally Hölder continuous. -/
theorem IsC21On.locParabolicHolderOn (hu : IsC21On u U) (hU : IsOpen U) (hα1 : α ≤ 1) :
    LocParabolicHolderOn α u U := by
  refine locParabolicHolderOn_of_bound fun z hz ↦ ?_
  obtain ⟨r, ⟨hr, -, hrU⟩, h0, h1, h3, hr1⟩ := ((eventually_parabolicBall_subset hU hz).and
    ((eventually_norm_le_parabolicBall hU hu.continuousOn hz).and
    ((eventually_norm_le_parabolicBall hU hu.continuousOn_spaceFDeriv hz).and
    ((eventually_norm_le_parabolicBall hU hu.continuousOn_timeDeriv hz).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)))))).exists
  refine ⟨_, isOpen_parabolicBall z r, mem_parabolicBall_self z hr, _,
    parabolicHolderBound_of_lipschitz hr hr1.2.le (K := ‖timeDeriv u z‖ + 1 +
      (‖spaceFDeriv u z‖ + 1)) (by positivity) hα1 h0 fun y hy w hw ↦ ?_⟩
  refine (hu.norm_sub_le (convex_Ioo _ _) (convex_ball _ _) hrU h1 h3 hy hw).trans ?_
  have h4 : parabolicDist y w ≤ 1 := by
    have h5 := (mem_parabolicBall hr).1 hy
    have h6 := (mem_parabolicBall hr).1 hw
    rw [parabolicDist_comm] at h6
    linarith [parabolicDist_triangle y z w, hr1.2]
  have h7 : |y.1 - w.1| ≤ parabolicDist y w :=
    (abs_sub_le_sq_parabolicDist y w).trans (by nlinarith [parabolicDist_nonneg y w])
  have h8 : dist y.2 w.2 ≤ parabolicDist y w := le_max_right _ _
  refine (add_le_add (mul_le_mul_of_nonneg_left h7 (by positivity))
    (mul_le_mul_of_nonneg_left h8 (by positivity))).trans_eq (add_mul _ _ _).symm

/-- The spatial differentials of functions of class `C^{2,1}` are locally Hölder continuous. -/
theorem IsC21On.locParabolicHolderOn_spaceFDeriv (hu : IsC21On u U) (hU : IsOpen U)
    (hα1 : α ≤ 1) : LocParabolicHolderOn α (spaceFDeriv u) U := by
  refine locParabolicHolderOn_of_bound fun z hz ↦ ?_
  obtain ⟨R, ⟨hR, -, hRU⟩, h0, h2, h3, hR1⟩ := ((eventually_parabolicBall_subset hU hz).and
    ((eventually_norm_le_parabolicBall hU hu.continuousOn_spaceFDeriv hz).and
    ((eventually_norm_le_parabolicBall hU hu.continuousOn_spaceFDeriv_two hz).and
    ((eventually_norm_le_parabolicBall hU hu.continuousOn_timeDeriv hz).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)))))).exists
  have hr : 0 < R / 4 := by positivity
  have hsub := parabolicBall_subset z hr.le (by linarith : R / 4 ≤ R)
  set K := 3 * (‖spaceFDeriv (spaceFDeriv u) z‖ + 1) + 2 * (‖timeDeriv u z‖ + 1) with hK
  have hK0 : 0 ≤ K := by
    have := norm_nonneg (timeDeriv u z)
    have : 0 ≤ ‖spaceFDeriv (spaceFDeriv u) z‖ := norm_nonneg _
    linarith
  have h4 : ∀ y ∈ parabolicBall z (R / 4), ∀ w ∈ parabolicBall z (R / 4), y.1 ≤ w.1 →
      ‖spaceFDeriv u y - spaceFDeriv u w‖ ≤ K * parabolicDist y w := fun y hy w hw hyw ↦ by
    have h5 := (mem_parabolicBall hr).1 hy
    have h6 := (mem_parabolicBall hr).1 hw
    have h7 : closedCylinder w (R / 2) ⊆ parabolicBall z R := by
      refine fun q hq ↦ (mem_parabolicBall hR).2 ?_
      have h8 := parabolicDist_le_of_mem_closedCylinder (by positivity) hq
      linarith [parabolicDist_triangle q w z]
    refine hu.norm_spaceFDeriv_sub_le (by positivity) (h7.trans hRU) (fun q hq ↦ h2 q (h7 hq))
      (fun q hq ↦ h3 q (h7 hq)) (mem_closedCylinder_of_parabolicDist_le hyw ?_)
    rw [parabolicDist_comm] at h6
    linarith [parabolicDist_triangle y z w]
  refine ⟨_, isOpen_parabolicBall z (R / 4), mem_parabolicBall_self z hr, _,
    parabolicHolderBound_of_lipschitz hr (by linarith [hR1.2]) hK0 hα1
      (fun w hw ↦ h0 w (hsub hw)) fun y hy w hw ↦ ?_⟩
  rcases le_total y.1 w.1 with h5 | h5
  · exact h4 y hy w hw h5
  · rw [norm_sub_rev, parabolicDist_comm]
    exact h4 w hw y hy h5

end Class

end EllipticRegularity.Parabolic
