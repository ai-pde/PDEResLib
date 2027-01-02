import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Functions with locally Hölder continuous derivatives

The local Hölder classes `C^{k,α}_loc(U)` on an open set `U` of a normed space, for functions with
values in a normed space. No boundedness on `U` is required, so the classes are stable under
products and under passing to derivatives.

## Main definitions

* `LocHolderOn α f U`: every point of `U` has a neighbourhood on which `f` is `α`-Hölder.
* `ContDiffHolderOn k α f U`: `f` is `C^k` on `U` and its `k`-th derivative is locally `α`-Hölder.

## Main results

* `contDiffHolderOn_succ_iff`: `f ∈ C^{k+1,α}_loc` if and only if `f` is differentiable and
  `Df ∈ C^{k,α}_loc`.
* `contDiffHolderOn_one_iff`, `contDiffHolderOn_two_iff`: the cases `k = 1` and `k = 2`.
* `ContDiffOn.contDiffHolderOn`: `C^{k+1}` functions are in `C^{k,α}_loc` for `α ≤ 1`.
* `ContDiffHolderOn.bilin`: products by continuous bilinear maps.
* `ContDiffHolderOn.of_locally`, `ContDiffHolderOn.of_clm_apply`: the property can be checked
  locally and, for operator-valued functions, on vectors.
-/

open Metric Set Filter
open scoped Topology ContDiff

namespace PDEResLib

universe u

section Zero

variable {X F G : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {α : ℝ} {f g : X → F} {U V : Set X}

/-- The function `f` is **locally `α`-Hölder** on `U`: every point of `U` has a neighbourhood on
which `|f(y) − f(z)| ≤ C |y − z|^α`. -/
def LocHolderOn (α : ℝ) (f : X → F) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ C : ℝ, 0 ≤ C ∧ ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, ‖f y - f z‖ ≤ C * dist y z ^ α

/-- Restriction to a smaller set. -/
theorem LocHolderOn.mono (h : LocHolderOn α f U) (hVU : V ⊆ U) : LocHolderOn α f V :=
  fun x hx ↦ h x (hVU hx)

/-- A locally Hölder function is continuous. -/
theorem LocHolderOn.continuousAt (h : LocHolderOn α f U) (hα : 0 < α) {x : X} (hx : x ∈ U) :
    ContinuousAt f x := by
  obtain ⟨C, _, N, hN, hC⟩ := h x hx
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y ↦ C * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    have h2 : Tendsto (fun y ↦ dist y x) (𝓝 x) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa [Real.zero_rpow hα.ne'] using
      (h2.rpow_const (Or.inr hα.le)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  filter_upwards [hN] with y hy using hC y hy x (mem_of_mem_nhds hN)

/-- Functions which agree on an open set are locally Hölder together. -/
theorem LocHolderOn.congr (h : LocHolderOn α f U) (hU : IsOpen U) (hfg : EqOn g f U) :
    LocHolderOn α g U := fun x hx ↦ by
  obtain ⟨C, hC0, N, hN, hC⟩ := h x hx
  refine ⟨C, hC0, N ∩ U, inter_mem hN (hU.mem_nhds hx), fun y hy z hz ↦ ?_⟩
  rw [hfg hy.2, hfg hz.2]
  exact hC y hy.1 z hz.1

/-- Being locally Hölder depends only on the norms of the increments. -/
theorem locHolderOn_iff_of_norm_sub_eq {k : X → G} (h : ∀ y z, ‖k y - k z‖ = ‖f y - f z‖) :
    LocHolderOn α k U ↔ LocHolderOn α f U := by
  simp only [LocHolderOn, h]

/-- A function whose increments are bounded by those of two locally Hölder functions is locally
Hölder. The factors of the bound may depend on the point. -/
theorem LocHolderOn.of_norm_sub_le {H : Type*} [NormedAddCommGroup H] {k : X → H} {f : X → F}
    {g : X → G} (hf : LocHolderOn α f U) (hg : LocHolderOn α g U)
    (h : ∀ x ∈ U, ∃ A : ℝ, 0 ≤ A ∧ ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      ‖k y - k z‖ ≤ A * (‖f y - f z‖ + ‖g y - g z‖)) : LocHolderOn α k U := fun x hx ↦ by
  obtain ⟨C, hC0, N, hN, hC⟩ := hf x hx
  obtain ⟨C', hC0', N', hN', hC'⟩ := hg x hx
  obtain ⟨A, hA, M, hM, hk⟩ := h x hx
  refine ⟨A * (C + C'), by positivity, N ∩ N' ∩ M, inter_mem (inter_mem hN hN') hM,
    fun y hy z hz ↦ (hk y hy.2 z hz.2).trans ?_⟩
  rw [mul_assoc, add_mul]
  gcongr
  · exact hC y hy.1.1 z hz.1.1
  · exact hC' y hy.1.2 z hz.1.2

/-- The sum of locally Hölder functions. -/
theorem LocHolderOn.add (hf : LocHolderOn α f U) (hg : LocHolderOn α g U) :
    LocHolderOn α (fun x ↦ f x + g x) U :=
  hf.of_norm_sub_le hg fun _ _ ↦ ⟨1, zero_le_one, univ, univ_mem, fun y _ z _ ↦ by
    rw [one_mul, add_sub_add_comm]
    exact norm_add_le _ _⟩

variable [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- Products of locally Hölder functions by continuous bilinear maps. -/
theorem LocHolderOn.bilin {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : X → F} {g : X → G} (hα : 0 < α) (hf : LocHolderOn α f U)
    (hg : LocHolderOn α g U) : LocHolderOn α (fun x ↦ B (f x) (g x)) U := by
  refine hf.of_norm_sub_le hg fun x hx ↦ ?_
  have h1 := (hf.continuousAt hα hx).norm.eventually_le_const (lt_add_one _)
  have h2 := (hg.continuousAt hα hx).norm.eventually_le_const (lt_add_one _)
  refine ⟨‖B‖ * (‖f x‖ + 1 + (‖g x‖ + 1)), by positivity, _, inter_mem h1 h2, fun y hy z hz ↦ ?_⟩
  have h3 : B (f y) (g y) - B (f z) (g z) = B (f y) (g y - g z) + B (f y - f z) (g z) := by
    simp
  calc ‖B (f y) (g y) - B (f z) (g z)‖ ≤
        ‖B‖ * ‖f y‖ * ‖g y - g z‖ + ‖B‖ * ‖f y - f z‖ * ‖g z‖ := by
        rw [h3]
        exact (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
    _ ≤ ‖B‖ * (‖f x‖ + 1) * ‖g y - g z‖ + ‖B‖ * ‖f y - f z‖ * (‖g x‖ + 1) := by
        gcongr
        · exact hy.1
        · exact hz.2
    _ ≤ _ := by
        have h4 : 0 ≤ ‖B‖ * (‖g x‖ + 1) * ‖g y - g z‖ := by positivity
        have h5 : 0 ≤ ‖B‖ * (‖f x‖ + 1) * ‖f y - f z‖ := by positivity
        linarith

/-- The image of a locally Hölder function under a continuous linear map. -/
theorem LocHolderOn.clm_comp (L : F →L[ℝ] G) (hf : LocHolderOn α f U) :
    LocHolderOn α (fun x ↦ L (f x)) U :=
  hf.of_norm_sub_le hf fun _ _ ↦ ⟨‖L‖, norm_nonneg _, univ, univ_mem, fun y _ z _ ↦ by
    rw [← map_sub]
    refine (L.le_opNorm _).trans ?_
    gcongr
    exact le_add_of_nonneg_left (norm_nonneg _)⟩

end Zero

section Derivatives

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} {α : ℝ} {f g : E → F}
  {U V : Set E}

/-- `C¹` functions are locally `α`-Hölder for `α ≤ 1`. -/
theorem _root_.ContDiffOn.locHolderOn (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U)
    (hα1 : α ≤ 1) : LocHolderOn α f U := fun x hx ↦ by
  obtain ⟨K, N, hN, hK⟩ := (hf.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  refine ⟨K, K.2, N ∩ ball x (1 / 2), inter_mem hN (ball_mem_nhds _ (by norm_num)),
    fun y hy z hz ↦ ?_⟩
  rw [← dist_eq_norm]
  refine (hK.dist_le_mul y hy.1 z hz.1).trans ?_
  have h1 : dist y z ≤ 1 := by
    linarith [dist_triangle_right y z x, mem_ball.1 hy.2, mem_ball.1 hz.2]
  gcongr
  calc dist y z = dist y z ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ dist y z ^ α := Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg h1 hα1 fun _ h ↦
        absurd h one_ne_zero

/-- The **local Hölder class** `C^{k,α}_loc(U)`: the function is `C^k` on `U` and its `k`-th
derivative is locally `α`-Hölder. -/
def ContDiffHolderOn (k : ℕ) (α : ℝ) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧ LocHolderOn α (iteratedFDeriv ℝ k f) U

/-- The class `C^{0,α}_loc` consists of the locally Hölder functions. -/
theorem contDiffHolderOn_zero_iff (hα : 0 < α) :
    ContDiffHolderOn 0 α f U ↔ LocHolderOn α f U := by
  have h1 : LocHolderOn α (iteratedFDeriv ℝ 0 f) U ↔ LocHolderOn α f U := by
    simp only [LocHolderOn, iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
  refine ⟨fun h ↦ h1.1 h.2, fun h ↦ ⟨?_, h1.2 h⟩⟩
  exact contDiffOn_zero.2 fun x hx ↦ (h.continuousAt hα hx).continuousWithinAt

/-- `f ∈ C^{k+1,α}_loc` if and only if `f` is differentiable and `Df ∈ C^{k,α}_loc`. -/
theorem contDiffHolderOn_succ_iff (hU : IsOpen U) :
    ContDiffHolderOn (k + 1) α f U ↔
      DifferentiableOn ℝ f U ∧ ContDiffHolderOn k α (fderiv ℝ f) U := by
  have h1 : LocHolderOn α (iteratedFDeriv ℝ (k + 1) f) U ↔
      LocHolderOn α (iteratedFDeriv ℝ k (fderiv ℝ f)) U :=
    locHolderOn_iff_of_norm_sub_eq fun y z ↦ by
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
        Function.comp_apply, Function.comp_apply]
      exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).symm.dist_map _ _ |>
        fun h ↦ by rwa [dist_eq_norm, dist_eq_norm] at h)
  rw [ContDiffHolderOn, ContDiffHolderOn, h1, Nat.cast_add, Nat.cast_one,
    contDiffOn_succ_iff_fderiv_of_isOpen hU]
  simp [and_assoc]

/-- `f ∈ C^{1,α}_loc` if and only if `f` is `C¹` and `Df` is locally Hölder. -/
theorem contDiffHolderOn_one_iff (hU : IsOpen U) (hα : 0 < α) :
    ContDiffHolderOn 1 α f U ↔ ContDiffOn ℝ 1 f U ∧ LocHolderOn α (fderiv ℝ f) U := by
  rw [← zero_add 1, contDiffHolderOn_succ_iff hU, contDiffHolderOn_zero_iff hα]
  refine ⟨fun h ↦ ⟨?_, h.2⟩, fun h ↦ ⟨h.1.differentiableOn one_ne_zero, h.2⟩⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨h.1, by simp, contDiffOn_zero.2 fun x hx ↦
    (h.2.continuousAt hα hx).continuousWithinAt⟩

/-- `f ∈ C^{2,α}_loc` if and only if `f` is `C²` and `D²f` is locally Hölder. -/
theorem contDiffHolderOn_two_iff (hU : IsOpen U) (hα : 0 < α) :
    ContDiffHolderOn 2 α f U ↔
      ContDiffOn ℝ 2 f U ∧ LocHolderOn α (fderiv ℝ (fderiv ℝ f)) U := by
  rw [show 2 = 1 + 1 by norm_num, contDiffHolderOn_succ_iff hU, contDiffHolderOn_one_iff hU hα,
    show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  simp [and_assoc]

/-- Restriction to a smaller set. -/
theorem ContDiffHolderOn.mono (h : ContDiffHolderOn k α f U) (hVU : V ⊆ U) :
    ContDiffHolderOn k α f V := ⟨h.1.mono hVU, h.2.mono hVU⟩

/-- `C^{k+1}` functions belong to `C^{k,α}_loc` for `α ≤ 1`. -/
theorem _root_.ContDiffOn.contDiffHolderOn (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) (hU : IsOpen U)
    (hα1 : α ≤ 1) : ContDiffHolderOn k α f U :=
  ⟨hf.of_le (by exact_mod_cast k.le_succ),
    ContDiffOn.locHolderOn (fun _ hx ↦ ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
      (by norm_cast; omega)).contDiffWithinAt) hU hα1⟩

/-- The classes decrease with `k`. -/
theorem ContDiffHolderOn.of_succ (h : ContDiffHolderOn (k + 1) α f U) (hU : IsOpen U)
    (hα1 : α ≤ 1) : ContDiffHolderOn k α f U :=
  h.1.contDiffHolderOn hU hα1

/-- The classes decrease with the order of differentiability. -/
theorem ContDiffHolderOn.of_le {m : ℕ} (h : ContDiffHolderOn k α f U) (hU : IsOpen U)
    (hα1 : α ≤ 1) (hm : m ≤ k) : ContDiffHolderOn m α f U := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih (h.of_succ hU hα1)

/-- Functions which agree on an open set belong to the same classes. -/
theorem ContDiffHolderOn.congr (h : ContDiffHolderOn k α f U) (hU : IsOpen U)
    (hfg : EqOn g f U) : ContDiffHolderOn k α g U :=
  ⟨h.1.congr hfg, h.2.congr hU fun _ hx ↦
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg).iteratedFDeriv ℝ k |>.eq_of_nhds⟩

/-- The sum of two functions in `C^{k,α}_loc`. -/
theorem ContDiffHolderOn.add (hf : ContDiffHolderOn k α f U) (hg : ContDiffHolderOn k α g U)
    (hU : IsOpen U) : ContDiffHolderOn k α (fun x ↦ f x + g x) U :=
  ⟨hf.1.add hg.1, (hf.2.add hg.2).congr hU fun _ hx ↦
    iteratedFDeriv_add_apply (hf.1.contDiffAt (hU.mem_nhds hx)) (hg.1.contDiffAt (hU.mem_nhds hx))⟩

end Derivatives

section Products

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} {U : Set E}

/-- Products of functions in `C^{k,α}_loc` by continuous bilinear maps. -/
theorem ContDiffHolderOn.bilin (hU : IsOpen U) (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    ∀ {F G H : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] (B : F →L[ℝ] G →L[ℝ] H)
      {f : E → F} {g : E → G}, ContDiffHolderOn k α f U → ContDiffHolderOn k α g U →
      ContDiffHolderOn k α (fun x ↦ B (f x) (g x)) U := by
  induction k with
  | zero =>
    intro F G H _ _ _ _ _ _ B f g hf hg
    rw [contDiffHolderOn_zero_iff hα] at hf hg ⊢
    exact hf.bilin B hα hg
  | succ k ih =>
    intro F G H _ _ _ _ _ _ B f g hf hg
    have hf' := (contDiffHolderOn_succ_iff hU).1 hf
    have hg' := (contDiffHolderOn_succ_iff hU).1 hg
    have hfd : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx ↦ (hf'.1 x hx).differentiableAt
      (hU.mem_nhds hx)
    have hgd : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx ↦ (hg'.1 x hx).differentiableAt
      (hU.mem_nhds hx)
    refine (contDiffHolderOn_succ_iff hU).2 ⟨fun x hx ↦
      (B.hasFDerivAt_of_bilinear (hfd x hx).hasFDerivAt
        (hgd x hx).hasFDerivAt).differentiableAt.differentiableWithinAt, ?_⟩
    refine ((ih (B.precompR E) (hf.of_succ hU hα1) hg'.2).add
      (ih (B.precompL E) hf'.2 (hg.of_succ hU hα1)) hU).congr hU fun x hx ↦ ?_
    exact B.fderiv_of_bilinear (hfd x hx) (hgd x hx)

/-- The image of a function in `C^{k,α}_loc` under a continuous linear map. -/
theorem ContDiffHolderOn.clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} {f : E → F} (L : F →L[ℝ] G)
    (hf : ContDiffHolderOn k α f U) (hU : IsOpen U) :
    ContDiffHolderOn k α (fun x ↦ L (f x)) U := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, ?_⟩
  refine (hf.2.clm_comp (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E)
    F G L)).congr hU fun x hx ↦ ?_
  exact L.iteratedFDeriv_comp_left (hf.1.contDiffAt (hU.mem_nhds hx)) le_rfl

/-- The difference of two functions in `C^{k,α}_loc`. -/
theorem ContDiffHolderOn.sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f g : E → F} (hf : ContDiffHolderOn k α f U) (hg : ContDiffHolderOn k α g U)
    (hU : IsOpen U) : ContDiffHolderOn k α (fun x ↦ f x - g x) U := by
  simpa [sub_eq_add_neg] using hf.add (hg.clm_comp (-ContinuousLinearMap.id ℝ F) hU) hU

/-- Membership in `C^{k,α}_loc` is a local property. -/
theorem ContDiffHolderOn.of_locally {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f : E → F} (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ ContDiffHolderOn k α f V) :
    ContDiffHolderOn k α f U := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨V, hV, hxV, hf⟩ := h x hx
    exact (hf.1.contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt
  · obtain ⟨V, _, hxV, hf⟩ := h x hx
    exact hf.2 x hxV

/-- Finite sums of functions in `C^{k,α}_loc`. -/
theorem ContDiffHolderOn.sum {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (hU : IsOpen U) {f : ι → E → F} (s : Finset ι) (h : ∀ i, ContDiffHolderOn k α (f i) U) :
    ContDiffHolderOn k α (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contDiffOn_const, fun x _ ↦ ⟨0, le_rfl, univ, univ_mem, fun y _ z _ ↦ ?_⟩⟩
    simp
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i).add ih hU

/-- A continuous linear map `L` on a space of finite dimension is `∑ i, T i (L (v i))` for finitely
many vectors `v i` and continuous linear maps `T i`, both independent of `L`. -/
theorem exists_clm_eq_sum_apply (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ∃ (n : ℕ) (v : Fin n → F) (T : Fin n → G →L[ℝ] F →L[ℝ] G), ∀ L : F →L[ℝ] G,
      L = ∑ i, T i (L (v i)) := by
  set b := Module.finBasis ℝ F
  refine ⟨_, b, fun i ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ F G
    (LinearMap.toContinuousLinearMap (b.coord i)), fun L ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  simpa [-Module.Basis.sum_repr, sum_apply] using (congrArg L (b.sum_repr v)).symm

/-- A function with values in the continuous linear maps on a space of finite dimension is in
`C^{k,α}_loc` if its values at every vector are. -/
theorem ContDiffHolderOn.of_clm_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} (hU : IsOpen U)
    {f : E → F →L[ℝ] G} (h : ∀ v, ContDiffHolderOn k α (fun x ↦ f x v) U) :
    ContDiffHolderOn k α f U := by
  obtain ⟨n, v, T, hT⟩ := exists_clm_eq_sum_apply F G
  exact (ContDiffHolderOn.sum hU Finset.univ fun i ↦ (h (v i)).clm_comp (T i) hU).congr hU
    fun x _ ↦ hT (f x)

end Products

end PDEResLib
