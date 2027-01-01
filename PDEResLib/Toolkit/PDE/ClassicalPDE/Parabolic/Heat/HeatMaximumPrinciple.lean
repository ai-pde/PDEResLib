import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatSolutionProperty
import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.MaximumPrinciples.WeakMaximumPrinciple
import Mathlib.Analysis.Calculus.TangentCone.Pi

/-!
# The weak maximum principle for the heat equation

For subsolutions of the heat equation on a bounded parabolic cylinder, the supremum over the closed
cylinder equals the supremum over the parabolic boundary. This follows from
`Parabolic.exists_forall_le_of_deriv_le_mul_laplacian`. The file also contains the perturbation of
`u` by `ε‖x‖²`, which makes the differential inequality strict and excludes maxima in the interior
and at the final time.

## Main definitions

* `Heat.parabolicCylinder`: the cylinder `Ω × (0, T]`.
* `Heat.parabolicBoundary`: its closure minus the cylinder itself.

## Main results

* `Heat.heat_equation_max_principle_cube`: the maximum principle on a cube.
* `Heat.parabolic_max_on_boundary`: on a bounded open set, a function without maxima in the interior
  and at the final time attains its maximum on the parabolic boundary. The other steps of the proof,
  and the weak maximum and minimum principles on such a set, are in
  `HeatMaximumPrincipleSlice.lean`.
-/

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval Laplacian Pointwise

namespace Heat

variable (n : ℕ) (l T α : ℝ)
variable (hl : 0 < l) (hT : 0 < T) (hα : 0 < α)

/-- The closed spatial cube with coordinate intervals `Icc 0 l`. -/
def Ω_spatial (n : ℕ) (l : ℝ) : Set (E n) :=
  WithLp.ofLp ⁻¹' Set.pi univ (fun _ ↦ Icc 0 l)

/-- The open spatial cube with coordinate intervals `Ioo 0 l`. -/
def Ω_spatial_int (n : ℕ) (l : ℝ) : Set (E n) :=
  WithLp.ofLp ⁻¹' Set.pi univ (fun _ ↦ Ioo 0 l)

/-- The closed space-time cylinder over the spatial cube for times in `Icc 0 T`. -/
def Ω_T (n : ℕ) (l T : ℝ) : Set (E n × ℝ) :=
  Ω_spatial n l ×ˢ Icc 0 T

/-- The parabolic boundary consisting of the initial slice and the lateral boundary. -/
def S_boundary (n : ℕ) (l T : ℝ) : Set (E n × ℝ) :=
  (Ω_spatial n l ×ˢ {0}) ∪ (frontier (Ω_spatial n l) ×ˢ Icc 0 T)

/-- The terminal time slice over the open spatial cube. -/
def Top_Edge (n : ℕ) (l T : ℝ) : Set (E n × ℝ) :=
  Ω_spatial_int n l ×ˢ {T}

/-- The open space-time cylinder over the spatial cube for times in `Ioo 0 T`. -/
def Interior (n : ℕ) (l T : ℝ) : Set (E n × ℝ) :=
  Ω_spatial_int n l ×ˢ Ioo 0 T

/-- If `f` is twice continuously differentiable at `x`, then `gradient f` is differentiable at
`x`. -/
lemma differentiableAt_gradient_of_contDiffAt (f : E n → ℝ) (x : E n) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x :=
  ((LinearIsometryEquiv.contDiff _).contDiffAt.comp x (ContDiffAt.fderiv (f := fun _ y ↦ f y) (g :=
      fun p ↦ p) (hf.comp (x, x) contDiffAt_snd) contDiffAt_id (by norm_num) : ContDiffAt ℝ 1 _
      x)).differentiableAt (by norm_num)

/-- If `f` is twice continuously differentiable at `x₀`, then `Δ f x₀` expands as the sum `∑ i :
Fin n, deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (x₀ + s • (WithLp.equiv 2 (Fin n → ℝ)).symm
(Pi.single i (1 : ℝ)))) t) (0 : ℝ)`. -/
lemma laplacian_eq_sum_deriv
    {f : E n → ℝ} {x₀ : E n}
    (h_smooth : ContDiffAt ℝ 2 f x₀) :
    Δ f x₀ = ∑ i : Fin n, deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      f (x₀ + s • (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i (1 : ℝ)))) t) (0 : ℝ) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i 1) = EuclideanSpace.basisFun (Fin n) ℝ i
    by simp, iteratedFDeriv_two_apply]
  set e := EuclideanSpace.basisFun (Fin n) ℝ i
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x₀ + s • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x₀
  have h0 : x₀ + (0 : ℝ) • e = x₀ := by simp
  have hev : deriv (fun s : ℝ ↦ f (x₀ + s • e)) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (x₀ + t • e) e := by
    have h : ∀ᶠ y in 𝓝 (x₀ + (0 : ℝ) • e), ContDiffAt ℝ 2 f y :=
      h0.symm ▸ h_smooth.eventually (by simp)
    filter_upwards [(hline 0).continuousAt.eventually h] with t ht
    exact ((ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x₀) (x₀ + (0 : ℝ) • e) :=
    h0.symm ▸ ((h_smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x₀ + t • e)) (fderiv ℝ (fderiv ℝ f) x₀ e) 0 :=
    h2.comp_hasDerivAt (0 : ℝ) (hline 0)
  exact (hev.deriv_eq.trans ((h3.clm_apply (hasDerivAt_const (0 : ℝ) e)).deriv.trans
    (by simp))).symm

/-- **One-dimensional Laplacian through the coordinate chart.** For a
function on `E 1 = EuclideanSpace ℝ (Fin 1)` of the form `x ↦ f (x 0)` with
`f : ℝ → ℝ` twice continuously differentiable at the coordinate `x 0`, the
Laplacian is the ordinary second derivative of the ℝ-slice:
`Δ (x' ↦ f (x' 0)) x = f'' (x 0)`. Bridge for one-dimensional problems
stated on `E 1` whose data are genuinely functions of the real coordinate. -/
lemma laplacian_comp_coord {f : ℝ → ℝ} {x : E 1}
    (hf : ContDiffAt ℝ 2 f (x 0)) :
    Δ (fun x' : E 1 ↦ f (x' 0)) x = deriv (deriv f) (x 0) := by
  have hcoord : ContDiff ℝ 2 (fun x' : E 1 ↦ x' 0) := by fun_prop
  have hcomp : ContDiffAt ℝ 2 (fun x' : E 1 ↦ f (x' 0)) x :=
    hf.comp x hcoord.contDiffAt
  rw [laplacian_eq_sum_deriv 1 hcomp, Fin.sum_univ_one]
  have hfun : (fun s : ℝ ↦ f ((x + s • (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        (Pi.single 0 (1 : ℝ))) 0)) = fun s : ℝ ↦ f (x 0 + s) := by simp
  rw [hfun]
  have hinner : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (x 0 + s)) t)
      = fun t : ℝ ↦ deriv f (x 0 + t) := by
    funext t; exact deriv_comp_const_add f (x 0) t
  rw [hinner]
  simpa using deriv_comp_const_add (deriv f) (x 0) 0

/-- At an interior point of `s`, the Laplacian relative to `s` (Mathlib's `Δ[s]`) is the
Laplacian. -/
lemma laplacianWithin_eq_laplacian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u : V → ℝ} {s : Set V} {x : V} (hx : x ∈ interior s) :
    (Δ[s] u) x = Δ u x := by
  have h_ev : fderivWithin ℝ u s =ᶠ[𝓝 x] fderiv ℝ u := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hy)
  have h2 : fderivWithin ℝ (fderivWithin ℝ u s) s x = fderiv ℝ (fderiv ℝ u) x := by
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx), h_ev.fderiv_eq]
  change tensorIteratedFDerivWithinTwo ℝ u s x _ = tensorIteratedFDerivTwo ℝ u x _
  simp only [tensorIteratedFDerivWithinTwo, tensorIteratedFDerivTwo,
    bilinearIteratedFDerivWithinTwo, bilinearIteratedFDerivTwo, h2]

/-- If `0 < l` and `0 < T`, then derivatives over `ℝ` within `Ω_T n l T` are unique. -/
lemma hΩ {l T : ℝ} (hl : 0 < l) (hT : 0 < T) : UniqueDiffOn ℝ (Ω_T n l T) := by
  unfold Ω_T Ω_spatial
  apply UniqueDiffOn.prod
  · refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).uniqueDiffOn_preimage_iff.mpr ?_
    apply UniqueDiffOn.pi
    intro i _
    exact uniqueDiffOn_Icc hl
  · exact uniqueDiffOn_Icc hT

/-- The open spatial cube is open. -/
private lemma isOpen_spatial_int (l : ℝ) : IsOpen (Ω_spatial_int n l) :=
  (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))

/-- The open spatial cube is the interior of the closed one. -/
private lemma interior_spatial (l : ℝ) : interior (Ω_spatial n l) = Ω_spatial_int n l := by
  refine ((PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).preimage_interior _).symm.trans ?_
  rw [interior_pi_set Set.finite_univ]
  simp_rw [interior_Icc]
  rfl

/-- For every `p ∈ Interior n l T`, `Ω_T n l T` belongs to `𝓝 p`. -/
lemma h_int_nhds {l T : ℝ} : ∀ p ∈ Interior n l T, Ω_T n l T ∈ 𝓝 p :=
fun _ hp ↦
  Filter.mem_of_superset (((isOpen_spatial_int n l).prod isOpen_Ioo).mem_nhds hp) <|
    Set.prod_mono (Set.preimage_mono (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self))
      Ioo_subset_Icc_self

/-- If `v = fun x t ↦ u x t + ε * ‖x‖ ^ 2`, then `fun t' ↦ v x t'` and `fun t' ↦ u x t'` have the
same derivative at every `t`. -/
lemma perturb_dt {ε : ℝ} {u : E n → ℝ → ℝ} {v : E n → ℝ → ℝ}
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2) (x : E n) (t : ℝ) :
    deriv (fun t' ↦ v x t') t = deriv (fun t' ↦ u x t') t := by
  simp [hv_def]

/-- If `f` is of differentiability order `⊤`, then `fun x'' ↦ f (x'' - y)` is differentiable at
`x'`. -/
lemma diff_shifted_f (f : E n → ℝ) (hf_smooth : ContDiff ℝ ⊤ f) (y x' : E n) :
  DifferentiableAt ℝ (fun x'' ↦ f (x'' - y)) x' := by
  exact Differentiable.differentiableAt ((hf_smooth.differentiable
      (by exact WithTop.top_ne_zero)).comp (differentiable_id.sub (differentiable_const y)))

/-- If `f` is of differentiability order `⊤`, then the gradient of `fun x'' ↦ Φ y * f (x'' - y)`
at `x'` equals `Φ y • gradient (fun x'' ↦ f (x'' - y)) x'`. -/
lemma gradient_const_mul (Φ f : E n → ℝ) (hf_smooth : ContDiff ℝ ⊤ f) (y : E n) (x' : E n) :
    gradient (fun x'' ↦ Φ y * f (x'' - y)) x' = Φ y • gradient (fun x'' ↦ f (x'' - y)) x' := by
  simp_rw [← smul_eq_mul]
  unfold gradient
  rw [fderiv_fun_const_smul (diff_shifted_f n f hf_smooth y x') (Φ y)]
  simp

/-- `Δ(ε‖·‖²) = 2nε` on `ℝⁿ`. -/
lemma laplacian_norm_sq_smul {ε : ℝ} (x : E n) :
    Δ (fun x' : E n ↦ ε * ‖x'‖ ^ 2) x = 2 * (n : ℝ) * ε := by
  simpa [finrank_euclideanSpace_fin] using
    PDEResLib.Laplace.laplacian_const_add_mul_norm_sub_sq 0 ε 0 x

/-- Assume `v = fun x t ↦ u x t + ε * ‖x‖ ^ 2` and `(fun p : E n × ℝ ↦ u p.1 p.2)` is twice
continuously differentiable on `Ω_T n l T`. Then for every `x t`, if `(x, t)` belongs to `Interior
n l T`, then `Δ (fun x' ↦ v x' t) x` equals `Δ (fun x' ↦ u x' t) x + 2 * (n : ℝ) * ε`. -/
lemma perturb_laplacian
    {l T ε : ℝ} {u : E n → ℝ → ℝ} {v : E n → ℝ → ℝ}
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ∀ x t, (x, t) ∈ Interior n l T
    → Δ (fun x' ↦ v x' t) x = Δ (fun x' ↦ u x' t) x + 2 * (n : ℝ) * ε := by
  intro x t ht
  rw [hv_def]
  have hc_u : ContDiffAt ℝ 2 (fun x' ↦ u x' t) x := by
    exact (h_smooth.contDiffAt (h_int_nhds n (x, t) ht)).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
  have hc_norm : ContDiffAt ℝ 2 (fun x' ↦ ε * ‖x'‖ ^ 2) x := by
    apply ContDiffAt.mul
    · exact contDiffAt_const
    · exact ContDiffAt.norm_sq ℝ (contDiffAt_id : ContDiffAt ℝ 2 (fun x' : E n ↦ x') x)
  exact (hc_u.laplacian_add hc_norm).trans (by rw [laplacian_norm_sq_smul])

/-- Adding the spatial quadratic perturbation makes the heat operator strictly negative at
interior points. -/
lemma heat_equation_perturbation_ineq_nd
    {l T α ε : ℝ} {u : E n → ℝ → ℝ} {v : E n → ℝ → ℝ}
    (hn : 0 < n) (hα : 0 < α) (hε : 0 < ε)
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_pde : ∀ (x : E n) (t : ℝ), (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ u x t') t = α * Δ (fun x' ↦ u x' t) x) :
    ∀ x t, (x, t) ∈ Interior n l T →
    deriv (fun t' ↦ v x t') t - α * Δ (fun x' ↦ v x' t) x < 0 :=
  fun x t ht_interior ↦ by
    rw [perturb_dt n hv_def x t]
    rw [perturb_laplacian n hv_def h_smooth x t ht_interior]
    rw [h_pde x t ht_interior]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    aesop

/-- If `p.2 ∈ t`, then `fderivWithin ℝ (fun x' ↦ f (x', p.2)) s p.1` equals `(fderivWithin ℝ f (s
×ˢ t) p).comp (ContinuousLinearMap.inl ℝ E ℝ)`. -/
lemma fderivWithin_slice_eq_comp_inl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {t : Set ℝ}
    {f : E × ℝ → F} {p : E × ℝ}
    (h_unique : UniqueDiffWithinAt ℝ s p.1)
    (hp2 : p.2 ∈ t)
    (hf : DifferentiableWithinAt ℝ f (s ×ˢ t) p) :
    fderivWithin ℝ (fun x' ↦ f (x', p.2)) s p.1 =
    (fderivWithin ℝ f (s ×ˢ t) p).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have h_ix_diff : DifferentiableWithinAt ℝ (fun x' ↦ (x', p.2)) s p.1 :=
    differentiableWithinAt_id.prodMk (differentiableWithinAt_const p.2)
  have h_maps : Set.MapsTo (fun x' ↦ (x', p.2)) s (s ×ˢ t) := fun x' hx' ↦ Set.mk_mem_prod hx' hp2
  erw [fderivWithin_comp p.1 hf h_ix_diff h_maps h_unique]
  have h_has : HasFDerivAt (fun x' ↦ (x', p.2)) (ContinuousLinearMap.inl ℝ E ℝ) p.1 := by fun_prop
  rw [h_has.hasFDerivWithinAt.fderivWithin h_unique]

/-- If `x₀ ∈ Ω_spatial_int n l`, then `x₀` belongs to `Ω_spatial n l`. -/
lemma mem_Omega_spatial_of_int {l : ℝ} {x₀ : E n} (hx0_in : x₀ ∈ Ω_spatial_int n l) :
    x₀ ∈ Ω_spatial n l := by
  unfold Ω_spatial_int at hx0_in
  unfold Ω_spatial
  intro i hi
  exact Ioo_subset_Icc_self (hx0_in i hi)

/-- Spatial slices of a `C²` function on the closed cylinder are `C²` inside the cube. -/
private lemma contDiffAt_slice {n : ℕ} {l T t : ℝ} {x : E n} {u : E n → ℝ → ℝ}
    (hx : x ∈ Ω_spatial_int n l) (ht : t ∈ Icc 0 T)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ContDiffAt ℝ 2 (fun x' ↦ u x' t) x :=
  (h_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ hy ↦ ⟨mem_Omega_spatial_of_int n hy, ht⟩).contDiffAt
      ((isOpen_spatial_int n l).mem_nhds hx)

/-- The time derivative, from below at `t = T`, of a `C²` function on the closed cylinder. -/
private lemma hasDerivWithinAt_slice {n : ℕ} {l T t : ℝ} {x : E n} {u : E n → ℝ → ℝ}
    (hx : x ∈ Ω_spatial_int n l) (ht : t ∈ Ioc 0 T)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    HasDerivWithinAt (u x)
      (fderivWithin ℝ (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T) (x, t) (0, 1)) (Iic T) t := by
  have hx' := mem_Omega_spatial_of_int n hx
  have h := (h_smooth.differentiableOn two_ne_zero (x, t)
    ⟨hx', Ioc_subset_Icc_self ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t
    (((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt (s := Icc 0 T))
    fun s hs ↦ ⟨hx', hs⟩
  refine h.mono_of_mem_nhdsWithin ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin] with s h0 hs
    using ⟨le_of_lt h0, hs⟩

/-- Assume `0 < l`, `0 < T`, and `(fun p : E n × ℝ ↦ u p.1 p.2)` is twice continuously
differentiable on `Ω_T n l T`. Then `(fun p : E n × ℝ ↦ fderivWithin ℝ (fun x' ↦ fderivWithin ℝ
(fun y ↦ u y p.2) (Ω_spatial n l) x') (Ω_spatial n l) p.1)` is continuous on `Ω_T n l T`. -/
lemma continuousOn_second_spatial_fderiv {n : ℕ} {l T : ℝ} {u : E n → ℝ → ℝ}
    (hl : 0 < l) (hT : 0 < T)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ContinuousOn (fun p : E n × ℝ ↦
      fderivWithin ℝ (fun x' ↦ fderivWithin ℝ (fun y ↦ u y p.2) (Ω_spatial n l) x') (Ω_spatial n l)
          p.1) (Ω_T n l T) := by
  have h_unique_spatial : UniqueDiffOn ℝ (Ω_spatial n l) := by
    unfold Ω_spatial
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).uniqueDiffOn_preimage_iff.mpr ?_
    apply UniqueDiffOn.pi (𝕜 := ℝ)
    intro i _
    exact uniqueDiffOn_Icc hl
  let u_1 := fun p' : E n × ℝ ↦ fderivWithin ℝ (fun x' ↦ u x' p'.2) (Ω_spatial n l) p'.1
  have h_unique_T : UniqueDiffOn ℝ (Ω_T n l T) := hΩ n hl hT
  let CompL1 := (ContinuousLinearMap.compL ℝ (E n) (E n × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (E n) ℝ)
  have h_u1_eq : Set.EqOn u_1 (fun p' ↦ CompL1 (fderivWithin ℝ (fun p'' : E n × ℝ ↦ u p''.1 p''.2)
      (Ω_T n l T) p')) (Ω_T n l T) := by
    intro p hp
    exact fderivWithin_slice_eq_comp_inl (h_unique_spatial p.1 hp.1) hp.2
        (h_smooth.differentiableOn (by norm_num) p hp)
  have h_fderiv_u_C1 : ContDiffOn ℝ 1 (fun p ↦ fderivWithin ℝ (fun p' : E n × ℝ ↦ u p'.1 p'.2)
      (Ω_T n l T) p) (Ω_T n l T) :=
    h_smooth.fderivWithin h_unique_T (by norm_num)
  have h_u1_C1 : ContDiffOn ℝ 1 u_1 (Ω_T n l T) :=
    (CompL1.contDiff.contDiffOn.comp h_fderiv_u_C1 (Set.mapsTo_univ _ _)).congr h_u1_eq
  let CompL1_u1 : (E n × ℝ →L[ℝ] E n →L[ℝ] ℝ) →L[ℝ] (E n →L[ℝ] E n →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp (E n →L[ℝ] ℝ) (ContinuousLinearMap.inl ℝ (E n) ℝ)
  have h_partial_u1_eq : Set.EqOn (fun p ↦ fderivWithin ℝ (fun x' ↦ u_1 (x', p.2))
      (Ω_spatial n l) p.1)
      (fun p ↦ CompL1_u1 (fderivWithin ℝ u_1 (Ω_T n l T) p)) (Ω_T n l T) := by
    intro p hp
    exact fderivWithin_slice_eq_comp_inl (h_unique_spatial p.1 hp.1) hp.2
        (h_u1_C1.differentiableOn (by norm_num) p hp)
  have h_fderiv_u1_cont : ContinuousOn (fun p ↦ fderivWithin ℝ u_1 (Ω_T n l T) p) (Ω_T n l T) :=
    h_u1_C1.continuousOn_fderivWithin h_unique_T (by norm_num)
  exact (CompL1_u1.continuous.comp_continuousOn h_fderiv_u1_cont).congr h_partial_u1_eq

/-- Continuity, on the closed space-time cube, of the spatial Laplacian relative to the closed
spatial cube (Mathlib's `Δ[s]`, a one-sided notion on the lateral boundary). -/
lemma continuousOn_spatial_laplacian {n : ℕ} {l T : ℝ} {u : E n → ℝ → ℝ} (hl : 0 < l)
    (hT : 0 < T) (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ContinuousOn (fun p : E n × ℝ ↦ (Δ[Ω_spatial n l] (fun x' ↦ u x' p.2)) p.1) (Ω_T n l T) := by
  have h_unique_spatial : UniqueDiffOn ℝ (Ω_spatial n l) := by
    unfold Ω_spatial
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).uniqueDiffOn_preimage_iff.mpr ?_
    apply UniqueDiffOn.pi (𝕜 := ℝ)
    exact fun i a ↦ uniqueDiffOn_Icc hl
  let b := stdOrthonormalBasis ℝ (E n)
  have h_eq : Set.EqOn (fun p : E n × ℝ ↦ ∑ i, fderivWithin ℝ (fun x' ↦
        fderivWithin ℝ (fun y ↦ u y p.2) (Ω_spatial n l) x') (Ω_spatial n l) p.1 (b i) (b i))
      (fun p : E n × ℝ ↦ (Δ[Ω_spatial n l] (fun x' ↦ u x' p.2)) p.1) (Ω_T n l T) := by
    intro p hp
    simp only [laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ h_unique_spatial hp.1,
      iteratedFDerivWithin_two_apply _ h_unique_spatial hp.1, Matrix.cons_val_zero,
      Matrix.cons_val_one, b]
  refine ContinuousOn.congr ?_ h_eq.symm
  refine continuousOn_finsetSum _ fun i _ ↦ ?_
  exact ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
    (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (b i)).continuous).comp_continuousOn
      (continuousOn_second_spatial_fderiv hl hT h_smooth)

/-- Assume `0 < T`, `0 < l`, `x₀ ∈ Ω_spatial_int n l`, and `(fun p : E n × ℝ ↦ u p.1 p.2)` is
twice continuously differentiable on `Ω_T n l T`. Then the map `fun t ↦ Δ (fun x' ↦ u x' t) x₀` is
continuous within `Iic T` at `T`. -/
lemma u_laplacian_continuous {l T : ℝ} {x₀ : E n} {u : E n → ℝ → ℝ}
    (hT : 0 < T) (hl : 0 < l)
    (hx0_in : x₀ ∈ Ω_spatial_int n l)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ContinuousWithinAt (fun t ↦ Δ (fun x' ↦ u x' t) x₀) (Iic T) T := by
  have hx := mem_Omega_spatial_of_int n hx0_in
  have h : ContinuousWithinAt (fun t ↦ (Δ[Ω_spatial n l] (fun x' ↦ u x' t)) x₀) (Icc 0 T) T :=
    ((continuousOn_spatial_laplacian hl hT h_smooth).comp (f := fun t ↦ (x₀, t)) (by fun_prop)
      fun t ht ↦ ⟨hx, ht⟩) T ⟨hT.le, le_rfl⟩
  simp_rw [laplacianWithin_eq_laplacian (interior_spatial n l ▸ hx0_in)] at h
  exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hT)

/-- If `p.1 ∈ s`, then `derivWithin (fun y ↦ f (p.1, y)) t p.2` equals `fderivWithin ℝ f (s ×ˢ t)
p (0, 1)`. -/
lemma derivWithin_slice_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {t : Set ℝ}
    {f : E × ℝ → F} {p : E × ℝ}
    (h_unique : UniqueDiffWithinAt ℝ t p.2)
    (hp1 : p.1 ∈ s)
    (hf : DifferentiableWithinAt ℝ f (s ×ˢ t) p) :
    derivWithin (fun y ↦ f (p.1, y)) t p.2 =
    fderivWithin ℝ f (s ×ˢ t) p (0, 1) := by
  have h_ix_diff : DifferentiableWithinAt ℝ (fun y ↦ (p.1, y)) t p.2 :=
    (differentiableWithinAt_const p.1).prodMk differentiableWithinAt_id
  have h_maps : Set.MapsTo (fun y ↦ (p.1, y)) t (s ×ˢ t) := fun y hy ↦ Set.mk_mem_prod hp1 hy
  unfold derivWithin
  erw [fderivWithin_comp p.2 hf h_ix_diff h_maps h_unique]
  have h_has : HasFDerivAt (fun y ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ E ℝ) p.2 := by fun_prop
  rw [h_has.hasFDerivWithinAt.fderivWithin h_unique]
  rfl

/-- Assume `0 < T`, `0 < l`, `x₀ ∈ Ω_spatial_int n l`, and `(fun p : E n × ℝ ↦ u p.1 p.2)` is
twice continuously differentiable on `Ω_T n l T`. Then the map `fun t ↦ derivWithin (fun s ↦ u x₀
s) (Iic T) t` is continuous within `Iic T` at `T`. -/
lemma u_t_continuous {l T : ℝ} {x₀ : E n} {u : E n → ℝ → ℝ}
    (hT : 0 < T) (hl : 0 < l) (hx0_in : x₀ ∈ Ω_spatial_int n l)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ContinuousWithinAt (fun t ↦ derivWithin (fun s ↦ u x₀ s) (Iic T) t) (Iic T) T := by
  have hG : ContinuousOn (fun t ↦ fderivWithin ℝ (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T) (x₀, t)
      (0, 1)) (Icc 0 T) :=
    ((h_smooth.continuousOn_fderivWithin (hΩ n hl hT) (by norm_num)).comp
      (f := fun t ↦ (x₀, t)) (by fun_prop)
      fun t ht ↦ ⟨mem_Omega_spatial_of_int n hx0_in, ht⟩).clm_apply continuousOn_const
  have h {t : ℝ} (ht : t ∈ Ioc 0 T) := (hasDerivWithinAt_slice hx0_in ht h_smooth).derivWithin
    (uniqueDiffOn_Iic T t ht.2)
  refine ((hG T ⟨hT.le, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE hT)).congr_of_eventuallyEq ?_ (h ⟨hT, le_rfl⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT), self_mem_nhdsWithin] with t h0 ht
    using h ⟨h0, ht⟩

/-- At terminal time the perturbed heat profile satisfies the one-sided heat identity with
correction $-2nαε$. -/
lemma pde_boundary_val {l T α ε : ℝ} {x₀ : E n} {u : E n → ℝ → ℝ}
    (hT : 0 < T) (hl : 0 < l) (hx0_in : x₀ ∈ Ω_spatial_int n l)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_pde : ∀ (x : E n) (t : ℝ), (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ u x t') t = α * Δ (fun x' ↦ u x' t) x) :
    let v := fun x t ↦ u x t + ε * ‖x‖ ^ 2
    derivWithin (fun t ↦ v x₀ t) (Iic T) T - α * Δ (fun x ↦ v x T) x₀ = -2 * (n : ℝ) * α * ε := by
  intro v
  have h_v_t : derivWithin (fun t ↦ v x₀ t) (Iic T) T = derivWithin (fun t ↦ u x₀ t) (Iic T) T :=
    derivWithin_add_const (ε * ‖x₀‖ ^ 2)
  have h_v_lapl : Δ (fun x ↦ v x T) x₀ = Δ (fun x ↦ u x T) x₀ + 2 * (n : ℝ) * ε :=
    ((contDiffAt_slice hx0_in ⟨hT.le, le_rfl⟩ h_smooth).laplacian_add (contDiffAt_const.mul
      (ContDiffAt.norm_sq ℝ contDiffAt_id))).trans
        (congrArg (_ + ·) (laplacian_norm_sq_smul n x₀))
  -- the equation passes to the limit `t → T⁻`
  have h_pde_T : derivWithin (fun t ↦ u x₀ t) (Iic T) T = α * Δ (fun x ↦ u x T) x₀ := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((u_t_continuous n hT hl hx0_in h_smooth).mono Iio_subset_Iic_self).tendsto
      (((u_laplacian_continuous n hT hl hx0_in h_smooth).mono
        Iio_subset_Iic_self).tendsto.const_mul α) ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [derivWithin_of_mem_nhds (Iic_mem_nhds ht.2)]
    exact h_pde x₀ t ⟨hx0_in, ht⟩
  rw [h_v_t, h_v_lapl, h_pde_T]
  ring

/-- A strictly perturbed heat solution cannot attain its space-time maximum at an interior point.
-/
lemma heat_equation_no_interior_max
    {l T α ε : ℝ} {u : E n → ℝ → ℝ} {v : E n → ℝ → ℝ}
    (hα : 0 < α)
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_int_nhds : ∀ p ∈ Interior n l T, Ω_T n l T ∈ 𝓝 p)
    (h_v_pde_ineq : ∀ x t, (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ v x t') t - α * Δ (fun x' ↦ v x' t) x < 0) :
    ∀ x₀ t₀, (x₀, t₀) ∈ Interior n l T → ¬ IsMaxOn (fun p ↦ v p.1 p.2) (Ω_T n l T) (x₀, t₀) := by
  intro x₀ t₀ h_int h_max
  have hc_v : ContDiffAt ℝ 2 (fun p : E n × ℝ ↦ v p.1 p.2) (x₀, t₀) := by
    rw [hv_def]
    exact (h_smooth.contDiffAt (h_int_nhds _ h_int)).add (contDiffAt_const.mul <|
        ContDiffAt.norm_sq ℝ contDiffAt_fst)
  obtain ⟨h1, h2⟩ := Parabolic.laplacian_nonpos_and_deriv_nonneg_of_isMaxOn
    (isOpen_spatial_int n l) h_int.1 (Ioo_subset_Ioc_self h_int.2) (h_max.of_subset (Set.prod_mono
      (fun _ ↦ mem_Omega_spatial_of_int n) Ioc_subset_Icc_self))
    (hc_v.comp x₀ (contDiffAt_id.prodMk contDiffAt_const))
    ((hc_v.comp t₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      two_ne_zero).hasDerivAt.hasDerivWithinAt
  exact (h_v_pde_ineq x₀ t₀ h_int).not_ge
    (sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos hα.le h1).trans h2))

/-- If `p ∈ Ω_T n l T`, then `p` belongs to `S_boundary n l T` or `p` belongs to `Interior n l T`
or `p` belongs to `Top_Edge n l T`. -/
lemma Omega_T_decompose {l T : ℝ} {p : E n × ℝ} (hp : p ∈ Ω_T n l T) :
    p ∈ S_boundary n l T ∨ p ∈ Interior n l T ∨ p ∈ Top_Edge n l T := by
  obtain ⟨x, t⟩ := p
  obtain ⟨hx, ht⟩ := hp
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact Or.inl (Or.inl ⟨hx, rfl⟩)
  by_cases hx_int : x ∈ Ω_spatial_int n l
  · rcases eq_or_lt_of_le ht.2 with rfl | htT
    · exact Or.inr (Or.inr ⟨hx_int, rfl⟩)
    · exact Or.inr (Or.inl ⟨hx_int, ht0, htT⟩)
  · exact Or.inl (Or.inr ⟨⟨subset_closure hx, by rwa [interior_spatial]⟩, ht⟩)

/-- A `C¹` function on `Icc a T`, `a < T`, with a local maximum (relative to `Icc a T`) at the right
endpoint has nonnegative one-sided derivative there. -/
lemma deriv_nonneg_of_isLocalMaxOn_Icc_right_general
    {f : ℝ → ℝ} {a T : ℝ} (haT : a < T)
    (hC1 : ContDiffOn ℝ 1 f (Icc a T))
    (hmax : IsLocalMaxOn f (Icc a T) T) :
    0 ≤ derivWithin f (Icc a T) T := by
  have h := ((hC1.differentiableOn one_ne_zero) T ⟨haT.le, le_rfl⟩).hasDerivWithinAt
  have hT : 𝓝[Icc a T] T = 𝓝[≤] T := nhdsWithin_Icc_eq_nhdsLE haT
  refine (h.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE haT)).nonneg_of_isLocalMaxOn_Iic ?_
  rwa [IsLocalMaxOn, ← hT]

/-- The strictly perturbed heat solution cannot attain its maximum in the spatial interior of the
terminal time slice. -/
lemma heat_equation_no_top_edge_max
    {l T α ε : ℝ} {u v : E n → ℝ → ℝ}
    (hn : 0 < n) (hl : 0 < l)
    (hT : 0 < T) (hα : 0 < α) (hε : 0 < ε)
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_pde : ∀ x t, (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ u x t') t = α * Δ (fun x' ↦ u x' t) x) :
    ∀ x₀, x₀ ∈ Ω_spatial_int n l → ¬ IsMaxOn (fun p ↦ v p.1 p.2) (Ω_T n l T) (x₀, T) := by
  intro x₀ hx₀ hmax
  have hT' : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  have hpde := pde_boundary_val (ε := ε) n hT hl hx₀ h_smooth h_pde
  subst hv_def
  obtain ⟨h1, h2⟩ := Parabolic.laplacian_nonpos_and_deriv_nonneg_of_isMaxOn
    (v := fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (isOpen_spatial_int n l) hx₀ hT' (hmax.of_subset (Set.prod_mono
      (fun _ ↦ mem_Omega_spatial_of_int n) Ioc_subset_Icc_self))
    ((contDiffAt_slice hx₀ ⟨hT.le, le_rfl⟩ h_smooth).add
      (contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)))
    ((hasDerivWithinAt_slice hx₀ hT' h_smooth).add_const
      (ε * ‖x₀‖ ^ 2)).differentiableWithinAt.hasDerivWithinAt
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h3 : 0 < 2 * (n : ℝ) * α * ε := by positivity
  linarith [mul_nonpos_of_nonneg_of_nonpos hα.le h1]

/-- The continuous perturbed heat profile attains its maximum on the initial or lateral boundary
of the cube. -/
lemma max_v_on_S_boundary
  {l T : ℝ} {v : E n → ℝ → ℝ}
  (hT : 0 < T)
  (h_compact : IsCompact (Ω_T n l T))
  (h_nonempty : (Ω_T n l T).Nonempty)
  (h_v_cont : ContinuousOn (fun p : E n × ℝ ↦ v p.1 p.2) (Ω_T n l T))
  (h_no_int : ∀ x₀ t₀, (x₀, t₀) ∈ Interior n l T → ¬ IsMaxOn (fun p ↦ v p.1 p.2)
      (Ω_T n l T) (x₀, t₀))
  (h_no_top : ∀ x₀, x₀ ∈ Ω_spatial_int n l → ¬ IsMaxOn (fun p ↦ v p.1 p.2) (Ω_T n l T) (x₀, T)) :
  ∃ s_max ∈ S_boundary n l T, ∀ p ∈ Ω_T n l T, v p.1 p.2 ≤ v s_max.1 s_max.2 := by
  obtain ⟨⟨x₀, t₀⟩, hp_max_in, hp_max_val⟩ := h_compact.exists_isMaxOn h_nonempty h_v_cont
  rcases Omega_T_decompose n hp_max_in with h_S | h_Int | h_Top
  · exact ⟨(x₀, t₀), h_S, hp_max_val⟩
  · exact False.elim (h_no_int x₀ t₀ h_Int hp_max_val)
  · simp only [Top_Edge, Set.mem_prod, Set.mem_singleton_iff] at h_Top
    rcases h_Top with ⟨hx0_in, rfl⟩
    exact False.elim (h_no_top x₀ hx0_in hp_max_val)

/-- **Maximum principle for the heat equation on a cube.** The supremum on the closed space-time
cylinder equals the supremum on its parabolic boundary. -/
theorem heat_equation_max_principle_cube
    (u : E n → ℝ → ℝ) (hn : 0 < n) (hl : 0 < l) (hT : 0 < T) (hα : 0 < α)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_pde : ∀ x t, (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ u x t') t = α * Δ (fun x' ↦ u x' t) x) :
    sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' (Ω_T n l T)) =
      sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' (S_boundary n l T)) := by
  have _ := hn
  have h_closed : closure (Ω_spatial_int n l) = Ω_spatial n l := by
    refine ((PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).preimage_closure _).symm.trans ?_
    rw [closure_pi_set]
    simp_rw [closure_Ioo hl.ne]
    rfl
  have h_front : frontier (Ω_spatial_int n l) = frontier (Ω_spatial n l) := by
    rw [(isOpen_spatial_int n l).frontier_eq, frontier, interior_spatial, ← h_closed,
      closure_closure]
  have h_bdd : Bornology.IsBounded (Ω_spatial_int n l) :=
    ((PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).isBounded.subset
      fun _ ↦ mem_Omega_spatial_of_int n
  have h_ne : (Ω_spatial_int n l).Nonempty :=
    closure_nonempty_iff.1 (h_closed ▸ ⟨0, fun _ _ ↦ ⟨le_rfl, hl.le⟩⟩)
  obtain ⟨p, hp, hmax⟩ := Parabolic.exists_forall_le_of_deriv_le_mul_laplacian (z := u)
    (z' := fun x t ↦ derivWithin (fun s ↦ u x s) (Iic T) t) (isOpen_spatial_int n l) h_bdd h_ne hT
    hα.le (by rw [h_closed]; exact h_smooth.continuousOn)
    (fun x hx t ht ↦ contDiffAt_slice hx (Ioc_subset_Icc_self ht) h_smooth)
    (fun x hx t ht ↦ (hasDerivWithinAt_slice hx ht
      h_smooth).differentiableWithinAt.hasDerivWithinAt.mono (Iic_subset_Iic.2 ht.2))
    fun x hx t ht ↦ by
      rcases ht.2.eq_or_lt with rfl | htT
      · have h := pde_boundary_val (ε := 0) n hT hl hx h_smooth h_pde
        simp only [zero_mul, add_zero, mul_zero] at h
        exact (sub_eq_zero.1 h).le
      · rw [derivWithin_of_mem_nhds (Iic_mem_nhds htT)]
        exact (h_pde x t ⟨hx, ht.1, htT⟩).le
  rw [h_closed, h_front] at hp
  rw [h_closed] at hmax
  have h_sub : S_boundary n l T ⊆ Ω_T n l T := by
    rintro ⟨x, t⟩ (⟨hx, rfl⟩ | h)
    · exact ⟨hx, le_rfl, hT.le⟩
    · exact ⟨h_closed ▸ frontier_subset_closure (h_front ▸ h.1), h.2⟩
  have h (S : Set (E n × ℝ)) (hpS : p ∈ S) (hS : S ⊆ Ω_T n l T) :
      sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' S) = u p.1 p.2 :=
    IsGreatest.csSup_eq ⟨⟨p, hpS, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax q (hS hq)⟩
  rw [h _ (h_sub hp) subset_rfl, h (S_boundary n l T) hp h_sub]

/-! ## The generalized weak maximum principle on open bounded domains

The declarations below generalize the cube-era theorem above
(`heat_equation_max_principle_cube`, domain `[0,l]^n`) to an arbitrary
nonempty open bounded domain `Ω ⊆ ℝⁿ`, with the parabolic cylinder
`Ω_T = Ω × (0, T]` and parabolic boundary `Γ_T = closure Ω_T \ Ω_T`. -/

/-- The **parabolic cylinder** `Ω_T = Ω × (0, T]` over a spatial domain `Ω`
with time horizon `T` (blueprint `def:parabolic-cylinder`). It contains the
open top edge `Ω × {T}` but neither the bottom `Ω × {0}` nor any lateral
point. -/
def parabolicCylinder (Ω : Set (E n)) (T : ℝ) : Set (E n × ℝ) :=
  Ω ×ˢ Set.Ioc 0 T

/-- The **parabolic boundary** `Γ_T = closure Ω_T \ Ω_T` (blueprint
`def:parabolic-boundary`). For `Ω` open and bounded it decomposes as the
bottom plus the lateral boundary,
`Γ_T = (closure Ω × {0}) ∪ (frontier Ω × [0, T])`; in particular the open
top edge `Ω × {T}` does NOT belong to `Γ_T`. -/
def parabolicBoundary (Ω : Set (E n)) (T : ℝ) : Set (E n × ℝ) :=
  closure (parabolicCylinder n Ω T) \ parabolicCylinder n Ω T

/-- The parabolic boundary of a cylinder over an open set is the union of the initial slice and the
lateral boundary: `Γ_T = (closure Ω × {0}) ∪ (frontier Ω × [0, T])`. -/
lemma parabolicBoundary_eq {Ω : Set (E n)} (hΩ_open : IsOpen Ω) {T : ℝ} (hT : 0 < T) :
    parabolicBoundary n Ω T = (closure Ω ×ˢ {(0 : ℝ)}) ∪ (frontier Ω ×ˢ Icc 0 T) := by
  unfold parabolicBoundary parabolicCylinder
  rw [closure_prod_eq, closure_Ioc hT.ne, hΩ_open.frontier_eq]
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨hx, ht⟩, hnot⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr ⟨⟨hx, fun hxΩ ↦ hnot ⟨hxΩ, ht0, ht.2⟩⟩, ht⟩
  · rintro (⟨hx, rfl⟩ | ⟨⟨hx, hxn⟩, ht⟩)
    · exact ⟨⟨hx, le_rfl, hT.le⟩, fun h ↦ lt_irrefl 0 h.2.1⟩
    · exact ⟨⟨hx, ht⟩, fun h ↦ hxn h.1⟩

/-- Compactness and nonemptiness of the closed parabolic cylinder and of the
parabolic boundary (blueprint `lem:heat-parabolic-compact`). Consequently
every function continuous on `closure Ω_T` attains finite extrema on both
sets. -/
lemma parabolic_compact_nonempty
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {T : ℝ} (hT : 0 < T) :
    IsCompact (closure (parabolicCylinder n Ω T)) ∧
      (closure (parabolicCylinder n Ω T)).Nonempty ∧
      IsCompact (parabolicBoundary n Ω T) ∧
      (parabolicBoundary n Ω T).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have h_comp : IsCompact (closure (parabolicCylinder n Ω T)) := by
    unfold parabolicCylinder
    rw [closure_prod_eq, closure_Ioc hT.ne]
    exact hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have h_mem : (x₀, (0 : ℝ)) ∈ parabolicBoundary n Ω T := by
    rw [parabolicBoundary_eq n hΩ_open hT]
    exact Or.inl ⟨subset_closure hx₀, rfl⟩
  refine ⟨h_comp, ⟨_, h_mem.1⟩, h_comp.of_isClosed_subset ?_ Set.sdiff_subset, ⟨_, h_mem⟩⟩
  rw [parabolicBoundary_eq n hΩ_open hT]
  exact (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)

/-- Three-piece decomposition of the closed parabolic cylinder (blueprint
`lem:heat-parabolic-closure-decompose`): every point of
`closure (Ω × (0, T])` lies in the parabolic boundary
`closure (Ω × (0, T]) \ (Ω × (0, T])`, in the open interior `Ω × (0, T)`,
or on the open top edge `Ω × {T}`. -/
lemma parabolic_closure_decompose
    {n : ℕ} {Ω : Set (E n)} {T : ℝ} :
    closure (Ω ×ˢ Set.Ioc 0 T) ⊆
      (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))
        ∪ Ω ×ˢ Set.Ioo 0 T ∪ Ω ×ˢ ({T} : Set ℝ) := by
  intro p hp
  by_cases hp' : p ∈ Ω ×ˢ Set.Ioc 0 T
  · rcases eq_or_lt_of_le hp'.2.2 with heq | hlt
    · exact Or.inr ⟨hp'.1, heq⟩
    · exact Or.inl (Or.inr ⟨hp'.1, hp'.2.1, hlt⟩)
  · exact Or.inl (Or.inl ⟨hp, hp'⟩)

/-- Attainment of the maximum on the parabolic boundary (blueprint
`lem:heat-parabolic-max-on-boundary`): a function continuous on the closed
cylinder whose maximum is excluded from the open interior and from the open
top edge (the conclusions of `parabolic_no_interior_max_of_slice_regularity` and
`parabolic_no_top_edge_max_of_slice_regularity`) attains its maximum over the closed cylinder at
a point of the parabolic boundary `closure (Ω × (0, T]) \ (Ω × (0, T])`. -/
lemma parabolic_max_on_boundary
    {n : ℕ}
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {T : ℝ} (hT : 0 < T)
    {v : E n → ℝ → ℝ}
    (h_v_cont : ContinuousOn (fun p : E n × ℝ ↦ v p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_no_int : ∀ x₀ t₀, (x₀, t₀) ∈ Ω ×ˢ Set.Ioo 0 T →
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, t₀))
    (h_no_top : ∀ x₀ ∈ Ω,
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, T)) :
    ∃ s ∈ closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T),
      ∀ p ∈ closure (Ω ×ˢ Set.Ioc 0 T), v p.1 p.2 ≤ v s.1 s.2 := by
  obtain ⟨h_cl_comp, h_cl_ne, -, -⟩ :=
    parabolic_compact_nonempty n hΩ_open hΩ_bdd hΩ_ne hT
  have h_cl_comp' : IsCompact (closure (Ω ×ˢ Set.Ioc 0 T)) := h_cl_comp
  have h_cl_ne' : (closure (Ω ×ˢ Set.Ioc 0 T)).Nonempty := h_cl_ne
  obtain ⟨⟨x₀, t₀⟩, hp_in, hp_max⟩ :=
    h_cl_comp'.exists_isMaxOn h_cl_ne' h_v_cont
  rcases parabolic_closure_decompose hp_in with (h_Γ | h_int) | h_top
  · exact ⟨(x₀, t₀), h_Γ, hp_max⟩
  · exact absurd hp_max (h_no_int x₀ t₀ h_int)
  · obtain ⟨hx₀, ht₀⟩ := h_top
    rw [Set.mem_singleton_iff] at ht₀
    subst ht₀
    exact absurd hp_max (h_no_top x₀ hx₀)

end Heat
