import PDE.Basics.Heat.HeatSolutionPropertyND
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Pi


open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval Pointwise

namespace Heat

variable (n : ℕ) (l T α : ℝ)
variable (hl : 0 < l) (hT : 0 < T) (hα : 0 < α)

def Ω_spatial (n : ℕ) (l : ℝ) : Set (E n) :=
  WithLp.ofLp ⁻¹' Set.pi univ (fun _ ↦ Icc 0 l)

def Ω_spatial_int (n : ℕ) (l : ℝ) : Set (E n) :=
  WithLp.ofLp ⁻¹' Set.pi univ (fun _ ↦ Ioo 0 l)

def Ω_T (n : ℕ) (l T : ℝ) : Set (E n × ℝ) :=
  Ω_spatial n l ×ˢ Icc 0 T

def S_boundary (n : ℕ) (l T : ℝ) : Set (E n × ℝ) :=
  (Ω_spatial n l ×ˢ {0}) ∪ (frontier (Ω_spatial n l) ×ˢ Icc 0 T)

def Top_Edge (n : ℕ) (l T : ℝ) : Set (E n × ℝ) :=
  Ω_spatial_int n l ×ˢ {T}

def Interior (n : ℕ) (l T : ℝ) : Set (E n × ℝ) :=
  Ω_spatial_int n l ×ˢ Ioo 0 T

lemma local_max_implies_second_deriv_nonpos
    {f : ℝ → ℝ} {x₀ : ℝ}
    (h_smooth : ContDiffAt ℝ 2 f x₀)
    (h_max : IsLocalMax f x₀) :
    deriv f x₀ = 0 ∧ deriv (deriv f) x₀ ≤ 0 := by
  have h_deriv : deriv f x₀ = 0 :=
    h_max.hasDerivAt_eq_zero (h_smooth.differentiableAt (by exact Ne.symm (NeZero.ne' 2))).hasDerivAt
  refine ⟨h_deriv, le_of_not_gt fun hpos ↦ ne_of_gt hpos ?_⟩
  simpa using (Filter.EventuallyLE.antisymm h_max <|
    isLocalMin_of_deriv_deriv_pos hpos h_deriv h_smooth.continuousAt).deriv.deriv_eq

lemma differentiableAt_gradient_of_contDiffAt (f : E n → ℝ) (x : E n) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x :=
  ((LinearIsometryEquiv.contDiff _).contDiffAt.comp x (ContDiffAt.fderiv (f := fun _ y ↦ f y) (g := fun p ↦ p) (hf.comp (x, x) contDiffAt_snd) contDiffAt_id (by norm_num) : ContDiffAt ℝ 1 _ x)).differentiableAt (by norm_num)

lemma laplacian_eq_sum_deriv
    {f : E n → ℝ} {x₀ : E n}
    (h_smooth : ContDiffAt ℝ 2 f x₀) :
    laplacian f x₀ = ∑ i : Fin n, deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (x₀ + s • (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i (1 : ℝ)))) t) (0 : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h_basis_eq : ∀ i : Fin n, (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i (1 : ℝ)) = b i := fun _ ↦ by aesop
  rw [show laplacian f x₀ = ∑ i : Fin n, ⟪b i, fderiv ℝ (gradient f) x₀ (b i)⟫_ℝ from
    LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient f) x₀) b]
  apply Finset.sum_congr rfl
  intro i _
  rw [h_basis_eq]
  have h_cont : Continuous (fun t : ℝ ↦ x₀ + t • b i) := continuous_const.add (continuous_id.smul continuous_const)
  have h_nhds_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (x₀ + t • b i) := by
    have h_tendsto : Tendsto (fun t : ℝ ↦ x₀ + t • b i) (𝓝 (0 : ℝ)) (𝓝 x₀) := by simpa using h_cont.tendsto (0 : ℝ)
    exact h_tendsto.eventually (h_smooth.eventually (by norm_num) |>.mono fun _ hy ↦ hy.differentiableAt (by norm_num))
  have h_eventually_eq : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun s : ℝ ↦ f (x₀ + s • b i)) t = ⟪gradient f (x₀ + t • b i), b i⟫_ℝ := by
    filter_upwards [h_nhds_diff] with t ht
    have h_path : HasDerivAt (fun s : ℝ ↦ x₀ + s • b i) (b i) t := by
      simpa using HasDerivAt.const_add x₀ (HasDerivAt.smul_const (hasDerivAt_id t) (b i))
    erw [HasDerivAt.deriv (ht.hasFDerivAt.comp_hasDerivAt t h_path)]
    unfold gradient
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [Filter.EventuallyEq.deriv_eq h_eventually_eq]
  have h_grad_diff : DifferentiableAt ℝ (gradient f) x₀ := differentiableAt_gradient_of_contDiffAt n f x₀ h_smooth
  have h_path_deriv : HasDerivAt (fun t : ℝ ↦ x₀ + t • b i) (b i) (0 : ℝ) := by
    simpa using HasDerivAt.const_add x₀ (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (b i))
  have h_grad_diff_eval : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x₀) (x₀ + (0 : ℝ) • b i) := by
    simpa using h_grad_diff.hasFDerivAt
  have h_inner_map : (fun t : ℝ ↦ ⟪gradient f (x₀ + t • b i), b i⟫_ℝ) =
      (InnerProductSpace.toDual ℝ (E n) (b i)) ∘ (fun t : ℝ ↦ gradient f (x₀ + t • b i)) := by
    ext t; rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply]; exact rfl
  have h_chain := HasFDerivAt.comp_hasDerivAt (0 : ℝ) h_grad_diff_eval h_path_deriv
  have h_full_chain := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (InnerProductSpace.toDual ℝ (E n) (b i)).hasFDerivAt h_chain
  erw [h_inner_map, HasDerivAt.deriv h_full_chain]
  exact rfl

/-- **One-dimensional Laplacian through the coordinate chart.** For a
function on `E 1 = EuclideanSpace ℝ (Fin 1)` of the form `x ↦ f (x 0)` with
`f : ℝ → ℝ` twice continuously differentiable at the coordinate `x 0`, the
project Laplacian is the ordinary second derivative of the ℝ-slice:
`Δ (x' ↦ f (x' 0)) x = f'' (x 0)`. Bridge for one-dimensional problems
stated on `E 1` whose data are genuinely functions of the real coordinate. -/
lemma laplacian_comp_coord {f : ℝ → ℝ} {x : E 1}
    (hf : ContDiffAt ℝ 2 f (x 0)) :
    laplacian (fun x' : E 1 ↦ f (x' 0)) x = deriv (deriv f) (x 0) := by
  have hcoord : ContDiff ℝ 2 (fun x' : E 1 ↦ x' 0) := by fun_prop
  have hcomp : ContDiffAt ℝ 2 (fun x' : E 1 ↦ f (x' 0)) x :=
    hf.comp x hcoord.contDiffAt
  rw [laplacian_eq_sum_deriv 1 hcomp, Fin.sum_univ_one]
  have hfun : (fun s : ℝ ↦ f ((x + s • (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        (Pi.single 0 (1 : ℝ))) 0)) = fun s : ℝ ↦ f (x 0 + s) := by
    funext s
    congr 1
    simp
  rw [hfun]
  have hinner : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (x 0 + s)) t)
      = fun t : ℝ ↦ deriv f (x 0 + t) := by
    funext t; exact deriv_comp_const_add f (x 0) t
  rw [hinner]
  simpa using deriv_comp_const_add (deriv f) (x 0) 0

lemma local_max_implies_laplacian_nonpos
    {f : E n → ℝ} {x₀ : E n}
    (h_smooth : ContDiffAt ℝ 2 f x₀)
    (h_max : IsLocalMax f x₀) :
    laplacian f x₀ ≤ 0 := by
  rw [laplacian_eq_sum_deriv n h_smooth]
  apply Finset.sum_nonpos
  intro i _
  let v := (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i (1 : ℝ))
  have h_cont : Continuous (fun (t : ℝ) ↦ x₀ + t • v) := continuous_const.add (continuous_id.smul continuous_const)
  have h_tendsto : Tendsto (fun (t : ℝ) ↦ x₀ + t • v) (𝓝 (0 : ℝ)) (𝓝 x₀) := by simpa using h_cont.tendsto (0 : ℝ)
  have h_slice_max : IsLocalMax (fun (t : ℝ) ↦ f (x₀ + t • v)) (0 : ℝ) :=
    h_tendsto.eventually h_max |>.mono fun t ht ↦ by simpa using ht
  have hg_smooth : ContDiffAt ℝ 2 (fun (t : ℝ) ↦ x₀ + t • v) (0 : ℝ) := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have h_slice_smooth : ContDiffAt ℝ 2 (fun (t : ℝ) ↦ f (x₀ + t • v)) (0 : ℝ) :=
    (show ContDiffAt ℝ 2 f (x₀ + (0 : ℝ) • v) by simpa using h_smooth).comp (0 : ℝ) hg_smooth
  exact (local_max_implies_second_deriv_nonpos h_slice_smooth h_slice_max).2

lemma laplacianWithin_eq_laplacian {u : E n → ℝ} {s : Set (E n)} {x : E n}
    (hx : x ∈ interior s) :
    laplacianWithin u s x = laplacian u x := by
  have hs_nhds : s ∈ 𝓝 x := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  unfold laplacianWithin div_fieldWithin gradientWithin laplacian div_field gradient
  have h_grad_eq : (fun y ↦ (InnerProductSpace.toDual ℝ (E n)).symm (fderivWithin ℝ u s y)) =ᶠ[𝓝 x]
                   (fun y ↦ (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ u y)) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)]
  rw [fderivWithin_of_mem_nhds hs_nhds, Filter.EventuallyEq.fderiv_eq h_grad_eq]

lemma hΩ {l T : ℝ} (hl : 0 < l) (hT : 0 < T) : UniqueDiffOn ℝ (Ω_T n l T) := by
  unfold Ω_T Ω_spatial
  apply UniqueDiffOn.prod
  · refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).uniqueDiffOn_preimage_iff.mpr ?_
    apply UniqueDiffOn.pi
    intro i _
    exact uniqueDiffOn_Icc hl
  · exact uniqueDiffOn_Icc hT

lemma h_int_nhds {l T : ℝ} : ∀ p ∈ Interior n l T, Ω_T n l T ∈ 𝓝 p := by
  intro p hp
  have h_subset : Interior n l T ⊆ Ω_T n l T := by
    unfold Interior Ω_T Ω_spatial_int Ω_spatial
    apply Set.prod_mono
    · exact Set.preimage_mono (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
    · exact Ioo_subset_Icc_self
  have h_open : IsOpen (Interior n l T) := by
    unfold Interior Ω_spatial_int
    apply IsOpen.prod
    · exact IsOpen.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)) (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    · exact isOpen_Ioo
  exact Filter.mem_of_superset (h_open.mem_nhds hp) h_subset

lemma perturb_dt
    {l T ε : ℝ} {u : E n → ℝ → ℝ} {v : E n → ℝ → ℝ}
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2) :
    ∀ x t, (x, t) ∈ Interior n l T
    → deriv (fun t' ↦ v x t') t = deriv (fun t' ↦ u x t') t :=
  fun x t _ ↦ by simp [hv_def]

lemma gradient_add_eventually {f g : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (fun y ↦ gradient (fun z ↦ f z + g z) y) =ᶠ[𝓝 x] (fun y ↦ gradient f y + gradient g y) := by
  filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
  unfold gradient
  erw [fderiv_add (hyf.differentiableAt (by norm_num)) (hyg.differentiableAt (by norm_num)), map_add]

lemma laplacian_add (f g : E n → ℝ) (x : E n)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y ↦ f y + g y) x = laplacian f x + laplacian g x := by
  unfold laplacian div_field
  erw [EventuallyEq.fderiv_eq (gradient_add_eventually n hf hg),
    fderiv_add (differentiableAt_gradient_of_contDiffAt n f x hf) (differentiableAt_gradient_of_contDiffAt n g x hg),
    map_add]

lemma diff_shifted_f (f : E n → ℝ) (hf_smooth : ContDiff ℝ ⊤ f) (y x' : E n) :
  DifferentiableAt ℝ (fun x'' ↦ f (x'' - y)) x' := by
  exact Differentiable.differentiableAt ((hf_smooth.differentiable (by exact WithTop.top_ne_zero)).comp (differentiable_id.sub (differentiable_const y)))

lemma gradient_const_mul (Φ f : E n → ℝ) (hf_smooth : ContDiff ℝ ⊤ f) (y : E n) (x' : E n) :
    gradient (fun x'' ↦ Φ y * f (x'' - y)) x' = Φ y • gradient (fun x'' ↦ f (x'' - y)) x' := by
  simp_rw [← smul_eq_mul]
  unfold gradient
  rw [fderiv_fun_const_smul (diff_shifted_f n f hf_smooth y x') (Φ y)]
  exact map_smul (InnerProductSpace.toDual ℝ (E n)).symm (Φ y) (fderiv ℝ (fun x'' ↦ f (x'' - y)) x')

lemma gradient_const_mul_scalar {c : ℝ} {f : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x) :
    gradient (fun x' ↦ c * f x') x = c • gradient f x := by
  unfold gradient
  rw [fderiv_const_mul]
  exact map_smul (InnerProductSpace.toDual ℝ (E n)).symm c (fderiv ℝ f x)
  · exact hf

lemma gradient_norm_sq (x : E n) :
    gradient (fun x' ↦ ‖x'‖ ^ 2) x = (2 : ℝ) • x := by
  unfold gradient
  rw [show fderiv ℝ (fun x' ↦ ‖x'‖ ^ 2) x = (2 : ℝ) • InnerProductSpace.toDual ℝ (E n) x by
    ext y
    rw [fderiv_norm_sq_apply]
    simp]
  rw [map_smul]
  rw [LinearIsometryEquiv.symm_apply_apply]

lemma fderiv_smul_id {c : ℝ} (x : E n) :
    fderiv ℝ (fun x' : E n ↦ c • x') x = c • ContinuousLinearMap.id ℝ (E n) := by
  have h_diff : DifferentiableAt ℝ (fun x' : E n ↦ x') x := differentiableAt_id
  erw [fderiv_const_smul h_diff c]
  erw [fderiv_id]

lemma trace_id_E :
    LinearMap.trace ℝ (E n) (ContinuousLinearMap.id ℝ (E n)) = n := by
  have h_coe : (ContinuousLinearMap.id ℝ (E n) : E n →ₗ[ℝ] E n) = LinearMap.id := rfl
  rw [h_coe]
  rw [LinearMap.trace_id]
  simp

lemma trace_smul_id {c : ℝ} :
    LinearMap.trace ℝ (E n) (c • ContinuousLinearMap.id ℝ (E n)) = c * (n : ℝ) := by
  rw [← ContinuousLinearMap.toLinearMap_smul]
  erw [LinearMap.map_smul]
  rw [trace_id_E]
  rw [smul_eq_mul]

lemma gradient_norm_sq_smul {ε : ℝ} (x : E n) :
    gradient (fun x' ↦ ε * ‖x'‖ ^ 2) x = (2 * ε) • x := by
  have hd : DifferentiableAt ℝ (fun x' : E n ↦ ‖x'‖ ^ 2) x :=
    DifferentiableAt.norm_sq ℝ (differentiableAt_id : DifferentiableAt ℝ (fun x' : E n ↦ x') x)
  rw [gradient_const_mul_scalar n hd]
  rw [gradient_norm_sq n x]
  simp [smul_smul, mul_comm]

lemma laplacian_norm_sq_smul {ε : ℝ} (x : E n) :
    laplacian (fun x' ↦ ε * ‖x'‖ ^ 2) x = 2 * (n : ℝ) * ε := by
  unfold laplacian div_field
  have h_grad : (fun x' : E n ↦ gradient (fun y ↦ ε * ‖y‖ ^ 2) x') = (fun x' : E n ↦ (2 * ε) • x') := by
    funext x'
    exact gradient_norm_sq_smul n x'
  simp_rw [h_grad]
  have h_fderiv : fderiv ℝ (fun x' : E n ↦ (2 * ε) • x') x = (2 * ε) • ContinuousLinearMap.id ℝ (E n) := by
    exact fderiv_smul_id n x
  rw [h_fderiv]
  erw [trace_smul_id]
  ring

lemma perturb_laplacian
    {l T ε : ℝ} {u : E n → ℝ → ℝ} {v : E n → ℝ → ℝ}
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ∀ x t, (x, t) ∈ Interior n l T
    → laplacian (fun x' ↦ v x' t) x = laplacian (fun x' ↦ u x' t) x + 2 * (n : ℝ) * ε := by
  intro x t ht
  rw [hv_def]
  have hc_u : ContDiffAt ℝ 2 (fun x' ↦ u x' t) x := by
    exact (h_smooth.contDiffAt (h_int_nhds n (x, t) ht)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hc_norm : ContDiffAt ℝ 2 (fun x' ↦ ε * ‖x'‖ ^ 2) x := by
    apply ContDiffAt.mul
    · exact contDiffAt_const
    · exact ContDiffAt.norm_sq ℝ (contDiffAt_id : ContDiffAt ℝ 2 (fun x' : E n ↦ x') x)
  rw [laplacian_add n (fun x' ↦ u x' t) (fun x' ↦ ε * ‖x'‖ ^ 2) x hc_u hc_norm]
  rw [laplacian_norm_sq_smul]

lemma heat_equation_perturbation_ineq_nd
    {l T α ε : ℝ} {u : E n → ℝ → ℝ} {v : E n → ℝ → ℝ}
    (hn : 0 < n) (hα : 0 < α) (hε : 0 < ε)
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_pde : ∀ (x : E n) (t : ℝ), (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ u x t') t = α * laplacian (fun x' ↦ u x' t) x) :
    ∀ x t, (x, t) ∈ Interior n l T →
    deriv (fun t' ↦ v x t') t - α * laplacian (fun x' ↦ v x' t) x < 0 :=
  fun x t ht_interior ↦ by
    rw [perturb_dt n hv_def x t ht_interior]
    rw [perturb_laplacian n hv_def h_smooth x t ht_interior]
    rw [h_pde x t ht_interior]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    aesop

lemma mem_Omega_spatial_of_int {l : ℝ} {x₀ : E n} (hx0_in : x₀ ∈ Ω_spatial_int n l) :
    x₀ ∈ Ω_spatial n l := by
  unfold Ω_spatial_int at hx0_in
  unfold Ω_spatial
  intro i hi
  exact Ioo_subset_Icc_self (hx0_in i hi)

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
  have h_has : HasFDerivAt (fun x' ↦ (x', p.2)) (ContinuousLinearMap.inl ℝ E ℝ) p.1 := by
    have h_eq : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) = ContinuousLinearMap.inl ℝ E ℝ := by ext x <;> rfl
    exact h_eq ▸ HasFDerivAt.prodMk (hasFDerivAt_id p.1) (hasFDerivAt_const p.2 p.1)
  rw [h_has.hasFDerivWithinAt.fderivWithin h_unique]

lemma continuousOn_second_spatial_fderiv {n : ℕ} {l T : ℝ} {u : E n → ℝ → ℝ} (hl : 0 < l) (hT : 0 < T)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ContinuousOn (fun p : E n × ℝ ↦
      fderivWithin ℝ (fun x' ↦ fderivWithin ℝ (fun y ↦ u y p.2) (Ω_spatial n l) x') (Ω_spatial n l) p.1) (Ω_T n l T) := by
  have h_unique_spatial : UniqueDiffOn ℝ (Ω_spatial n l) := by
    unfold Ω_spatial
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).uniqueDiffOn_preimage_iff.mpr ?_
    apply UniqueDiffOn.pi (𝕜 := ℝ)
    intro i _
    exact uniqueDiffOn_Icc hl
  let u_1 := fun p' : E n × ℝ ↦ fderivWithin ℝ (fun x' ↦ u x' p'.2) (Ω_spatial n l) p'.1
  have h_unique_T : UniqueDiffOn ℝ (Ω_T n l T) := hΩ n hl hT
  let CompL1 := (ContinuousLinearMap.compL ℝ (E n) (E n × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ (E n) ℝ)
  have h_u1_eq : Set.EqOn u_1 (fun p' ↦ CompL1 (fderivWithin ℝ (fun p'' : E n × ℝ ↦ u p''.1 p''.2) (Ω_T n l T) p')) (Ω_T n l T) := by
    intro p hp
    exact fderivWithin_slice_eq_comp_inl (h_unique_spatial p.1 hp.1) hp.2 (h_smooth.differentiableOn (by norm_num) p hp)
  have h_fderiv_u_C1 : ContDiffOn ℝ 1 (fun p ↦ fderivWithin ℝ (fun p' : E n × ℝ ↦ u p'.1 p'.2) (Ω_T n l T) p) (Ω_T n l T) :=
    h_smooth.fderivWithin h_unique_T (by norm_num)
  have h_u1_C1 : ContDiffOn ℝ 1 u_1 (Ω_T n l T) :=
    (CompL1.contDiff.contDiffOn.comp h_fderiv_u_C1 (Set.mapsTo_univ _ _)).congr h_u1_eq
  let CompL1_u1 : ((E n × ℝ) →L[ℝ] (E n →L[ℝ] ℝ)) →L[ℝ] (E n →L[ℝ] (E n →L[ℝ] ℝ)) :=
    ContinuousLinearMap.precomp (E n →L[ℝ] ℝ) (ContinuousLinearMap.inl ℝ (E n) ℝ)
  have h_partial_u1_eq : Set.EqOn (fun p ↦ fderivWithin ℝ (fun x' ↦ u_1 (x', p.2)) (Ω_spatial n l) p.1)
      (fun p ↦ CompL1_u1 (fderivWithin ℝ u_1 (Ω_T n l T) p)) (Ω_T n l T) := by
    intro p hp
    exact fderivWithin_slice_eq_comp_inl (h_unique_spatial p.1 hp.1) hp.2 (h_u1_C1.differentiableOn (by norm_num) p hp)
  have h_fderiv_u1_cont : ContinuousOn (fun p ↦ fderivWithin ℝ u_1 (Ω_T n l T) p) (Ω_T n l T) :=
    h_u1_C1.continuousOn_fderivWithin h_unique_T (by norm_num)
  exact (CompL1_u1.continuous.comp_continuousOn h_fderiv_u1_cont).congr h_partial_u1_eq

lemma fderivWithin_clm_comp_of_inv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (L_inv : G →L[ℝ] F) (h_inv : ∀ y, L_inv (L y) = y)
    (f : E → F) (s : Set E) (x : E) (hx : UniqueDiffWithinAt ℝ s x) :
    fderivWithin ℝ (L ∘ f) s x = L.comp (fderivWithin ℝ f s x) := by
  by_cases h_diff : DifferentiableWithinAt ℝ f s x
  · have h_maps : Set.MapsTo f s Set.univ := by exact fun ⦃x⦄ a ↦ trivial
    have h_L_diff : DifferentiableWithinAt ℝ L Set.univ (f x) := L.differentiableAt.differentiableWithinAt
    rw [fderivWithin_comp x h_L_diff h_diff h_maps hx, fderivWithin_univ, ContinuousLinearMap.fderiv]
  · have h_not_diff : ¬ DifferentiableWithinAt ℝ (L ∘ f) s x := by
      intro h
      have h_maps : Set.MapsTo (L ∘ f) s Set.univ := by exact fun ⦃x⦄ a ↦ trivial
      have h_L_inv_diff : DifferentiableWithinAt ℝ L_inv Set.univ (L (f x)) := L_inv.differentiableAt.differentiableWithinAt
      have h_comp := DifferentiableWithinAt.comp x h_L_inv_diff h h_maps
      have h_eq : (L_inv ∘ L ∘ f) = f := by ext y; exact h_inv (f y)
      rw [h_eq] at h_comp
      exact h_diff h_comp
    rw [fderivWithin_zero_of_not_differentiableWithinAt h_diff,
        fderivWithin_zero_of_not_differentiableWithinAt h_not_diff]
    ext; simp

lemma continuousOn_spatial_laplacian {n : ℕ} {l T : ℝ} {u : E n → ℝ → ℝ} (hl : 0 < l) (hT : 0 < T)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ContinuousOn (fun p : E n × ℝ ↦ laplacianWithin (fun x' ↦ u x' p.2) (Ω_spatial n l) p.1) (Ω_T n l T) := by
  unfold laplacianWithin div_fieldWithin
  have h_unique_spatial : UniqueDiffOn ℝ (Ω_spatial n l) := by
    unfold Ω_spatial
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).uniqueDiffOn_preimage_iff.mpr ?_
    apply UniqueDiffOn.pi (𝕜 := ℝ)
    exact fun i a ↦ uniqueDiffOn_Icc hl
  let L := (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap
  let L_inv := (InnerProductSpace.toDual ℝ (E n)).toContinuousLinearMap
  let CompL := ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℝ) (E n) L
  have h_fderiv_grad_eq : Set.EqOn (fun p : E n × ℝ ↦ fderivWithin ℝ (fun x' ↦ gradientWithin (fun y ↦ u y p.2) (Ω_spatial n l) x') (Ω_spatial n l) p.1)
      (fun p ↦ CompL (fderivWithin ℝ (fun x' ↦ fderivWithin ℝ (fun y ↦ u y p.2) (Ω_spatial n l) x') (Ω_spatial n l) p.1)) (Ω_T n l T) := by
    intro p hp
    have h_grad : (fun x' ↦ gradientWithin (fun y ↦ u y p.2) (Ω_spatial n l) x') = L ∘ (fun x' ↦ fderivWithin ℝ (fun y ↦ u y p.2) (Ω_spatial n l) x') := rfl
    simp_rw [h_grad]
    exact fderivWithin_clm_comp_of_inv L L_inv (fun y ↦ (InnerProductSpace.toDual ℝ (E n)).apply_symm_apply y)
      (fun x' ↦ fderivWithin ℝ (fun y ↦ u y p.2) (Ω_spatial n l) x') (Ω_spatial n l) p.1 (h_unique_spatial p.1 hp.1)
  have h_continuous_second_fderiv := continuousOn_second_spatial_fderiv hl hT h_smooth
  have h_continuous_fderiv_grad := (CompL.continuous.comp_continuousOn h_continuous_second_fderiv).congr h_fderiv_grad_eq
  have h_continuous_trace : Continuous (fun (M : E n →L[ℝ] E n) ↦ LinearMap.trace ℝ (E n) M) := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have h_eq : (fun (M : E n →L[ℝ] E n) ↦ LinearMap.trace ℝ (E n) M) = fun M ↦ ∑ i : Fin n, ⟪b i, M (b i)⟫_ℝ := by
      ext M; exact LinearMap.trace_eq_sum_inner (M : E n →ₗ[ℝ] E n) b
    rw [h_eq]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.inner (ContinuousLinearMap.apply ℝ (E n) (b i)).continuous
  exact h_continuous_trace.comp_continuousOn h_continuous_fderiv_grad

lemma u_laplacian_continuous {l T : ℝ} {x₀ : E n} {u : E n → ℝ → ℝ}
    (hT : 0 < T) (hl : 0 < l)
    (hx0_in : x₀ ∈ Ω_spatial_int n l)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ContinuousWithinAt (fun t ↦ laplacian (fun x' ↦ u x' t) x₀) (Iic T) T := by
  have h_int : x₀ ∈ interior (Ω_spatial n l) := by
    have h1 : IsOpen (Ω_spatial_int n l) :=
      IsOpen.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)) (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    have h2 : Ω_spatial_int n l ⊆ Ω_spatial n l := by
      intro y hy i hi
      exact Ioo_subset_Icc_self (hy i hi)
    exact interior_maximal h2 h1 hx0_in
  have h_eq : (fun t ↦ laplacian (fun x' ↦ u x' t) x₀) = (fun t ↦ laplacianWithin (fun x' ↦ u x' t) (Ω_spatial n l) x₀) := by
    funext t
    exact (laplacianWithin_eq_laplacian n h_int).symm
  rw [h_eq]
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin (t := Icc 0 T)
  · have h_cont_lapl := continuousOn_spatial_laplacian hl hT h_smooth
    have h_pt : (x₀, T) ∈ Ω_T n l T := by
      unfold Ω_T
      exact Set.mk_mem_prod (mem_Omega_spatial_of_int n hx0_in) (Set.right_mem_Icc.mpr hT.le)
    have h_comp : ContinuousWithinAt (fun t ↦ (x₀, t)) (Icc 0 T) T :=
      continuousWithinAt_const.prodMk continuousWithinAt_id
    have h_mapsTo : Set.MapsTo (fun t ↦ (x₀, t)) (Icc 0 T) (Ω_T n l T) := by
      intro t ht
      unfold Ω_T
      exact Set.mk_mem_prod (mem_Omega_spatial_of_int n hx0_in) ht
    change ContinuousWithinAt ((fun p : E n × ℝ ↦ laplacianWithin (fun x' ↦ u x' p.2) (Ω_spatial n l) p.1) ∘ (fun t ↦ (x₀, t))) (Icc 0 T) T
    exact ContinuousWithinAt.comp (h_cont_lapl (x₀, T) h_pt) h_comp h_mapsTo
  · exact Icc_mem_nhdsLE hT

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
  have h_has : HasFDerivAt (fun y ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ E ℝ) p.2 := by
    have h_eq : (0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.inr ℝ E ℝ := by ext <;> rfl
    exact h_eq ▸ HasFDerivAt.prodMk (hasFDerivAt_const p.1 p.2) (hasFDerivAt_id p.2)
  rw [h_has.hasFDerivWithinAt.fderivWithin h_unique]
  rfl

lemma u_t_continuous {l T : ℝ} {x₀ : E n} {u : E n → ℝ → ℝ}
    (hT : 0 < T) (hl : 0 < l) (hx0_in : x₀ ∈ Ω_spatial_int n l)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T)) :
    ContinuousWithinAt (fun t ↦ derivWithin (fun s ↦ u x₀ s) (Iic T) t) (Iic T) T := by
  have h_nhds_eq : 𝓝[Iic T] T = 𝓝[Icc 0 T] T := by
    have hs : Ici (0 : ℝ) ∈ 𝓝 T := mem_of_superset (Ioi_mem_nhds hT) fun x (hx : 0 < x) ↦ (le_of_lt hx : 0 ≤ x)
    rw [← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hs)]
    congr 1
  have h_deriv_eq_Ioc : ∀ t ∈ Ioc 0 T, derivWithin (fun s ↦ u x₀ s) (Iic T) t = derivWithin (fun s ↦ u x₀ s) (Icc 0 T) t := fun t ht ↦ by
    rw [← derivWithin_inter (mem_of_superset (Ioi_mem_nhds ht.1) Ioi_subset_Ici_self)]
    congr 1
    exact inter_comm (Iic T) (Ici 0)
  have h_deriv_eq : ∀ t ∈ Icc 0 T, derivWithin (fun s ↦ u x₀ s) (Icc 0 T) t =
      (fderivWithin ℝ (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T) (x₀, t)) (0, 1) := fun t ht ↦ by
    exact derivWithin_slice_eq (uniqueDiffOn_Icc hT t ht) (mem_Omega_spatial_of_int n hx0_in)
      (h_smooth.differentiableOn (by norm_num) (x₀, t) (Set.mk_mem_prod (mem_Omega_spatial_of_int n hx0_in) ht))
  have h_F_cont : ContinuousOn (fun p ↦ fderivWithin ℝ (fun p' : E n × ℝ ↦ u p'.1 p'.2) (Ω_T n l T) p) (Ω_T n l T) :=
    h_smooth.continuousOn_fderivWithin (hΩ n hl hT) (by norm_num)
  have h_H_cont : ContinuousOn (fun t ↦ (fderivWithin ℝ (fun p' : E n × ℝ ↦ u p'.1 p'.2) (Ω_T n l T) (x₀, t)) (0, 1)) (Icc 0 T) := by
    let eval_map : (E n × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
    exact eval_map.continuous.comp_continuousOn (h_F_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ Set.mk_mem_prod (mem_Omega_spatial_of_int n hx0_in) ht))
  have h_Ioc_nhds : Ioc 0 T ∈ 𝓝[Icc 0 T] T := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Ioi 0, Ioi_mem_nhds hT, fun _ hx ↦ ⟨hx.1, hx.2.2⟩⟩
  have h_eventually_eq : (fun t ↦ derivWithin (fun s ↦ u x₀ s) (Iic T) t) =ᶠ[𝓝[Icc 0 T] T] (fun t ↦ (fderivWithin ℝ (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T) (x₀, t)) (0, 1)) := by
    apply EventuallyEq.trans
    · exact Eventually.mono h_Ioc_nhds h_deriv_eq_Ioc
    · exact Eventually.mono self_mem_nhdsWithin h_deriv_eq
  have h_cont_Icc : ContinuousWithinAt (fun t ↦ (fderivWithin ℝ (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T) (x₀, t)) (0, 1)) (Icc 0 T) T :=
    h_H_cont T ⟨hT.le, le_rfl⟩
  have h_eq_at_T : derivWithin (fun s ↦ u x₀ s) (Iic T) T = (fderivWithin ℝ (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T) (x₀, T)) (0, 1) := by
    rw [h_deriv_eq_Ioc T ⟨hT, le_rfl⟩, h_deriv_eq T ⟨hT.le, le_rfl⟩]
  have h_res := h_cont_Icc.congr_of_eventuallyEq h_eventually_eq h_eq_at_T
  unfold ContinuousWithinAt at h_res ⊢
  rw [h_nhds_eq]
  exact h_res

lemma pde_boundary_val {l T α ε : ℝ} {x₀ : E n} {u : E n → ℝ → ℝ}
    (hT : 0 < T) (hl : 0 < l) (hx0_in : x₀ ∈ Ω_spatial_int n l)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_pde : ∀ (x : E n) (t : ℝ), (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ u x t') t = α * laplacian (fun x' ↦ u x' t) x) :
    let v := fun x t ↦ u x t + ε * ‖x‖ ^ 2
    derivWithin (fun t ↦ v x₀ t) (Iic T) T - α * laplacian (fun x ↦ v x T) x₀ = -2 * (n : ℝ) * α * ε := by
  intro v
  have h_v_t : derivWithin (fun t ↦ v x₀ t) (Iic T) T = derivWithin (fun t ↦ u x₀ t) (Iic T) T :=
    derivWithin_add_const (ε * ‖x₀‖ ^ 2)
  have h_v_lapl : laplacian (fun x ↦ v x T) x₀ = laplacian (fun x ↦ u x T) x₀ + 2 * (n : ℝ) * ε := by
    change laplacian (fun x ↦ u x T + ε * ‖x‖ ^ 2) x₀ = _
    have h_open_int : IsOpen (Ω_spatial_int n l) :=
      IsOpen.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)) (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    have h_nhds : Ω_spatial_int n l ∈ 𝓝 x₀ := h_open_int.mem_nhds hx0_in
    have hc_u : ContDiffAt ℝ 2 (fun x' ↦ u x' T) x₀ := (h_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x' hx' ↦ ⟨mem_Omega_spatial_of_int n hx', hT.le, le_rfl⟩)).contDiffAt h_nhds
    have hc_norm : ContDiffAt ℝ 2 (fun x' ↦ ε * ‖x'‖ ^ 2) x₀ :=
      contDiffAt_const.mul <| ContDiffAt.norm_sq ℝ contDiffAt_id
    rw [laplacian_add n _ _ x₀ hc_u hc_norm, laplacian_norm_sq_smul]
  have h_pde_T : derivWithin (fun t ↦ u x₀ t) (Iic T) T = α * laplacian (fun x ↦ u x T) x₀ := by
    have h_lhs_cont : ContinuousWithinAt (fun t ↦ derivWithin (fun t' ↦ u x₀ t') (Iic T) t) (Iio T) T :=
      (u_t_continuous n hT hl hx0_in h_smooth).mono Iio_subset_Iic_self
    have h_rhs_cont : ContinuousWithinAt (fun t ↦ α * laplacian (fun x ↦ u x t) x₀) (Iio T) T :=
      (continuousWithinAt_const.mul (u_laplacian_continuous n hT hl hx0_in h_smooth)).mono Iio_subset_Iic_self
    have h_ev_eq : (fun t ↦ derivWithin (fun t' ↦ u x₀ t') (Iic T) t) =ᶠ[𝓝[<] T] (fun t ↦ α * laplacian (fun x ↦ u x t) x₀) := by
      filter_upwards [Ioo_mem_nhdsLT_of_mem (Set.right_mem_Ioc.mpr hT)] with t ht
      rw [derivWithin_of_mem_nhds (Iic_mem_nhds ht.2)]
      exact h_pde x₀ t ⟨hx0_in, ht⟩
    have h_ne_bot : NeBot (𝓝[<] T) := nhdsWithin_Iio_neBot (by exact Preorder.le_refl T)
    exact tendsto_nhds_unique h_lhs_cont.tendsto (h_rhs_cont.tendsto.congr' (by exact id (EventuallyEq.symm h_ev_eq)))
  rw [h_v_t, h_v_lapl, h_pde_T]
  ring

lemma heat_equation_no_interior_max
    {l T α ε : ℝ} {u : E n → ℝ → ℝ} {v : E n → ℝ → ℝ}
    (hα : 0 < α)
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_int_nhds : ∀ p ∈ Interior n l T, Ω_T n l T ∈ 𝓝 p)
    (h_v_pde_ineq : ∀ x t, (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ v x t') t - α * laplacian (fun x' ↦ v x' t) x < 0) :
    ∀ x₀ t₀, (x₀, t₀) ∈ Interior n l T → ¬ IsMaxOn (fun p ↦ v p.1 p.2) (Ω_T n l T) (x₀, t₀) := by
  intro x₀ t₀ h_int h_max
  have h_local_max : IsLocalMax (fun p ↦ v p.1 p.2) (x₀, t₀) := h_max.isLocalMax (h_int_nhds _ h_int)
  have hc_v : ContDiffAt ℝ 2 (fun p : E n × ℝ ↦ v p.1 p.2) (x₀, t₀) := by
    rw [hv_def]
    exact (h_smooth.contDiffAt (h_int_nhds _ h_int)).add (contDiffAt_const.mul <| ContDiffAt.norm_sq ℝ contDiffAt_fst)
  have h_v_t_zero : deriv (fun t' ↦ v x₀ t') t₀ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero
      (h_local_max.comp_of_tendsto (g := fun t' ↦ (x₀, t')) ((continuous_const.prodMk continuous_id).tendsto t₀))
      ((hc_v.comp t₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)).hasDerivAt
  have h_v_lapl_nonpos : laplacian (fun x' ↦ v x' t₀) x₀ ≤ 0 :=
    local_max_implies_laplacian_nonpos n (hc_v.comp x₀ (contDiffAt_id.prodMk contDiffAt_const))
      (h_local_max.comp_of_tendsto (g := fun x' ↦ (x', t₀)) ((continuous_id.prodMk continuous_const).tendsto x₀))
  have h_ineq := h_v_pde_ineq x₀ t₀ h_int
  rw [h_v_t_zero] at h_ineq
  nlinarith

lemma Omega_T_decompose {l T : ℝ} {p : E n × ℝ} (hp : p ∈ Ω_T n l T) :
    p ∈ S_boundary n l T ∨ p ∈ Interior n l T ∨ p ∈ Top_Edge n l T := by
  obtain ⟨x, t⟩ := p
  simp only [Ω_T, S_boundary, Interior, Top_Edge, Set.mem_prod,
    Set.mem_union, Set.mem_singleton_iff] at hp ⊢
  rcases hp with ⟨hx, ht⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact Or.inl (Or.inl ⟨hx, rfl⟩)
  by_cases hx_int : x ∈ Ω_spatial_int n l
  · rcases eq_or_lt_of_le ht.2 with rfl | htT
    · exact Or.inr (Or.inr ⟨hx_int, rfl⟩)
    · exact Or.inr (Or.inl ⟨hx_int, ⟨ht0, htT⟩⟩)
  · apply Or.inl; apply Or.inr
    refine ⟨?_, ht⟩
    change x ∈ closure (Ω_spatial n l) \ interior (Ω_spatial n l)
    have h_int_eq : interior (Ω_spatial n l) = Ω_spatial_int n l := by
      unfold Ω_spatial Ω_spatial_int
      have h_homeo := (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).preimage_interior (Set.pi univ (fun _ ↦ Icc 0 l))
      exact h_homeo.symm.trans (by
        rw [interior_pi_set]
        · simp_rw [interior_Icc]
          exact preimage_congr (congrFun rfl)
        · exact Set.finite_univ
      )
    rw [h_int_eq]
    exact ⟨subset_closure hx, hx_int⟩

lemma deriv_nonneg_of_isLocalMaxOn_Icc_right_S
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hC1 : ContDiffOn ℝ 1 f (Icc 0 T))
    (hmax : IsLocalMaxOn f (Icc 0 T) T) :
    0 ≤ derivWithin f (Icc 0 T) T := by
  have hy : (-T : ℝ) ∈ posTangentConeAt (Icc 0 T) T := by
    apply mem_posTangentConeAt_of_segment_subset
    rintro _ ⟨c, d, hc, hd, hsum, rfl⟩
    exact ⟨by simp only [smul_eq_mul]; nlinarith, by simp only [smul_eq_mul]; nlinarith⟩
  have h_eq : fderivWithin ℝ f (Icc 0 T) T (-T) = derivWithin f (Icc 0 T) T * -T := by
    rw [show (-T : ℝ) = -T • (1 : ℝ) by simp, map_smul]
    simp [fderivWithin_derivWithin, mul_comm]
  have hnonpos := hmax.hasFDerivWithinAt_nonpos ((hC1 T ⟨hT.le, le_rfl⟩).differentiableWithinAt (by
  exact
    Ne.symm (zero_ne_one' (WithTop ℕ∞)))).hasFDerivWithinAt hy
  rw [h_eq] at hnonpos
  nlinarith

lemma heat_equation_no_top_edge_max
    {l T α ε : ℝ} {u v : E n → ℝ → ℝ}
    (hn : 0 < n) (hl : 0 < l)
    (hT : 0 < T) (hα : 0 < α) (hε : 0 < ε)
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_pde : ∀ x t, (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ u x t') t = α * laplacian (fun x' ↦ u x' t) x) :
    ∀ x₀, x₀ ∈ Ω_spatial_int n l → ¬ IsMaxOn (fun p ↦ v p.1 p.2) (Ω_T n l T) (x₀, T) := by
  intro x₀ hx0_int hmax
  subst hv_def
  have h_open_int : IsOpen (Ω_spatial_int n l) :=
    IsOpen.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)) (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have h_nhds : Ω_spatial_int n l ∈ 𝓝 x₀ := h_open_int.mem_nhds hx0_int
  have h_vxx_le : laplacian (fun x ↦ u x T + ε * ‖x‖ ^ 2) x₀ ≤ 0 := by
    have h_map : Set.MapsTo (fun x' ↦ (x', T)) (Ω_spatial_int n l) (Ω_T n l T) := fun x' hx' ↦ Set.mk_mem_prod (mem_Omega_spatial_of_int n hx') (Set.right_mem_Icc.mpr hT.le)
    have hc_u : ContDiffAt ℝ 2 (fun x' ↦ u x' T) x₀ := (h_smooth.comp (f := fun x' ↦ (x', T))
      (contDiff_id.prodMk contDiff_const).contDiffOn h_map).contDiffAt h_nhds
    have hc_v : ContDiffAt ℝ 2 (fun x ↦ u x T + ε * ‖x‖ ^ 2) x₀ := hc_u.add (contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id))
    have h_max_x : IsLocalMax (fun x ↦ u x T + ε * ‖x‖ ^ 2) x₀ :=
      (isMaxOn_iff.2 fun x hx ↦ isMaxOn_iff.1 hmax (x, T) (Set.mk_mem_prod
        (mem_Omega_spatial_of_int n hx) (Set.right_mem_Icc.mpr hT.le))).isLocalMax h_nhds
    exact local_max_implies_laplacian_nonpos n hc_v h_max_x
  have h_vt_ge : 0 ≤ derivWithin (fun t ↦ u x₀ t + ε * ‖x₀‖ ^ 2) (Iic T) T := by
    erw [derivWithin_congr_set' T (eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)) fun y hy ↦ (Iff.intro (fun (h : y ∈ Iic T) ↦ And.intro (le_of_lt hy) h) (fun (h : y ∈ Icc 0 T) ↦ h.2)))]
    apply deriv_nonneg_of_isLocalMaxOn_Icc_right_S hT
    · have h_map_t : Set.MapsTo (fun t ↦ (x₀, t)) (Icc 0 T) (Ω_T n l T) := fun t ht ↦ Set.mk_mem_prod (mem_Omega_spatial_of_int n hx0_int) ht
      exact ((h_smooth.comp (f := fun t ↦ (x₀, t)) (contDiff_const.prodMk contDiff_id).contDiffOn h_map_t).of_le (by norm_num)).add contDiffOn_const
    · exact eventually_of_mem self_mem_nhdsWithin fun t ht ↦ isMaxOn_iff.1 hmax (x₀, t)
        (Set.mk_mem_prod (mem_Omega_spatial_of_int n hx0_int) ht)
  have hpde_eq := pde_boundary_val (ε := ε) n hT hl hx0_int h_smooth h_pde
  change derivWithin (fun t ↦ u x₀ t + ε * ‖x₀‖ ^ 2) (Iic T) T - α * laplacian (fun x ↦ u x T + ε * ‖x‖ ^ 2) x₀ = -2 * (n : ℝ) * α * ε at hpde_eq
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_rhs_neg : -2 * (n : ℝ) * α * ε < 0 := by
    have h_pos : 0 < 2 * (n : ℝ) * α * ε := by positivity
    linarith
  nlinarith

lemma max_v_on_S_boundary
  {l T : ℝ} {v : E n → ℝ → ℝ}
  (hT : 0 < T)
  (h_compact : IsCompact (Ω_T n l T))
  (h_nonempty : (Ω_T n l T).Nonempty)
  (h_v_cont : ContinuousOn (fun p : E n × ℝ ↦ v p.1 p.2) (Ω_T n l T))
  (h_no_int : ∀ x₀ t₀, (x₀, t₀) ∈ Interior n l T → ¬ IsMaxOn (fun p ↦ v p.1 p.2) (Ω_T n l T) (x₀, t₀))
  (h_no_top : ∀ x₀, x₀ ∈ Ω_spatial_int n l → ¬ IsMaxOn (fun p ↦ v p.1 p.2) (Ω_T n l T) (x₀, T)) :
  ∃ s_max ∈ S_boundary n l T, ∀ p ∈ Ω_T n l T, v p.1 p.2 ≤ v s_max.1 s_max.2 := by
  obtain ⟨⟨x₀, t₀⟩, hp_max_in, hp_max_val⟩ := h_compact.exists_isMaxOn h_nonempty h_v_cont
  rcases Omega_T_decompose n hp_max_in with h_S | h_Int | h_Top
  · exact ⟨(x₀, t₀), h_S, hp_max_val⟩
  · exact False.elim (h_no_int x₀ t₀ h_Int hp_max_val)
  · simp only [Top_Edge, Set.mem_prod, Set.mem_singleton_iff] at h_Top
    rcases h_Top with ⟨hx0_in, rfl⟩
    exact False.elim (h_no_top x₀ hx0_in hp_max_val)

theorem heat_equation_max_principle_cube
    (u : E n → ℝ → ℝ) (hn : 0 < n) (hl : 0 < l) (hT : 0 < T) (hα : 0 < α)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω_T n l T))
    (h_pde : ∀ x t, (x, t) ∈ Interior n l T →
      deriv (fun t' ↦ u x t') t = α * laplacian (fun x' ↦ u x' t) x) :
    sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' (Ω_T n l T)) =
      sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' (S_boundary n l T)) := by
  have h_closed : IsClosed (Ω_spatial n l) :=
    IsClosed.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)) (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
  have h_sub : S_boundary n l T ⊆ Ω_T n l T := by
    rintro ⟨x, t⟩ (⟨hx, rfl⟩ | h)
    · exact ⟨hx, le_rfl, hT.le⟩
    · exact ⟨h_closed.closure_eq ▸ frontier_subset_closure h.1, h.2⟩
  have h_zero_in : (0 : E n) ∈ Ω_spatial n l := fun _ _ ↦ ⟨le_rfl, hl.le⟩
  have h_ne : (Ω_T n l T).Nonempty := ⟨(0, 0), h_zero_in, le_rfl, hT.le⟩
  have h_Sne : (S_boundary n l T).Nonempty := ⟨(0, 0), Or.inl ⟨h_zero_in, rfl⟩⟩
  have h_comp_spatial : IsCompact (Ω_spatial n l) :=
    (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have h_comp_front : IsCompact (frontier (Ω_spatial n l)) :=
    h_comp_spatial.of_isClosed_subset isClosed_frontier (fun _ hx ↦ h_closed.closure_eq ▸ frontier_subset_closure hx)
  have h_comp_T : IsCompact (Ω_T n l T) := h_comp_spatial.prod isCompact_Icc
  have h_Scomp : IsCompact (S_boundary n l T) :=
    (h_comp_spatial.prod isCompact_singleton).union (h_comp_front.prod isCompact_Icc)
  have h_Sbdd : BddAbove ((fun p : E n × ℝ ↦ u p.1 p.2) '' S_boundary n l T) :=
    (h_Scomp.image_of_continuousOn (h_smooth.continuousOn.mono h_sub)).bddAbove
  refine le_antisymm ?_ (csSup_le (h_Sne.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    exact le_csSup (h_comp_T.image_of_continuousOn h_smooth.continuousOn).bddAbove ⟨p, h_sub hp, rfl⟩)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let M := max (1 : ℝ) (sSup ((fun x : E n ↦ ‖x‖ ^ 2) '' Ω_spatial n l))
  have hM_pos : 0 < M := lt_max_iff.mpr (Or.inl zero_lt_one)
  let ε := δ / M
  have hε : 0 < ε := div_pos hδ hM_pos
  have h_norm_sq_le : ∀ x ∈ Ω_spatial n l, ‖x‖ ^ 2 ≤ M := fun x hx ↦
    (le_csSup (h_comp_spatial.image_of_continuousOn (continuous_norm.pow 2).continuousOn).bddAbove (Set.mem_image_of_mem _ hx)).trans (le_max_right 1 _)
  let v := fun x t ↦ u x t + ε * ‖x‖ ^ 2
  have hc_v_term : ContinuousOn (fun p : E n × ℝ ↦ ε * ‖p.1‖ ^ 2) (Ω_T n l T) :=
    (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)).continuousOn
  obtain ⟨s, hs_in, hs_val⟩ := max_v_on_S_boundary n (v := v) hT h_comp_T h_ne
    (h_smooth.continuousOn.add hc_v_term)
    (heat_equation_no_interior_max (ε := ε) (u := u) (v := v) n hα rfl h_smooth (h_int_nhds n) <| heat_equation_perturbation_ineq_nd n hn hα hε rfl h_smooth h_pde)
    (heat_equation_no_top_edge_max (ε := ε) (u := u) (v := v) n hn hl hT hα hε rfl h_smooth h_pde)
  refine csSup_le (h_ne.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    calc u p.1 p.2
      _ ≤ v p.1 p.2 := le_add_of_nonneg_right (by positivity)
      _ ≤ v s.1 s.2 := hs_val p hp
      _ = u s.1 s.2 + ε * ‖s.1‖ ^ 2 := rfl
      _ ≤ sSup ((fun p ↦ u p.1 p.2) '' S_boundary n l T) + ε * M :=
            add_le_add (le_csSup h_Sbdd ⟨s, hs_in, rfl⟩) (mul_le_mul_of_nonneg_left (h_norm_sq_le s.1 (h_sub hs_in).1) hε.le)
      _ = sSup ((fun p ↦ u p.1 p.2) '' S_boundary n l T) + δ := by
            rw [div_mul_cancel₀ δ hM_pos.ne']

/-! ## The generalized weak maximum principle on open bounded domains

The declarations below generalize the cube-era theorem above
(`heat_equation_max_principle_cube`, domain `[0,l]^n`) to an arbitrary
nonempty open bounded domain `Ω ⊆ ℝⁿ`, with the parabolic cylinder
`Ω_T = Ω × (0, T]` and parabolic boundary `Γ_T = closure Ω_T \ Ω_T`,
following blueprint chapter `PDE_Basics_Heat_HeatMaximumPrincipleND.tex`. -/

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

/- Planner strategy (blueprint `lem:heat-parabolic-compact`):
   * `closure (Ω ×ˢ Ioc 0 T) = closure Ω ×ˢ Icc 0 T` via `closure_prod_eq`
     (verified) and `closure_Ioc` (needs `0 ≠ T`, i.e. `hT.ne`).
   * `closure Ω` is compact: `Metric.isCompact_of_isClosed_isBounded`
     (verified name) fed by `isClosed_closure` and `hΩ_bdd.closure`
     (`Bornology.IsBounded.closure`, verified); then the closure of the
     cylinder is compact via `IsCompact.prod` with `isCompact_Icc`.
   * Nonemptiness of the closure: `(x₀, 0)` or `(x₀, T)` with `x₀ ∈ Ω`.
   * `parabolicBoundary` is compact: it is a closed subset of the compact
     closure — closed because it is `closure \ (open ×ˢ Ioc)`… careful:
     `Ioc 0 T` is not open, so `parabolicCylinder` is not open in `E n × ℝ`.
     Instead use the explicit decomposition
     `Γ_T = (closure Ω ×ˢ {0}) ∪ (frontier Ω ×ˢ Icc 0 T)` (prove it as an
     inline `have` via `Set.ext`, splitting on `t = 0`, `x ∈ Ω`), each piece
     closed (product of closed sets), then
     `IsCompact.of_isClosed_subset` from the compact closure. Alternatively
     avoid the decomposition: `Γ_T` is compact iff closed-in-compact, and
     `Γ_T = closure Ω_T ∩ (Ω ×ˢ Ioc 0 T)ᶜ` — but the complement is not
     closed, so the decomposition route is the robust one.
   * Nonemptiness of the boundary: `(x₀, 0)` with `x₀ ∈ Ω` lies in the
     closure (bottom face) but not in `Ω ×ˢ Ioc 0 T` (since `0 ∉ Ioc 0 T`,
     `lt_irrefl`).
   * The cube proof of `heat_equation_max_principle_cube` (the block of
     `have`s starting at `h_closed`/`h_comp_spatial`) proves the analogous
     compactness/nonemptiness facts inline — imitate it. -/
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
  have h_cl_eq : closure (parabolicCylinder n Ω T) = closure Ω ×ˢ Icc 0 T := by
    unfold parabolicCylinder
    rw [closure_prod_eq, closure_Ioc hT.ne]
  have h_cl_comp : IsCompact (closure (parabolicCylinder n Ω T)) := by
    rw [h_cl_eq]
    exact hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have h_bot : (x₀, (0 : ℝ)) ∈ closure (parabolicCylinder n Ω T) := by
    rw [h_cl_eq]
    exact ⟨subset_closure hx₀, le_rfl, hT.le⟩
  have h_bot_not : (x₀, (0 : ℝ)) ∉ parabolicCylinder n Ω T := fun h ↦ lt_irrefl 0 h.2.1
  -- the closed decomposition Γ_T = (closure Ω × {0}) ∪ (frontier Ω × [0,T])
  have h_Γ_eq : parabolicBoundary n Ω T =
      (closure Ω ×ˢ {(0 : ℝ)}) ∪ (frontier Ω ×ˢ Icc 0 T) := by
    unfold parabolicBoundary
    rw [h_cl_eq]
    ext ⟨x, t⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_Icc, Set.mem_Ioc, parabolicCylinder, hΩ_open.frontier_eq]
    constructor
    · rintro ⟨⟨hx, ht0, htT⟩, hnot⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr ⟨⟨hx, fun hxΩ ↦ hnot ⟨hxΩ, ht0', htT⟩⟩, ht0, htT⟩
    · rintro (⟨hx, rfl⟩ | ⟨⟨hx, hxn⟩, ht⟩)
      · exact ⟨⟨hx, le_rfl, hT.le⟩, fun h ↦ lt_irrefl 0 h.2.1⟩
      · exact ⟨⟨hx, ht⟩, fun h ↦ hxn h.1⟩
  have h_Γ_closed : IsClosed (parabolicBoundary n Ω T) := by
    rw [h_Γ_eq]
    exact (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)
  have h_Γ_sub : parabolicBoundary n Ω T ⊆ closure (parabolicCylinder n Ω T) :=
    fun p hp ↦ hp.1
  exact ⟨h_cl_comp, ⟨_, h_bot⟩, h_cl_comp.of_isClosed_subset h_Γ_closed h_Γ_sub,
    ⟨(x₀, 0), h_bot, h_bot_not⟩⟩

/- Planner strategy (blueprint `lem:heat-parabolic-perturbation-ineq`):
   Mirror the cube's `heat_equation_perturbation_ineq_nd` above.
   * Time derivative: the summand `ε * ‖x‖ ^ 2` is t-independent, so
     `derivWithin (fun t' ↦ v x t') (Iic T) t = derivWithin (fun t' ↦ u x t') (Iic T) t`
     via `derivWithin_add_const` (verified — already used in
     `pde_boundary_val` above, line `h_v_t`).
   * Laplacian: `laplacian (fun x' ↦ v x' t) x = laplacian (fun x' ↦ u x' t) x + 2 * n * ε`
     via the local `laplacian_add` + `laplacian_norm_sq_smul` (both proved
     above; they carry over UNCHANGED — stated at a point of `ℝⁿ`).
     `ContDiffAt ℝ 2 (fun x' ↦ u x' t) x` needed by `laplacian_add`: the map
     `x' ↦ (x', t)` sends the OPEN set `Ω` into `Ω ×ˢ Ioc 0 T` (using
     `t ∈ Ioc 0 T` from the membership hypothesis), so
     `(h_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn h_maps).contDiffAt (hΩ_open.mem_nhds hx)`
     — cf. `hc_u` in `pde_boundary_val` above.
   * Then `derivWithin u - α * (laplacian u + 2nε) ≤ -2nαε` follows from the
     subsolution hypothesis `h_pde x t` and `hα` by `nlinarith`/`linarith`.
   * The strict form `< 0` needed downstream follows since `0 < n, α, ε`
     (`Nat.cast_pos.mpr hn`, `positivity`). -/
/-- Strict differential inequality for the perturbed function
`v = u + ε‖x‖²` (blueprint `lem:heat-parabolic-perturbation-ineq`): if `u`
is a subsolution of the heat equation on the parabolic cylinder
`Ω × (0, T]`, then `∂ₜ v - α Δ v ≤ -2nαε` (hence `< 0` when `0 < n, α, ε`)
at every point of the cylinder, the time derivative being one-sided from
below at `t = T`. -/
lemma parabolic_perturbation_ineq
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω)
    {T : ℝ} {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {u v : E n → ℝ → ℝ}
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2)
      (Ω ×ˢ Set.Ioc 0 T))
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≤ α * laplacian (fun x' ↦ u x' t) x) :
    ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ v x' t) x ≤ -2 * (n : ℝ) * α * ε := by
  intro x t hxt
  obtain ⟨hx, ht⟩ := hxt
  subst hv_def
  have h_v_t : derivWithin (fun t' ↦ u x t' + ε * ‖x‖ ^ 2) (Set.Iic T) t
      = derivWithin (fun t' ↦ u x t') (Set.Iic T) t :=
    derivWithin_add_const (ε * ‖x‖ ^ 2)
  have h_maps : Set.MapsTo (fun x' ↦ (x', t)) Ω (Ω ×ˢ Set.Ioc 0 T) :=
    fun x' hx' ↦ ⟨hx', ht⟩
  have hc_u : ContDiffAt ℝ 2 (fun x' ↦ u x' t) x :=
    (h_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn h_maps).contDiffAt
      (hΩ_open.mem_nhds hx)
  have hc_norm : ContDiffAt ℝ 2 (fun x' ↦ ε * ‖x'‖ ^ 2) x :=
    contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)
  have h_v_lapl : laplacian (fun x' ↦ u x' t + ε * ‖x'‖ ^ 2) x
      = laplacian (fun x' ↦ u x' t) x + 2 * (n : ℝ) * ε := by
    rw [laplacian_add n _ _ x hc_u hc_norm, laplacian_norm_sq_smul]
  have h_sub := h_pde x t ⟨hx, ht⟩
  calc derivWithin (fun t' ↦ u x t' + ε * ‖x‖ ^ 2) (Set.Iic T) t
        - α * laplacian (fun x' ↦ u x' t + ε * ‖x'‖ ^ 2) x
      = derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ u x' t) x - 2 * (n : ℝ) * α * ε := by
        rw [h_v_t, h_v_lapl]; ring
    _ ≤ -2 * (n : ℝ) * α * ε := by linarith

/- Planner strategy (blueprint `lem:heat-parabolic-no-interior-max`):
   Port the cube's `heat_equation_no_interior_max` above.
   * `Ω ×ˢ Ioo 0 T` is open (`hΩ_open.prod isOpen_Ioo`) and contained in
     `closure (Ω ×ˢ Ioc 0 T)` (`subset_closure` composed with
     `Set.prod_mono subset_rfl Ioo_subset_Ioc_self`), so the closure is a
     neighborhood of `(x₀, t₀)` (`mem_of_superset (h_open.mem_nhds _)`),
     and `IsMaxOn.isLocalMax` upgrades the max to an `IsLocalMax`.
   * `ContDiffAt ℝ 2 (fun p ↦ v p.1 p.2) (x₀, t₀)` from
     `hv_smooth.contDiffAt` — `Ω ×ˢ Ioc 0 T ∈ 𝓝 (x₀, t₀)` by the same open
     subset.
   * Time slice: `deriv (fun t' ↦ v x₀ t') t₀ = 0` via
     `IsLocalMax.hasDerivAt_eq_zero` on the composed local max — cf.
     `h_v_t_zero` in the cube proof. The strict-inequality hypothesis is
     stated with `derivWithin (Iic T)`; at `t₀ < T` it collapses to `deriv`
     via `derivWithin_of_mem_nhds (Iic_mem_nhds ht.2)` (both names VERIFIED:
     `Iic_mem_nhds : a < b → Iic b ∈ 𝓝 a`,
     `derivWithin_of_mem_nhds : s ∈ 𝓝 x → derivWithin f s x = deriv f x`).
   * Space slice: `laplacian (fun x' ↦ v x' t₀) x₀ ≤ 0` via
     `local_max_implies_laplacian_nonpos` (proved above), with the slice
     `ContDiffAt` from `hc_v.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)`.
   * Contradiction with
     `h_v_pde_ineq x₀ t₀ ⟨hx₀, Ioo_subset_Ioc_self ht₀⟩` by `nlinarith`
     (uses `hα`). -/
/-- No maximizer of the perturbed function in the open interior
`Ω × (0, T)` of the cylinder (blueprint
`lem:heat-parabolic-no-interior-max`): a `C²` function satisfying the
strict differential inequality `∂ₜ v - α Δ v < 0` on `Ω × (0, T]` cannot
attain its maximum over the closed cylinder at an interior point. -/
lemma parabolic_no_interior_max
    {n : ℕ}
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω)
    {T : ℝ} {α : ℝ} (hα : 0 < α)
    {v : E n → ℝ → ℝ}
    (hv_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ v p.1 p.2)
      (Ω ×ˢ Set.Ioc 0 T))
    (h_v_pde_ineq : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ v x' t) x < 0) :
    ∀ x₀ t₀, (x₀, t₀) ∈ Ω ×ˢ Set.Ioo 0 T →
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, t₀) := by
  intro x₀ t₀ h_int h_max
  have h_open : IsOpen (Ω ×ˢ Set.Ioo 0 T) := hΩ_open.prod isOpen_Ioo
  have h_sub_cl : Ω ×ˢ Set.Ioo 0 T ⊆ closure (Ω ×ˢ Set.Ioc 0 T) :=
    (Set.prod_mono subset_rfl Set.Ioo_subset_Ioc_self).trans subset_closure
  have h_nhds : closure (Ω ×ˢ Set.Ioc 0 T) ∈ 𝓝 (x₀, t₀) :=
    mem_of_superset (h_open.mem_nhds h_int) h_sub_cl
  have h_cyl_nhds : Ω ×ˢ Set.Ioc 0 T ∈ 𝓝 (x₀, t₀) :=
    mem_of_superset (h_open.mem_nhds h_int)
      (Set.prod_mono subset_rfl Set.Ioo_subset_Ioc_self)
  have h_local_max : IsLocalMax (fun p ↦ v p.1 p.2) (x₀, t₀) := h_max.isLocalMax h_nhds
  have hc_v : ContDiffAt ℝ 2 (fun p : E n × ℝ ↦ v p.1 p.2) (x₀, t₀) :=
    hv_smooth.contDiffAt h_cyl_nhds
  have h_v_t_zero : deriv (fun t' ↦ v x₀ t') t₀ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero
      (h_local_max.comp_of_tendsto (g := fun t' ↦ (x₀, t'))
        ((continuous_const.prodMk continuous_id).tendsto t₀))
      ((hc_v.comp t₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num)).hasDerivAt
  have h_v_lapl_nonpos : laplacian (fun x' ↦ v x' t₀) x₀ ≤ 0 :=
    local_max_implies_laplacian_nonpos n (hc_v.comp x₀ (contDiffAt_id.prodMk contDiffAt_const))
      (h_local_max.comp_of_tendsto (g := fun x' ↦ (x', t₀))
        ((continuous_id.prodMk continuous_const).tendsto x₀))
  have h_ineq := h_v_pde_ineq x₀ t₀ ⟨h_int.1, Set.Ioo_subset_Ioc_self h_int.2⟩
  rw [derivWithin_of_mem_nhds (Iic_mem_nhds h_int.2.2), h_v_t_zero] at h_ineq
  nlinarith

/- Planner strategy (blueprint `lem:heat-parabolic-no-top-edge-max`):
   Port the cube's `heat_equation_no_top_edge_max` above — SIMPLER here:
   the strict-inequality hypothesis holds AT `t = T` directly
   (`T ∈ Ioc 0 T` via `Set.right_mem_Ioc.mpr hT`), so NO
   `pde_boundary_val`-style limiting argument is needed.
   * Spatial slice: `(x₀, T)` maximizes over `closure (Ω ×ˢ Ioc 0 T)`, which
     contains `Ω ×ˢ {T}` (`subset_closure` on `⟨hx, right_mem_Ioc.mpr hT⟩`),
     so `x' ↦ v x' T` has a local max at `x₀` (`Ω` open, `hΩ_open.mem_nhds`);
     `ContDiffAt` of the slice from `hv_smooth` composed with `x' ↦ (x', T)`
     (maps `Ω` into the cylinder since `T ∈ Ioc 0 T`); then
     `local_max_implies_laplacian_nonpos` gives
     `laplacian (fun x' ↦ v x' T) x₀ ≤ 0`. Cf. `h_vxx_le` in the cube proof.
   * Time direction: one-sided derivative
     `0 ≤ derivWithin (fun t ↦ v x₀ t) (Iic T) T` from maximality from below.
     CAUTION: the cube route `deriv_nonneg_of_isLocalMaxOn_Icc_right_S`
     (proved above) is stated on `Icc 0 T`, but here the slice is only C¹ on
     `Ioc 0 T` (regularity does NOT reach `t = 0`). Either (a) re-run that
     lemma's `posTangentConeAt` argument directly at `T` relative to
     `Iic T` / `Icc (T/2) T` (its proof shape —
     `mem_posTangentConeAt_of_segment_subset`, then
     `IsLocalMaxOn.hasFDerivWithinAt_nonpos` — works verbatim on
     `Icc (T/2) T` with endpoint gap `T/2 > 0`), converting
     `derivWithin (Iic T)` to `derivWithin (Icc (T/2) T)` at `T` by
     `derivWithin_congr_set'` (cf. cube proof line `h_vt_ge`); or (b) apply
     the lemma as-is after an affine reparametrization. [Route choice left
     to the prover; (a) expected cheaper.]
   * Contradiction with
     `h_v_pde_ineq x₀ T ⟨hx₀, Set.right_mem_Ioc.mpr hT⟩` by `nlinarith`
     (uses `hα`). -/
/-- Helper generalizing `deriv_nonneg_of_isLocalMaxOn_Icc_right_S` from
`Icc 0 T` to an arbitrary `Icc a T` with `a < T`: a `C¹` function on
`Icc a T` with a local max (relative to `Icc a T`) at the right endpoint has
nonnegative one-sided derivative there. Same `posTangentConeAt` argument
with tangent direction `a - T`. -/
lemma deriv_nonneg_of_isLocalMaxOn_Icc_right_general
    {f : ℝ → ℝ} {a T : ℝ} (haT : a < T)
    (hC1 : ContDiffOn ℝ 1 f (Icc a T))
    (hmax : IsLocalMaxOn f (Icc a T) T) :
    0 ≤ derivWithin f (Icc a T) T := by
  have hy : (a - T : ℝ) ∈ posTangentConeAt (Icc a T) T := by
    apply mem_posTangentConeAt_of_segment_subset
    rintro _ ⟨c, d, hc, hd, hsum, rfl⟩
    constructor
    · simp only [smul_eq_mul]
      nlinarith [mul_nonneg hc (sub_pos.mpr haT).le,
        (by linear_combination a * hsum : c * a + d * a = a)]
    · simp only [smul_eq_mul]
      nlinarith [mul_nonneg hd (sub_pos.mpr haT).le,
        (by linear_combination T * hsum : c * T + d * T = T)]
  have h_eq : fderivWithin ℝ f (Icc a T) T (a - T) = derivWithin f (Icc a T) T * (a - T) := by
    rw [show (a - T : ℝ) = (a - T) • (1 : ℝ) by simp, map_smul]
    simp [fderivWithin_derivWithin, mul_comm]
  have hnonpos := hmax.hasFDerivWithinAt_nonpos
    ((hC1 T ⟨haT.le, le_rfl⟩).differentiableWithinAt
      (by exact Ne.symm (zero_ne_one' (WithTop ℕ∞)))).hasFDerivWithinAt hy
  rw [h_eq] at hnonpos
  nlinarith

/-- No maximizer of the perturbed function on the open top edge `Ω × {T}`
(blueprint `lem:heat-parabolic-no-top-edge-max`): under the same hypotheses
as `parabolic_no_interior_max` (with `0 < T`), no point `(x₀, T)` with
`x₀ ∈ Ω` maximizes `v` over the closed cylinder. -/
lemma parabolic_no_top_edge_max
    {n : ℕ}
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    {v : E n → ℝ → ℝ}
    (hv_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ v p.1 p.2)
      (Ω ×ˢ Set.Ioc 0 T))
    (h_v_pde_ineq : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ v x' t) x < 0) :
    ∀ x₀ ∈ Ω,
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, T) := by
  intro x₀ hx₀ hmax
  have hT2 : T / 2 < T := by linarith
  have h_top_mem : ∀ t ∈ Set.Icc (T / 2) T, ((x₀ : E n), t) ∈ Ω ×ˢ Set.Ioc 0 T :=
    fun t ht ↦ ⟨hx₀, lt_of_lt_of_le (by linarith) ht.1, ht.2⟩
  -- spatial slice: local max of `x' ↦ v x' T` at `x₀`, so the laplacian is ≤ 0
  have h_nhds : Ω ∈ 𝓝 x₀ := hΩ_open.mem_nhds hx₀
  have h_maps : Set.MapsTo (fun x' ↦ (x', T)) Ω (Ω ×ˢ Set.Ioc 0 T) :=
    fun x' hx' ↦ ⟨hx', Set.right_mem_Ioc.mpr hT⟩
  have hc_vT : ContDiffAt ℝ 2 (fun x' ↦ v x' T) x₀ :=
    (hv_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn h_maps).contDiffAt h_nhds
  have h_max_x : IsLocalMax (fun x' ↦ v x' T) x₀ :=
    (show IsMaxOn (fun x' ↦ v x' T) Ω x₀ from fun x' hx' ↦
      hmax (show ((x', T) : E n × ℝ) ∈ closure (Ω ×ˢ Set.Ioc 0 T) from
        subset_closure ⟨hx', Set.right_mem_Ioc.mpr hT⟩)).isLocalMax h_nhds
  have h_vxx_le : laplacian (fun x' ↦ v x' T) x₀ ≤ 0 :=
    local_max_implies_laplacian_nonpos n hc_vT h_max_x
  -- time slice: one-sided derivative from below is nonnegative at the max
  have h_vt_ge : 0 ≤ derivWithin (fun t ↦ v x₀ t) (Set.Iic T) T := by
    erw [derivWithin_congr_set' T (eventually_of_mem
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT2)) fun y hy ↦
      (Iff.intro (fun (h : y ∈ Iic T) ↦ And.intro (le_of_lt hy) h)
        (fun (h : y ∈ Icc (T / 2) T) ↦ h.2)))]
    apply deriv_nonneg_of_isLocalMaxOn_Icc_right_general hT2
    · have h_map_t : Set.MapsTo (fun t ↦ ((x₀ : E n), t)) (Set.Icc (T / 2) T)
          (Ω ×ˢ Set.Ioc 0 T) := h_top_mem
      exact (hv_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn h_map_t).of_le
        (by norm_num)
    · exact eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        hmax (subset_closure (h_top_mem t ht))
  have h_ineq := h_v_pde_ineq x₀ T ⟨hx₀, Set.right_mem_Ioc.mpr hT⟩
  nlinarith

/- Planner strategy (blueprint `lem:heat-parabolic-closure-decompose`):
   Pure membership case split — cf. the cube's `Omega_T_decompose` above,
   but simpler (no interior/frontier bookkeeping needed here):
   * `intro p hp`; `by_cases hp' : p ∈ Ω ×ˢ Set.Ioc 0 T`. If NOT, `p` lies
     in the set difference `⟨hp, hp'⟩` — left-left disjunct.
   * If yes: `p.1 ∈ Ω` and `p.2 ∈ Ioc 0 T`; split `p.2 ≤ T` via
     `eq_or_lt_of_le hp'.2.2` — either `p.2 = T` (right disjunct,
     `Ω ×ˢ {T}`) or `p.2 < T` (middle disjunct, `Ω ×ˢ Ioo 0 T`).
   * The closure formula
     `closure (Ω ×ˢ Ioc 0 T) = closure Ω ×ˢ Icc 0 T` (`closure_prod_eq` +
     `closure_Ioc hT.ne`, established the same way inside
     `parabolic_compact_nonempty` above) should NOT be needed for this
     membership split; `hT` is kept to match the blueprint statement. -/
/-- Three-piece decomposition of the closed parabolic cylinder (blueprint
`lem:heat-parabolic-closure-decompose`): every point of
`closure (Ω × (0, T])` lies in the parabolic boundary
`closure (Ω × (0, T]) \ (Ω × (0, T])`, in the open interior `Ω × (0, T)`,
or on the open top edge `Ω × {T}`. -/
lemma parabolic_closure_decompose
    {n : ℕ} {Ω : Set (E n)} {T : ℝ} (hT : 0 < T) :
    closure (Ω ×ˢ Set.Ioc 0 T) ⊆
      (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))
        ∪ Ω ×ˢ Set.Ioo 0 T ∪ Ω ×ˢ ({T} : Set ℝ) := by
  intro p hp
  by_cases hp' : p ∈ Ω ×ˢ Set.Ioc 0 T
  · rcases eq_or_lt_of_le hp'.2.2 with heq | hlt
    · exact Or.inr ⟨hp'.1, heq⟩
    · exact Or.inl (Or.inr ⟨hp'.1, hp'.2.1, hlt⟩)
  · exact Or.inl (Or.inl ⟨hp, hp'⟩)

/- Planner strategy (blueprint `lem:heat-parabolic-max-on-boundary`):
   Cf. the cube's `max_v_on_S_boundary` above.
   * `parabolic_compact_nonempty n hΩ_open hΩ_bdd hΩ_ne hT` gives
     `IsCompact (closure (parabolicCylinder n Ω T))` and its nonemptiness;
     `parabolicCylinder n Ω T` is DEFINITIONALLY `Ω ×ˢ Set.Ioc 0 T`
     (`unfold parabolicCylinder` / `show` / `rfl`-rewrite), so both facts
     transfer to the inline spelling.
   * `IsCompact.exists_isMaxOn` (VERIFIED:
     `IsCompact s → s.Nonempty → ContinuousOn f s → ∃ x ∈ s, IsMaxOn f s x`)
     applied to `fun p ↦ v p.1 p.2` on the closure gives a maximizer
     `(x₀, t₀) ∈ closure (Ω ×ˢ Ioc 0 T)` with
     `IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, t₀)`.
   * Case split on `parabolic_closure_decompose hT` applied to the
     maximizer:
     - in the set difference: done, take `s = (x₀, t₀)` (an `IsMaxOn` IS the
       required `∀ p ∈ closure …, v p.1 p.2 ≤ v s.1 s.2` up to unfolding);
     - in `Ω ×ˢ Ioo 0 T`: contradicts `h_no_int x₀ t₀`;
     - in `Ω ×ˢ {T}`: `Set.mem_singleton_iff` forces `t₀ = T`, contradicting
       `h_no_top x₀`. -/
/-- Attainment of the maximum on the parabolic boundary (blueprint
`lem:heat-parabolic-max-on-boundary`): a function continuous on the closed
cylinder whose maximum is excluded from the open interior and from the open
top edge (the conclusions of `parabolic_no_interior_max` and
`parabolic_no_top_edge_max`) attains its maximum over the closed cylinder at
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
  rcases parabolic_closure_decompose hT hp_in with (h_Γ | h_int) | h_top
  · exact ⟨(x₀, t₀), h_Γ, hp_max⟩
  · exact absurd hp_max (h_no_int x₀ t₀ h_int)
  · obtain ⟨hx₀, ht₀⟩ := h_top
    rw [Set.mem_singleton_iff] at ht₀
    subst ht₀
    exact absurd hp_max (h_no_top x₀ hx₀)

/- Planner strategy (blueprint `thm:heat-max-principle-nd`):
   ASSEMBLE from the five sub-lemmas above
   (`parabolic_perturbation_ineq`, `parabolic_no_interior_max`,
   `parabolic_no_top_edge_max`, `parabolic_closure_decompose`,
   `parabolic_max_on_boundary`) — do not re-derive their content inline.
   The statement uses the INLINE spelling `Ω ×ˢ Set.Ioc 0 T` so that it
   matches `Problems.Undergraduate.Problem11.min_principle` (and Problems
   12–13) verbatim; it is definitionally equal to `parabolicCylinder n Ω T`
   (and the RHS set to `parabolicBoundary n Ω T`), so
   `parabolic_compact_nonempty` applies via `show`/`rfl`-rewriting.
   * ≥ direction: `Γ_T ⊆ closure Ω_T`, so `csSup_le` + `le_csSup` with
     bounds from compactness (`IsCompact.image_of_continuousOn` +
     `.bddAbove`, via `parabolic_compact_nonempty`).
   * ≤ direction: `le_of_forall_pos_le_add`; fix `δ > 0`, set
     `M = max 1 (sSup ((‖·‖^2) '' closure Ω))` (`M > 0`; `‖x‖² ≤ M` on
     `closure Ω` by `le_csSup` from compactness of `closure Ω`,
     `hΩ_bdd.isCompact_closure`), `ε = δ / M`, perturb
     `v = fun x t ↦ u x t + ε * ‖x‖ ^ 2` (continuous on the closure:
     `h_cont.add`; `C²` on the cylinder: `h_smooth.add` of the smooth
     perturbation term, cf. `hc_v_term` in the cube proof).
   * `parabolic_perturbation_ineq` gives `∂ₜ v - α Δ v ≤ -2nαε`, hence `< 0`
     (`0 < 2nαε` by `positivity` with `hn`); feed that to
     `parabolic_no_interior_max` and `parabolic_no_top_edge_max`, whose
     conclusions are exactly the two exclusion hypotheses of
     `parabolic_max_on_boundary`. Attainment comes from
     `parabolic_compact_nonempty` + `parabolic_max_on_boundary` (which does
     the `parabolic_closure_decompose` case split internally), producing a
     boundary maximizer `s ∈ Γ_T`.
   * Close with the ε = δ/M `calc` chain mirroring the cube proof's closing
     `calc` (see `heat_equation_max_principle_cube` above, the block from
     `refine csSup_le …` through `div_mul_cancel₀ δ hM_pos.ne'`):
     `u p ≤ v p ≤ v s ≤ sSup_Γ u + ε * M = sSup_Γ u + δ`. -/
/-- **Weak maximum principle for subsolutions of the heat equation** on an
arbitrary nonempty open bounded domain (blueprint `thm:heat-max-principle-nd`).

If `u` is continuous on the closed parabolic cylinder `closure (Ω × (0,T])`,
is `C²` within the cylinder `Ω × (0,T]`, and satisfies the subsolution
inequality `∂ₜ u ≤ α Δ u` there (one-sided time derivative at the top edge
`t = T`), then the supremum of `u` over the closed cylinder equals its
supremum over the parabolic boundary. The sets are spelled inline
(`Ω ×ˢ Set.Ioc 0 T`), definitionally equal to `parabolicCylinder n Ω T`
resp. `parabolicBoundary n Ω T`. -/
theorem heat_equation_max_principle
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    (u : E n → ℝ → ℝ)
    (h_cont : ContinuousOn (fun p : E n × ℝ ↦ u p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2)
      (Ω ×ˢ Set.Ioc 0 T))
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≤ α * laplacian (fun x' ↦ u x' t) x) :
    sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' closure (Ω ×ˢ Set.Ioc 0 T))
      = sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
          (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) := by
  obtain ⟨h_cl_comp, h_cl_ne, h_Γ_comp, h_Γ_ne⟩ :=
    parabolic_compact_nonempty n hΩ_open hΩ_bdd hΩ_ne hT
  have h_cl_comp' : IsCompact (closure (Ω ×ˢ Set.Ioc 0 T)) := h_cl_comp
  have h_cl_ne' : (closure (Ω ×ˢ Set.Ioc 0 T)).Nonempty := h_cl_ne
  have h_Γ_comp' : IsCompact (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T)) := h_Γ_comp
  have h_Γ_ne' : (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T)).Nonempty := h_Γ_ne
  have h_Γ_sub : closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T) ⊆
      closure (Ω ×ˢ Set.Ioc 0 T) := Set.sdiff_subset
  have h_cl_eq : closure (Ω ×ˢ Set.Ioc 0 T) = closure Ω ×ˢ Icc 0 T := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
  have h_Γbdd : BddAbove ((fun p : E n × ℝ ↦ u p.1 p.2) ''
      (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) :=
    (h_Γ_comp'.image_of_continuousOn (h_cont.mono h_Γ_sub)).bddAbove
  refine le_antisymm ?_ (csSup_le (h_Γ_ne'.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    exact le_csSup (h_cl_comp'.image_of_continuousOn h_cont).bddAbove ⟨p, h_Γ_sub hp, rfl⟩)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have h_comp_clΩ : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  let M := max (1 : ℝ) (sSup ((fun x : E n ↦ ‖x‖ ^ 2) '' closure Ω))
  have hM_pos : 0 < M := lt_max_iff.mpr (Or.inl zero_lt_one)
  let ε := δ / M
  have hε : 0 < ε := div_pos hδ hM_pos
  have h_norm_sq_le : ∀ x ∈ closure Ω, ‖x‖ ^ 2 ≤ M := fun x hx ↦
    (le_csSup (h_comp_clΩ.image_of_continuousOn
      (continuous_norm.pow 2).continuousOn).bddAbove
      (Set.mem_image_of_mem _ hx)).trans (le_max_right 1 _)
  let v := fun x t ↦ u x t + ε * ‖x‖ ^ 2
  have hc_v_term : Continuous (fun p : E n × ℝ ↦ ε * ‖p.1‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)
  have h_v_cont : ContinuousOn (fun p : E n × ℝ ↦ v p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)) := h_cont.add hc_v_term.continuousOn
  have hv_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ v p.1 p.2)
      (Ω ×ˢ Set.Ioc 0 T) :=
    h_smooth.add (contDiff_const.mul (ContDiff.norm_sq ℝ contDiff_fst)).contDiffOn
  have h_strict : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ v x' t) x < 0 := by
    intro x t hxt
    refine lt_of_le_of_lt
      (parabolic_perturbation_ineq hn hΩ_open hα hε rfl h_smooth h_pde x t hxt) ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_pos : (0 : ℝ) < 2 * (n : ℝ) * α * ε := by positivity
    linarith
  obtain ⟨s, hs_Γ, hs_max⟩ :=
    parabolic_max_on_boundary hΩ_open hΩ_bdd hΩ_ne hT h_v_cont
      (parabolic_no_interior_max hΩ_open hα hv_smooth h_strict)
      (parabolic_no_top_edge_max hΩ_open hT hα hv_smooth h_strict)
  have hs1_cl : s.1 ∈ closure Ω := (h_cl_eq ▸ hs_Γ.1).1
  refine csSup_le (h_cl_ne'.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    calc u p.1 p.2
      _ ≤ v p.1 p.2 := le_add_of_nonneg_right (by positivity)
      _ ≤ v s.1 s.2 := hs_max p hp
      _ = u s.1 s.2 + ε * ‖s.1‖ ^ 2 := rfl
      _ ≤ sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
            (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) + ε * M :=
          add_le_add (le_csSup h_Γbdd ⟨s, hs_Γ, rfl⟩)
            (mul_le_mul_of_nonneg_left (h_norm_sq_le s.1 hs1_cl) hε.le)
      _ = sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
            (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) + δ := by
          rw [div_mul_cancel₀ δ hM_pos.ne']

/- Planner strategy (blueprint `cor:heat-min-principle`):
   Apply `heat_equation_max_principle` to `-u`:
   * `(-u)` has the same regularity (`h_cont.neg`, `h_smooth.neg`).
   * Subsolution inequality for `-u`: `derivWithin (fun t' ↦ -u x t') (Iic T) t
     = -derivWithin … ` via `derivWithin_neg` (or `derivWithin.neg` — check
     exact name/form), and `laplacian (fun x' ↦ -u x' t) x = -laplacian …` —
     prove as an inline `have` from `laplacian_add`-style linearity or
     directly: `laplacian (-f) = -laplacian f` follows by unfolding
     `laplacian`/`div_field`/`gradient` with `fderiv_neg` and `map_neg`
     (no ready-made `laplacian_neg` exists in this file — prove a small
     helper inline). Then `h_pde` for `u` (`≥`) negates to the `≤` form.
   * Convert `sInf`/`sSup`: `Real.sInf_neg : sInf (-s) = -sSup s` (verified;
     NOT `Real.sInf_eq_neg_sSup_neg` — that name does not exist). Note
     `(fun p ↦ -u p.1 p.2) '' A = -((fun p ↦ u p.1 p.2) '' A)` via
     `Set.image_neg_eq_neg`/`Set.neg_image` (verify exact name; fallback:
     `Set.image_comp` with `Neg.neg`). Then negate both sides. -/
/-- Negation commutes with the Laplacian: `Δ(-f) = -Δf` (unconditionally,
by `fderiv_fun_neg` + linearity of `toDual.symm` and the trace; both sides
are `0` at non-differentiable points thanks to junk values). Helper for
`heat_equation_min_principle`. -/
lemma laplacian_neg (f : E n → ℝ) (x : E n) :
    laplacian (fun y ↦ -f y) x = -laplacian f x := by
  unfold laplacian div_field
  have h_grad : gradient (fun z ↦ -f z) = fun y ↦ -gradient f y := by
    funext y
    unfold gradient
    rw [fderiv_fun_neg, map_neg]
  rw [h_grad]
  have h_fderiv : fderiv ℝ (fun y ↦ -gradient f y) x = -fderiv ℝ (gradient f) x :=
    fderiv_fun_neg
  rw [h_fderiv]
  rw [show ((-fderiv ℝ (gradient f) x : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)
      = -((fderiv ℝ (gradient f) x : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) from rfl]
  exact map_neg _ _

/-- **Weak minimum principle for supersolutions of the heat equation**
(blueprint `cor:heat-min-principle`): if `u` is a supersolution,
`∂ₜ u ≥ α Δ u` on the parabolic cylinder, with the same regularity as in
`heat_equation_max_principle`, then the infimum of `u` over the closed
cylinder equals its infimum over the parabolic boundary. Proved by applying
the maximum principle to `-u`. -/
theorem heat_equation_min_principle
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    (u : E n → ℝ → ℝ)
    (h_cont : ContinuousOn (fun p : E n × ℝ ↦ u p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2)
      (Ω ×ˢ Set.Ioc 0 T))
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≥ α * laplacian (fun x' ↦ u x' t) x) :
    sInf ((fun p : E n × ℝ ↦ u p.1 p.2) '' closure (Ω ×ˢ Set.Ioc 0 T))
      = sInf ((fun p : E n × ℝ ↦ u p.1 p.2) ''
          (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) := by
  have h_max := heat_equation_max_principle hn hΩ_open hΩ_bdd hΩ_ne hT hα
    (fun x t ↦ -u x t)
    (h_cont.neg)
    (h_smooth.neg)
    (fun x t hxt ↦ by
      have h1 : derivWithin (fun t' ↦ -u x t') (Set.Iic T) t
          = -derivWithin (fun t' ↦ u x t') (Set.Iic T) t := derivWithin.fun_neg
      have h2 : laplacian (fun x' ↦ -u x' t) x = -laplacian (fun x' ↦ u x' t) x :=
        laplacian_neg n (fun x' ↦ u x' t) x
      rw [h1, h2]
      have := h_pde x t hxt
      linarith)
  have h_img : ∀ A : Set (E n × ℝ),
      (fun p : E n × ℝ ↦ -u p.1 p.2) '' A = -((fun p : E n × ℝ ↦ u p.1 p.2) '' A) := by
    intro A
    ext y
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by ring⟩
    · rintro ⟨p, hp, hy⟩; exact ⟨p, hp, by linarith⟩
  rw [h_img, h_img, Real.sSup_neg, Real.sSup_neg, neg_inj] at h_max
  exact h_max

/-! ## Slice-regularity variants

The joint hypothesis `ContDiffOn ℝ 2 (fun p ↦ u p.1 p.2) (Ω ×ˢ Ioc 0 T)` in
`heat_equation_max_principle` / `heat_equation_min_principle` is stronger
than the classical parabolic class `C²₁(Ω_T)`: joint `C²` also provides a
second *time* derivative, which the proof never uses. Inspection of the
proof shows the only regularity consumed is
* `C²` of each spatial slice `x' ↦ u x' t` at each point of the cylinder
  (for `laplacian_add` and the second-derivative test
  `local_max_implies_laplacian_nonpos`), and
* differentiability of each time slice `t' ↦ u x t'` within `Iic T`
  (two-sided for `t < T`, one-sided from below at `t = T`, for the
  first-derivative tests), together with
* the joint continuity on the closed cylinder already demanded by `h_cont`.

The variants below take exactly these slice hypotheses. They strictly
generalize the joint-`C²` theorems: slice regularity follows from joint
regularity by composing with `x' ↦ (x', t)` resp. `t' ↦ (x, t')`. -/

/-- One-sided first-derivative test at the right endpoint of `Iic T`: a
function differentiable within `Iic T` at `T` with a local max relative to
`Iic T` at `T` has nonnegative one-sided derivative there. Same
`posTangentConeAt` argument as `deriv_nonneg_of_isLocalMaxOn_Icc_right_S`,
with tangent direction `-1`, but requiring differentiability only at the
single point `T` (within `Iic T`) instead of `C¹` on a whole interval. -/
lemma derivWithin_Iic_nonneg_of_isLocalMaxOn
    {f : ℝ → ℝ} {T : ℝ}
    (hdiff : DifferentiableWithinAt ℝ f (Iic T) T)
    (hmax : IsLocalMaxOn f (Iic T) T) :
    0 ≤ derivWithin f (Iic T) T := by
  have hy : (-1 : ℝ) ∈ posTangentConeAt (Iic T) T := by
    apply mem_posTangentConeAt_of_segment_subset
    rintro _ ⟨c, d, hc, hd, hsum, rfl⟩
    simp only [smul_eq_mul, mem_Iic]
    nlinarith [(by linear_combination T * hsum : c * T + d * T = T)]
  have h_eq : fderivWithin ℝ f (Iic T) T (-1 : ℝ)
      = derivWithin f (Iic T) T * (-1) := by
    rw [show (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) by simp, map_smul]
    simp [fderivWithin_derivWithin, mul_comm]
  have hnonpos := hmax.hasFDerivWithinAt_nonpos hdiff.hasFDerivWithinAt hy
  rw [h_eq] at hnonpos
  nlinarith

/-- Slice-regularity version of `parabolic_perturbation_ineq`: the joint
`C²` hypothesis on `u` is weakened to `C²` of each spatial slice, which is
all the perturbation computation needs (the time-derivative side is handled
by `derivWithin_add_const`, unconditionally). -/
lemma parabolic_perturbation_ineq_of_slice_regularity
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)}
    {T : ℝ} {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {u v : E n → ℝ → ℝ}
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ u x' t) x)
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≤ α * laplacian (fun x' ↦ u x' t) x) :
    ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ v x' t) x ≤ -2 * (n : ℝ) * α * ε := by
  intro x t hxt
  subst hv_def
  have h_v_t : derivWithin (fun t' ↦ u x t' + ε * ‖x‖ ^ 2) (Set.Iic T) t
      = derivWithin (fun t' ↦ u x t') (Set.Iic T) t :=
    derivWithin_add_const (ε * ‖x‖ ^ 2)
  have hc_norm : ContDiffAt ℝ 2 (fun x' ↦ ε * ‖x'‖ ^ 2) x :=
    contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)
  have h_v_lapl : laplacian (fun x' ↦ u x' t + ε * ‖x'‖ ^ 2) x
      = laplacian (fun x' ↦ u x' t) x + 2 * (n : ℝ) * ε := by
    rw [laplacian_add n _ _ x (h_space x t hxt) hc_norm, laplacian_norm_sq_smul]
  have h_sub := h_pde x t hxt
  calc derivWithin (fun t' ↦ u x t' + ε * ‖x‖ ^ 2) (Set.Iic T) t
        - α * laplacian (fun x' ↦ u x' t + ε * ‖x'‖ ^ 2) x
      = derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ u x' t) x - 2 * (n : ℝ) * α * ε := by
        rw [h_v_t, h_v_lapl]; ring
    _ ≤ -2 * (n : ℝ) * α * ε := by linarith

/-- Slice-regularity version of `parabolic_no_interior_max`: the joint `C²`
hypothesis on `v` is weakened to `C²` spatial slices plus time slices
differentiable within `Iic T`. At an interior point `t₀ < T` the within-set
time differentiability upgrades to genuine differentiability, so the usual
two first/second-derivative tests apply. -/
lemma parabolic_no_interior_max_of_slice_regularity
    {n : ℕ}
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω)
    {T : ℝ} {α : ℝ} (hα : 0 < α)
    {v : E n → ℝ → ℝ}
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ v x' t) x)
    (h_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ v x t') (Set.Iic T) t)
    (h_v_pde_ineq : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ v x' t) x < 0) :
    ∀ x₀ t₀, (x₀, t₀) ∈ Ω ×ˢ Set.Ioo 0 T →
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, t₀) := by
  intro x₀ t₀ h_int h_max
  have h_cyl_mem : (x₀, t₀) ∈ Ω ×ˢ Set.Ioc 0 T :=
    ⟨h_int.1, Set.Ioo_subset_Ioc_self h_int.2⟩
  have h_open : IsOpen (Ω ×ˢ Set.Ioo 0 T) := hΩ_open.prod isOpen_Ioo
  have h_sub_cl : Ω ×ˢ Set.Ioo 0 T ⊆ closure (Ω ×ˢ Set.Ioc 0 T) :=
    (Set.prod_mono subset_rfl Set.Ioo_subset_Ioc_self).trans subset_closure
  have h_nhds : closure (Ω ×ˢ Set.Ioc 0 T) ∈ 𝓝 (x₀, t₀) :=
    mem_of_superset (h_open.mem_nhds h_int) h_sub_cl
  have h_local_max : IsLocalMax (fun p ↦ v p.1 p.2) (x₀, t₀) := h_max.isLocalMax h_nhds
  -- time slice: two-sided derivative vanishes at the interior local max
  have h_t_diff : DifferentiableAt ℝ (fun t' ↦ v x₀ t') t₀ :=
    (h_time x₀ t₀ h_cyl_mem).differentiableAt (Iic_mem_nhds h_int.2.2)
  have h_v_t_zero : deriv (fun t' ↦ v x₀ t') t₀ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero
      (h_local_max.comp_of_tendsto (g := fun t' ↦ (x₀, t'))
        ((continuous_const.prodMk continuous_id).tendsto t₀))
      h_t_diff.hasDerivAt
  -- space slice: the laplacian is nonpositive at the local max
  have h_v_lapl_nonpos : laplacian (fun x' ↦ v x' t₀) x₀ ≤ 0 :=
    local_max_implies_laplacian_nonpos n (h_space x₀ t₀ h_cyl_mem)
      (h_local_max.comp_of_tendsto (g := fun x' ↦ (x', t₀))
        ((continuous_id.prodMk continuous_const).tendsto x₀))
  have h_ineq := h_v_pde_ineq x₀ t₀ h_cyl_mem
  rw [derivWithin_of_mem_nhds (Iic_mem_nhds h_int.2.2), h_v_t_zero] at h_ineq
  nlinarith

/-- Slice-regularity version of `parabolic_no_top_edge_max`: the joint `C²`
hypothesis on `v` is weakened to `C²` spatial slices plus time slices
differentiable within `Iic T`; at the top edge the one-sided
first-derivative test `derivWithin_Iic_nonneg_of_isLocalMaxOn` replaces the
`C¹`-on-an-interval argument. -/
lemma parabolic_no_top_edge_max_of_slice_regularity
    {n : ℕ}
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    {v : E n → ℝ → ℝ}
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ v x' t) x)
    (h_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ v x t') (Set.Iic T) t)
    (h_v_pde_ineq : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ v x' t) x < 0) :
    ∀ x₀ ∈ Ω,
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, T) := by
  intro x₀ hx₀ hmax
  have h_top_mem : ((x₀ : E n), T) ∈ Ω ×ˢ Set.Ioc 0 T :=
    ⟨hx₀, Set.right_mem_Ioc.mpr hT⟩
  -- spatial slice: local max of `x' ↦ v x' T` at `x₀`, so the laplacian is ≤ 0
  have h_nhds : Ω ∈ 𝓝 x₀ := hΩ_open.mem_nhds hx₀
  have h_max_x : IsLocalMax (fun x' ↦ v x' T) x₀ :=
    (show IsMaxOn (fun x' ↦ v x' T) Ω x₀ from fun x' hx' ↦
      hmax (show ((x', T) : E n × ℝ) ∈ closure (Ω ×ˢ Set.Ioc 0 T) from
        subset_closure ⟨hx', Set.right_mem_Ioc.mpr hT⟩)).isLocalMax h_nhds
  have h_vxx_le : laplacian (fun x' ↦ v x' T) x₀ ≤ 0 :=
    local_max_implies_laplacian_nonpos n (h_space x₀ T h_top_mem) h_max_x
  -- time slice: one-sided derivative from below is nonnegative at the max
  have h_t_max : IsLocalMaxOn (fun t ↦ v x₀ t) (Set.Iic T) T :=
    eventually_of_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT))) fun t ht ↦
      hmax (subset_closure (⟨hx₀, ht.2, ht.1⟩ :
        ((x₀ : E n), t) ∈ Ω ×ˢ Set.Ioc 0 T))
  have h_vt_ge : 0 ≤ derivWithin (fun t ↦ v x₀ t) (Set.Iic T) T :=
    derivWithin_Iic_nonneg_of_isLocalMaxOn (h_time x₀ T h_top_mem) h_t_max
  have h_ineq := h_v_pde_ineq x₀ T h_top_mem
  nlinarith

/-- **Weak maximum principle for subsolutions of the heat equation, with
classical `C²₁` slice regularity.** Variant of `heat_equation_max_principle`
whose regularity hypothesis is the classical parabolic class: each spatial
slice `x' ↦ u x' t` is `C²` at each point of the cylinder, and each time
slice `t' ↦ u x t'` is differentiable within `Iic T` (two-sided for
`t < T`, one-sided from below at `t = T`), plus continuity on the closed
cylinder. This is weaker than the joint `C²` hypothesis of
`heat_equation_max_principle` (which also demands a second time
derivative); the conclusion is identical. -/
theorem heat_equation_max_principle_of_slice_regularity
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    (u : E n → ℝ → ℝ)
    (h_cont : ContinuousOn (fun p : E n × ℝ ↦ u p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ u x' t) x)
    (h_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ u x t') (Set.Iic T) t)
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≤ α * laplacian (fun x' ↦ u x' t) x) :
    sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' closure (Ω ×ˢ Set.Ioc 0 T))
      = sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
          (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) := by
  obtain ⟨h_cl_comp, h_cl_ne, h_Γ_comp, h_Γ_ne⟩ :=
    parabolic_compact_nonempty n hΩ_open hΩ_bdd hΩ_ne hT
  have h_cl_comp' : IsCompact (closure (Ω ×ˢ Set.Ioc 0 T)) := h_cl_comp
  have h_cl_ne' : (closure (Ω ×ˢ Set.Ioc 0 T)).Nonempty := h_cl_ne
  have h_Γ_comp' : IsCompact (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T)) := h_Γ_comp
  have h_Γ_ne' : (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T)).Nonempty := h_Γ_ne
  have h_Γ_sub : closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T) ⊆
      closure (Ω ×ˢ Set.Ioc 0 T) := Set.sdiff_subset
  have h_cl_eq : closure (Ω ×ˢ Set.Ioc 0 T) = closure Ω ×ˢ Icc 0 T := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
  have h_Γbdd : BddAbove ((fun p : E n × ℝ ↦ u p.1 p.2) ''
      (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) :=
    (h_Γ_comp'.image_of_continuousOn (h_cont.mono h_Γ_sub)).bddAbove
  refine le_antisymm ?_ (csSup_le (h_Γ_ne'.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    exact le_csSup (h_cl_comp'.image_of_continuousOn h_cont).bddAbove ⟨p, h_Γ_sub hp, rfl⟩)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have h_comp_clΩ : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  let M := max (1 : ℝ) (sSup ((fun x : E n ↦ ‖x‖ ^ 2) '' closure Ω))
  have hM_pos : 0 < M := lt_max_iff.mpr (Or.inl zero_lt_one)
  let ε := δ / M
  have hε : 0 < ε := div_pos hδ hM_pos
  have h_norm_sq_le : ∀ x ∈ closure Ω, ‖x‖ ^ 2 ≤ M := fun x hx ↦
    (le_csSup (h_comp_clΩ.image_of_continuousOn
      (continuous_norm.pow 2).continuousOn).bddAbove
      (Set.mem_image_of_mem _ hx)).trans (le_max_right 1 _)
  let v := fun x t ↦ u x t + ε * ‖x‖ ^ 2
  have hc_v_term : Continuous (fun p : E n × ℝ ↦ ε * ‖p.1‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)
  have h_v_cont : ContinuousOn (fun p : E n × ℝ ↦ v p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)) := h_cont.add hc_v_term.continuousOn
  -- slice regularity of the perturbed function
  have h_v_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ v x' t) x := fun x t hxt ↦
    (h_space x t hxt).add (contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id))
  have h_v_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ v x t') (Set.Iic T) t := fun x t hxt ↦
    (h_time x t hxt).add (differentiableWithinAt_const (ε * ‖x‖ ^ 2))
  have h_strict : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * laplacian (fun x' ↦ v x' t) x < 0 := by
    intro x t hxt
    refine lt_of_le_of_lt
      (parabolic_perturbation_ineq_of_slice_regularity hn hα hε rfl h_space h_pde
        x t hxt) ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_pos : (0 : ℝ) < 2 * (n : ℝ) * α * ε := by positivity
    linarith
  obtain ⟨s, hs_Γ, hs_max⟩ :=
    parabolic_max_on_boundary hΩ_open hΩ_bdd hΩ_ne hT h_v_cont
      (parabolic_no_interior_max_of_slice_regularity hΩ_open hα h_v_space h_v_time h_strict)
      (parabolic_no_top_edge_max_of_slice_regularity hΩ_open hT hα h_v_space h_v_time h_strict)
  have hs1_cl : s.1 ∈ closure Ω := (h_cl_eq ▸ hs_Γ.1).1
  refine csSup_le (h_cl_ne'.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    calc u p.1 p.2
      _ ≤ v p.1 p.2 := le_add_of_nonneg_right (by positivity)
      _ ≤ v s.1 s.2 := hs_max p hp
      _ = u s.1 s.2 + ε * ‖s.1‖ ^ 2 := rfl
      _ ≤ sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
            (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) + ε * M :=
          add_le_add (le_csSup h_Γbdd ⟨s, hs_Γ, rfl⟩)
            (mul_le_mul_of_nonneg_left (h_norm_sq_le s.1 hs1_cl) hε.le)
      _ = sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
            (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) + δ := by
          rw [div_mul_cancel₀ δ hM_pos.ne']

/-- **Weak minimum principle for supersolutions of the heat equation, with
classical `C²₁` slice regularity.** Variant of `heat_equation_min_principle`
with the regularity hypothesis weakened exactly as in
`heat_equation_max_principle_of_slice_regularity`. Proved by applying the
slice-regularity maximum principle to `-u`. -/
theorem heat_equation_min_principle_of_slice_regularity
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    (u : E n → ℝ → ℝ)
    (h_cont : ContinuousOn (fun p : E n × ℝ ↦ u p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ u x' t) x)
    (h_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ u x t') (Set.Iic T) t)
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≥ α * laplacian (fun x' ↦ u x' t) x) :
    sInf ((fun p : E n × ℝ ↦ u p.1 p.2) '' closure (Ω ×ˢ Set.Ioc 0 T))
      = sInf ((fun p : E n × ℝ ↦ u p.1 p.2) ''
          (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) := by
  have h_max := heat_equation_max_principle_of_slice_regularity hn hΩ_open hΩ_bdd
    hΩ_ne hT hα
    (fun x t ↦ -u x t)
    (h_cont.neg)
    (fun x t hxt ↦ (h_space x t hxt).neg)
    (fun x t hxt ↦ (h_time x t hxt).neg)
    (fun x t hxt ↦ by
      have h1 : derivWithin (fun t' ↦ -u x t') (Set.Iic T) t
          = -derivWithin (fun t' ↦ u x t') (Set.Iic T) t := derivWithin.fun_neg
      have h2 : laplacian (fun x' ↦ -u x' t) x = -laplacian (fun x' ↦ u x' t) x :=
        laplacian_neg n (fun x' ↦ u x' t) x
      rw [h1, h2]
      have := h_pde x t hxt
      linarith)
  have h_img : ∀ A : Set (E n × ℝ),
      (fun p : E n × ℝ ↦ -u p.1 p.2) '' A = -((fun p : E n × ℝ ↦ u p.1 p.2) '' A) := by
    intro A
    ext y
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by ring⟩
    · rintro ⟨p, hp, hy⟩; exact ⟨p, hp, by linarith⟩
  rw [h_img, h_img, Real.sSup_neg, Real.sSup_neg, neg_inj] at h_max
  exact h_max
