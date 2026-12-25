import Mathlib.Analysis.ODE.Gronwall
import PDE.Basics.Transport.CharacteristicsFirstOrder2D
import PDE.Equations.Hyperbolic.BurgersImplicitSolution

/-!
# Characteristics for the scalar equation `u_t + a(u) u_x = 0`

For a `C¹` velocity `a` and initial data `u(x,0) = f(x)`, the characteristics of
`u_t + a(u) u_x = 0` are the straight lines `x = ξ + t a(f(ξ))`, along which a classical solution is
constant.  This file records the standard consequences for the Cauchy problem, in the coordinates
`u : ℝ → ℝ → ℝ` (`x` first) with slice derivatives `Wave.dx`, `Wave.dt`.

* `IsClassicalSolution a f T u` — a classical solution on `ℝ × [0, T)`: jointly `C¹` on
  `ℝ × [0, T)`, the equation at every interior point `0 < t < T`, and the initial condition.
* **A priori characteristic identity** (`IsClassicalSolution.eq_along_characteristic`): every
  classical solution satisfies `u(ξ + t a(f ξ), t) = f ξ` for `0 ≤ t < T`.  The proof is Grönwall's
  inequality for `φ(t) = u(ξ + t a(f ξ), t) − f ξ`, whose derivative is
  `(a(f ξ) − a(u)) u_x`; the mean value bound on `a` gives `|φ'| ≤ K C |φ|`.
* **Derivative along characteristics** (`IsClassicalSolution.dx_mul_eq`): for `C¹` data,
  `u_x(ξ + t a(f ξ), t) · (1 + t (a∘f)'(ξ)) = f'(ξ)` for `0 < t < T`.  Hence
  (`one_add_ne_zero`, `one_add_pos`, `lifespan_le`) wherever `f'(ξ) ≠ 0` the factor
  `1 + t (a∘f)'(ξ)` stays positive on `[0, T)`, so if `(a∘f)'(ξ) < 0` the lifespan satisfies
  `T ≤ −1/(a∘f)'(ξ)` — the gradient catastrophe/breaking time bound.
* **Existence and uniqueness for bounded data** via the Burgers label machinery with
  `g = a ∘ f` (`Burgers.BreakingData g M B`): `solFlux a f x t = f(ζ(x,t))`, where `ζ` is the
  inverse of the characteristic map `ζ ↦ ζ + t g(ζ)`, is jointly `C¹` on `ℝ × [0, 1/M)`
  (`contDiffAt_solFlux`), takes the data (`solFlux_zero`), solves the equation (`solFlux_pde`),
  is a classical solution on `[0, T)` for `T ≤ 1/M` (`isClassicalSolution_solFlux`), and every
  classical solution on such an interval coincides with it (`IsClassicalSolution.eq_solFlux`).
-/

open Wave Set Filter Topology Function

namespace Hyperbolic

/-- A **classical solution** of `u_t + a(u) u_x = 0` on `ℝ × [0, T)` with data `u(·, 0) = f`:
jointly `C¹` on `ℝ × [0, T)`, the equation at every interior point, and the initial condition. -/
structure IsClassicalSolution (a f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (uncurry u) (univ ×ˢ Ico 0 T)
  pde : ∀ x t, 0 < t → t < T → dt u x t + a (u x t) * dx u x t = 0
  init : ∀ x, u x 0 = f x

namespace IsClassicalSolution

variable {a f : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}

/-- The open strip `ℝ × (0, T)` is a neighbourhood of each of its points inside `ℝ × [0, T)`. -/
theorem strip_mem_nhds {x t : ℝ} (ht : 0 < t) (htT : t < T) :
    (univ ×ˢ Ico 0 T : Set (ℝ × ℝ)) ∈ 𝓝 (x, t) := by
  apply Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht, htT⟩)
  rintro ⟨y, s⟩ ⟨_, hs⟩
  exact ⟨trivial, hs.1.le, hs.2⟩

/-- Joint differentiability at interior points. -/
theorem differentiableAt (hu : IsClassicalSolution a f T u) {x t : ℝ} (ht : 0 < t) (htT : t < T) :
    DifferentiableAt ℝ (uncurry u) (x, t) :=
  (hu.contDiffOn.contDiffAt (strip_mem_nhds ht htT)).differentiableAt one_ne_zero

/-- **A priori characteristic identity.** A classical solution is constant along the straight
characteristic `t ↦ ξ + t a(f ξ)`: `u(ξ + t a(f ξ), t) = f ξ` for `0 ≤ t < T`. -/
theorem eq_along_characteristic (ha : ContDiff ℝ 1 a) (hu : IsClassicalSolution a f T u)
    {ξ t : ℝ} (ht : 0 ≤ t) (htT : t < T) : u (ξ + t * a (f ξ)) t = f ξ := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [hu.init]
  set c := a (f ξ) with hc
  set S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T with hS
  set X : ℝ → ℝ := fun s => ξ + s * c with hX
  set φ : ℝ → ℝ := fun s => u (X s) s - f ξ with hφ
  have hφ0 : φ 0 = 0 := by simp [φ, X, hu.init]
  have hcurve : Continuous (fun s => (X s, s)) := by fun_prop
  have hmaps : MapsTo (fun s => (X s, s)) (Icc 0 t) S := fun s hs =>
    ⟨trivial, hs.1, lt_of_le_of_lt hs.2 htT⟩
  have hcontφ : ContinuousOn φ (Icc 0 t) := by
    have : ContinuousOn (fun s => uncurry u (X s, s)) (Icc 0 t) :=
      hu.contDiffOn.continuousOn.comp hcurve.continuousOn hmaps
    exact this.sub continuousOn_const
  -- bound on `u` along the curve, hence a Lipschitz bound for `a` on the relevant interval
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontφ
  have hR₀0 : 0 ≤ R₀ := le_trans (norm_nonneg _) (hR₀ 0 ⟨le_rfl, ht⟩)
  set R := |f ξ| + R₀ with hR
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) (ha.continuous_deriv le_rfl).continuousOn
  have hfξ : f ξ ∈ Icc (-R) R := by
    have := abs_le.mp (le_refl |f ξ|)
    constructor <;> linarith
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK (f ξ) hfξ)
  have hlip : ∀ s ∈ Icc 0 t, |a (f ξ) - a (u (X s) s)| ≤ K * |φ s| := by
    intro s hs
    have hφs := hR₀ s hs
    rw [Real.norm_eq_abs] at hφs
    have hus : u (X s) s ∈ Icc (-R) R := by
      have h1 := abs_le.mp hφs
      have h2 := abs_le.mp (le_refl |f ξ|)
      simp only [φ] at h1
      constructor <;> linarith
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := a)
      (fun x _ => (ha.differentiable one_ne_zero) x) (fun x hx => hK x hx) (convex_Icc _ _) hus hfξ
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc |a (f ξ) - a (u (X s) s)| ≤ K * |f ξ - u (X s) s| := this
      _ = K * |φ s| := by
        congr 1
        rw [← abs_neg]
        congr 1
        simp only [φ]
        ring
  -- bound on `u_x` along the curve, via continuity of the (within) derivative up to `t = 0`
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)
  have hDcont : ContinuousOn (fun s => fderivWithin ℝ (uncurry u) S (X s, s)) (Icc 0 t) :=
    (hu.contDiffOn.continuousOn_fderivWithin hUD le_rfl).comp hcurve.continuousOn hmaps
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hDcont
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨le_rfl, ht⟩)
  have hsS : ∀ s ∈ Ioo 0 t, S ∈ 𝓝 (X s, s) := fun s hs =>
    strip_mem_nhds hs.1 (hs.2.trans htT)
  have hdiff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ (uncurry u) (X s, s) := fun s hs =>
    hu.differentiableAt hs.1 (hs.2.trans htT)
  have hdx_eq : ∀ s ∈ Ioo 0 t, dx u (X s) s = fderivWithin ℝ (uncurry u) S (X s, s) (1, 0) := by
    intro s hs
    rw [fderivWithin_of_mem_nhds (hsS s hs),
      Characteristics.fderiv_apply_one_zero_eq_deriv (hdiff s hs)]
    rfl
  have hdx_bound : ∀ s ∈ Ioo 0 t, |dx u (X s) s| ≤ C := by
    intro s hs
    rw [hdx_eq s hs]
    have hn : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc |fderivWithin ℝ (uncurry u) S (X s, s) (1, 0)|
        = ‖fderivWithin ℝ (uncurry u) S (X s, s) (1, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderivWithin ℝ (uncurry u) S (X s, s)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * 1 := by
          rw [hn]
          exact mul_le_mul_of_nonneg_right (hC s ⟨hs.1.le, hs.2.le⟩) zero_le_one
      _ = C := mul_one C
  -- derivative of `φ` at interior points
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivAt φ ((c - a (u (X s) s)) * dx u (X s) s) s := by
    intro s hs
    have hXd : HasDerivAt X c s := by
      have h0 : HasDerivAt (fun y : ℝ => ξ + y * c) c s := by
        simpa using ((hasDerivAt_id' s).mul_const c).const_add ξ
      exact h0
    have h := Characteristics.hasDerivAt_comp_curve (u := uncurry u) (X := X)
      (Y := fun s => s) (hdiff s hs) hXd (hasDerivAt_id s)
    have e1 : fderiv ℝ (uncurry u) (X s, s) (1, 0) = dx u (X s) s := by
      rw [Characteristics.fderiv_apply_one_zero_eq_deriv (hdiff s hs)]; rfl
    have e2 : fderiv ℝ (uncurry u) (X s, s) (0, 1) = dt u (X s) s := by
      rw [Characteristics.fderiv_apply_zero_one_eq_deriv (hdiff s hs)]; rfl
    have hpde := hu.pde (X s) s hs.1 (hs.2.trans htT)
    have h' : HasDerivAt φ (c * dx u (X s) s + 1 * dt u (X s) s) s := by
      have := h.sub_const (f ξ)
      rw [e1, e2] at this
      exact this
    convert h' using 1
    linarith
  -- Grönwall on `[ε, t]`
  have hbound : ∀ ε ∈ Ioo 0 t, |φ t| ≤ |φ ε| * Real.exp (K * C * t) := by
    intro ε hε
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := φ)
      (f' := fun s => (c - a (u (X s) s)) * dx u (X s) s) (δ := ‖φ ε‖) (K := K * C) (ε := 0)
      (a := ε) (b := t) (hcontφ.mono (Icc_subset_Icc hε.1.le le_rfl))
      (fun s hs => (hderiv s ⟨hε.1.trans_le hs.1, hs.2⟩).hasDerivWithinAt) le_rfl
      (fun s hs => by
        have hs' : s ∈ Icc 0 t := ⟨hε.1.le.trans hs.1, hs.2.le⟩
        have hsopen : s ∈ Ioo 0 t := ⟨hε.1.trans_le hs.1, hs.2⟩
        rw [add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have h1 := hlip s hs'
        have h2 := hdx_bound s hsopen
        calc |c - a (u (X s) s)| * |dx u (X s) s| ≤ (K * |φ s|) * C :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = K * C * |φ s| := by ring)
    have := hg t ⟨hε.2.le, le_rfl⟩
    rw [gronwallBound_ε0, Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc |φ t| ≤ |φ ε| * Real.exp (K * C * (t - ε)) := this
      _ ≤ |φ ε| * Real.exp (K * C * t) := by
          gcongr
          nlinarith [hε.1, hK0, hC0, mul_nonneg hK0 hC0]
  -- let `ε → 0⁺`
  show u (X t) t = f ξ
  by_contra hne
  have hpos : 0 < |φ t| := by
    simp only [φ]
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  set E := Real.exp (K * C * t) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hcw : ContinuousWithinAt φ (Icc 0 t) 0 := hcontφ 0 ⟨le_rfl, ht⟩
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ, hδ'⟩ := hcw (|φ t| / E) (div_pos hpos hEpos)
  set ε := min (δ / 2) (t / 2) with hεdef
  have hε : ε ∈ Ioo 0 t :=
    ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hdist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h1 := hδ' ⟨hε.1.le, hε.2.le⟩ hdist
  rw [Real.dist_eq, hφ0, sub_zero, lt_div_iff₀ hEpos] at h1
  have h2 := hbound ε hε
  linarith

/-- **Derivative along characteristics.** For `C¹` data and `0 < t < T`,
`u_x(ξ + t a(f ξ), t) · (1 + t (a∘f)'(ξ)) = f'(ξ)`. -/
theorem dx_mul_eq (ha : ContDiff ℝ 1 a) (hf : ContDiff ℝ 1 f) (hu : IsClassicalSolution a f T u)
    {ξ t : ℝ} (ht : 0 < t) (htT : t < T) :
    dx u (ξ + t * a (f ξ)) t * (1 + t * deriv (a ∘ f) ξ) = deriv f ξ := by
  have hg : ContDiff ℝ 1 (a ∘ f) := ha.comp hf
  have hX : HasDerivAt (fun ζ => ζ + t * a (f ζ)) (1 + t * deriv (a ∘ f) ξ) ξ := by
    have h1 : HasDerivAt (a ∘ f) (deriv (a ∘ f) ξ) ξ :=
      ((hg.differentiable one_ne_zero) ξ).hasDerivAt
    have h2 : HasDerivAt (fun ζ => t * (a ∘ f) ζ) (t * deriv (a ∘ f) ξ) ξ := h1.const_mul t
    have h3 : HasDerivAt (fun ζ => ζ + t * (a ∘ f) ζ) (1 + t * deriv (a ∘ f) ξ) ξ :=
      (hasDerivAt_id' ξ).add h2
    exact h3
  have hdiff : DifferentiableAt ℝ (uncurry u) (ξ + t * a (f ξ), t) := hu.differentiableAt ht htT
  have hslice : HasDerivAt (fun x => u x t) (dx u (ξ + t * a (f ξ)) t) (ξ + t * a (f ξ)) := by
    have h1 : DifferentiableAt ℝ (fun x : ℝ => (x, t)) (ξ + t * a (f ξ)) :=
      differentiableAt_id.prodMk (differentiableAt_const t)
    have h2 : DifferentiableAt ℝ (uncurry u ∘ fun x : ℝ => (x, t)) (ξ + t * a (f ξ)) :=
      DifferentiableAt.comp (ξ + t * a (f ξ)) hdiff h1
    have : DifferentiableAt ℝ (fun x => u x t) (ξ + t * a (f ξ)) := h2
    exact this.hasDerivAt
  have hcomp := hslice.comp ξ hX
  have hf' : HasDerivAt f (deriv f ξ) ξ := ((hf.differentiable one_ne_zero) ξ).hasDerivAt
  have hcomp' : HasDerivAt f (dx u (ξ + t * a (f ξ)) t * (1 + t * deriv (a ∘ f) ξ)) ξ :=
    hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ζ =>
      (hu.eq_along_characteristic ha (ξ := ζ) ht.le htT).symm)
  exact hcomp'.unique hf'

/-- Where `f'(ξ) ≠ 0`, the characteristic Jacobian `1 + t (a∘f)'(ξ)` cannot vanish for
`0 < t < T`. -/
theorem one_add_ne_zero (ha : ContDiff ℝ 1 a) (hf : ContDiff ℝ 1 f)
    (hu : IsClassicalSolution a f T u) {ξ : ℝ} (hξ : deriv f ξ ≠ 0) {t : ℝ} (ht : 0 < t)
    (htT : t < T) : 1 + t * deriv (a ∘ f) ξ ≠ 0 := by
  intro h0
  have := hu.dx_mul_eq ha hf (ξ := ξ) ht htT
  rw [h0, mul_zero] at this
  exact hξ this.symm

/-- **Lifespan bound.** If `f'(ξ) ≠ 0` and `(a∘f)'(ξ) < 0`, a classical solution on `[0, T)`
has `T ≤ −1/(a∘f)'(ξ)`. -/
theorem lifespan_le (ha : ContDiff ℝ 1 a) (hf : ContDiff ℝ 1 f)
    (hu : IsClassicalSolution a f T u) {ξ : ℝ} (hξ : deriv f ξ ≠ 0)
    (hm : deriv (a ∘ f) ξ < 0) : T ≤ -1 / deriv (a ∘ f) ξ := by
  by_contra h
  rw [not_le] at h
  have hpos : 0 < -1 / deriv (a ∘ f) ξ := div_pos_of_neg_of_neg (by norm_num) hm
  apply hu.one_add_ne_zero ha hf hξ hpos h
  rw [div_mul_cancel₀ (-1 : ℝ) hm.ne]
  norm_num

/-- Where `f'(ξ) ≠ 0`, the characteristic Jacobian stays positive on `[0, T)`. -/
theorem one_add_pos (ha : ContDiff ℝ 1 a) (hf : ContDiff ℝ 1 f)
    (hu : IsClassicalSolution a f T u) {ξ : ℝ} (hξ : deriv f ξ ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (htT : t < T) : 0 < 1 + t * deriv (a ∘ f) ξ := by
  rcases le_or_gt 0 (deriv (a ∘ f) ξ) with hm | hm
  · nlinarith
  · have hT := hu.lifespan_le ha hf hξ hm
    have : t < -1 / deriv (a ∘ f) ξ := htT.trans_le hT
    rw [lt_div_iff_of_neg hm] at this
    linarith

end IsClassicalSolution

/-! ## Existence and uniqueness for bounded data -/

section Existence

variable {a f : ℝ → ℝ} {M B : ℝ}

/-- **The solution** `u(x,t) = f(ζ(x,t))`, where `ζ(x,t)` is the label of the characteristic
through `(x,t)`: the inverse of `ζ ↦ ζ + t a(f ζ)` (`Burgers.label (a ∘ f) t`). -/
noncomputable def solFlux (a f : ℝ → ℝ) (x t : ℝ) : ℝ := f (Burgers.label (a ∘ f) t x)

theorem solFlux_zero (h : Burgers.BreakingData (a ∘ f) M B) (x : ℝ) : solFlux a f x 0 = f x := by
  simp [solFlux, Burgers.label_zero h]

theorem hasDerivAt_solFlux_x (hf : ContDiff ℝ 1 f) (h : Burgers.BreakingData (a ∘ f) M B) {t : ℝ}
    (ht : 0 ≤ t) (htM : t * M < 1) (x : ℝ) :
    HasDerivAt (fun x => solFlux a f x t)
      (deriv f (Burgers.label (a ∘ f) t x) *
        (1 / (1 + t * deriv (a ∘ f) (Burgers.label (a ∘ f) t x)))) x :=
  ((hf.differentiable one_ne_zero) _).hasDerivAt.comp x (Burgers.hasDerivAt_label_x h ht htM x)

theorem hasDerivAt_solFlux_t (hf : ContDiff ℝ 1 f) (h : Burgers.BreakingData (a ∘ f) M B) {t : ℝ}
    (ht : 0 ≤ t) (htM : t * M < 1) (x : ℝ) :
    HasDerivAt (fun t => solFlux a f x t)
      (deriv f (Burgers.label (a ∘ f) t x) *
        (-(a ∘ f) (Burgers.label (a ∘ f) t x) /
          (1 + t * deriv (a ∘ f) (Burgers.label (a ∘ f) t x)))) t :=
  ((hf.differentiable one_ne_zero) _).hasDerivAt.comp t (Burgers.hasDerivAt_label_t h ht htM x)

/-- `solFlux` solves `u_t + a(u) u_x = 0` on `ℝ × [0, 1/M)`. -/
theorem solFlux_pde (hf : ContDiff ℝ 1 f) (h : Burgers.BreakingData (a ∘ f) M B) {t : ℝ}
    (ht : 0 ≤ t) (htM : t * M < 1) (x : ℝ) :
    dt (solFlux a f) x t + a (solFlux a f x t) * dx (solFlux a f) x t = 0 := by
  have hx := (hasDerivAt_solFlux_x hf h ht htM x).deriv
  have htd := (hasDerivAt_solFlux_t hf h ht htM x).deriv
  simp only [dx, dt]
  rw [hx, htd]
  simp only [solFlux, Function.comp_apply]
  ring

/-- `solFlux` is jointly `C¹` at every `(x, t)` with `0 ≤ t < 1/M`. -/
theorem contDiffAt_solFlux (hf : ContDiff ℝ 1 f) (h : Burgers.BreakingData (a ∘ f) M B) {t : ℝ}
    (ht : 0 ≤ t) (htM : t * M < 1) (x : ℝ) :
    ContDiffAt ℝ 1 (uncurry (solFlux a f)) (x, t) := by
  have hl : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Burgers.label (a ∘ f) p.2 p.1) (x, t) := by
    have := Burgers.contDiffAt_label h (n := 1) le_rfl h.contDiff ht htM x
    exact_mod_cast this
  exact hf.contDiffAt.comp (x, t) hl

/-- `solFlux` is a classical solution on `[0, T)` for every `T ≤ 1/M`. -/
theorem isClassicalSolution_solFlux (hf : ContDiff ℝ 1 f) (h : Burgers.BreakingData (a ∘ f) M B)
    {T : ℝ} (hT : T ≤ 1 / M) : IsClassicalSolution a f T (solFlux a f) where
  contDiffOn := by
    intro p hp
    have htM : p.2 * M < 1 := by
      have := hp.2.2.trans_le hT
      rwa [lt_div_iff₀ h.M_pos] at this
    exact (contDiffAt_solFlux hf h hp.2.1 htM p.1).contDiffWithinAt
  pde := fun x t ht htT => by
    have htM : t * M < 1 := by
      have := htT.trans_le hT
      rwa [lt_div_iff₀ h.M_pos] at this
    exact solFlux_pde hf h ht.le htM x
  init := solFlux_zero h

/-- **Uniqueness.** Every classical solution on `[0, T)`, `T ≤ 1/M`, equals `solFlux`. -/
theorem IsClassicalSolution.eq_solFlux (ha : ContDiff ℝ 1 a) (h : Burgers.BreakingData (a ∘ f) M B)
    {T : ℝ} (hT : T ≤ 1 / M) {v : ℝ → ℝ → ℝ} (hv : IsClassicalSolution a f T v) {x t : ℝ}
    (ht : 0 ≤ t) (htT : t < T) : v x t = solFlux a f x t := by
  have htM : t * M < 1 := by
    have := htT.trans_le hT
    rwa [lt_div_iff₀ h.M_pos] at this
  have hc : Burgers.charMap (a ∘ f) t (Burgers.label (a ∘ f) t x) = x :=
    Burgers.charMap_label h ht htM x
  have := hv.eq_along_characteristic ha (ξ := Burgers.label (a ∘ f) t x) ht htT
  simp only [Burgers.charMap, Function.comp_apply] at hc
  rw [hc] at this
  exact this

end Existence

end Hyperbolic
