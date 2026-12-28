import PDE.FunctionSpaces.SobolevSpace.SmoothCutoffProduct
import PDE.FunctionSpaces.SobolevSpace.BoundedDomainElementsLp
import PDE.FunctionSpaces.SobolevSpace.SmoothCutoffExistence
import PDE.FunctionSpaces.SobolevSpace.TestFunctionsDenseWkp

/-!
# Extension of `W^{1,p}` functions on the (sup-norm) unit ball by reflection

We construct a bounded extension `W^{1,p}(B) → W^{1,p}(ℝᵈ)` for the **sup-norm unit ball**
`B = Metric.ball (0 : Fin d → ℝ) 1 = (-1,1)ᵈ` (the cube) — see the discussion below on the
choice of model — by successive *even reflections across the faces*.

## Mathematical content

* `reflect i c` is the reflection `x ↦ x − 2(xᵢ − c) eᵢ` across the hyperplane `{xᵢ = c}`: an
  affine, measure-preserving involution of `ℝᵈ`.
* **Reflection step** (`exists_reflectExt`): let `V` be a bounded open set, `A = V ∩ {σ(xᵢ−c) < 0}`
  the part of `V` on one side of the hyperplane (`σ = ±1`), and assume the other part
  `V ∩ {σ(xᵢ−c) > 0}` is contained in the reflection of `A`. Then every `u ∈ W^{1,p}(A)` has an
  extension `w ∈ W^{1,p}(V)`, `w = u` a.e. on `A`, `w = u ∘ reflect` on the other side, with
  `‖w‖ ≤ 2‖u‖`. The weak derivatives are `∂ⱼw = ∂ⱼu` on `A` and `∂ⱼw = ±(∂ⱼu) ∘ reflect` on the
  other side (sign `−1` exactly for `j = i`).

  The proof is the classical one: for a test function `ψ ∈ C_c^∞(V)` the change of variables
  turns `∫_V w ∂ⱼψ` into `∫_A u ∂ⱼΨ` with `Ψ = ψ ± ψ ∘ reflect`, which is *even* (tangential
  `j ≠ i`) or *odd* (normal `j = i`) with respect to the reflection. The identity
  `∫_A u ∂ⱼΨ = −∫_A ∂ⱼu Ψ` for such `Ψ` (which is not compactly supported in `A`: its support
  touches the hyperplane) is obtained by inserting one-sided cutoffs `ζₙ = ζₙ(xᵢ)` vanishing near
  the hyperplane and passing to the limit by dominated convergence; the error term
  `∫ u Ψ ∂ⱼζₙ` vanishes identically for `j ≠ i` and tends to zero for `j = i` because the odd
  function `Ψ` satisfies `|Ψ(x)| ≤ L |xᵢ − c|` while `|∂ᵢζₙ| ≲ n` is supported where
  `|xᵢ − c| ≲ 1/n`.
* Iterating the step coordinate by coordinate extends `u ∈ W^{1,p}((-1,1)ᵈ)` to `W^{1,p}((-3,3)ᵈ)`
  (`exists_ext_cubeK`); a smooth cutoff and extension by zero (`exists_zeroExt`) then give
  `Eu ∈ W^{1,p}(ℝᵈ)` with `Eu = u` a.e. on `B`, `Eu = 0` outside `Metric.ball 0 3`, and
  `‖Eu‖ ≤ C_d ‖u‖` (`exists_extension_ball`).
* `WkpU.restrict`: restriction `W^{1,p}(ℝᵈ) → W^{1,p}(U')`, non-expansive; the restriction of
  `Eu` to a ball `U' ⊇ closedBall 0 4` lies in `W₀^{1,p}(U')` (`restrict_mem_WkpU0`), which is the
  form needed to feed the `H¹₀`-compactness theorem in `RellichKondrachovBall.lean`.

## Choice of model for the ball

The library models `ℝᵈ` as `Fin d → ℝ` with the sup norm, so `Metric.ball 0 1` is the cube
`(-1,1)ᵈ`. For this domain the boundary reflections are the *affine isometries* `reflect i c`, so
the change of variables in the weak-derivative identity is exact and needs no approximation
argument. (For the Euclidean ball `{Σxᵢ² < 1}` of `RadialPowerSobolev.lean` one would need the
chain rule for weak derivatives under the non-linear diffeomorphism `x ↦ x/|x|²`, which is not
available; this is the only obstruction to transporting the results below to that model.)
-/

open MeasureTheory ENNReal Filter Topology Set
open scoped ContDiff

namespace Sobolev

variable {d : ℕ+}

/-! ## The reflection across a coordinate hyperplane -/

/-- Reflection `x ↦ x − 2 (xᵢ − c) eᵢ` across the hyperplane `{x | x i = c}`. -/
noncomputable def reflect (i : Fin d) (c : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  x - (2 * (x i - c)) • Pi.single i (1 : ℝ)

/-- The sign `±1` by which `∂ⱼ` transforms under `reflect i c`: `−1` iff `j = i`. -/
noncomputable def refSign (i j : Fin d) : ℝ := if j = i then -1 else 1

theorem refSign_self (i : Fin d) : refSign i i = -1 := by simp [refSign]

theorem refSign_of_ne {i j : Fin d} (h : j ≠ i) : refSign i j = 1 := by simp [refSign, h]

theorem refSign_mul_self (i j : Fin d) : refSign i j * refSign i j = 1 := by
  unfold refSign; split_ifs <;> norm_num

theorem abs_refSign (i j : Fin d) : |refSign i j| = 1 := by
  unfold refSign; split_ifs <;> norm_num

theorem reflect_apply_self (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflect i c x i = 2 * c - x i := by
  simp [reflect]; ring

theorem reflect_apply_of_ne (i : Fin d) (c : ℝ) (x : Fin d → ℝ) {j : Fin d} (hj : j ≠ i) :
    reflect i c x j = x j := by
  simp [reflect, hj]

theorem reflect_apply (i : Fin d) (c : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    reflect i c x j = if j = i then 2 * c - x i else x j := by
  split_ifs with h
  · rw [h]; exact reflect_apply_self i c x
  · exact reflect_apply_of_ne i c x h

theorem reflect_involutive (i : Fin d) (c : ℝ) : Function.Involutive (reflect i c) := by
  intro x
  funext j
  by_cases hj : j = i
  · rw [hj, reflect_apply_self, reflect_apply_self]; ring
  · rw [reflect_apply_of_ne _ _ _ hj, reflect_apply_of_ne _ _ _ hj]

theorem reflect_reflect (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflect i c (reflect i c x) = x := reflect_involutive i c x

theorem reflect_injective (i : Fin d) (c : ℝ) : Function.Injective (reflect i c) :=
  (reflect_involutive i c).injective

theorem reflect_apply_self_sub (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflect i c x i - c = -(x i - c) := by
  rw [reflect_apply_self]; ring

theorem norm_sub_reflect (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    ‖x - reflect i c x‖ = 2 * |x i - c| := by
  have : x - reflect i c x = (2 * (x i - c)) • Pi.single i (1 : ℝ) := by
    simp [reflect]
  rw [this, norm_smul, Pi.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two,
    abs_one, mul_one]

theorem reflect_eq_pi (i : Fin d) (c : ℝ) :
    reflect i c = fun x j ↦ (if j = i then (fun t : ℝ ↦ 2 * c - t) else id) (x j) := by
  funext x j
  rw [reflect_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem measurePreserving_reflect (i : Fin d) (c : ℝ) :
    MeasurePreserving (reflect i c) (volume : Measure (Fin d → ℝ)) volume := by
  rw [reflect_eq_pi, volume_pi]
  refine measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume) fun j ↦ ?_
  split_ifs with h
  · exact Measure.measurePreserving_sub_left volume (2 * c)
  · exact MeasurePreserving.id volume

theorem contDiff_reflect (i : Fin d) (c : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (reflect i c) := by
  have h1 : ContDiff ℝ n (fun x : Fin d → ℝ ↦ x i) := contDiff_apply ℝ (fun _ ↦ ℝ) i
  exact contDiff_id.sub (((h1.sub contDiff_const).const_smul (2 : ℝ)).smul contDiff_const)

theorem continuous_reflect (i : Fin d) (c : ℝ) : Continuous (reflect i c) :=
  (contDiff_reflect i c (n := 0)).continuous

theorem measurable_reflect (i : Fin d) (c : ℝ) : Measurable (reflect i c) :=
  (continuous_reflect i c).measurable

/-- The reflection as a measurable equivalence. -/
noncomputable def reflectEquiv (i : Fin d) (c : ℝ) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
  MeasurableEquiv.ofInvolutive (reflect i c) (reflect_involutive i c) (measurable_reflect i c)

theorem reflectEquiv_apply (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflectEquiv i c x = reflect i c x := rfl

theorem measurableEmbedding_reflect (i : Fin d) (c : ℝ) :
    MeasurableEmbedding (reflect i c) :=
  (reflectEquiv i c).measurableEmbedding

/-- The reflection as a homeomorphism. -/
noncomputable def reflectHomeomorph (i : Fin d) (c : ℝ) : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toEquiv := (reflect_involutive i c).toPerm
  continuous_toFun := continuous_reflect i c
  continuous_invFun := continuous_reflect i c

theorem reflectHomeomorph_apply (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflectHomeomorph i c x = reflect i c x := rfl

theorem hasFDerivAt_reflect (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (reflect i c)
      (ContinuousLinearMap.id ℝ (Fin d → ℝ) -
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).smulRight
          (Pi.single i (1 : ℝ) : Fin d → ℝ)) x := by
  have h0 : HasFDerivAt (fun x : Fin d → ℝ ↦ x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x := hasFDerivAt_apply i x
  have h1 : HasFDerivAt (fun x : Fin d → ℝ ↦ 2 * (x i - c))
      ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x := by
    have := (h0.sub_const c).const_mul (2 : ℝ)
    simpa [mul_sub] using this
  have h2 := h1.smul_const (Pi.single i (1 : ℝ) : Fin d → ℝ)
  exact (hasFDerivAt_id x).sub h2

theorem fderiv_reflect_single (i : Fin d) (c : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    fderiv ℝ (reflect i c) x (Pi.single j 1) = refSign i j • Pi.single j (1 : ℝ) := by
  rw [(hasFDerivAt_reflect i c x).fderiv]
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.proj_apply, refSign]
  split_ifs with h
  · subst h
    simp only [Pi.single_eq_same, smul_eq_mul, mul_one]
    funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    simp

/-- Chain rule for the reflection: `∂ⱼ(ψ ∘ reflect)(x) = ±(∂ⱼψ)(reflect x)`. -/
theorem fderiv_comp_reflect_single {ψ : (Fin d → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (i : Fin d) (c : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    fderiv ℝ (fun y ↦ ψ (reflect i c y)) x (Pi.single j 1)
      = refSign i j * fderiv ℝ ψ (reflect i c x) (Pi.single j 1) := by
  have h := (hψ (reflect i c x)).hasFDerivAt.comp x (hasFDerivAt_reflect i c x)
  have h' : HasFDerivAt (fun y ↦ ψ (reflect i c y)) _ x := h
  rw [h'.fderiv, ContinuousLinearMap.comp_apply, ← (hasFDerivAt_reflect i c x).fderiv,
    fderiv_reflect_single, map_smul, smul_eq_mul]

/-- The hyperplane `{x | x i = c}` is Lebesgue-null. -/
theorem volume_hyperplane (i : Fin d) (c : ℝ) :
    volume {x : Fin d → ℝ | x i = c} = 0 := by
  have hsub : {x : Fin d → ℝ | x i = c} ⊆ Set.pi univ (fun j ↦ if j = i then {c} else univ) := by
    intro x hx
    rw [Set.mem_univ_pi]
    intro j
    split_ifs with h
    · subst h; exact hx
    · trivial
  refine measure_mono_null hsub ?_
  rw [volume_pi, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-! ## One-sided smooth cutoffs in one coordinate -/

/-- Bounds for the derivative of `Real.smoothTransition`: it vanishes outside `[0,1]` and is
globally bounded. -/
theorem deriv_smoothTransition_eq_zero_of_neg {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

theorem deriv_smoothTransition_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_smoothTransition.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [deriv_smoothTransition_eq_zero_of_neg ht, abs_zero]; exact le_max_right _ _
    · rw [deriv_smoothTransition_eq_zero_of_one_lt ht, abs_zero]; exact le_max_right _ _

theorem hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
  (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) t).hasDerivAt

/-- The argument of the one-sided cutoff. -/
noncomputable def sideArg (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) : ℝ :=
  -(σ * (x i - c)) * ((n : ℝ) + 1) - 1

/-- One-sided smooth cutoff depending only on `xᵢ`: equals `1` where `σ (xᵢ − c) ≤ −2/(n+1)`
and `0` where `σ (xᵢ − c) ≥ −1/(n+1)`. -/
noncomputable def sideCutoff (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.smoothTransition (sideArg i c σ n x)

theorem sideCutoff_nonneg (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    0 ≤ sideCutoff i c σ n x := Real.smoothTransition.nonneg _

theorem sideCutoff_le_one (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    sideCutoff i c σ n x ≤ 1 := Real.smoothTransition.le_one _

theorem abs_sideCutoff_le_one (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    |sideCutoff i c σ n x| ≤ 1 := by
  rw [abs_of_nonneg (sideCutoff_nonneg i c σ n x)]; exact sideCutoff_le_one i c σ n x

theorem sideCutoff_eq_zero (i : Fin d) (c σ : ℝ) (n : ℕ) {x : Fin d → ℝ}
    (h : -(1 / ((n : ℝ) + 1)) ≤ σ * (x i - c)) : sideCutoff i c σ n x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold sideArg
  have : -(σ * (x i - c)) * ((n : ℝ) + 1) ≤ 1 := by
    have h2 : -(σ * (x i - c)) ≤ 1 / ((n : ℝ) + 1) := by linarith
    calc -(σ * (x i - c)) * ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2 hn.le
      _ = 1 := by field_simp
  linarith

theorem sideCutoff_eq_one (i : Fin d) (c σ : ℝ) (n : ℕ) {x : Fin d → ℝ}
    (h : σ * (x i - c) ≤ -(2 / ((n : ℝ) + 1))) : sideCutoff i c σ n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold sideArg
  have : 2 ≤ -(σ * (x i - c)) * ((n : ℝ) + 1) := by
    have h2 : 2 / ((n : ℝ) + 1) ≤ -(σ * (x i - c)) := by linarith
    calc (2 : ℝ) = 2 / ((n : ℝ) + 1) * ((n : ℝ) + 1) := by field_simp
      _ ≤ -(σ * (x i - c)) * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right h2 hn.le
  linarith

theorem hasFDerivAt_sideArg (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    HasFDerivAt (sideArg i c σ n)
      (((n : ℝ) + 1) • -(σ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i))
      x := by
  have h0 : HasFDerivAt (fun x : Fin d → ℝ ↦ x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x := hasFDerivAt_apply i x
  have h1 := (((h0.sub_const c).const_mul σ).neg.mul_const ((n : ℝ) + 1)).sub_const (1 : ℝ)
  exact h1

theorem contDiff_sideArg (i : Fin d) (c σ : ℝ) (n : ℕ) : ContDiff ℝ ∞ (sideArg i c σ n) := by
  have h1 : ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ x i) := contDiff_apply ℝ (fun _ ↦ ℝ) i
  exact ((((h1.sub contDiff_const).const_smul σ).neg).mul contDiff_const).sub contDiff_const

theorem contDiff_sideCutoff (i : Fin d) (c σ : ℝ) (n : ℕ) : ContDiff ℝ ∞ (sideCutoff i c σ n) :=
  Real.smoothTransition.contDiff.comp (contDiff_sideArg i c σ n)

theorem continuous_sideCutoff (i : Fin d) (c σ : ℝ) (n : ℕ) : Continuous (sideCutoff i c σ n) :=
  (contDiff_sideCutoff i c σ n).continuous

theorem hasFDerivAt_sideCutoff (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) :
    HasFDerivAt (sideCutoff i c σ n)
      ((deriv Real.smoothTransition (sideArg i c σ n x)) •
        (((n : ℝ) + 1) • -(σ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)))
      x :=
  (hasDerivAt_smoothTransition _).comp_hasFDerivAt x (hasFDerivAt_sideArg i c σ n x)

theorem fderiv_sideCutoff_single (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) (j : Fin d) :
    fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1)
      = if j = i then deriv Real.smoothTransition (sideArg i c σ n x) * (-(σ * ((n : ℝ) + 1)))
        else 0 := by
  rw [(hasFDerivAt_sideCutoff i c σ n x).fderiv]
  simp only [_root_.smul_apply, _root_.neg_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp only [Pi.single_eq_same, mul_one]; ring
  · rw [Pi.single_eq_of_ne (Ne.symm h)]; ring

theorem fderiv_sideCutoff_single_of_ne (i : Fin d) (c σ : ℝ) (n : ℕ) (x : Fin d → ℝ) {j : Fin d}
    (hj : j ≠ i) : fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1) = 0 := by
  rw [fderiv_sideCutoff_single, ite_eq_right hj]

/-- Far from the hyperplane (`|xᵢ − c| > 2/(n+1)`) the cutoff is locally constant. -/
theorem fderiv_sideCutoff_eq_zero_of_far (i : Fin d) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ)
    {x : Fin d → ℝ} (hx : 2 / ((n : ℝ) + 1) < |x i - c|) (j : Fin d) :
    fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1) = 0 := by
  rw [fderiv_sideCutoff_single]
  split_ifs with h
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (2 : ℝ) < |x i - c| * ((n : ℝ) + 1) := by
      rwa [div_lt_iff₀ hn] at hx
    have hcases : |σ * (x i - c)| = |x i - c| := by
      rcases hσ with rfl | rfl <;> simp [abs_sub_comm]
    have key : sideArg i c σ n x < 0 ∨ 1 < sideArg i c σ n x := by
      unfold sideArg
      rcases le_or_gt 0 (σ * (x i - c)) with hs | hs
      · left
        have : σ * (x i - c) = |x i - c| := by rw [← hcases, abs_of_nonneg hs]
        rw [this]; nlinarith
      · right
        have : -(σ * (x i - c)) = |x i - c| := by rw [← hcases, abs_of_neg hs]
        rw [this]; nlinarith
    rcases key with hk | hk
    · rw [deriv_smoothTransition_eq_zero_of_neg hk, zero_mul]
    · rw [deriv_smoothTransition_eq_zero_of_one_lt hk, zero_mul]
  · rfl

theorem abs_fderiv_sideCutoff_le (i : Fin d) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ)
    {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (x : Fin d → ℝ) (j : Fin d) :
    |fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1)| ≤ M * ((n : ℝ) + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [fderiv_sideCutoff_single]
  split_ifs with h
  · rw [abs_mul, abs_neg, abs_mul]
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [hσ1, one_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  · rw [abs_zero]; positivity

theorem tsupport_sideCutoff_subset (i : Fin d) (c σ : ℝ) (n : ℕ) :
    tsupport (sideCutoff i c σ n) ⊆ {x | σ * (x i - c) ≤ -(1 / ((n : ℝ) + 1))} := by
  refine closure_minimal ?_ (isClosed_le (by fun_prop) continuous_const)
  intro x hx
  by_contra hcon
  rw [mem_ofPred_eq, not_le] at hcon
  exact hx (sideCutoff_eq_zero i c σ n hcon.le)

theorem tendsto_two_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  rw [mul_zero] at this
  refine this.congr fun n ↦ ?_
  rw [mul_one_div]

/-- For `x` strictly on the negative side, `sideCutoff n x = 1` for all large `n`. -/
theorem eventually_sideCutoff_eq_one (i : Fin d) (c σ : ℝ) (n₀ : ℕ) {x : Fin d → ℝ}
    (hx : σ * (x i - c) < 0) :
    ∀ᶠ n : ℕ in atTop, sideCutoff i c σ n x = 1 := by
  have hlim : Tendsto (fun n : ℕ ↦ -(2 / ((n : ℝ) + 1))) atTop (𝓝 (-0)) :=
    (tendsto_two_div_add_atTop_nhds_zero_nat).neg
  rw [neg_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hx)] with n hn
  exact sideCutoff_eq_one i c σ n hn.le

/-- For `x` off the hyperplane, `∂ⱼ (sideCutoff n) x = 0` for all large `n`. -/
theorem eventually_fderiv_sideCutoff_eq_zero (i : Fin d) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {x : Fin d → ℝ} (hx : x i ≠ c) (j : Fin d) :
    ∀ᶠ n : ℕ in atTop, fderiv ℝ (sideCutoff i c σ n) x (Pi.single j 1) = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_two_div_add_atTop_nhds_zero_nat
  have hpos : 0 < |x i - c| := abs_pos.mpr (sub_ne_zero.mpr hx)
  filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with n hn
  exact fderiv_sideCutoff_eq_zero_of_far i c σ hσ n hn j

/-! ## Integration by parts against even/odd test functions -/

/-- **Integration by parts on one side of a hyperplane.** Let `A = V ∩ {σ(xᵢ−c) < 0}` and let
`∂ⱼf = g` weakly on `A` (with `f, g ∈ L¹(A)`). If `Ψ` is smooth with compact support, its support
meets the open half-space only inside `V`, and — in the normal direction `j = i` — `Ψ` vanishes
on the hyperplane in the Lipschitz sense `|Ψ x| ≤ L |xᵢ − c|`, then
`∫_A f ∂ⱼΨ = −∫_A g Ψ`, although `Ψ` need not be compactly supported in `A`. -/
theorem integral_mul_fderiv_eq_neg_of_side {V : Set (Fin d → ℝ)} (hV : IsOpen V) (i : Fin d)
    (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (V ∩ {x | σ * (x i - c) < 0}))
    (hg : IntegrableOn g (V ∩ {x | σ * (x i - c) < 0})) (j : Fin d)
    (hw : ∀ φ ∈ Cc_inftyU d (V ∩ {x | σ * (x i - c) < 0}),
      ∫ x in V ∩ {x | σ * (x i - c) < 0}, f x * fderiv ℝ φ x (Pi.single j 1)
        = -∫ x in V ∩ {x | σ * (x i - c) < 0}, g x * φ x)
    {Ψ : (Fin d → ℝ) → ℝ} (hΨs : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (hΨA : tsupport Ψ ∩ {x | σ * (x i - c) < 0} ⊆ V)
    (hodd : j = i → ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |Ψ x| ≤ L * |x i - c|) :
    ∫ x in V ∩ {x | σ * (x i - c) < 0}, f x * fderiv ℝ Ψ x (Pi.single j 1)
      = -∫ x in V ∩ {x | σ * (x i - c) < 0}, g x * Ψ x := by
  set H : Set (Fin d → ℝ) := {x | σ * (x i - c) < 0} with hH
  set A := V ∩ H with hA
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hAo : IsOpen A := hV.inter hHo
  have hAm : MeasurableSet A := hAo.measurableSet
  set ζ : ℕ → (Fin d → ℝ) → ℝ := fun n ↦ sideCutoff i c σ n with hζ
  -- the products `Ψ ζₙ` are test functions on `A`
  have hΦ : ∀ n, (fun x ↦ Ψ x * ζ n x) ∈ Cc_inftyU d A := by
    intro n
    refine ⟨hΨc.mul_right, ?_, hΨs.mul (contDiff_sideCutoff i c σ n)⟩
    intro x hx
    have h1 : x ∈ tsupport Ψ := tsupport_mul_subset_left hx
    have h2 : x ∈ tsupport (ζ n) := tsupport_mul_subset_right hx
    have h3 := tsupport_sideCutoff_subset i c σ n h2
    have hxH : x ∈ H := by
      show σ * (x i - c) < 0
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_of_le_of_lt h3 (by linarith)
    exact ⟨hΨA ⟨h1, hxH⟩, hxH⟩
  -- Leibniz rule for the products
  have hΨd : Differentiable ℝ Ψ := hΨs.differentiable (by simp)
  have hζd : ∀ n, Differentiable ℝ (ζ n) := fun n ↦
    (contDiff_sideCutoff i c σ n).differentiable (by simp)
  have hprod : ∀ n x, fderiv ℝ (fun y ↦ Ψ y * ζ n y) x (Pi.single j 1)
      = fderiv ℝ Ψ x (Pi.single j 1) * ζ n x + Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1) := by
    intro n x
    rw [fderiv_fun_mul (hΨd x) (hζd n x)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  -- bounds
  have hΨ' : Ψ ∈ Cc_inftyU d univ := ⟨hΨc, subset_univ _, hΨs⟩
  have hDΨ := fderiv_single_mem_Cc_inftyU hΨ' j
  obtain ⟨B, hB⟩ := exists_abs_le_of_hasCompactSupport hDΨ.2.2.continuous hDΨ.1
  obtain ⟨B', hB'⟩ := exists_abs_le_of_hasCompactSupport hΨs.continuous hΨc
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  have hfm : AEStronglyMeasurable f (volume.restrict A) := hf.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g (volume.restrict A) := hg.aestronglyMeasurable
  have hDΨc : Continuous fun x ↦ fderiv ℝ Ψ x (Pi.single j 1) := hDΨ.2.2.continuous
  have hDζc : ∀ n, Continuous fun x ↦ fderiv ℝ (ζ n) x (Pi.single j 1) := fun n ↦
    ((contDiff_sideCutoff i c σ n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hζc : ∀ n, Continuous (ζ n) := fun n ↦ continuous_sideCutoff i c σ n
  -- (a) `∫ f ∂ⱼΨ ζₙ → ∫ f ∂ⱼΨ`
  have hlimA : Tendsto (fun n ↦ ∫ x in A, f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x)) atTop
      (𝓝 (∫ x in A, f x * fderiv ℝ Ψ x (Pi.single j 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ * B) ?_ ?_ ?_ ?_
    · intro n; exact hfm.mul (hDΨc.mul (hζc n)).aestronglyMeasurable
    · exact hf.norm.mul_const B
    · intro n
      refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs (fderiv ℝ Ψ x _), Real.norm_eq_abs (ζ n x)]
      have h1 := hB x
      have h2 := abs_sideCutoff_le_one i c σ n x
      have h3 : 0 ≤ |fderiv ℝ Ψ x (Pi.single j 1)| := abs_nonneg _
      have hB0 : 0 ≤ B := h3.trans h1
      calc ‖f x‖ * (|fderiv ℝ Ψ x (Pi.single j 1)| * |sideCutoff i c σ n x|)
          ≤ ‖f x‖ * (B * 1) := by gcongr
        _ = ‖f x‖ * B := by ring
    · filter_upwards [ae_restrict_mem hAm] with x hx
      have hev := eventually_sideCutoff_eq_one i c σ 0 hx.2
      have hζ1 : Tendsto (fun n ↦ ζ n x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (hev.mono fun n hn ↦ hn.symm)
      have h1 : Tendsto (fun n ↦ f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x)) atTop
          (𝓝 (f x * (fderiv ℝ Ψ x (Pi.single j 1) * 1))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul hζ1)
      rwa [mul_one] at h1
  -- (b) `∫ f Ψ ∂ⱼζₙ → 0`
  have hlimB : Tendsto (fun n ↦ ∫ x in A, f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1))) atTop
      (𝓝 0) := by
    by_cases hj : j = i
    · obtain ⟨L, hL0, hL⟩ := hodd hj
      have h0 : (0 : ℝ) = ∫ x in A, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ * (2 * L * M)) ?_ ?_ ?_ ?_
      · intro n; exact hfm.mul (hΨs.continuous.mul (hDζc n)).aestronglyMeasurable
      · exact hf.norm.mul_const _
      · intro n
        refine ae_of_all _ fun x ↦ ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_mul]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rcases lt_or_ge (2 / ((n : ℝ) + 1)) |x i - c| with hfar | hnear
        · rw [fderiv_sideCutoff_eq_zero_of_far i c σ hσ n hfar, abs_zero, mul_zero]
          positivity
        · calc |Ψ x| * |fderiv ℝ (ζ n) x (Pi.single j 1)|
              ≤ (L * (2 / ((n : ℝ) + 1))) * (M * ((n : ℝ) + 1)) := by
                refine mul_le_mul ((hL x).trans ?_) (abs_fderiv_sideCutoff_le i c σ hσ n hM x j)
                  (abs_nonneg _) (by positivity)
                exact mul_le_mul_of_nonneg_left hnear hL0
            _ = 2 * L * M := by field_simp
      · have hnull : ∀ᵐ x ∂(volume.restrict A), x i ≠ c := by
          refine ae_restrict_of_ae ?_
          have := compl_mem_ae_iff.mpr (volume_hyperplane i c)
          filter_upwards [this] with x hx
          exact hx
        filter_upwards [hnull] with x hx
        have hev := eventually_fderiv_sideCutoff_eq_zero i c σ hσ hx j
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        show (0 : ℝ) = f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1))
        rw [hn, mul_zero, mul_zero]
    · have : ∀ n, ∫ x in A, f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1)) = 0 := by
        intro n
        simp [hζ, fderiv_sideCutoff_single_of_ne i c σ n _ hj]
      simp only [this]
      exact tendsto_const_nhds
  -- (c) `∫ g Ψ ζₙ → ∫ g Ψ`
  have hlimC : Tendsto (fun n ↦ ∫ x in A, g x * (Ψ x * ζ n x)) atTop
      (𝓝 (∫ x in A, g x * Ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ * B') ?_ ?_ ?_ ?_
    · intro n; exact hgm.mul (hΨs.continuous.mul (hζc n)).aestronglyMeasurable
    · exact hg.norm.mul_const B'
    · intro n
      refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs (Ψ x), Real.norm_eq_abs (ζ n x)]
      have h1 := hB' x
      have h2 := abs_sideCutoff_le_one i c σ n x
      have h3 : 0 ≤ |Ψ x| := abs_nonneg _
      have hB0 : 0 ≤ B' := h3.trans h1
      calc ‖g x‖ * (|Ψ x| * |sideCutoff i c σ n x|) ≤ ‖g x‖ * (B' * 1) := by gcongr
        _ = ‖g x‖ * B' := by ring
    · filter_upwards [ae_restrict_mem hAm] with x hx
      have hev := eventually_sideCutoff_eq_one i c σ 0 hx.2
      have hζ1 : Tendsto (fun n ↦ ζ n x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (hev.mono fun n hn ↦ hn.symm)
      have h1 : Tendsto (fun n ↦ g x * (Ψ x * ζ n x)) atTop (𝓝 (g x * (Ψ x * 1))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul hζ1)
      rwa [mul_one] at h1
  -- the identity for each `n`, split into the two pieces
  have hidn : ∀ n, (∫ x in A, f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x))
      + ∫ x in A, f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1))
      = -∫ x in A, g x * (Ψ x * ζ n x) := by
    intro n
    have h := hw _ (hΦ n)
    have hint1 : Integrable (fun x ↦ f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x))
        (volume.restrict A) := by
      refine hf.mul_bdd (c := B * 1) (hDΨc.mul (hζc n)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hB x) (abs_sideCutoff_le_one i c σ n x) (abs_nonneg _)
        ((abs_nonneg _).trans (hB x))
    have hint2 : Integrable (fun x ↦ f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1)))
        (volume.restrict A) := by
      refine hf.mul_bdd (c := B' * (M * ((n : ℝ) + 1)))
        (hΨs.continuous.mul (hDζc n)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hB' x) (abs_fderiv_sideCutoff_le i c σ hσ n hM x j) (abs_nonneg _)
        ((abs_nonneg _).trans (hB' x))
    rw [← integral_add hint1 hint2, ← h]
    congr 1
    funext x
    rw [hprod n x]
    ring
  have hlimL : Tendsto (fun n ↦ (∫ x in A, f x * (fderiv ℝ Ψ x (Pi.single j 1) * ζ n x))
      + ∫ x in A, f x * (Ψ x * fderiv ℝ (ζ n) x (Pi.single j 1))) atTop
      (𝓝 ((∫ x in A, f x * fderiv ℝ Ψ x (Pi.single j 1)) + 0)) := hlimA.add hlimB
  have hlimR : Tendsto (fun n ↦ -∫ x in A, g x * (Ψ x * ζ n x)) atTop
      (𝓝 (-∫ x in A, g x * Ψ x)) := hlimC.neg
  have hEq := tendsto_nhds_unique hlimL (hlimR.congr fun n ↦ (hidn n).symm)
  rw [add_zero] at hEq
  exact hEq

/-! ## The reflection step: weak derivatives of the reflected function -/

section ReflectStep

variable {V : Set (Fin d → ℝ)} {i : Fin d} {c σ : ℝ}

theorem reflect_mem_pos_side_iff (x : Fin d → ℝ) :
    reflect i c x ∈ {x | 0 < σ * (x i - c)} ↔ x ∈ {x | σ * (x i - c) < 0} := by
  simp only [mem_ofPred_eq, reflect_apply_self_sub, mul_neg]
  exact neg_pos

theorem reflect_mem_neg_side_iff (x : Fin d → ℝ) :
    reflect i c x ∈ {x | σ * (x i - c) < 0} ↔ x ∈ {x | 0 < σ * (x i - c)} := by
  simp only [mem_ofPred_eq, reflect_apply_self_sub, mul_neg]
  exact neg_neg_iff_pos

/-- Under the geometric hypothesis, the reflection maps the positive part of `V` into `A`. -/
theorem preimage_posPart_subset
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0})) :
    reflect i c ⁻¹' (V ∩ {x | 0 < σ * (x i - c)}) ⊆ V ∩ {x | σ * (x i - c) < 0} := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hVR hx
  have : y = x := by
    have := congrArg (reflect i c) hyx
    rwa [reflect_reflect, reflect_reflect] at this
  rw [← this]; exact hy

/-- Change of variables under the reflection. -/
theorem setIntegral_comp_reflect (i : Fin d) (c : ℝ) (s : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) :
    ∫ x in s, F (reflect i c x) = ∫ y in reflect i c ⁻¹' s, F y := by
  have h := (measurePreserving_reflect i c).setIntegral_preimage_emb
    (measurableEmbedding_reflect i c) F (reflect i c ⁻¹' s)
  rwa [preimage_preimage, show (fun x ↦ reflect i c (reflect i c x)) = id from
    funext (reflect_reflect i c), preimage_id] at h

theorem measurePreserving_reflect_restrict (i : Fin d) (c : ℝ) (s : Set (Fin d → ℝ)) :
    MeasurePreserving (reflect i c) (volume.restrict s)
      (volume.restrict (reflect i c ⁻¹' s)) := by
  have h := (measurePreserving_reflect i c).restrict_preimage_emb
    (measurableEmbedding_reflect i c) (reflect i c ⁻¹' s)
  rwa [preimage_preimage, show (fun x ↦ reflect i c (reflect i c x)) = id from
    funext (reflect_reflect i c), preimage_id] at h

theorem integrableOn_comp_reflect_iff (i : Fin d) (c : ℝ) (s : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) :
    IntegrableOn (fun x ↦ F (reflect i c x)) s ↔ IntegrableOn F (reflect i c ⁻¹' s) :=
  (measurePreserving_reflect_restrict i c s).integrable_comp_emb (measurableEmbedding_reflect i c)

theorem tsupport_comp_reflect_subset (i : Fin d) (c : ℝ) (ψ : (Fin d → ℝ) → ℝ) :
    tsupport (fun y ↦ ψ (reflect i c y)) ⊆ reflect i c ⁻¹' tsupport ψ := by
  have h1 : Function.support (fun y ↦ ψ (reflect i c y)) = reflect i c ⁻¹' Function.support ψ :=
    Function.support_comp_eq_preimage ψ (reflect i c)
  unfold tsupport
  rw [h1]
  exact (continuous_reflect i c).closure_preimage_subset _

/-- The even/odd symmetrization `ψ ± ψ ∘ reflect` of a test function is a test function whose
support meets the negative half-space inside `V`; in the normal direction it is odd, hence
vanishes on the hyperplane in the Lipschitz sense. -/
theorem symmetrization_props (hV : IsOpen V)
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0}))
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d V) (j : Fin d) :
    ContDiff ℝ ∞ (fun y ↦ ψ y + refSign i j * ψ (reflect i c y)) ∧
    HasCompactSupport (fun y ↦ ψ y + refSign i j * ψ (reflect i c y)) ∧
    tsupport (fun y ↦ ψ y + refSign i j * ψ (reflect i c y)) ∩ {x | σ * (x i - c) < 0} ⊆ V ∧
    (j = i → ∃ L : ℝ, 0 ≤ L ∧ ∀ x,
      |ψ x + refSign i j * ψ (reflect i c x)| ≤ L * |x i - c|) := by
  obtain ⟨hψc, hψsupp, hψs⟩ := id hψ
  have hcomp : HasCompactSupport (fun y ↦ ψ (reflect i c y)) :=
    hψc.comp_homeomorph (reflectHomeomorph i c)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hψs.add (contDiff_const.mul (hψs.comp (contDiff_reflect i c)))
  · exact hψc.add hcomp.mul_left
  · intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have h1 : x ∈ tsupport ψ ∪ tsupport (fun y ↦ refSign i j * ψ (reflect i c y)) :=
      tsupport_add _ _ hx1
    rcases h1 with h1 | h1
    · exact hψsupp h1
    · have h2 : x ∈ tsupport (fun y ↦ ψ (reflect i c y)) := tsupport_mul_subset_right h1
      have h3 : reflect i c x ∈ tsupport ψ := tsupport_comp_reflect_subset i c ψ h2
      have h4 : reflect i c x ∈ V ∩ {x | 0 < σ * (x i - c)} :=
        ⟨hψsupp h3, (reflect_mem_pos_side_iff x).mpr hx2⟩
      exact (preimage_posPart_subset hVR h4).1
  · intro hj
    subst hj
    obtain ⟨K, hK⟩ := hψs.lipschitzWith_of_hasCompactSupport hψc (by simp)
    refine ⟨2 * K, by positivity, fun x ↦ ?_⟩
    rw [refSign_self, neg_one_mul, ← sub_eq_add_neg]
    have h1 : dist (ψ x) (ψ (reflect j c x)) ≤ K * dist x (reflect j c x) := hK.dist_le_mul _ _
    rw [Real.dist_eq, dist_eq_norm, norm_sub_reflect] at h1
    linarith

/-- **Weak derivative of the reflected function.** With `A = V ∩ {σ(xᵢ−c) < 0}` and
`∂ⱼf = g` weakly on `A`, the function `f̃ = f` on `A`, `f̃ = f ∘ reflect` on the positive part
has weak derivative `g̃ = g` on `A`, `g̃ = ±g ∘ reflect` on the positive part, on all of `V`. -/
theorem integral_reflectExt_eq (hV : IsOpen V) (i : Fin d) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0}))
    {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (V ∩ {x | σ * (x i - c) < 0}))
    (hg : IntegrableOn g (V ∩ {x | σ * (x i - c) < 0})) (j : Fin d)
    (hw : ∀ φ ∈ Cc_inftyU d (V ∩ {x | σ * (x i - c) < 0}),
      ∫ x in V ∩ {x | σ * (x i - c) < 0}, f x * fderiv ℝ φ x (Pi.single j 1)
        = -∫ x in V ∩ {x | σ * (x i - c) < 0}, g x * φ x)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d V) :
    ∫ x in V, ({x | σ * (x i - c) < 0}.indicator f x
        + {x | 0 < σ * (x i - c)}.indicator (fun y ↦ f (reflect i c y)) x)
      * fderiv ℝ ψ x (Pi.single j 1)
      = -∫ x in V, ({x | σ * (x i - c) < 0}.indicator g x
        + {x | 0 < σ * (x i - c)}.indicator (fun y ↦ refSign i j * g (reflect i c y)) x)
      * ψ x := by
  set H : Set (Fin d → ℝ) := {x | σ * (x i - c) < 0} with hH
  set H' : Set (Fin d → ℝ) := {x | 0 < σ * (x i - c)} with hH'
  set A := V ∩ H with hA
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hH'o : IsOpen H' := isOpen_lt continuous_const (by fun_prop)
  have hHm : MeasurableSet H := hHo.measurableSet
  have hH'm : MeasurableSet H' := hH'o.measurableSet
  have hAo : IsOpen A := hV.inter hHo
  have hAm : MeasurableSet A := hAo.measurableSet
  have hVm : MeasurableSet V := hV.measurableSet
  obtain ⟨hψc, hψsupp, hψs⟩ := id hψ
  have hψd : Differentiable ℝ ψ := hψs.differentiable (by simp)
  have hDψ := fderiv_single_mem_Cc_inftyU hψ j
  obtain ⟨B, hB⟩ := exists_abs_le_of_hasCompactSupport hDψ.2.2.continuous hDψ.1
  obtain ⟨B', hB'⟩ := exists_abs_le_of_hasCompactSupport hψs.continuous hψc
  have hDψc : Continuous fun x ↦ fderiv ℝ ψ x (Pi.single j 1) := hDψ.2.2.continuous
  have hR : Continuous (reflect i c) := continuous_reflect i c
  have hpre : reflect i c ⁻¹' (V ∩ H') ⊆ A := preimage_posPart_subset hVR
  have hpre_m : MeasurableSet (reflect i c ⁻¹' (V ∩ H')) :=
    (hV.inter hH'o).measurableSet.preimage (measurable_reflect i c)
  -- vanishing of `ψ ∘ reflect` and its derivative on `A \ reflect⁻¹'(V ∩ H')`
  have hvan : ∀ y ∈ A \ reflect i c ⁻¹' (V ∩ H'), reflect i c y ∉ tsupport ψ := by
    intro y hy hmem
    have h1 : reflect i c y ∈ V := hψsupp hmem
    have h2 : reflect i c y ∈ H' := (reflect_mem_pos_side_iff y).mpr hy.1.2
    exact hy.2 ⟨h1, h2⟩
  have hvanD : ∀ y ∈ A \ reflect i c ⁻¹' (V ∩ H'), fderiv ℝ ψ (reflect i c y) (Pi.single j 1) = 0 := by
    intro y hy
    have h0 : fderiv ℝ ψ (reflect i c y) = 0 := by
      by_contra h
      exact hvan y hy (support_fderiv_subset ℝ h)
    rw [h0]; rfl
  have hvanψ : ∀ y ∈ A \ reflect i c ⁻¹' (V ∩ H'), ψ (reflect i c y) = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (hvan y hy)
  -- integrability of the pieces
  have hfA : IntegrableOn (fun x ↦ f x * fderiv ℝ ψ x (Pi.single j 1)) A := by
    refine hf.mul_bdd (c := B) hDψc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; exact hB x
  have hfR : IntegrableOn (fun x ↦ f (reflect i c x) * fderiv ℝ ψ x (Pi.single j 1)) (V ∩ H') := by
    have h1 : IntegrableOn (fun x ↦ f (reflect i c x)) (V ∩ H') := by
      rw [integrableOn_comp_reflect_iff]
      exact hf.mono_set hpre
    refine h1.mul_bdd (c := B) hDψc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; exact hB x
  have hgA : IntegrableOn (fun x ↦ g x * ψ x) A := by
    refine hg.mul_bdd (c := B') hψs.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; exact hB' x
  have hgR : IntegrableOn (fun x ↦ refSign i j * g (reflect i c x) * ψ x) (V ∩ H') := by
    have h1 : IntegrableOn (fun x ↦ g (reflect i c x)) (V ∩ H') := by
      rw [integrableOn_comp_reflect_iff]
      exact hg.mono_set hpre
    refine (h1.const_mul (refSign i j)).mul_bdd (c := B') hψs.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; exact hB' x
  -- split the indicator integrals
  have hsplit : ∀ (F G : (Fin d → ℝ) → ℝ) (φ : (Fin d → ℝ) → ℝ),
      IntegrableOn (fun x ↦ F x * φ x) A → IntegrableOn (fun x ↦ G x * φ x) (V ∩ H') →
      ∫ x in V, (H.indicator F x + H'.indicator G x) * φ x
        = (∫ x in A, F x * φ x) + ∫ x in V ∩ H', G x * φ x := by
    intro F G φ hF hG
    have e1 : ∀ x, (H.indicator F x + H'.indicator G x) * φ x
        = H.indicator (fun y ↦ F y * φ y) x + H'.indicator (fun y ↦ G y * φ y) x := by
      intro x
      rw [add_mul, Set.indicator_mul_left, Set.indicator_mul_left]
    simp_rw [e1]
    have i1 : Integrable (H.indicator fun y ↦ F y * φ y) (volume.restrict V) := by
      rw [integrable_indicator_iff hHm, IntegrableOn, Measure.restrict_restrict hHm, inter_comm]
      exact hF
    have i2 : Integrable (H'.indicator fun y ↦ G y * φ y) (volume.restrict V) := by
      rw [integrable_indicator_iff hH'm, IntegrableOn, Measure.restrict_restrict hH'm, inter_comm]
      exact hG
    rw [integral_add i1 i2, integral_indicator hHm, integral_indicator hH'm,
      Measure.restrict_restrict hHm, Measure.restrict_restrict hH'm, inter_comm H V,
      inter_comm H' V]
  rw [hsplit f (fun y ↦ f (reflect i c y)) _ hfA hfR,
    hsplit g (fun y ↦ refSign i j * g (reflect i c y)) _ hgA hgR]
  -- change of variables in the reflected pieces
  have hcov1 : ∫ x in V ∩ H', f (reflect i c x) * fderiv ℝ ψ x (Pi.single j 1)
      = ∫ y in A, f y * (refSign i j * fderiv ℝ (fun z ↦ ψ (reflect i c z)) y (Pi.single j 1)) := by
    have h := setIntegral_comp_reflect i c (V ∩ H')
      (fun y ↦ f y * fderiv ℝ ψ (reflect i c y) (Pi.single j 1))
    simp only [reflect_reflect] at h
    rw [h, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (f := fun y ↦ f y * fderiv ℝ ψ (reflect i c y) (Pi.single j 1)) hAm hpre
      (fun y hy ↦ by rw [hvanD y hy, mul_zero])]
    refine setIntegral_congr_fun hAm fun y _ ↦ ?_
    rw [fderiv_comp_reflect_single hψd]
    have := refSign_mul_self i j
    calc f y * fderiv ℝ ψ (reflect i c y) (Pi.single j 1)
        = f y * ((refSign i j * refSign i j) * fderiv ℝ ψ (reflect i c y) (Pi.single j 1)) := by
          rw [this, one_mul]
      _ = _ := by ring
  have hcov2 : ∫ x in V ∩ H', refSign i j * g (reflect i c x) * ψ x
      = ∫ y in A, refSign i j * (g y * ψ (reflect i c y)) := by
    have h := setIntegral_comp_reflect i c (V ∩ H')
      (fun y ↦ refSign i j * (g y * ψ (reflect i c y)))
    simp only [reflect_reflect] at h
    have e1 : (fun x ↦ refSign i j * g (reflect i c x) * ψ x)
        = fun x ↦ refSign i j * (g (reflect i c x) * ψ x) := by
      funext x; ring
    rw [e1, h]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (f := fun y ↦ refSign i j * (g y * ψ (reflect i c y))) hAm hpre (fun y hy ↦ by
        rw [hvanψ y hy, mul_zero, mul_zero])).symm
  rw [hcov1, hcov2]
  -- the symmetrized test function
  set Ψ : (Fin d → ℝ) → ℝ := fun y ↦ ψ y + refSign i j * ψ (reflect i c y) with hΨ
  obtain ⟨hΨs, hΨc, hΨA, hodd⟩ := symmetrization_props hV hVR hψ j
  have hΨD : ∀ y, fderiv ℝ Ψ y (Pi.single j 1)
      = fderiv ℝ ψ y (Pi.single j 1)
        + refSign i j * fderiv ℝ (fun z ↦ ψ (reflect i c z)) y (Pi.single j 1) := by
    intro y
    have hd2 : DifferentiableAt ℝ (fun z ↦ ψ (reflect i c z)) y :=
      (hψd _).comp y ((contDiff_reflect i c (n := 1)).differentiable (by simp) y)
    have h : HasFDerivAt Ψ
        (fderiv ℝ ψ y + refSign i j • fderiv ℝ (fun z ↦ ψ (reflect i c z)) y) y :=
      (hψd y).hasFDerivAt.add (hd2.hasFDerivAt.const_mul _)
    rw [h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have key := integral_mul_fderiv_eq_neg_of_side hV i c σ hσ hf hg j hw hΨs hΨc hΨA hodd
  -- assemble
  have hL : (∫ x in A, f x * fderiv ℝ ψ x (Pi.single j 1))
      + ∫ y in A, f y * (refSign i j * fderiv ℝ (fun z ↦ ψ (reflect i c z)) y (Pi.single j 1))
      = ∫ x in A, f x * fderiv ℝ Ψ x (Pi.single j 1) := by
    have hint2 : IntegrableOn
        (fun y ↦ f y * (refSign i j * fderiv ℝ (fun z ↦ ψ (reflect i c z)) y (Pi.single j 1))) A := by
      have hc : Continuous fun y ↦ refSign i j * fderiv ℝ (fun z ↦ ψ (reflect i c z)) y (Pi.single j 1) := by
        have : (fun y ↦ refSign i j * fderiv ℝ (fun z ↦ ψ (reflect i c z)) y (Pi.single j 1))
            = fun y ↦ refSign i j * (refSign i j * fderiv ℝ ψ (reflect i c y) (Pi.single j 1)) := by
          funext y; rw [fderiv_comp_reflect_single hψd]
        rw [this]
        exact continuous_const.mul (continuous_const.mul (hDψc.comp hR))
      refine hf.mul_bdd (c := B) hc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [fderiv_comp_reflect_single hψd, ← mul_assoc, refSign_mul_self, one_mul,
        Real.norm_eq_abs]
      exact hB _
    rw [← integral_add hfA hint2]
    refine setIntegral_congr_fun hAm fun y _ ↦ ?_
    rw [hΨD y]; ring
  have hR' : (∫ x in A, g x * ψ x) + ∫ y in A, refSign i j * (g y * ψ (reflect i c y))
      = ∫ x in A, g x * Ψ x := by
    have hint2 : IntegrableOn (fun y ↦ refSign i j * (g y * ψ (reflect i c y))) A := by
      refine (hg.mul_bdd (c := B') (hψs.continuous.comp hR).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)).const_mul _
      rw [Real.norm_eq_abs]; exact hB' _
    rw [← integral_add hgA hint2]
    refine setIntegral_congr_fun hAm fun y _ ↦ ?_
    rw [hΨ]; ring
  rw [hL, hR', key]

end ReflectStep

/-! ## Comparing Sobolev norms componentwise -/

/-- If every weak-derivative component of `f` is dominated by `C` times the corresponding
component of `g` (possibly on a different domain), then `‖f‖ ≤ C ‖g‖` (`eNorm` form). -/
theorem WkpU.eNorm_le_of_derivELpNorm_le {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U U' : Set (Fin d → ℝ)} {hU : IsOpen U} {hU' : IsOpen U'}
    (f : WkpU d k p U hU) (g : WkpU d k p U' hU') (C : ℝ≥0∞)
    (h : ∀ (n : ℕ) (s : Fin n → Fin d), WkpU.derivELpNorm f n s ≤ C * WkpU.derivELpNorm g n s) :
    WkpU.eNorm k p f ≤ C * WkpU.eNorm k p g := by
  simp only [WkpU.eNorm]
  split_ifs with hp
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun n ↦ le_iSup_of_le n ?_
    rw [ENNReal.mul_iSup]
    exact iSup_le fun s ↦ (h n.val s).trans (le_iSup_of_le s le_rfl)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' hp
    have hCp : C = (C ^ p.toReal) ^ (1 / p.toReal) := by
      rw [← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]
    conv_rhs => rw [hCp]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p.toReal)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    exact ENNReal.rpow_le_rpow (h n.val s) hp_pos.le

/-- Real-norm form of `WkpU.eNorm_le_of_derivELpNorm_le`. -/
theorem WkpU.norm_le_of_derivELpNorm_le {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U U' : Set (Fin d → ℝ)} {hU : IsOpen U} {hU' : IsOpen U'}
    (f : WkpU d k p U hU) (g : WkpU d k p U' hU') {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (s : Fin n → Fin d),
      WkpU.derivELpNorm f n s ≤ ENNReal.ofReal C * WkpU.derivELpNorm g n s) :
    ‖f‖ ≤ C * ‖g‖ := by
  have h1 := WkpU.eNorm_le_of_derivELpNorm_le f g (ENNReal.ofReal C) h
  have h2 : ‖f‖ = (WkpU.eNorm k p f).toReal := rfl
  have h3 : ‖g‖ = (WkpU.eNorm k p g).toReal := rfl
  rw [h2, h3, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (WkpU.eNorm_ne_top g)) h1

/-- The `eLpNorm` of the first weak derivative along `s : Fin 1 → Fin d` is the corresponding
`derivELpNorm` component. -/
theorem WkpU.derivELpNorm_one_eq {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    WkpU.derivELpNorm f 1 s
      = eLpNorm (WkpU.weakDeriv f 1 le_rfl s : (Fin d → ℝ) → ℝ) p (μU d U) := by
  have := WkpU.eLpNorm_weakDeriv_eq f 1 le_rfl s
  exact this.symm

/-- Any first-order multi-index `s : Fin 1 → Fin d` is `fun _ ↦ s 0`. -/
theorem fin_one_fun_eq (s : Fin 1 → Fin d) : (fun _ : Fin 1 ↦ s 0) = s :=
  funext fun j ↦ by rw [Fin.fin_one_eq_zero j]

/-- For `k = 1`, components of order `≥ 2` vanish. -/
theorem WkpU.derivELpNorm_succ_succ {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : WkpU d 1 p U hU) (m : ℕ) (s : Fin (m + 2) → Fin d) :
    WkpU.derivELpNorm f (m + 2) s = 0 := by
  simp only [WkpU.derivELpNorm]
  split_ifs with h
  · exfalso
    have : m + 2 ≤ 1 := h
    omega
  · rfl

/-! ## The reflection step for `W^{1,p}` -/

/-- **Reflection extension step.** Let `V` be bounded open, `A = V ∩ {σ(xᵢ−c) < 0}` and assume
`V ∩ {σ(xᵢ−c) > 0} ⊆ reflect '' A`. Every `u ∈ W^{1,p}(A)` extends to `w ∈ W^{1,p}(V)` with
`w = u` a.e. on `A` and `‖w‖ ≤ 2 ‖u‖`. -/
theorem exists_reflectExt {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : Set (Fin d → ℝ)} (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (i : Fin d) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0}) (hAo : IsOpen A)
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A)
    (u : WkpU d 1 p A hAo) :
    ∃ w : WkpU d 1 p V hV, (⇑w : (Fin d → ℝ) → ℝ) =ᵐ[μU d A] ⇑u ∧ ‖w‖ ≤ 2 * ‖u‖ := by
  subst hA
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set H : Set (Fin d → ℝ) := {x | σ * (x i - c) < 0} with hH
  set H' : Set (Fin d → ℝ) := {x | 0 < σ * (x i - c)} with hH'
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hH'o : IsOpen H' := isOpen_lt continuous_const (by fun_prop)
  have hHm : MeasurableSet H := hHo.measurableSet
  have hH'm : MeasurableSet H' := hH'o.measurableSet
  have hAm : MeasurableSet (V ∩ H) := hAo.measurableSet
  have hpre : reflect i c ⁻¹' (H' ∩ V) ⊆ V ∩ H := by
    rw [inter_comm]; exact preimage_posPart_subset hVR
  haveI : IsFiniteMeasure (μU d V) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  haveI : IsFiniteMeasure (μU d (V ∩ H)) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact (hVb.subset inter_subset_left).measure_lt_top⟩
  -- the data of `u`
  set f : (Fin d → ℝ) → ℝ := ⇑u with hfdef
  set g : Fin d → (Fin d → ℝ) → ℝ := fun j ↦ (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ j) : (Fin d → ℝ) → ℝ)
    with hgdef
  have hfLp : MemLp f p (μU d (V ∩ H)) := WkpU.memLp u
  have hgLp : ∀ j, MemLp (g j) p (μU d (V ∩ H)) := fun j ↦ WkpU.weakDeriv_memLp u 1 le_rfl _
  have hf : IntegrableOn f (V ∩ H) := hfLp.integrable hp1
  have hg : ∀ j, IntegrableOn (g j) (V ∩ H) := fun j ↦ (hgLp j).integrable hp1
  have hw : ∀ j, ∀ φ ∈ Cc_inftyU d (V ∩ H),
      ∫ x in V ∩ H, f x * fderiv ℝ φ x (Pi.single j 1) = -∫ x in V ∩ H, g j x * φ x := fun j ↦
    (isWeakMultiDerivU_fin_one_iff j u.val _).mp
      (WeakmultiderivU_spec _ u.val (fun _ ↦ j) (WkpU.hasWeakDeriv u 1 le_rfl _))
  -- the extended functions
  set ft : (Fin d → ℝ) → ℝ := fun x ↦ H.indicator f x + H'.indicator (fun y ↦ f (reflect i c y)) x
    with hft
  set gt : Fin d → (Fin d → ℝ) → ℝ := fun j x ↦ H.indicator (g j) x
    + H'.indicator (fun y ↦ refSign i j * g j (reflect i c y)) x with hgt
  -- `Lᵖ` bounds for a generic pair (function on `A`, its reflected extension)
  have hext : ∀ (F : (Fin d → ℝ) → ℝ) (a : ℝ), MemLp F p (μU d (V ∩ H)) →
      MemLp (fun x ↦ H.indicator F x + H'.indicator (fun y ↦ a * F (reflect i c y)) x) p (μU d V) ∧
      eLpNorm (fun x ↦ H.indicator F x + H'.indicator (fun y ↦ a * F (reflect i c y)) x) p (μU d V)
        ≤ (1 + ENNReal.ofReal |a|) * eLpNorm F p (μU d (V ∩ H)) := by
    intro F a hF
    have h1 : MemLp (H.indicator F) p (μU d V) := by
      rw [memLp_indicator_iff_restrict hHm.nullMeasurableSet, μU, Measure.restrict_restrict hHm, inter_comm]
      exact hF
    have h2' : MemLp (fun y ↦ a * F (reflect i c y)) p (volume.restrict (H' ∩ V)) := by
      have h3 : MemLp F p (volume.restrict (reflect i c ⁻¹' (H' ∩ V))) :=
        hF.mono_measure (Measure.restrict_mono hpre le_rfl)
      have h4 := h3.comp_measurePreserving (measurePreserving_reflect_restrict i c (H' ∩ V))
      exact h4.const_mul a
    have h2 : MemLp (H'.indicator (fun y ↦ a * F (reflect i c y))) p (μU d V) := by
      rw [memLp_indicator_iff_restrict hH'm.nullMeasurableSet, μU, Measure.restrict_restrict hH'm]
      exact h2'
    refine ⟨h1.add h2, ?_⟩
    have e1 : eLpNorm (H.indicator F) p (μU d V) = eLpNorm F p (μU d (V ∩ H)) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet, μU, Measure.restrict_restrict hHm, inter_comm]
      rfl
    have e2 : eLpNorm (H'.indicator (fun y ↦ a * F (reflect i c y))) p (μU d V)
        ≤ ENNReal.ofReal |a| * eLpNorm F p (μU d (V ∩ H)) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hH'm.nullMeasurableSet, μU, Measure.restrict_restrict hH'm]
      have e3 : (fun y ↦ a * F (reflect i c y)) = a • (F ∘ reflect i c) := by
        funext y; simp
      have e4 := eLpNorm_const_smul a (F ∘ reflect i c) p (volume.restrict (H' ∩ V))
      have e5 : eLpNorm (F ∘ reflect i c) p (volume.restrict (H' ∩ V))
          = eLpNorm F p (volume.restrict (reflect i c ⁻¹' (H' ∩ V))) :=
        eLpNorm_comp_measurePreserving
          (hF.mono_measure (Measure.restrict_mono hpre le_rfl)).aestronglyMeasurable
          (measurePreserving_reflect_restrict i c (H' ∩ V))
      rw [e3, e4, e5, Real.eNorm_eq_ofReal_abs]
      exact mul_le_mul_right (eLpNorm_mono_measure F (Measure.restrict_mono hpre le_rfl)) _
    calc eLpNorm (fun x ↦ H.indicator F x + H'.indicator (fun y ↦ a * F (reflect i c y)) x) p
          (μU d V)
        ≤ eLpNorm (H.indicator F) p (μU d V)
          + eLpNorm (H'.indicator (fun y ↦ a * F (reflect i c y))) p (μU d V) :=
          eLpNorm_add_le hp1
      _ ≤ eLpNorm F p (μU d (V ∩ H)) + ENNReal.ofReal |a| * eLpNorm F p (μU d (V ∩ H)) :=
          add_le_add e1.le e2
      _ = (1 + ENNReal.ofReal |a|) * eLpNorm F p (μU d (V ∩ H)) := by ring
  have hft' : ft = fun x ↦ H.indicator f x + H'.indicator (fun y ↦ 1 * f (reflect i c y)) x := by
    funext x; simp [hft]
  have hftLp : MemLp ft p (μU d V) := by rw [hft']; exact (hext f 1 hfLp).1
  have hftN : eLpNorm ft p (μU d V) ≤ 2 * eLpNorm f p (μU d (V ∩ H)) := by
    rw [hft']
    refine (hext f 1 hfLp).2.trans (le_of_eq ?_)
    rw [abs_one, ENNReal.ofReal_one, one_add_one_eq_two]
  have hgtLp : ∀ j, MemLp (gt j) p (μU d V) := fun j ↦ (hext (g j) (refSign i j) (hgLp j)).1
  have hgtN : ∀ j, eLpNorm (gt j) p (μU d V) ≤ 2 * eLpNorm (g j) p (μU d (V ∩ H)) := fun j ↦ by
    refine (hext (g j) (refSign i j) (hgLp j)).2.trans (le_of_eq ?_)
    rw [abs_refSign, ENNReal.ofReal_one, one_add_one_eq_two]
  -- the classes
  have hftInt : IntegrableOn ft V := hftLp.integrable hp1
  have hgtInt : ∀ j, IntegrableOn (gt j) V := fun j ↦ (hgtLp j).integrable hp1
  set ftc : Lp_locU d 1 V := Lp_locU.ofLocallyIntegrableOn hV hftInt.locallyIntegrableOn with hftc
  set gtc : Fin d → Lp_locU d 1 V := fun j ↦
    Lp_locU.ofLocallyIntegrableOn hV (hgtInt j).locallyIntegrableOn with hgtc
  have hftc_coe : ((ftc : (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d V] ft :=
    Lp_locU.ofLocallyIntegrableOn_coe hV _
  have hgtc_coe : ∀ j, ((gtc j : (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d V] gt j :=
    fun j ↦ Lp_locU.ofLocallyIntegrableOn_coe hV _
  -- weak derivatives
  have hweak : ∀ j, IsWeakMultiDerivU V (fun _ : Fin 1 ↦ j) ftc (gtc j) := by
    intro j
    rw [isWeakMultiDerivU_fin_one_iff]
    intro φ hφ
    have e1 : ∫ x in V, (ftc : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1)
        = ∫ x in V, ft x * fderiv ℝ φ x (Pi.single j 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hftc_coe] with x hx
      rw [hx]
    have e2 : ∫ x in V, (gtc j : (Fin d → ℝ) → ℝ) x * φ x = ∫ x in V, gt j x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hgtc_coe j] with x hx
      rw [hx]
    rw [e1, e2]
    exact integral_reflectExt_eq hV i c σ hσ hVR hf (hg j) j (hw j) hφ
  have hmem : ftc ∈ WkpU d 1 p V hV :=
    mem_WkpU_one_of_weakDerivs ftc ((memLp_congr_ae hftc_coe).mpr hftLp) gtc hweak
      (fun j ↦ (memLp_congr_ae (hgtc_coe j)).mpr (hgtLp j))
  set w : WkpU d 1 p V hV := ⟨ftc, hmem⟩ with hwdef
  have hw_coe : (⇑w : (Fin d → ℝ) → ℝ) =ᵐ[μU d V] ft := hftc_coe
  have hweak' : ∀ s : Fin 1 → Fin d, IsWeakMultiDerivU V s ftc (gtc (s 0)) := by
    intro s
    have h := hweak (s 0)
    rwa [fin_one_fun_eq s] at h
  have hw_deriv : ∀ s : Fin 1 → Fin d, (WkpU.weakDeriv w 1 le_rfl s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] gt (s 0) := fun s ↦
    (WeakmultiderivU_unique hV s w.val (WkpU.hasWeakDeriv w 1 le_rfl s) (gtc (s 0))
      (hweak' s)).trans (hgtc_coe (s 0))
  refine ⟨w, ?_, ?_⟩
  · -- `w = u` a.e. on `A`
    have h1 : (⇑w : (Fin d → ℝ) → ℝ) =ᵐ[μU d (V ∩ H)] ft :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hw_coe
    filter_upwards [h1, ae_restrict_mem hAm] with x hx hxA
    rw [hx, hft]
    have hxH : x ∈ H := hxA.2
    have hxH' : x ∉ H' := by
      intro h
      have h1' : σ * (x i - c) < 0 := hxH
      have h2' : 0 < σ * (x i - c) := h
      linarith
    simp only [Set.indicator_of_mem hxH, Set.indicator_of_notMem hxH', add_zero]
  · -- norm bound
    refine WkpU.norm_le_of_derivELpNorm_le w u (by norm_num) fun n s ↦ ?_
    rw [ENNReal.ofReal_ofNat]
    match n with
    | 0 =>
      simp only [WkpU.derivELpNorm]
      rw [eLpNorm_congr_ae hw_coe]
      exact hftN
    | 1 =>
      rw [WkpU.derivELpNorm_one_eq, WkpU.derivELpNorm_one_eq, eLpNorm_congr_ae (hw_deriv s)]
      have h1 := hgtN (s 0)
      have h2 : WkpU.weakDeriv u 1 le_rfl (fun _ ↦ s 0) = WkpU.weakDeriv u 1 le_rfl s :=
        congrArg _ (fin_one_fun_eq s)
      simp only [hgdef] at h1
      rw [h2] at h1
      exact h1
    | m + 2 =>
      rw [WkpU.derivELpNorm_succ_succ]
      exact bot_le

/-! ## Iterating the reflection over the coordinates of the cube -/

/-- The box `(-3,3)ᵏ × (-1,1)^{d-k}`: coordinates `j < k` have been reflected already. -/
def cubeK (d : ℕ+) (k : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ j : Fin d, |x j| < if (j : ℕ) < k then 3 else 1}

/-- The intermediate box in which the `k`-th coordinate ranges over `(-1,3)`. -/
def cubeHalf (d : ℕ+) (k : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ j : Fin d, if (j : ℕ) < k then |x j| < 3
    else if (j : ℕ) = k then (-1 < x j ∧ x j < 3) else |x j| < 1}

theorem isOpen_cubeK (k : ℕ) : IsOpen (cubeK d k) := by
  have : cubeK d k = ⋂ j : Fin d, {x : Fin d → ℝ | |x j| < if (j : ℕ) < k then 3 else 1} := by
    ext x; simp [cubeK]
  rw [this]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const

theorem isOpen_cubeHalf (k : ℕ) : IsOpen (cubeHalf d k) := by
  have : cubeHalf d k = ⋂ j : Fin d, {x : Fin d → ℝ | if (j : ℕ) < k then |x j| < 3
      else if (j : ℕ) = k then (-1 < x j ∧ x j < 3) else |x j| < 1} := by
    ext x; simp only [cubeHalf, mem_ofPred_eq, mem_iInter]
  rw [this]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  split_ifs
  · exact isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const
  · exact (isOpen_lt (f := fun _ ↦ (-1 : ℝ)) (g := fun x : Fin d → ℝ ↦ x j) continuous_const
      (continuous_apply j)).inter (isOpen_lt (g := fun _ ↦ (3 : ℝ)) (f := fun x : Fin d → ℝ ↦ x j)
        (continuous_apply j) continuous_const)
  · exact isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const

theorem cubeK_subset_ball (k : ℕ) : cubeK d k ⊆ Metric.ball (0 : Fin d → ℝ) 3 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
  intro j
  have := hx j
  rw [Real.norm_eq_abs]
  split_ifs at this with h
  · exact this
  · linarith

theorem cubeHalf_subset_ball (k : ℕ) : cubeHalf d k ⊆ Metric.ball (0 : Fin d → ℝ) 3 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
  intro j
  have := hx j
  rw [Real.norm_eq_abs]
  split_ifs at this with h1 h2
  · exact this
  · rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  · rw [abs_lt] at this ⊢; constructor <;> linarith [this.1, this.2]

theorem isBounded_cubeK (k : ℕ) : Bornology.IsBounded (cubeK d k) :=
  Metric.isBounded_ball.subset (cubeK_subset_ball k)

theorem isBounded_cubeHalf (k : ℕ) : Bornology.IsBounded (cubeHalf d k) :=
  Metric.isBounded_ball.subset (cubeHalf_subset_ball k)

theorem cubeK_zero : cubeK d 0 = Metric.ball (0 : Fin d → ℝ) 1 := by
  ext x
  simp only [cubeK, mem_ofPred_eq, Nat.not_lt_zero, ite_false, Metric.mem_ball, dist_zero_right,
    pi_norm_lt_iff (zero_lt_one' ℝ), Real.norm_eq_abs]

theorem cubeK_of_le (k : ℕ) (hk : (d : ℕ) ≤ k) : cubeK d k = Metric.ball (0 : Fin d → ℝ) 3 := by
  ext x
  simp only [cubeK, mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
    pi_norm_lt_iff (by norm_num : (0 : ℝ) < 3), Real.norm_eq_abs]
  refine forall_congr' fun j ↦ ?_
  rw [ite_eq_left (lt_of_lt_of_le j.2 hk)]

theorem ball_one_subset_cubeK (k : ℕ) : Metric.ball (0 : Fin d → ℝ) 1 ⊆ cubeK d k := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (zero_lt_one' ℝ)] at hx
  intro j
  have := hx j
  rw [Real.norm_eq_abs] at this
  split_ifs
  · linarith
  · exact this

/-- Step 1 of the `k`-th reflection: `cubeK k` is the negative side of `cubeHalf k` w.r.t. the
hyperplane `{xₖ = 1}`. -/
theorem cubeK_eq_cubeHalf_inter {k : ℕ} (i : Fin d) (hi : (i : ℕ) = k) :
    cubeK d k = cubeHalf d k ∩ {x | (1 : ℝ) * (x i - 1) < 0} := by
  ext x
  simp only [cubeK, cubeHalf, mem_inter_iff, mem_ofPred_eq, one_mul, sub_neg]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := h j
      split_ifs with h1 h2
      · rwa [ite_eq_left h1] at hj
      · rw [ite_eq_right h1] at hj
        rw [abs_lt] at hj
        constructor <;> linarith [hj.1, hj.2]
      · rwa [ite_eq_right h1] at hj
    · have hj := h i
      rw [hi, ite_eq_right (lt_irrefl k), abs_lt] at hj
      exact hj.2
  · rintro ⟨h, hxi⟩ j
    have hj := h j
    split_ifs with h1
    · rwa [ite_eq_left h1] at hj
    · rw [ite_eq_right h1] at hj
      by_cases h2 : (j : ℕ) = k
      · rw [ite_eq_left h2] at hj
        have hji : j = i := Fin.ext (by rw [h2, hi])
        rw [hji] at hj ⊢
        rw [abs_lt]
        exact ⟨hj.1, hxi⟩
      · rwa [ite_eq_right h2] at hj

theorem cubeHalf_pos_subset_image {k : ℕ} (i : Fin d) (hi : (i : ℕ) = k) :
    cubeHalf d k ∩ {x | 0 < (1 : ℝ) * (x i - 1)} ⊆ reflect i 1 '' cubeK d k := by
  rintro x ⟨hx, hxi⟩
  simp only [mem_ofPred_eq, one_mul, sub_pos] at hxi
  refine ⟨reflect i 1 x, ?_, reflect_reflect i 1 x⟩
  intro j
  by_cases hji : j = i
  · subst hji
    rw [reflect_apply_self, hi, ite_eq_right (lt_irrefl k)]
    have hj := hx j
    rw [hi, ite_eq_right (lt_irrefl k), ite_eq_left rfl] at hj
    rw [abs_lt]; constructor <;> linarith [hj.2]
  · rw [reflect_apply_of_ne _ _ _ hji]
    have hj := hx j
    have hjk : (j : ℕ) ≠ k := fun h ↦ hji (Fin.ext (by rw [h, hi]))
    split_ifs with h1
    · rwa [ite_eq_left h1] at hj
    · rwa [ite_eq_right h1, ite_eq_right hjk] at hj

/-- Step 2 of the `k`-th reflection: `cubeHalf k` is the negative side of `cubeK (k+1)` w.r.t.
the hyperplane `{xₖ = −1}` (with `σ = −1`). -/
theorem cubeHalf_eq_cubeK_succ_inter {k : ℕ} (i : Fin d) (hi : (i : ℕ) = k) :
    cubeHalf d k = cubeK d (k + 1) ∩ {x | (-1 : ℝ) * (x i - (-1)) < 0} := by
  ext x
  simp only [cubeK, cubeHalf, mem_inter_iff, mem_ofPred_eq]
  have hlin : ∀ t : ℝ, (-1 : ℝ) * (t - (-1)) < 0 ↔ -1 < t := fun t ↦ by constructor <;> intro h <;> linarith
  rw [hlin]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := h j
      by_cases h1 : (j : ℕ) < k
      · rw [ite_eq_left h1] at hj; rw [ite_eq_left (by omega)]; exact hj
      · rw [ite_eq_right h1] at hj
        by_cases h2 : (j : ℕ) = k
        · rw [ite_eq_left h2] at hj
          rw [ite_eq_left (by omega), abs_lt]
          constructor <;> linarith [hj.1, hj.2]
        · rw [ite_eq_right h2] at hj
          rw [ite_eq_right (by omega)]
          exact hj
    · have hj := h i
      rw [hi, ite_eq_right (lt_irrefl k), ite_eq_left rfl] at hj
      exact hj.1
  · rintro ⟨h, hxi⟩ j
    have hj := h j
    by_cases h1 : (j : ℕ) < k
    · rw [ite_eq_left h1]; rwa [ite_eq_left (by omega)] at hj
    · rw [ite_eq_right h1]
      by_cases h2 : (j : ℕ) = k
      · rw [ite_eq_left h2]
        have hji : j = i := Fin.ext (by rw [h2, hi])
        rw [ite_eq_left (by omega), abs_lt] at hj
        rw [hji] at hj ⊢
        exact ⟨hxi, hj.2⟩
      · rw [ite_eq_right h2]; rwa [ite_eq_right (by omega)] at hj

theorem cubeK_succ_neg_subset_image {k : ℕ} (i : Fin d) (hi : (i : ℕ) = k) :
    cubeK d (k + 1) ∩ {x | 0 < (-1 : ℝ) * (x i - (-1))} ⊆ reflect i (-1) '' cubeHalf d k := by
  rintro x ⟨hx, hxi⟩
  have hxi' : x i < -1 := by
    simp only [mem_ofPred_eq] at hxi; linarith
  refine ⟨reflect i (-1) x, ?_, reflect_reflect i (-1) x⟩
  intro j
  by_cases hji : j = i
  · subst hji
    rw [reflect_apply_self, hi, ite_eq_right (lt_irrefl k), ite_eq_left rfl]
    have hj := hx j
    rw [hi, ite_eq_left (by omega), abs_lt] at hj
    constructor <;> linarith [hj.1]
  · rw [reflect_apply_of_ne _ _ _ hji]
    have hj := hx j
    have hjk : (j : ℕ) ≠ k := fun h ↦ hji (Fin.ext (by rw [h, hi]))
    by_cases h1 : (j : ℕ) < k
    · rw [ite_eq_left h1]; rwa [ite_eq_left (by omega)] at hj
    · rw [ite_eq_right h1, ite_eq_right hjk]; rwa [ite_eq_right (by omega)] at hj

/-- **Extension from `(-1,1)ᵈ` to `(-3,3)ᵏ × (-1,1)^{d−k}`** by `2k` reflections. -/
theorem exists_ext_cubeK {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q : Set (Fin d → ℝ)} (hQ : Q = cubeK d 0)
    (hQo : IsOpen Q) (u : WkpU d 1 p Q hQo) (k : ℕ) (hk : k ≤ d) :
    ∃ w : WkpU d 1 p (cubeK d k) (isOpen_cubeK k),
      (⇑w : (Fin d → ℝ) → ℝ) =ᵐ[μU d Q] ⇑u ∧ ‖w‖ ≤ 4 ^ k * ‖u‖ := by
  subst hQ
  induction k with
  | zero => exact ⟨u, ae_eq_refl _, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw_ae, hw_norm⟩ := ih (Nat.le_of_succ_le hk)
    set i : Fin d := ⟨k, hk⟩ with hi
    have hik : (i : ℕ) = k := rfl
    -- step 1: reflect across `xₖ = 1`
    obtain ⟨w₁, hw₁_ae, hw₁_norm⟩ := exists_reflectExt (isOpen_cubeHalf k) (isBounded_cubeHalf k)
      i 1 1 (Or.inl rfl) (cubeK_eq_cubeHalf_inter i hik) (isOpen_cubeK k)
      (cubeHalf_pos_subset_image i hik) w
    -- step 2: reflect across `xₖ = −1`
    obtain ⟨w₂, hw₂_ae, hw₂_norm⟩ := exists_reflectExt (isOpen_cubeK (k + 1)) (isBounded_cubeK (k + 1))
      i (-1) (-1) (Or.inr rfl) (cubeHalf_eq_cubeK_succ_inter i hik) (isOpen_cubeHalf k)
      (cubeK_succ_neg_subset_image i hik) w₁
    refine ⟨w₂, ?_, ?_⟩
    · have hsub0 : cubeK d 0 ⊆ cubeK d k := by
        rw [cubeK_zero]; exact ball_one_subset_cubeK k
      have hsub1 : cubeK d k ⊆ cubeHalf d k := by
        rw [cubeK_eq_cubeHalf_inter i hik]; exact inter_subset_left
      have h1 : (⇑w₂ : (Fin d → ℝ) → ℝ) =ᵐ[μU d (cubeK d 0)] ⇑w₁ :=
        ae_mono (Measure.restrict_mono (hsub0.trans hsub1) le_rfl) hw₂_ae
      have h2 : (⇑w₁ : (Fin d → ℝ) → ℝ) =ᵐ[μU d (cubeK d 0)] ⇑w :=
        ae_mono (Measure.restrict_mono hsub0 le_rfl) hw₁_ae
      exact h1.trans (h2.trans hw_ae)
    · calc ‖w₂‖ ≤ 2 * ‖w₁‖ := hw₂_norm
        _ ≤ 2 * (2 * ‖w‖) := by gcongr
        _ ≤ 2 * (2 * (4 ^ k * ‖u‖)) := by gcongr
        _ = 4 ^ (k + 1) * ‖u‖ := by ring

/-! ## Multiplication by a smooth cutoff is bounded on `W^{1,p}(U)` -/

/-- The element `ζu ∈ W^{1,p}(U)` for a test function `ζ ∈ C_c^∞(U)`. -/
noncomputable def cutoffMulElem {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  ⟨smoothMulClass hζ u.val, smoothMulClass_mem_WkpU hζ u⟩

theorem cutoffMulElem_coe {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) :
    (⇑(cutoffMulElem hζ u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun x ↦ ζ x * u x :=
  smoothMulClass_coe hζ u.val

theorem weakDeriv_cutoffMulElem_ae {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    (WkpU.weakDeriv (cutoffMulElem hζ u) 1 le_rfl s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ s 0) : (Fin d → ℝ) → ℝ) x
        + fderiv ℝ ζ x (Pi.single (s 0) 1) * (u : (Fin d → ℝ) → ℝ) x := by
  have h := weakDeriv_smoothMulClass_ae hζ u (s 0)
  have e : WkpU.weakDeriv (cutoffMulElem hζ u) 1 le_rfl (fun _ ↦ s 0)
      = WkpU.weakDeriv (cutoffMulElem hζ u) 1 le_rfl s := congrArg _ (fin_one_fun_eq s)
  rw [← e]
  exact h

/-- **Boundedness of the cutoff multiplication**: for a fixed `ζ ∈ C_c^∞(U)` there is `C` with
`‖ζu‖_{W^{1,p}} ≤ C ‖u‖_{W^{1,p}}` for all `u`. -/
theorem exists_norm_cutoffMulElem_le {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU d 1 p U hU, ‖cutoffMulElem hζ u‖ ≤ C * ‖u‖ := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_hasCompactSupport hζ.2.2.continuous hζ.1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- a uniform bound on all partial derivatives of `ζ`
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Fin d) x, |fderiv ℝ ζ x (Pi.single j 1)| ≤ M := by
    have hb : ∀ j : Fin d, ∃ M : ℝ, ∀ x, |fderiv ℝ ζ x (Pi.single j 1)| ≤ M := fun j ↦
      exists_abs_le_of_hasCompactSupport (fderiv_single_mem_Cc_inftyU hζ j).2.2.continuous
        (fderiv_single_mem_Cc_inftyU hζ j).1
    choose Mj hMj using hb
    refine ⟨∑ j, |Mj j|, Finset.sum_nonneg fun j _ ↦ abs_nonneg _, fun j x ↦ ?_⟩
    calc |fderiv ℝ ζ x (Pi.single j 1)| ≤ Mj j := hMj j x
      _ ≤ |Mj j| := le_abs_self _
      _ ≤ ∑ j, |Mj j| := Finset.single_le_sum (f := fun j ↦ |Mj j|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
  obtain ⟨M, hM0, hM⟩ := hM
  set N : ℝ := ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, (1 : ℝ) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one
  refine ⟨N * (B + M), mul_nonneg hN0 (add_nonneg hB0 hM0), fun u ↦ ?_⟩
  set v := cutoffMulElem hζ u with hv
  -- each component of `v` is bounded by `(B + M) ‖u‖`
  have hcomp : ∀ (n : Fin 2) (s : Fin n.val → Fin d),
      (WkpU.derivELpNorm v n.val s).toReal ≤ (B + M) * ‖u‖ := by
    intro n s
    have hu0 : eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) ≤ WkpU.eNorm 1 p u :=
      WkpU.derivELpNorm_zero_le_eNorm u
    have hu1 : ∀ j : Fin d, eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ j) : (Fin d → ℝ) → ℝ) p
        (μU d U) ≤ WkpU.eNorm 1 p u := fun j ↦
      (WkpU.derivELpNorm_one_eq u (fun _ ↦ j)).symm.le.trans
        (WkpU.derivELpNorm_le_eNorm u 1 le_rfl _)
    have hfin : (ENNReal.ofReal (B + M)) * WkpU.eNorm 1 p u ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (WkpU.eNorm_ne_top u)
    have key : WkpU.derivELpNorm v n.val s ≤ ENNReal.ofReal (B + M) * WkpU.eNorm 1 p u := by
      rcases n with ⟨m, hm⟩
      match m, hm with
      | 0, _ =>
        simp only [WkpU.derivELpNorm]
        rw [eLpNorm_congr_ae (cutoffMulElem_coe hζ u)]
        calc eLpNorm (fun x ↦ ζ x * u x) p (μU d U)
            ≤ ‖B‖ₑ * eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) :=
              eLpNorm_mul_le_of_abs_le hζ.2.2.continuous.aestronglyMeasurable hB0 hB
          _ ≤ ENNReal.ofReal (B + M) * WkpU.eNorm 1 p u := by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hB0]
              exact mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith)) hu0 bot_le bot_le
      | 1, _ =>
        rw [WkpU.derivELpNorm_one_eq, eLpNorm_congr_ae (weakDeriv_cutoffMulElem_ae hζ u s)]
        have hζm : AEStronglyMeasurable ζ (μU d U) := hζ.2.2.continuous.aestronglyMeasurable
        have hDζm : AEStronglyMeasurable (fun x ↦ fderiv ℝ ζ x (Pi.single (s 0) 1)) (μU d U) :=
          (fderiv_single_mem_Cc_inftyU hζ (s 0)).2.2.continuous.aestronglyMeasurable
        calc eLpNorm (fun x ↦ ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ s 0) : (Fin d → ℝ) → ℝ) x
              + fderiv ℝ ζ x (Pi.single (s 0) 1) * (u : (Fin d → ℝ) → ℝ) x) p (μU d U)
            ≤ eLpNorm (fun x ↦ ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ s 0) : (Fin d → ℝ) → ℝ) x)
                p (μU d U)
              + eLpNorm (fun x ↦ fderiv ℝ ζ x (Pi.single (s 0) 1) * (u : (Fin d → ℝ) → ℝ) x)
                p (μU d U) :=
              eLpNorm_add_le Fact.out
          _ ≤ ‖B‖ₑ * eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ s 0) : (Fin d → ℝ) → ℝ) p (μU d U)
              + ‖M‖ₑ * eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) :=
              add_le_add (eLpNorm_mul_le_of_abs_le hζm hB0 hB)
                (eLpNorm_mul_le_of_abs_le hDζm hM0 (hM (s 0)))
          _ ≤ ENNReal.ofReal B * WkpU.eNorm 1 p u + ENNReal.ofReal M * WkpU.eNorm 1 p u := by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hB0, Real.eNorm_eq_ofReal_abs,
                abs_of_nonneg hM0]
              exact add_le_add (mul_le_mul_right (hu1 (s 0)) _) (mul_le_mul_right hu0 _)
          _ = ENNReal.ofReal (B + M) * WkpU.eNorm 1 p u := by
              rw [ENNReal.ofReal_add hB0 hM0, add_mul]
    have h1 := ENNReal.toReal_mono hfin key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg hB0 hM0)] at h1
  calc ‖v‖ ≤ ∑ n : Fin 2, ∑ s : Fin n.val → Fin d, (WkpU.derivELpNorm v n.val s).toReal :=
        WkpU.norm_le_sum_derivELpNorm v
    _ ≤ ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, (B + M) * ‖u‖ :=
        Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun s _ ↦ hcomp n s
    _ = N * (B + M) * ‖u‖ := by
        rw [hN, mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [one_mul]

/-! ## Extension by zero of a compactly supported `W^{1,p}(U)` function -/

/-- **Extension by zero.** If `v ∈ W^{1,p}(U)` and `v`, `∇v` vanish a.e. outside a compact
`K ⊆ U`, then the zero extension of `v` lies in `W^{1,p}(ℝᵈ)`, agrees with `v` a.e. on `U`,
vanishes a.e. outside `U`, and has the same norm bound `‖v⁰‖ ≤ ‖v‖`. -/
theorem exists_zeroExt {U : Set (Fin d → ℝ)} (hU : IsOpen U) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0)
    (hvd : ∀ j : Fin d, ∀ᵐ x ∂(μU d U), x ∉ K →
      (WkpU.weakDeriv v 1 le_rfl (fun _ ↦ j) : (Fin d → ℝ) → ℝ) x = 0) :
    ∃ v₀ : WkpU d 1 p univ isOpen_univ,
      (⇑v₀ : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] ⇑v ∧
      (∀ᵐ x ∂(μU d univ), x ∉ U → (v₀ : (Fin d → ℝ) → ℝ) x = 0) ∧ ‖v₀‖ ≤ ‖v‖ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hUm : MeasurableSet U := hU.measurableSet
  have hμ : μU d univ = volume := Measure.restrict_univ
  -- the zero extensions
  set f : (Fin d → ℝ) → ℝ := U.indicator (⇑v : (Fin d → ℝ) → ℝ) with hf
  set g : Fin d → (Fin d → ℝ) → ℝ := fun j ↦
    U.indicator (WkpU.weakDeriv v 1 le_rfl (fun _ ↦ j) : (Fin d → ℝ) → ℝ) with hg
  have hfLp : MemLp f p (μU d univ) := by
    rw [hμ, memLp_indicator_iff_restrict hUm.nullMeasurableSet]; exact WkpU.memLp v
  have hgLp : ∀ j, MemLp (g j) p (μU d univ) := fun j ↦ by
    rw [hμ, memLp_indicator_iff_restrict hUm.nullMeasurableSet]; exact WkpU.weakDeriv_memLp v 1 le_rfl _
  have hfN : eLpNorm f p (μU d univ) = eLpNorm (⇑v : (Fin d → ℝ) → ℝ) p (μU d U) := by
    rw [hμ, eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet]; rfl
  have hgN : ∀ j, eLpNorm (g j) p (μU d univ)
      = eLpNorm (WkpU.weakDeriv v 1 le_rfl (fun _ ↦ j) : (Fin d → ℝ) → ℝ) p (μU d U) := fun j ↦ by
    rw [hμ, eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet]; rfl
  -- classes
  have hfloc : LocallyIntegrableOn f univ volume :=
    (extZ_locallyIntegrable hU (WkpU.memLp v)).locallyIntegrableOn univ
  have hgloc : ∀ j, LocallyIntegrableOn (g j) univ volume := fun j ↦
    (extZ_locallyIntegrable hU (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ ↦ j))).locallyIntegrableOn
      univ
  set fc : Lp_locU d 1 univ := Lp_locU.ofLocallyIntegrableOn isOpen_univ hfloc with hfc
  set gc : Fin d → Lp_locU d 1 univ := fun j ↦ Lp_locU.ofLocallyIntegrableOn isOpen_univ (hgloc j)
    with hgc
  have hfc_coe : ((fc : (Fin d → ℝ) →ₘ[μU d univ] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ] f :=
    Lp_locU.ofLocallyIntegrableOn_coe isOpen_univ _
  have hgc_coe : ∀ j, ((gc j : (Fin d → ℝ) →ₘ[μU d univ] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ] g j :=
    fun j ↦ Lp_locU.ofLocallyIntegrableOn_coe isOpen_univ _
  -- the auxiliary cutoff equal to `1` near `K`
  obtain ⟨O, hOo, hKO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ, hχ1, -⟩ := exists_cutoff_of_subset hU hOc hOU
  -- weak derivatives of the zero extension
  have hweak : ∀ j, IsWeakMultiDerivU univ (fun _ : Fin 1 ↦ j) fc (gc j) := by
    intro j
    rw [isWeakMultiDerivU_fin_one_iff]
    intro ψ hψ
    obtain ⟨hψc, -, hψs⟩ := id hψ
    have hψd : Differentiable ℝ ψ := hψs.differentiable (by simp)
    have hχd : Differentiable ℝ χ := hχ.2.2.differentiable (by simp)
    -- the localized test function `φ = ψ χ ∈ C_c^∞(U)`
    set φ : (Fin d → ℝ) → ℝ := fun x ↦ ψ x * χ x with hφ
    have hφmem : φ ∈ Cc_inftyU d U := smooth_mul_mem_Cc_inftyU hψs hχ
    -- on `O`, `φ = ψ` so the derivatives agree
    have hDφ : ∀ x ∈ O, fderiv ℝ φ x (Pi.single j 1) = fderiv ℝ ψ x (Pi.single j 1) := by
      intro x hx
      have hev : φ =ᶠ[𝓝 x] ψ := by
        filter_upwards [hOo.mem_nhds hx] with y hy
        rw [hφ]; simp only; rw [hχ1 hy, Pi.one_apply, mul_one]
      rw [hev.fderiv_eq]
    have hφK : ∀ x ∈ K, φ x = ψ x := fun x hx ↦ by
      rw [hφ]; simp only; rw [hχ1 (hKO hx), Pi.one_apply, mul_one]
    -- the weak-derivative identity for `v` and `φ`
    have hwv := (isWeakMultiDerivU_fin_one_iff j v.val _).mp
      (WeakmultiderivU_spec _ v.val (fun _ ↦ j) (WkpU.hasWeakDeriv v 1 le_rfl _)) φ hφmem
    -- rewrite both sides
    have e1 : ∫ x in univ, (fc : (Fin d → ℝ) → ℝ) x * fderiv ℝ ψ x (Pi.single j 1)
        = ∫ x in U, (v : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1) := by
      have h1 : ∫ x in univ, (fc : (Fin d → ℝ) → ℝ) x * fderiv ℝ ψ x (Pi.single j 1)
          = ∫ x in univ, U.indicator
              (fun y ↦ (v : (Fin d → ℝ) → ℝ) y * fderiv ℝ ψ y (Pi.single j 1)) x := by
        refine integral_congr_ae ?_
        filter_upwards [hfc_coe] with x hx
        rw [hx, hf, Set.indicator_mul_left]
      rw [h1, integral_indicator hUm, Measure.restrict_restrict hUm, inter_univ]
      refine integral_congr_ae ?_
      filter_upwards [hv0] with x hx
      by_cases hxK : x ∈ K
      · rw [hDφ x (hKO hxK)]
      · rw [hx hxK, zero_mul, zero_mul]
    have e2 : ∫ x in univ, (gc j : (Fin d → ℝ) → ℝ) x * ψ x
        = ∫ x in U, (WkpU.weakDeriv v 1 le_rfl (fun _ ↦ j) : (Fin d → ℝ) → ℝ) x * φ x := by
      have h1 : ∫ x in univ, (gc j : (Fin d → ℝ) → ℝ) x * ψ x
          = ∫ x in univ, U.indicator
              (fun y ↦ (WkpU.weakDeriv v 1 le_rfl (fun _ ↦ j) : (Fin d → ℝ) → ℝ) y * ψ y) x := by
        refine integral_congr_ae ?_
        filter_upwards [hgc_coe j] with x hx
        rw [hx, hg]; simp only; rw [Set.indicator_mul_left]
      rw [h1, integral_indicator hUm, Measure.restrict_restrict hUm, inter_univ]
      refine integral_congr_ae ?_
      filter_upwards [hvd j] with x hx
      by_cases hxK : x ∈ K
      · rw [hφK x hxK]
      · rw [hx hxK, zero_mul, zero_mul]
    rw [e1, e2]
    exact hwv
  have hmem : fc ∈ WkpU d 1 p univ isOpen_univ :=
    mem_WkpU_one_of_weakDerivs fc ((memLp_congr_ae hfc_coe).mpr hfLp) gc hweak
      (fun j ↦ (memLp_congr_ae (hgc_coe j)).mpr (hgLp j))
  set v₀ : WkpU d 1 p univ isOpen_univ := ⟨fc, hmem⟩ with hv₀
  have hv₀_coe : (⇑v₀ : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ] f := hfc_coe
  have hweak' : ∀ s : Fin 1 → Fin d, IsWeakMultiDerivU univ s fc (gc (s 0)) := by
    intro s
    have h := hweak (s 0)
    rwa [fin_one_fun_eq s] at h
  have hv₀_deriv : ∀ s : Fin 1 → Fin d, (WkpU.weakDeriv v₀ 1 le_rfl s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d univ] g (s 0) := fun s ↦
    (WeakmultiderivU_unique isOpen_univ s v₀.val (WkpU.hasWeakDeriv v₀ 1 le_rfl s) (gc (s 0))
      (hweak' s)).trans (hgc_coe (s 0))
  refine ⟨v₀, ?_, ?_, ?_⟩
  · have h1 : (⇑v₀ : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] f :=
      ae_mono (Measure.restrict_mono (subset_univ U) le_rfl) hv₀_coe
    filter_upwards [h1, ae_restrict_mem hUm] with x hx hxU
    rw [hx, hf, Set.indicator_of_mem hxU]
  · filter_upwards [hv₀_coe] with x hx hxU
    rw [hx, hf, Set.indicator_of_notMem hxU]
  · rw [← one_mul ‖v‖]
    refine WkpU.norm_le_of_derivELpNorm_le v₀ v zero_le_one fun n s ↦ ?_
    rw [ENNReal.ofReal_one, one_mul]
    match n with
    | 0 =>
      simp only [WkpU.derivELpNorm]
      rw [eLpNorm_congr_ae hv₀_coe, hfN]
    | 1 =>
      rw [WkpU.derivELpNorm_one_eq, WkpU.derivELpNorm_one_eq, eLpNorm_congr_ae (hv₀_deriv s), hgN]
      have h2 : WkpU.weakDeriv v 1 le_rfl (fun _ ↦ s 0) = WkpU.weakDeriv v 1 le_rfl s :=
        congrArg _ (fin_one_fun_eq s)
      rw [h2]
    | m + 2 =>
      rw [WkpU.derivELpNorm_succ_succ]
      exact bot_le

/-! ## The extension operator on the sup-norm unit ball -/

/-- **Bounded extension from the sup-norm unit ball `(-1,1)ᵈ` to `ℝᵈ`.** There is `C ≥ 0` such
that every `u ∈ W^{1,p}(B)`, `B = Metric.ball 0 1`, has an extension `v ∈ W^{1,p}(ℝᵈ)` with
`v = u` a.e. on `B`, `v = 0` a.e. on `{‖x‖ ≥ 3}` and `‖v‖ ≤ C ‖u‖`. -/
theorem exists_extension_ball {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU d 1 p (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball,
      ∃ v : WkpU d 1 p univ isOpen_univ,
        (⇑v : (Fin d → ℝ) → ℝ) =ᵐ[μU d (Metric.ball 0 1)] ⇑u ∧
        (∀ᵐ x ∂(μU d univ), (3 : ℝ) ≤ ‖x‖ → (v : (Fin d → ℝ) → ℝ) x = 0) ∧
        ‖v‖ ≤ C * ‖u‖ := by
  have hQ : Metric.ball (0 : Fin d → ℝ) 1 = cubeK d 0 := cubeK_zero.symm
  have hcube : cubeK d d = Metric.ball (0 : Fin d → ℝ) 3 := cubeK_of_le d le_rfl
  -- the cutoff `χ ∈ C_c^∞((-3,3)ᵈ)`, `χ = 1` on `B`
  have hVc : IsCompact (closure (Metric.ball (0 : Fin d → ℝ) 1)) :=
    (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hVU : closure (Metric.ball (0 : Fin d → ℝ) 1) ⊆ cubeK d d := by
    rw [hcube]
    exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨χ, hχ, hχ1, -⟩ := exists_cutoff_of_subset (isOpen_cubeK (d := d) d) hVc hVU
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_norm_cutoffMulElem_le (p := p) hχ
  refine ⟨Cχ * 4 ^ (d : ℕ), by positivity, fun u ↦ ?_⟩
  -- reflect `2d` times
  obtain ⟨w, hw_ae, hw_norm⟩ := exists_ext_cubeK hQ Metric.isOpen_ball u d le_rfl
  -- cut off
  have hv₁_coe := cutoffMulElem_coe hχ w
  have hv0 : ∀ᵐ x ∂(μU d (cubeK d d)), x ∉ tsupport χ →
      (cutoffMulElem hχ w : (Fin d → ℝ) → ℝ) x = 0 := by
    filter_upwards [hv₁_coe] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  have hvd : ∀ j : Fin d, ∀ᵐ x ∂(μU d (cubeK d d)), x ∉ tsupport χ →
      (WkpU.weakDeriv (cutoffMulElem hχ w) 1 le_rfl (fun _ ↦ j) : (Fin d → ℝ) → ℝ) x = 0 := by
    intro j
    filter_upwards [weakDeriv_cutoffMulElem_ae hχ w (fun _ ↦ j)] with x hx hxK
    refine hx.trans ?_
    have hD : fderiv ℝ χ x = 0 := by
      by_contra h
      exact hxK (support_fderiv_subset ℝ h)
    rw [image_eq_zero_of_notMem_tsupport hxK, hD]
    simp
  obtain ⟨v, hv_ae, hv_zero, hv_norm⟩ :=
    exists_zeroExt (isOpen_cubeK d) (cutoffMulElem hχ w) hχ.1 hχ.2.1 hv0 hvd
  refine ⟨v, ?_, ?_, ?_⟩
  · -- `v = u` a.e. on `B`
    have hsub : Metric.ball (0 : Fin d → ℝ) 1 ⊆ cubeK d d := ball_one_subset_cubeK d
    have h1 : (⇑v : (Fin d → ℝ) → ℝ) =ᵐ[μU d (Metric.ball 0 1)] ⇑(cutoffMulElem hχ w) :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hv_ae
    have h2 : (⇑(cutoffMulElem hχ w) : (Fin d → ℝ) → ℝ) =ᵐ[μU d (Metric.ball 0 1)]
        fun x ↦ χ x * w x :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hv₁_coe
    filter_upwards [h1, h2, hw_ae, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx1 hx2 hx3 hxB
    rw [hx1, hx2, hχ1 hxB, Pi.one_apply, one_mul, hx3]
  · filter_upwards [hv_zero] with x hx hx3
    apply hx
    rw [hcube, Metric.mem_ball, dist_zero_right, not_lt]
    exact hx3
  · calc ‖v‖ ≤ ‖cutoffMulElem hχ w‖ := hv_norm
      _ ≤ Cχ * ‖w‖ := hCχ w
      _ ≤ Cχ * (4 ^ (d : ℕ) * ‖u‖) := by gcongr
      _ = Cχ * 4 ^ (d : ℕ) * ‖u‖ := by ring

/-! ## Restriction `W^{1,p}(ℝᵈ) → W^{1,p}(U')` -/

section Restrict

variable {U' : Set (Fin d → ℝ)}

/-- Restriction of an `L¹_loc(ℝᵈ)` class to the open set `U'`. -/
noncomputable def restrictClass (hU' : IsOpen U') (f : Lp_locU d 1 univ) : Lp_locU d 1 U' :=
  ⟨AEEqFun.mk (⇑(f : (Fin d → ℝ) →ₘ[μU d univ] ℝ))
      ((f : (Fin d → ℝ) →ₘ[μU d univ] ℝ).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (subset_univ U') le_rfl)),
    fun C hC hCU' ↦
      (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU' le_rfl) (AEEqFun.coeFn_mk _ _))).mpr
        (f.2 C hC (subset_univ C))⟩

theorem restrictClass_coe (hU' : IsOpen U') (f : Lp_locU d 1 univ) :
    ((restrictClass hU' f : (Fin d → ℝ) →ₘ[μU d U'] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U'] (f : (Fin d → ℝ) → ℝ) :=
  AEEqFun.coeFn_mk _ _

/-- Weak derivatives restrict. -/
theorem isWeakMultiDerivU_restrictClass (hU' : IsOpen U') {f g : Lp_locU d 1 univ}
    (s : Fin 1 → Fin d) (h : IsWeakMultiDerivU univ s f g) :
    IsWeakMultiDerivU U' s (restrictClass hU' f) (restrictClass hU' g) := by
  rw [← fin_one_fun_eq s] at h ⊢
  set j := s 0 with hj
  rw [isWeakMultiDerivU_fin_one_iff] at h ⊢
  intro φ hφ
  have hφ' : φ ∈ Cc_inftyU d univ := ⟨hφ.1, subset_univ _, hφ.2.2⟩
  have hDφ := fderiv_single_mem_Cc_inftyU hφ j
  have e1 : ∫ x in U', (restrictClass hU' f : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1)
      = ∫ x in univ, (f : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1) := by
    have h1 : ∫ x in U', (restrictClass hU' f : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1)
        = ∫ x, fderiv ℝ φ x (Pi.single j 1) • (f : (Fin d → ℝ) → ℝ) x ∂(μU d U') := by
      refine integral_congr_ae ?_
      filter_upwards [restrictClass_coe hU' f] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [h1, integral_muU_eq_volume_of_Cc hU' hDφ, setIntegral_univ]
    congr 1; funext x; rw [smul_eq_mul, mul_comm]
  have e2 : ∫ x in U', (restrictClass hU' g : (Fin d → ℝ) → ℝ) x * φ x
      = ∫ x in univ, (g : (Fin d → ℝ) → ℝ) x * φ x := by
    have h1 : ∫ x in U', (restrictClass hU' g : (Fin d → ℝ) → ℝ) x * φ x
        = ∫ x, φ x • (g : (Fin d → ℝ) → ℝ) x ∂(μU d U') := by
      refine integral_congr_ae ?_
      filter_upwards [restrictClass_coe hU' g] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [h1, integral_muU_eq_volume_of_Cc hU' hφ, setIntegral_univ]
    congr 1; funext x; rw [smul_eq_mul, mul_comm]
  rw [e1, e2]
  exact h φ hφ'

/-- **Restriction** of `u ∈ W^{1,p}(ℝᵈ)` to `W^{1,p}(U')`. -/
noncomputable def WkpU.restrict (hU' : IsOpen U') {p : ℝ≥0∞} (u : WkpU d 1 p univ isOpen_univ) :
    WkpU d 1 p U' hU' :=
  ⟨restrictClass hU' u.val,
    mem_WkpU_one_of_weakDerivs (restrictClass hU' u.val)
      ((memLp_congr_ae (restrictClass_coe hU' u.val)).mpr
        ((WkpU.memLp u).mono_measure (Measure.restrict_mono (subset_univ U') le_rfl)))
      (fun j ↦ restrictClass hU' (WkpU.weakDerivClass u 1 le_rfl (fun _ ↦ j)))
      (fun j ↦ isWeakMultiDerivU_restrictClass hU' (fun _ ↦ j)
        (WeakmultiderivU_spec _ u.val (fun _ ↦ j) (WkpU.hasWeakDeriv u 1 le_rfl _)))
      (fun j ↦ (memLp_congr_ae (restrictClass_coe hU' _)).mpr
        ((WkpU.weakDeriv_memLp u 1 le_rfl (fun _ ↦ j)).mono_measure
          (Measure.restrict_mono (subset_univ U') le_rfl)))⟩

theorem WkpU.restrict_coe (hU' : IsOpen U') {p : ℝ≥0∞} (u : WkpU d 1 p univ isOpen_univ) :
    (⇑(WkpU.restrict hU' u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U'] ⇑u :=
  restrictClass_coe hU' u.val

theorem WkpU.weakDeriv_restrict_ae (hU' : IsOpen U') {p : ℝ≥0∞} (u : WkpU d 1 p univ isOpen_univ)
    (s : Fin 1 → Fin d) :
    (WkpU.weakDeriv (WkpU.restrict hU' u) 1 le_rfl s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U'] (WkpU.weakDeriv u 1 le_rfl s : (Fin d → ℝ) → ℝ) := by
  have hw : IsWeakMultiDerivU U' s (restrictClass hU' u.val)
      (restrictClass hU' (WkpU.weakDerivClass u 1 le_rfl s)) :=
    isWeakMultiDerivU_restrictClass hU' s
      (WeakmultiderivU_spec _ u.val s (WkpU.hasWeakDeriv u 1 le_rfl s))
  exact (WeakmultiderivU_unique hU' s _ (WkpU.hasWeakDeriv (WkpU.restrict hU' u) 1 le_rfl s) _
    hw).trans (restrictClass_coe hU' _)

/-- Restriction is non-expansive on differences. -/
theorem WkpU.norm_restrict_sub_le (hU' : IsOpen U') {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u w : WkpU d 1 p univ isOpen_univ) :
    ‖WkpU.restrict hU' u - WkpU.restrict hU' w‖ ≤ ‖u - w‖ := by
  have hle : μU d U' ≤ μU d univ := Measure.restrict_mono (subset_univ U') le_rfl
  rw [← one_mul ‖u - w‖]
  refine WkpU.norm_le_of_derivELpNorm_le _ _ zero_le_one fun n s ↦ ?_
  rw [ENNReal.ofReal_one, one_mul]
  match n with
  | 0 =>
    simp only [WkpU.derivELpNorm]
    have h1 : (⇑(WkpU.restrict hU' u - WkpU.restrict hU' w) : (Fin d → ℝ) → ℝ)
        =ᵐ[μU d U'] (⇑(u - w) : (Fin d → ℝ) → ℝ) := by
      filter_upwards [WkpU.coeFn_sub' (WkpU.restrict hU' u) (WkpU.restrict hU' w),
        WkpU.restrict_coe hU' u, WkpU.restrict_coe hU' w, ae_mono hle (WkpU.coeFn_sub' u w)]
        with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    rw [eLpNorm_congr_ae h1]
    exact eLpNorm_mono_measure _ hle
  | 1 =>
    rw [WkpU.derivELpNorm_one_eq, WkpU.derivELpNorm_one_eq]
    have h1 : (WkpU.weakDeriv (WkpU.restrict hU' u - WkpU.restrict hU' w) 1 le_rfl s :
        (Fin d → ℝ) → ℝ) =ᵐ[μU d U'] (WkpU.weakDeriv (u - w) 1 le_rfl s : (Fin d → ℝ) → ℝ) := by
      filter_upwards [WkpU.weakDeriv_sub (WkpU.restrict hU' u) (WkpU.restrict hU' w) 1 le_rfl s,
        WkpU.weakDeriv_restrict_ae hU' u s, WkpU.weakDeriv_restrict_ae hU' w s,
        ae_mono hle (WkpU.weakDeriv_sub u w 1 le_rfl s)] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    rw [eLpNorm_congr_ae h1]
    exact eLpNorm_mono_measure _ hle
  | m + 2 =>
    rw [WkpU.derivELpNorm_succ_succ]
    exact bot_le

theorem WkpU.restrict_zero (hU' : IsOpen U') {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    WkpU.restrict hU' (0 : WkpU d 1 p univ isOpen_univ) = 0 := by
  apply WkpU.eq_zero_of_norm_zero (Fact.out : 1 ≤ p)
  rw [WkpUNorm_eq_zero_iff (Fact.out : 1 ≤ p)]
  have h := WkpU.restrict_coe hU' (0 : WkpU d 1 p univ isOpen_univ)
  refine h.trans ?_
  have h0 : ((0 : WkpU d 1 p univ isOpen_univ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ] 0 :=
    AEEqFun.coeFn_zero
  exact ae_mono (Measure.restrict_mono (subset_univ U') le_rfl) h0

theorem WkpU.norm_restrict_le (hU' : IsOpen U') {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p univ isOpen_univ) : ‖WkpU.restrict hU' u‖ ≤ ‖u‖ := by
  have h := WkpU.norm_restrict_sub_le hU' u 0
  rwa [WkpU.restrict_zero, sub_zero, sub_zero] at h

/-- **The restriction of a compactly supported `W^{1,p}(ℝᵈ)` function lies in `W₀^{1,p}(U')`**
as soon as `U'` contains a `1`-neighbourhood of the support (`1 ≤ p < ∞`). -/
theorem restrict_mem_WkpU0 (hU' : IsOpen U') {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : WkpU d 1 p univ isOpen_univ) {ρ : ℝ}
    (hu : ∀ᵐ t ∂(μU d univ), ρ ≤ ‖t‖ → (u : (Fin d → ℝ) → ℝ) t = 0)
    (hρU : Metric.closedBall (0 : Fin d → ℝ) (ρ + 1) ⊆ U') :
    WkpU.restrict hU' u ∈ WkpU0 d 1 p U' hU' := by
  show WkpU.restrict hU' u ∈ closure (WkpU0.baseSet d 1 p U' hU')
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n ↦ WkpU.restrict hU' (mollifyElem u hu n), fun n ↦ ?_, ?_⟩
  · -- each restricted mollification is a test-function class on `U'`
    set φb := Mollifier.stdBumpSeq (d := d) n with hφb
    set φ : (Fin d → ℝ) → ℝ := mollify φb univ u.val.val with hφ
    have hrOut : φb.rOut ≤ 1 := by
      rw [hφb, Mollifier.stdBumpSeq_rOut]
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hsupp : tsupport φ ⊆ U' := by
      have hsupp0 : Function.support φ ⊆ Metric.closedBall (0 : Fin d → ℝ) (ρ + φb.rOut) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hcon
        rw [not_le] at hcon
        exact hx (mollify_eq_zero_of_ae_zero_outside φb hu hcon.le)
      refine (closure_minimal hsupp0 Metric.isClosed_closedBall).trans
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hρU)
    have hφmem : φ ∈ Cc_inftyU d U' :=
      ⟨hasCompactSupport_mollify_of_ae_zero_outside φb hu, hsupp,
        mollify_contDiff φb isOpen_univ (WkpU.memLp u) (n := ⊤)⟩
    refine ⟨φ, hφmem, ?_⟩
    have h1 := WkpU.restrict_coe hU' (mollifyElem u hu n)
    have h2 : (⇑(mollifyElem u hu n) : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ] φ :=
      testElem_coe p (mollify_mem_Cc_infty φb (WkpU.memLp u) hu)
    exact h1.trans (ae_mono (Measure.restrict_mono (subset_univ U') le_rfl) h2)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ WkpU.norm_restrict_sub_le hU' _ _) ?_
    exact tendsto_mollifyElem hpt u hu

end Restrict

end Sobolev
