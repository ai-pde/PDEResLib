import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Linear Transport Equation `u_t + b · Du = f` in `ℝⁿ`

For a constant velocity `b ∈ ℝⁿ`:

* **characteristics**: along `X(s) = x₀ + s b` (so `X' = b`), `(d/ds) u(X(s), s) = u_t + b·Du`
  (`hasDerivAt_along_characteristic`); for a solution this equals `f(X(s), s)`.
* **Duhamel formula**: `u(x,t) = g(x − tb) + ∫₀ᵗ f(x + (s − t)b, s) ds` (`transportDuhamelND`)
  solves `u_t + b·Du = f` with `u(·,0) = g` (`transportDuhamelND_init`, `transportDuhamelND_solves`).

Here `u_t + b·Du` at `(x,t)` is the directional derivative `fderiv ℝ (uncurry u) (x,t) (b, 1)`;
the bridge to the slice form `∂ₜ u(x,·)(t) + ⟪b, ∇ₓ u(·,t)(x)⟫` is
`deriv_slice_add_inner_gradient_eq_fderiv`.

* **backward characteristics** through `(x,t)`: `X(σ) = x + (σ − t) b`, `X(t) = x`, `X(0) = x − tb`
  (`hasDerivAt_backwardCharacteristic`, pointwise chain rule
  `hasDerivAt_along_backwardCharacteristic_at`);
* **representation / uniqueness**: a solution on `ℝⁿ × (0,∞)`, continuous up to `t = 0`, satisfies
  `u(x,t) − u(x − tb, 0) = ∫₀ᵗ f(x + (s − t)b, s) ds` (`sub_eq_integral_along_backwardCharacteristic`),
  hence coincides with Duhamel's formula (`eq_transportDuhamelND_of_solution`).
-/

open Filter Topology intervalIntegral
open scoped InnerProductSpace

namespace Transport

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Chain rule along a characteristic** `X(s) = x₀ + s b`:
`(d/ds) u(X(s), s) = D(uncurry u)(X(s), s)[(b, 1)] = u_t + b · Du`. -/
theorem hasDerivAt_along_characteristic {u : E → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) (b x₀ : E) (s : ℝ) :
    HasDerivAt (fun s ↦ u (x₀ + s • b) s)
      (fderiv ℝ (Function.uncurry u) (x₀ + s • b, s) (b, 1)) s := by
  have hγ : HasDerivAt (fun s : ℝ ↦ ((x₀ + s • b, s) : E × ℝ)) ((b, 1) : E × ℝ) s := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • b) b s := by
      have := ((hasDerivAt_id s).smul_const b).const_add x₀
      simpa using this
    exact h1.prodMk (hasDerivAt_id s)
  exact (hu _).hasFDerivAt.comp_hasDerivAt s hγ

/-- For a solution of `u_t + b·Du = f`, `(d/ds) u(X(s), s) = f(X(s), s)` along characteristics. -/
theorem hasDerivAt_along_characteristic_of_solution {u f : E → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) {b : E}
    (hpde : ∀ x t, fderiv ℝ (Function.uncurry u) (x, t) (b, 1) = f x t) (x₀ : E) (s : ℝ) :
    HasDerivAt (fun s ↦ u (x₀ + s • b) s) (f (x₀ + s • b) s) s := by
  have := hasDerivAt_along_characteristic hu b x₀ s
  rwa [hpde] at this

/-- **Duhamel's formula** `u(x,t) = g(x − tb) + ∫₀ᵗ f(x + (s−t)b, s) ds`. -/
noncomputable def transportDuhamelND (b : E) (g : E → ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  g (x - t • b) + ∫ s in (0:ℝ)..t, f (x + (s - t) • b) s

theorem transportDuhamelND_init (b : E) (g : E → ℝ) (f : E → ℝ → ℝ) (x : E) :
    transportDuhamelND b g f x 0 = g x := by
  simp [transportDuhamelND]

/-! ### Infrastructure for the ND Duhamel characteristic primitive -/

section DuhamelNDInfra

variable {b : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}

/-- The shifted integrand `(ξ, s) ↦ f(ξ + s • b) s` is `C¹`. -/
private lemma contDiff_shiftedND (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (fun (ξ : E) (s : ℝ) ↦ f (ξ + s • b) s)) :=
  hf.comp ((contDiff_fst.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd)

private lemma continuous_shiftedND (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (fun (ξ : E) (s : ℝ) ↦ f (ξ + s • b) s)) :=
  (contDiff_shiftedND hf).continuous

/-- Joint continuity of the ξ-partial derivative of the shifted integrand. -/
private lemma continuous_shiftedPartialND (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (fun (ξ : E) (s : ℝ) ↦
      fderiv ℝ (Function.uncurry f) (ξ + s • b, s) ∘L
        ContinuousLinearMap.inl ℝ E ℝ)) := by
  have h1 : Continuous (fun p : E × ℝ ↦
      fderiv ℝ (Function.uncurry f) (p.1 + p.2 • b, p.2)) :=
    (hf.continuous_fderiv one_ne_zero).comp
      ((continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_snd)
  exact h1.clm_comp continuous_const

/-- `HasFDerivAt` of `ξ' ↦ f(ξ' + s • b) s` at every point. -/
private lemma hasFDerivAt_shiftedSliceND (hf : ContDiff ℝ 1 (Function.uncurry f))
    (ξ : E) (s : ℝ) :
    HasFDerivAt (fun ξ' ↦ f (ξ' + s • b) s)
      (fderiv ℝ (Function.uncurry f) (ξ + s • b, s) ∘L
        ContinuousLinearMap.inl ℝ E ℝ) ξ := by
  have hinl : HasFDerivAt (fun ξ' : E ↦ ((ξ' + s • b, s) : E × ℝ))
      (ContinuousLinearMap.inl ℝ E ℝ) ξ := by
    have h1 : HasFDerivAt (fun ξ' : E ↦ ξ' + s • b)
        (ContinuousLinearMap.id ℝ E) ξ := by
      have ha := hasFDerivAt_id (𝕜 := ℝ) ξ
      have hb : HasFDerivAt (fun (_ : E) ↦ s • b) (0 : E →L[ℝ] E) ξ := hasFDerivAt_const _ _
      have := ha.add hb; rwa [add_zero] at this
    have := h1.prodMk (hasFDerivAt_const (s : ℝ) ξ)
    refine this.congr_fderiv ?_
    ext v <;> simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.prod_apply]
  exact ((hf.differentiable one_ne_zero) (ξ + s • b, s)).hasFDerivAt.comp ξ hinl

/-- **FTC**: endpoint derivative of the characteristic primitive. -/
private lemma hasDerivAt_charPrimND_endpoint
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (ξ : E) (τ : ℝ) :
    HasDerivAt (fun τ' ↦ ∫ s in (0 : ℝ)..τ', f (ξ + s • b) s)
      (f (ξ + τ • b) τ) τ := by
  have hslice : Continuous fun s ↦ f (ξ + s • b) s :=
    (continuous_shiftedND hf).comp (continuous_const.prodMk continuous_id)
  exact (hslice.integral_hasStrictDerivAt 0 τ).hasDerivAt

/-- Differentiation under the integral sign for the parameter `ξ`. -/
private lemma hasFDerivAt_charPrimND_param
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (ξ₀ : E) (τ : ℝ) :
    HasFDerivAt (fun ξ ↦ ∫ s in (0 : ℝ)..τ, f (ξ + s • b) s)
      (∫ s in (0 : ℝ)..τ,
        fderiv ℝ (Function.uncurry f) (ξ₀ + s • b, s) ∘L
          ContinuousLinearMap.inl ℝ E ℝ) ξ₀ := by
  have hK : IsCompact (Metric.closedBall ξ₀ 1 ×ˢ Set.uIcc (0 : ℝ) τ) :=
    (isCompact_closedBall ξ₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_shiftedPartialND hf).continuousOn
  have hcont_slice : ∀ ξ, Continuous fun s ↦ f (ξ + s • b) s :=
    fun ξ ↦ (continuous_shiftedND hf).comp (f := fun s : ℝ ↦ (ξ, s))
      (continuous_const.prodMk continuous_id)
  have hcont_deriv_slice : ∀ ξ, Continuous fun s ↦
      fderiv ℝ (Function.uncurry f) (ξ + s • b, s) ∘L
        ContinuousLinearMap.inl ℝ E ℝ :=
    fun ξ ↦ (continuous_shiftedPartialND hf).comp (f := fun s : ℝ ↦ (ξ, s))
      (continuous_const.prodMk continuous_id)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun ξ s ↦ f (ξ + s • b) s)
    (F' := fun ξ s ↦ fderiv ℝ (Function.uncurry f) (ξ + s • b, s) ∘L
      ContinuousLinearMap.inl ℝ E ℝ)
    (Metric.ball_mem_nhds ξ₀ one_pos)
    (Eventually.of_forall fun ξ ↦
      (hcont_slice ξ).aestronglyMeasurable.restrict)
    ((hcont_slice ξ₀).intervalIntegrable 0 τ)
    ((hcont_deriv_slice ξ₀).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun s hs ξ hξ ↦
      hC (ξ, s) ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hξ).le,
        Set.uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ ξ _ ↦ hasFDerivAt_shiftedSliceND hf ξ s)

/-- Joint `HasFDerivAt` of the characteristic primitive via
`hasStrictFDerivAt_uncurry_coprod`. -/
private lemma hasFDerivAt_charPrimND
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (q : E × ℝ) :
    HasFDerivAt
      (Function.uncurry (fun (ξ : E) (τ : ℝ) ↦
        ∫ s in (0 : ℝ)..τ, f (ξ + s • b) s))
      ((∫ s in (0 : ℝ)..q.2,
          fderiv ℝ (Function.uncurry f) (q.1 + s • b, s) ∘L
            ContinuousLinearMap.inl ℝ E ℝ).coprod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (f (q.1 + q.2 • b) q.2))) q := by
  set W₁ : E → ℝ → (E →L[ℝ] ℝ) := fun ξ τ ↦
    ∫ s in (0 : ℝ)..τ, fderiv ℝ (Function.uncurry f) (ξ + s • b, s) ∘L
      ContinuousLinearMap.inl ℝ E ℝ
  set W₂ : E → ℝ → (ℝ →L[ℝ] ℝ) := fun ξ τ ↦
    (1 : ℝ →L[ℝ] ℝ).smulRight (f (ξ + τ • b) τ)
  have df₁ : ∀ᶠ w in 𝓝 q, HasFDerivAt
      (fun ξ ↦ ∫ s in (0 : ℝ)..w.2, f (ξ + s • b) s) (↿W₁ w) w.1 :=
    Eventually.of_forall fun w ↦ hasFDerivAt_charPrimND_param hf w.1 w.2
  have df₂ : ∀ᶠ w in 𝓝 q, HasFDerivAt
      (fun τ ↦ ∫ s in (0 : ℝ)..τ, f (w.1 + s • b) s) (↿W₂ w) w.2 :=
    Eventually.of_forall fun w ↦
      (hasDerivAt_charPrimND_endpoint hf w.1 w.2).hasFDerivAt
  have cf₁ : ContinuousAt ↿W₁ q :=
    (intervalIntegral.continuous_parametric_primitive_of_continuous
      (continuous_shiftedPartialND hf)).continuousAt
  have cf₂ : ContinuousAt ↿W₂ q :=
    ((StrongDual.smulRightL ℝ ℝ ℝ
        (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (continuous_shiftedND hf)).continuousAt
  exact (hasStrictFDerivAt_uncurry_coprod
    (f := fun (ξ : E) (τ : ℝ) ↦ ∫ s in (0 : ℝ)..τ, f (ξ + s • b) s)
    df₁ df₂ cf₁ cf₂).hasFDerivAt

/-- Continuity of the joint derivative of the characteristic primitive. -/
private lemma continuous_charPrimNDDeriv
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun q : E × ℝ ↦
      (∫ s in (0 : ℝ)..q.2,
          fderiv ℝ (Function.uncurry f) (q.1 + s • b, s) ∘L
            ContinuousLinearMap.inl ℝ E ℝ).coprod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (f (q.1 + q.2 • b) q.2))) := by
  have h1 : Continuous (fun q : E × ℝ ↦
      ∫ s in (0 : ℝ)..q.2,
        fderiv ℝ (Function.uncurry f) (q.1 + s • b, s) ∘L
          ContinuousLinearMap.inl ℝ E ℝ) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun (ξ : E) (s : ℝ) ↦ fderiv ℝ (Function.uncurry f) (ξ + s • b, s) ∘L
        ContinuousLinearMap.inl ℝ E ℝ)
      (continuous_shiftedPartialND hf)
  have h2 : Continuous (fun q : E × ℝ ↦
      (1 : ℝ →L[ℝ] ℝ).smulRight (f (q.1 + q.2 • b) q.2)) :=
    (StrongDual.smulRightL ℝ ℝ ℝ
      (1 : ℝ →L[ℝ] ℝ)).continuous.comp (continuous_shiftedND hf)
  exact (ContinuousLinearMap.coprodEquivL (S := ℝ) (G := ℝ)
    (F := ℝ)).continuous.comp (h1.prodMk h2)

/-- The characteristic primitive is jointly `C¹`. -/
private lemma contDiff_charPrimND
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (fun (ξ : E) (τ : ℝ) ↦
      ∫ s in (0 : ℝ)..τ, f (ξ + s • b) s)) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨_, continuous_charPrimNDDeriv hf, hasFDerivAt_charPrimND hf⟩

end DuhamelNDInfra

/-- Duhamel's formula is `C¹` for `C¹` data. -/
theorem contDiff_transportDuhamelND {b : E} {g : E → ℝ} {f : E → ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (transportDuhamelND b g f)) := by
  -- Rewrite via characteristic coordinates ξ = x - t • b
  have hueq : Function.uncurry (transportDuhamelND b g f) =
      fun p : E × ℝ ↦ g (p.1 - p.2 • b) +
        (Function.uncurry (fun (ξ : E) (τ : ℝ) ↦
          ∫ s in (0 : ℝ)..τ, f (ξ + s • b) s)) (p.1 - p.2 • b, p.2) := by
    funext ⟨x, t⟩
    simp only [Function.uncurry_apply_pair, transportDuhamelND]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    simp only [sub_smul]
    congr 1; abel
  rw [hueq]
  have hL : ContDiff ℝ 1 (fun p : E × ℝ ↦ ((p.1 - p.2 • b, p.2) : E × ℝ)) :=
    (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
  exact (hg.comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const))).add
    ((contDiff_charPrimND hf).comp hL)

/-- **Duhamel's formula solves the transport equation**: `u_t + b·Du = f`. -/
theorem transportDuhamelND_solves {b : E} {g : E → ℝ} {f : E → ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : E) (t : ℝ) :
    fderiv ℝ (Function.uncurry (transportDuhamelND b g f)) (x, t) (b, 1) = f x t := by
  -- Strategy: along the curve r ↦ (x + r • b, t + r), the integrand simplifies so
  -- that the composition is constant + ∫₀^{t+r} G(s) with G(s) = f(x + (s-t)•b) s.
  -- By FTC, the derivative at r = 0 is G(t) = f x t.
  set u := Function.uncurry (transportDuhamelND b g f) with hu_def
  -- u is differentiable from C¹
  have hC1 := contDiff_transportDuhamelND (b := b) hg hf
  have hdiff : DifferentiableAt ℝ u (x, t) := hC1.differentiable one_ne_zero (x, t)
  -- The curve γ(r) = (x + r • b, t + r) has derivative (b, 1) at 0
  have hγ : HasDerivAt (fun r : ℝ ↦ ((x + r • b, t + r) : E × ℝ))
      ((b, 1) : E × ℝ) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ x + r • b) b 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x
      simpa using this
    exact h1.prodMk ((hasDerivAt_id 0).const_add t)
  -- By chain rule: d/dr [u(γ(r))] |_{r=0} = fderiv u (x,t) (b,1)
  have hchain : HasDerivAt (fun r ↦ u (x + r • b, t + r))
      (fderiv ℝ u (x, t) (b, 1)) 0 := by
    have hpt : (x + (0 : ℝ) • b, t + (0 : ℝ)) = (x, t) := by simp
    have hdiff' : DifferentiableAt ℝ u (x + (0 : ℝ) • b, t + (0 : ℝ)) := hpt ▸ hdiff
    have h := hdiff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    simp only [Function.comp_def] at h
    rwa [show fderiv ℝ u (x + (0 : ℝ) • b, t + (0 : ℝ)) = fderiv ℝ u (x, t) from
      congr_arg (fderiv ℝ u) hpt] at h
  -- The key simplification: u(x + r•b, t + r) = g(x - t•b) + ∫ s in 0..(t+r), G s
  -- where G s = f(x + (s - t) • b) s (independent of r!)
  set G : ℝ → ℝ := fun s ↦ f (x + (s - t) • b) s with hG_def
  have hfun_eq : (fun r ↦ u (x + r • b, t + r)) =
      fun r ↦ g (x - t • b) + ∫ s in (0 : ℝ)..(t + r), G s := by
    funext r
    simp only [hu_def, Function.uncurry_apply_pair, transportDuhamelND, hG_def]
    congr 1
    · -- x + r • b - (t + r) • b = x - t • b
      congr 1
      simp only [add_smul]
      abel
    · -- ∫ s in 0..(t+r), f(x + r•b + (s - (t+r))•b) s = ∫ s in 0..(t+r), f(x + (s-t)•b) s
      apply intervalIntegral.integral_congr
      intro s _
      -- x + r • b + (s - (t + r)) • b = x + (s - t) • b
      simp only [sub_smul, add_smul]
      congr 1; abel
  -- G is continuous
  have hG_cont : Continuous G := by
    show Continuous fun s ↦ f (x + (s - t) • b) s
    exact hf.continuous.comp
      ((continuous_const.add ((continuous_id.sub continuous_const).smul
        continuous_const)).prodMk continuous_id)
  -- By FTC: ∫ s in 0..u, G s has derivative G(t) at u = t
  have hFTC : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, G s) (G t) t :=
    (hG_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  -- Compose with r ↦ t + r: derivative is G(t) * 1 = G(t) at r = 0
  have hshift : HasDerivAt (fun r ↦ t + r) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hFTC_comp : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..(t + r), G s) (G t) 0 := by
    have hFTC' : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, G s) (G t) (t + (0 : ℝ)) := by
      rwa [add_zero]
    have := hFTC'.comp (0 : ℝ) hshift
    simp only [Function.comp_def, mul_one] at this
    exact this
  -- The constant g(x - t • b) has derivative 0
  have hconst_deriv : HasDerivAt (fun _ : ℝ ↦ g (x - t • b)) 0 0 :=
    hasDerivAt_const 0 _
  -- Combine: d/dr [g(x-t•b) + ∫...] = 0 + G(t) = G(t) = f x t
  have hGt : G t = f x t := by simp only [hG_def, sub_self, zero_smul, add_zero]
  have hcurve_deriv : HasDerivAt (fun r ↦ u (x + r • b, t + r)) (f x t) 0 := by
    rw [hfun_eq, ← hGt]
    exact hFTC_comp.const_add _
  -- Uniqueness of derivatives
  exact hchain.unique hcurve_deriv

/-! ### Backward characteristics, slice form of `u_t + b·Du`, and the representation formula -/

section BackwardCharacteristics

variable {u f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {b x : EuclideanSpace ℝ (Fin n)} {t σ : ℝ}

/-- The **backward characteristic** through `(x,t)`, `X(σ) = x + (σ − t) b`, solves `X' = b`. -/
theorem hasDerivAt_backwardCharacteristic (b x : E) (t σ : ℝ) :
    HasDerivAt (fun σ ↦ x + (σ - t) • b) b σ := by
  simpa using (((hasDerivAt_id σ).sub_const t).smul_const b).const_add x

/-- The space-time characteristic `σ ↦ (x + (σ − t) b, σ)` has velocity `(b, 1)`
(the characteristic system `ẋ = b`, `ṫ = 1`). -/
theorem hasDerivAt_backwardCharacteristic_spaceTime (b x : E) (t σ : ℝ) :
    HasDerivAt (fun σ ↦ ((x + (σ - t) • b, σ) : E × ℝ)) ((b, 1) : E × ℝ) σ :=
  (hasDerivAt_backwardCharacteristic b x t σ).prodMk (hasDerivAt_id σ)

/-- `X(t) = x`. -/
theorem backwardCharacteristic_self (b x : E) (t : ℝ) : x + (t - t) • b = x := by simp

/-- `X(0) = x − t b`. -/
theorem backwardCharacteristic_zero (b x : E) (t : ℝ) : x + ((0 : ℝ) - t) • b = x - t • b := by
  rw [zero_sub, neg_smul, ← sub_eq_add_neg]

/-- **Pointwise chain rule along the backward characteristic** through `(x,t)`:
`(d/dσ) u(X(σ), σ) = D(uncurry u)(X(σ), σ)[(b,1)] = u_t + b·Du` wherever `u` is differentiable. -/
theorem hasDerivAt_along_backwardCharacteristic_at
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x + (σ - t) • b, σ)) :
    HasDerivAt (fun σ ↦ u (x + (σ - t) • b) σ)
      (fderiv ℝ (Function.uncurry u) (x + (σ - t) • b, σ) (b, 1)) σ := by
  have hγ := hasDerivAt_backwardCharacteristic_spaceTime b x t σ
  have h0 := hu.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ ↦ (x + (σ - t) • b, σ)) σ h0 hγ

/-- For a solution of `u_t + b·Du = f` at the point `(X(σ), σ)`: `(d/dσ) u(X(σ), σ) = f(X(σ), σ)`. -/
theorem hasDerivAt_along_backwardCharacteristic_of_solution
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x + (σ - t) • b, σ))
    (hpde : fderiv ℝ (Function.uncurry u) (x + (σ - t) • b, σ) (b, 1) = f (x + (σ - t) • b) σ) :
    HasDerivAt (fun σ ↦ u (x + (σ - t) • b) σ) (f (x + (σ - t) • b) σ) σ := by
  have := hasDerivAt_along_backwardCharacteristic_at hu
  rwa [hpde] at this

/-- **Slice form of the transport operator**: wherever `uncurry u` is differentiable,
`∂ₜ u(x,·)(t) + ⟪b, ∇ₓ u(·,t)(x)⟫ = D(uncurry u)(x,t)[(b,1)]`. -/
theorem deriv_slice_add_inner_gradient_eq_fderiv
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    deriv (fun τ ↦ u x τ) t + ⟪b, gradient (fun y ↦ u y t) x⟫_ℝ
      = fderiv ℝ (Function.uncurry u) (x, t) (b, 1) := by
  have h1 : HasDerivAt (fun τ ↦ u x τ) (fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) t :=
    hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have h0 := hu.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have h2 : HasFDerivAt (fun y ↦ u y t)
      ((fderiv ℝ (Function.uncurry u) (x, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) x := h0
  have h3 : ⟪gradient (fun y ↦ u y t) x, b⟫_ℝ = fderiv ℝ (fun y ↦ u y t) x b :=
    InnerProductSpace.toDual_symm_apply
  rw [h1.deriv, real_inner_comm, h3, h2.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ← map_add, Prod.mk_add_mk, zero_add, add_zero]

/-- **Representation along backward characteristics.** If `u` is continuous on `ℝⁿ × [0,∞)`,
differentiable on `ℝⁿ × (0,∞)` and solves `u_t + b·Du = f` there (`f` continuous), then for `t ≥ 0`
`u(x,t) − u(x − tb, 0) = ∫₀ᵗ f(x + (s − t)b, s) ds`. -/
theorem sub_eq_integral_along_backwardCharacteristic
    (hf : Continuous (Function.uncurry f))
    (hu : ContinuousOn (Function.uncurry u) {p : E × ℝ | 0 ≤ p.2})
    (hud : ∀ x t, 0 < t → DifferentiableAt ℝ (Function.uncurry u) (x, t))
    (hpde : ∀ x t, 0 < t → fderiv ℝ (Function.uncurry u) (x, t) (b, 1) = f x t)
    (x : E) (ht : 0 ≤ t) :
    u x t - u (x - t • b) 0 = ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s := by
  have hγ : Continuous fun σ : ℝ ↦ (x + (σ - t) • b, σ) := by fun_prop
  have hz : ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s
      = u (x + (t - t) • b) t - u (x + ((0 : ℝ) - t) • b) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun σ ↦ u (x + (σ - t) • b) σ) ht ?_ ?_ ?_
    · exact hu.comp hγ.continuousOn fun σ (hσ : σ ∈ Set.Icc 0 t) ↦ hσ.1
    · intro σ hσ
      exact hasDerivAt_along_backwardCharacteristic_of_solution (hud _ _ hσ.1) (hpde _ _ hσ.1)
    · exact (hf.comp hγ).intervalIntegrable 0 t
  rw [hz, backwardCharacteristic_self, backwardCharacteristic_zero]

/-- **Uniqueness**: a solution of `u_t + b·Du = f` on `ℝⁿ × (0,∞)`, continuous on `ℝⁿ × [0,∞)` with
`u(·,0) = g`, is given by Duhamel's formula for `t ≥ 0`. -/
theorem eq_transportDuhamelND_of_solution {g : E → ℝ}
    (hf : Continuous (Function.uncurry f))
    (hu : ContinuousOn (Function.uncurry u) {p : E × ℝ | 0 ≤ p.2})
    (hud : ∀ x t, 0 < t → DifferentiableAt ℝ (Function.uncurry u) (x, t))
    (hpde : ∀ x t, 0 < t → fderiv ℝ (Function.uncurry u) (x, t) (b, 1) = f x t)
    (hinit : ∀ x, u x 0 = g x) (x : E) (ht : 0 ≤ t) :
    u x t = transportDuhamelND b g f x t := by
  have h := sub_eq_integral_along_backwardCharacteristic hf hu hud hpde x ht
  rw [transportDuhamelND, ← hinit]
  linarith

end BackwardCharacteristics

/-- Duhamel's formula solves `u_t + b·Du = f` in slice form:
`∂ₜ u(x,·)(t) + ⟪b, ∇ₓ u(·,t)(x)⟫ = f(x,t)`. -/
theorem transportDuhamelND_solves_slice {b : E} {g : E → ℝ} {f : E → ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : E) (t : ℝ) :
    deriv (fun τ ↦ transportDuhamelND b g f x τ) t
      + ⟪b, gradient (fun y ↦ transportDuhamelND b g f y t) x⟫_ℝ = f x t := by
  rw [deriv_slice_add_inner_gradient_eq_fderiv
    ((contDiff_transportDuhamelND hg hf).differentiable one_ne_zero (x, t))]
  exact transportDuhamelND_solves hg hf x t

/-! ### Transport with linear damping -/

/-- **Damped transport**: `u(x,t) = e^{−ct} g(x − tb)` solves `u_t + b·Du + c u = 0`, `u(·,0) = g`. -/
noncomputable def dampedTransportND (b : E) (c : ℝ) (g : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  Real.exp (-c * t) * g (x - t • b)

@[simp] theorem dampedTransportND_init (b : E) (c : ℝ) (g : E → ℝ) (x : E) :
    dampedTransportND b c g x 0 = g x := by
  simp [dampedTransportND]

theorem contDiff_dampedTransportND {b : E} {c : ℝ} {g : E → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (Function.uncurry (dampedTransportND b c g)) := by
  show ContDiff ℝ 1 (fun p : E × ℝ ↦ Real.exp (-c * p.2) * g (p.1 - p.2 • b))
  exact (ContDiff.comp Real.contDiff_exp (contDiff_const.mul contDiff_snd)).mul
    (hg.comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const)))

/-- The damped transport formula solves `u_t + b·Du + c u = 0` (with `u_t + b·Du` the directional
derivative of `uncurry u` in the direction `(b, 1)`). -/
theorem dampedTransportND_solves {b : E} {c : ℝ} {g : E → ℝ} (hg : ContDiff ℝ 1 g) (x : E)
    (t : ℝ) :
    fderiv ℝ (Function.uncurry (dampedTransportND b c g)) (x, t) (b, 1)
      + c * dampedTransportND b c g x t = 0 := by
  set u := Function.uncurry (dampedTransportND b c g) with hu_def
  -- u is differentiable from C¹
  have hC1 := contDiff_dampedTransportND (b := b) (c := c) hg
  have hdiff : DifferentiableAt ℝ u (x, t) := hC1.differentiable one_ne_zero (x, t)
  -- The curve γ(r) = (x + r • b, t + r) has derivative (b, 1) at 0
  have hγ : HasDerivAt (fun r : ℝ ↦ ((x + r • b, t + r) : E × ℝ))
      ((b, 1) : E × ℝ) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ x + r • b) b 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x
      simpa using this
    exact h1.prodMk ((hasDerivAt_id 0).const_add t)
  -- By chain rule: d/dr [u(γ(r))] |_{r=0} = fderiv u (x,t) (b,1)
  have hchain : HasDerivAt (fun r ↦ u (x + r • b, t + r))
      (fderiv ℝ u (x, t) (b, 1)) 0 := by
    have hpt : (x + (0 : ℝ) • b, t + (0 : ℝ)) = (x, t) := by simp
    have hdiff' : DifferentiableAt ℝ u (x + (0 : ℝ) • b, t + (0 : ℝ)) := hpt ▸ hdiff
    have h := hdiff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    simp only [Function.comp_def] at h
    rwa [show fderiv ℝ u (x + (0 : ℝ) • b, t + (0 : ℝ)) = fderiv ℝ u (x, t) from
      congr_arg (fderiv ℝ u) hpt] at h
  -- Along γ, the argument x + r•b - (t+r)•b = x - t•b is constant
  have hfun_eq : (fun r ↦ u (x + r • b, t + r)) =
      fun r ↦ Real.exp (-c * (t + r)) * g (x - t • b) := by
    funext r
    simp only [hu_def, Function.uncurry_apply_pair, dampedTransportND]
    congr 1
    congr 1
    simp only [add_smul]
    abel
  -- Derivative of r ↦ exp(-c*(t+r)) at r=0 is -c * exp(-c*t)
  have hinner : HasDerivAt (fun r ↦ -c * (t + r)) (-c) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add t).const_mul (-c)
    simp only [mul_one] at this
    exact this
  have hexp : HasDerivAt (fun r ↦ Real.exp (-c * (t + r)))
      (Real.exp (-c * t) * (-c)) 0 := by
    have h := HasDerivAt.exp hinner
    rwa [add_zero] at h
  -- Derivative of r ↦ exp(-c*(t+r)) * g(x-t•b) at r=0
  have hcurve : HasDerivAt (fun r ↦ Real.exp (-c * (t + r)) * g (x - t • b))
      (-c * (Real.exp (-c * t) * g (x - t • b))) 0 := by
    have h := hexp.mul_const (g (x - t • b))
    rwa [show Real.exp (-c * t) * (-c) * g (x - t • b) =
         -c * (Real.exp (-c * t) * g (x - t • b)) from by ring] at h
  -- This equals -c * u(x,t) = -c * dampedTransportND b c g x t
  have hcurve' : HasDerivAt (fun r ↦ u (x + r • b, t + r))
      (-c * dampedTransportND b c g x t) 0 := by
    rw [hfun_eq, dampedTransportND]
    exact hcurve
  -- By uniqueness of derivatives
  have hkey : fderiv ℝ u (x, t) (b, 1) = -c * dampedTransportND b c g x t :=
    hchain.unique hcurve'
  linarith

end Transport
