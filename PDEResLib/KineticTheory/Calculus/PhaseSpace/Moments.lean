import PDEResLib.KineticTheory.Calculus.PhaseSpace.Partials
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Parametric moments: differentiation under the integral sign

For a family `G(p, V)` (parameter `p` in a normed space `P`, e.g. `X ∈ ℝ^{dx}`, `s ∈ ℝ` or
`(s, X)`; velocity `V` in a measure space `Ω`, e.g. `ℝ^{dv}`) and a velocity weight `φ`, the
**moment** `moment μ G φ p = ∫ G(p, V) φ(V) dμ(V)` is differentiated under the integral.

## Main statements

* One derivative, with an explicit dominating function (any `G`, any `Ω`):
  - `hasFDerivAt_moment` — `D_p ∫ G φ = ∫ φ • D_p G`, if `‖D_p G(p, V)‖ ≤ b(V)` on a ball,
    `|φ| ≤ C w` and `w b ∈ L¹`;
  - `hasDerivAt_moment` — the same for a real parameter `s` (`∂_s ∫ G φ = ∫ ∂_s G φ`);
  - `hasFDerivAt_moment_of_contDiff`, `hasDerivAt_moment_of_contDiff` — the measurability
    hypotheses discharged from joint `C¹` regularity in `(p, V)` (`Ω` a normed space);
  - `integral_fderiv_mul_eq_zero` — **differentiating a conservation law**: if
    `∫ G(p, V) φ(V) dμ` is constant near `p₀`, then `∫ D_p G(p₀, V)(u) φ(V) dμ = 0`;
  - `continuous_fderiv_slice`, `iteratedFDeriv_slice`, `norm_iteratedFDeriv_slice_le`,
    `continuous_iteratedFDeriv_slice` — `p`-derivatives of slices of jointly smooth `G`.
* All orders: the hypothesis structure **`LocDom μ w G`** (`G(·, V)` smooth, `p`-derivatives
  of every order dominated, locally uniformly in `p`, by `b_n(V)` with `w b_n ∈ L¹`). For
  `|φ| ≤ C w`:
  - `LocDom.iteratedFDeriv_moment` — `Dⁿ_p ∫ G φ = ∫ φ • Dⁿ_p G` (as multilinear maps);
  - `LocDom.iteratedFDeriv_moment_apply` — applied to directions `v`;
  - `LocDom.contDiff_moment` — the moment is `C^∞`;
  - constructors: `LocDom.of_contDiff` (domination of the joint derivatives `Dⁿ_{(p,V)} G`),
    `LocDom.of_pdX_decay` (phase space: rapid decay in `V` of `∂^α_X g`, locally uniformly in
    `X`; weight `wt k V = (1 + |V|²)^{k/2}`).
* Phase space (`P = Vel dx`, `Ω = Vel dv`, `g : PhaseFun dx dv`):
  - `LocDom.dXL_moment` — `∂_{X_{i₁}} ⋯ ∂_{X_{i_k}} ∫ g φ dV = ∫ (∂_{X_{i₁}} ⋯ g) φ dV`;
  - `LocDom.pdX_moment` — `∂^α_X ∫ g φ dV = ∫ (∂^α_X g) φ dV` (`dXL (lX α)` on the left,
    `pdXV α 0 g` on the right);
  - helpers `ddL_eX_eq_dXL`, `dXL_ofFn`, `norm_iteratedFDeriv_slice_le_sum` (the norm of the
    `X`-derivative of order `n` is at most the sum of the `|∂^α_X g|`, `|α| = n`).

## Usage recipe

*One derivative* (e.g. differentiating a vanishing momentum `∫ U(Y, V) Vⱼ dV ≡ 0` in `Y`): if
`U` is jointly `C¹` (`hU1`), `‖D_Y U(Y, V)‖ ≤ G(V)` for `Y ∈ B(X, ε)` (`hG`), `|φ| ≤ C w`
(`hφ`), `w G ∈ L¹` (`hGi`) and `U(X, ·) φ ∈ L¹` (`hint0`), then

    hasFDerivAt_moment_of_contDiff (μ := volume) (φ := φ) (w := w) hU1 hε hφm hφ hG hGi hint0 :
      HasFDerivAt (moment volume U φ) (∫ V, φ V • fderiv ℝ (fun Y => U Y V) X) X

and, if moreover `∫ U(Y, V) φ(V) dV = c` for `Y ∈ B(X, ε)` (`hc`),

    integral_fderiv_mul_eq_zero (μ := volume) (φ := φ) (w := w) hU1 hε hφm hφ hG hGi hint0 hc u :
      ∫ V, fderiv ℝ (fun Y => U Y V) X u * φ V = 0.

Typical use: differentiating a vanishing momentum `∫ M₁^{1/2} g Vⱼ dV ≡ 0` in `X` (BCGJVY
(3.14); see `KineticTheory/Implosion/Calculus/MomentsBridge.lean`). The `s`-derivative analogues
are `hasDerivAt_moment(_of_contDiff)`.

*All orders* (e.g. `C^∞` in `X` of `∫ g(X, V) φ(V) dV` with `|φ| ≤ C⟨V⟩ᵏ`): build
`hG : LocDom volume (wt k) g` — in the implosion framework by `IsPhaseRegular.locDom`
(`MomentsBridge.lean`), in general by `LocDom.of_pdX_decay` or `LocDom.of_contDiff` — then
`hG.contDiff_moment hφm hφ` and
`hG.pdX_moment hg hφm hφ α X : dXL (lX α) (moment volume g φ) X = ∫ V, pdXV α 0 g X V * φ V`.
For a time derivative of a time family, use `hasDerivAt_moment` with `G' = dt f s`
(`IsRegularFamily.hasDerivAt_moment_pdXV` in `MomentsBridge.lean` packages it for the
framework's regular families).
-/

open MeasureTheory Metric Set Filter
open scoped ContDiff

noncomputable section

namespace KineticTheory.PhaseSpace

section General

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The moment `p ↦ ∫ G(p, V) φ(V) dμ(V)`. -/
def moment (μ : Measure Ω) (G : P → Ω → ℝ) (φ : Ω → ℝ) (p : P) : ℝ := ∫ V, G p V * φ V ∂μ

/-- The polynomial weight `⟨V⟩ᵏ = (1 + |V|²)^{k/2}`. -/
def wt {E : Type*} [Norm E] (k : ℝ) (V : E) : ℝ := (1 + ‖V‖ ^ 2) ^ (k / 2)

/-- `wt k V` is positive. -/
theorem wt_pos {E : Type*} [Norm E] (k : ℝ) (V : E) : 0 < wt k V :=
  Real.rpow_pos_of_pos (by positivity) _

/-- `wt (a + b) V` equals `wt a V * wt b V`. -/
theorem wt_add {E : Type*} [Norm E] (a b : ℝ) (V : E) : wt (a + b) V = wt a V * wt b V := by
  rw [wt, wt, wt, ← Real.rpow_add (by positivity)]; ring_nf

omit [MeasurableSpace Ω] in
/-- `|φ| ≤ C w` and `‖M‖ ≤ b` give `‖φ • M‖ ≤ C (w b)`. -/
theorem norm_smul_le_of_dom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ w : Ω → ℝ} {C : ℝ} (hφ : ∀ V, |φ V| ≤ C * w V) {M : E} {V : Ω} {b : ℝ} (hM : ‖M‖ ≤ b) :
    ‖φ V • M‖ ≤ C * (w V * b) := by
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul (hφ V) hM (norm_nonneg _) ((abs_nonneg _).trans (hφ V))

/-! ### One derivative -/

/-- **Differentiation of a moment in a vector parameter**: if `G(·, V)` has derivative `G'(p, V)`
on `B(p₀, ε)`, with `‖G'(p, V)‖ ≤ b(V)` there, `|φ| ≤ C w` and `w b ∈ L¹`, then
`D_p ∫ G φ = ∫ φ • D_p G` at `p₀`. -/
theorem hasFDerivAt_moment {G : P → Ω → ℝ} {G' : P → Ω → P →L[ℝ] ℝ} {φ w b : Ω → ℝ}
    {C ε : ℝ} {p₀ : P} (hε : 0 < ε)
    (hG : ∀ p ∈ ball p₀ ε, ∀ V, HasFDerivAt (fun q => G q V) (G' p V) p)
    (hGm : ∀ p ∈ ball p₀ ε, AEStronglyMeasurable (G p) μ)
    (hG'm : AEStronglyMeasurable (G' p₀) μ) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ V, |φ V| ≤ C * w V) (hb : ∀ p ∈ ball p₀ ε, ∀ V, ‖G' p V‖ ≤ b V)
    (hwb : Integrable (fun V => w V * b V) μ) (hG0 : Integrable (fun V => G p₀ V * φ V) μ) :
    HasFDerivAt (moment μ G φ) (∫ V, φ V • G' p₀ V ∂μ) p₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun p V => G p V * φ V)
    (F' := fun p V => φ V • G' p V) (bound := fun V => C * (w V * b V)) (ball_mem_nhds p₀ hε)
    (eventually_of_mem (ball_mem_nhds p₀ hε) fun p hp => (hGm p hp).mul hφm) hG0
    (hφm.smul hG'm) (ae_of_all _ fun V p hp => norm_smul_le_of_dom hφ (hb p hp V))
    (hwb.const_mul C) (ae_of_all _ fun V p hp => (hG p hp V).mul_const (φ V))

/-- **Differentiation of a moment in a real parameter**: `∂_s ∫ G φ = ∫ (∂_s G) φ`. -/
theorem hasDerivAt_moment {G G' : ℝ → Ω → ℝ} {φ w b : Ω → ℝ} {C ε s₀ : ℝ} (hε : 0 < ε)
    (hG : ∀ s ∈ ball s₀ ε, ∀ V, HasDerivAt (fun τ => G τ V) (G' s V) s)
    (hGm : ∀ s ∈ ball s₀ ε, AEStronglyMeasurable (G s) μ)
    (hG'm : AEStronglyMeasurable (G' s₀) μ) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ V, |φ V| ≤ C * w V) (hb : ∀ s ∈ ball s₀ ε, ∀ V, |G' s V| ≤ b V)
    (hwb : Integrable (fun V => w V * b V) μ) (hG0 : Integrable (fun V => G s₀ V * φ V) μ) :
    HasDerivAt (moment μ G φ) (∫ V, G' s₀ V * φ V ∂μ) s₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s V => G s V * φ V)
    (F' := fun s V => G' s V * φ V) (bound := fun V => C * (w V * b V)) (ball_mem_nhds s₀ hε)
    (eventually_of_mem (ball_mem_nhds s₀ hε) fun s hs => (hGm s hs).mul hφm) hG0
    (hG'm.mul hφm) (ae_of_all _ fun V s hs => by
      rw [mul_comm, ← smul_eq_mul]
      exact norm_smul_le_of_dom hφ (by rw [Real.norm_eq_abs]; exact hb s hs V))
    (hwb.const_mul C) (ae_of_all _ fun V s hs => (hG s hs V).mul_const (φ V))).2

/-! ### Slices of jointly smooth functions -/

section Joint

variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]

/-- The `p`-derivatives of a slice `G(·, V)` are the restrictions of the joint derivatives. -/
theorem iteratedFDeriv_slice {G : P × Ω → ℝ} (hG : ContDiff ℝ ∞ G) (n : ℕ) (p : P) (V : Ω) :
    iteratedFDeriv ℝ n (fun q => G (q, V)) p =
      (iteratedFDeriv ℝ n G (p, V)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ P Ω := by
  have e : (fun q => G (q, V)) =
      (fun z => G (z + ((0 : P), V))) ∘ ContinuousLinearMap.inl ℝ P Ω := by
    funext q; simp
  have hT : ContDiff ℝ ∞ fun z => G (z + ((0 : P), V)) := hG.comp (contDiff_id.add contDiff_const)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hT _ (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp

/-- If `G` is smooth, then the norm of `iteratedFDeriv ℝ n (fun q => G (q, V)) p` is bounded above
by the norm of `iteratedFDeriv ℝ n G (p, V)`. -/
theorem norm_iteratedFDeriv_slice_le {G : P × Ω → ℝ} (hG : ContDiff ℝ ∞ G) (n : ℕ) (p : P)
    (V : Ω) : ‖iteratedFDeriv ℝ n (fun q => G (q, V)) p‖ ≤ ‖iteratedFDeriv ℝ n G (p, V)‖ := by
  rw [iteratedFDeriv_slice hG]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      ContinuousLinearMap.norm_inl_le_one ℝ P Ω)

/-- If `G` is smooth, then the map `fun V => iteratedFDeriv ℝ n (fun q => G (q, V)) p` is
continuous. -/
theorem continuous_iteratedFDeriv_slice {G : P × Ω → ℝ} (hG : ContDiff ℝ ∞ G) (n : ℕ)
    (p : P) : Continuous fun V => iteratedFDeriv ℝ n (fun q => G (q, V)) p := by
  simp_rw [iteratedFDeriv_slice hG]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    fun _ => ContinuousLinearMap.inl ℝ P Ω).continuous.comp
    ((hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_const.prodMk continuous_id))

/-- `V ↦ D_p G(p, V)` is continuous for jointly `C¹` families. -/
theorem continuous_fderiv_slice {G : P → Ω → ℝ} (hG : ContDiff ℝ 1 fun z : P × Ω => G z.1 z.2)
    (p : P) : Continuous fun V => fderiv ℝ (fun q => G q V) p := by
  have hd : ∀ V, HasFDerivAt (fun q => G q V)
      ((fderiv ℝ (fun z : P × Ω => G z.1 z.2) (p, V)).comp
        (ContinuousLinearMap.inl ℝ P Ω)) p := fun V => by
    have h := ((hG.differentiable one_ne_zero (p, V)).hasFDerivAt).comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p V)
    exact h
  simp_rw [fun V => (hd V).fderiv]
  exact ((hG.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω]
  {μ : Measure Ω}

/-- `hasFDerivAt_moment` for jointly `C¹` families (measurability from continuity). -/
theorem hasFDerivAt_moment_of_contDiff {G : P → Ω → ℝ}
    (hG : ContDiff ℝ 1 fun z : P × Ω => G z.1 z.2) {φ w b : Ω → ℝ} {C ε : ℝ} {p₀ : P}
    (hε : 0 < ε) (hφm : AEStronglyMeasurable φ μ) (hφ : ∀ V, |φ V| ≤ C * w V)
    (hb : ∀ p ∈ ball p₀ ε, ∀ V, ‖fderiv ℝ (fun q => G q V) p‖ ≤ b V)
    (hwb : Integrable (fun V => w V * b V) μ) (hG0 : Integrable (fun V => G p₀ V * φ V) μ) :
    HasFDerivAt (moment μ G φ) (∫ V, φ V • fderiv ℝ (fun q => G q V) p₀ ∂μ) p₀ := by
  have hd : ∀ p V, DifferentiableAt ℝ (fun q => G q V) p := fun p V => by
    have h := ((hG.differentiable one_ne_zero (p, V)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p V)).differentiableAt
    exact h
  refine hasFDerivAt_moment (G' := fun p V => fderiv ℝ (fun q => G q V) p) (p₀ := p₀) hε
    (fun p _ V => (hd p V).hasFDerivAt) (fun p _ => ?_)
    (continuous_fderiv_slice hG p₀).aestronglyMeasurable hφm hφ hb hwb hG0
  exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

/-- **Differentiating a conservation law**: if `∫ G(p, V) φ(V) dμ = c` for `p` near `p₀`, then
`∫ D_p G(p₀, V)(u) φ(V) dμ = 0` for every direction `u`. -/
theorem integral_fderiv_mul_eq_zero {G : P → Ω → ℝ}
    (hG : ContDiff ℝ 1 fun z : P × Ω => G z.1 z.2) {φ w b : Ω → ℝ} {C ε c : ℝ} {p₀ : P}
    (hε : 0 < ε) (hφm : AEStronglyMeasurable φ μ) (hφ : ∀ V, |φ V| ≤ C * w V)
    (hb : ∀ p ∈ ball p₀ ε, ∀ V, ‖fderiv ℝ (fun q => G q V) p‖ ≤ b V)
    (hwb : Integrable (fun V => w V * b V) μ) (hG0 : Integrable (fun V => G p₀ V * φ V) μ)
    (hc : ∀ p ∈ ball p₀ ε, moment μ G φ p = c) (u : P) :
    ∫ V, fderiv ℝ (fun q => G q V) p₀ u * φ V ∂μ = 0 := by
  have h := hasFDerivAt_moment_of_contDiff hG hε hφm hφ hb hwb hG0
  have h0 : HasFDerivAt (moment μ G φ) (0 : P →L[ℝ] ℝ) p₀ :=
    (hasFDerivAt_const c p₀).congr_of_eventuallyEq (eventually_of_mem (ball_mem_nhds p₀ hε) hc)
  have hi : Integrable (fun V => φ V • fderiv ℝ (fun q => G q V) p₀) μ :=
    (hwb.const_mul C).mono' (hφm.smul (continuous_fderiv_slice hG p₀).aestronglyMeasurable)
      (ae_of_all _ fun V => norm_smul_le_of_dom hφ (hb p₀ (mem_ball_self hε) V))
  have := congrArg (fun L : P →L[ℝ] ℝ => L u) (h.unique h0)
  simp only [zero_apply] at this
  rw [ContinuousLinearMap.integral_apply hi] at this
  simpa [mul_comm] using this

omit [SecondCountableTopology Ω] in
/-- `hasDerivAt_moment` for jointly `C¹` families (measurability from continuity). -/
theorem hasDerivAt_moment_of_contDiff {G : ℝ → Ω → ℝ}
    (hG : ContDiff ℝ 1 fun z : ℝ × Ω => G z.1 z.2) {φ w b : Ω → ℝ} {C ε s₀ : ℝ}
    (hε : 0 < ε) (hφm : AEStronglyMeasurable φ μ) (hφ : ∀ V, |φ V| ≤ C * w V)
    (hb : ∀ s ∈ ball s₀ ε, ∀ V, |deriv (fun τ => G τ V) s| ≤ b V)
    (hwb : Integrable (fun V => w V * b V) μ) (hG0 : Integrable (fun V => G s₀ V * φ V) μ) :
    HasDerivAt (moment μ G φ) (∫ V, deriv (fun τ => G τ V) s₀ * φ V ∂μ) s₀ := by
  have hd : ∀ s V, HasDerivAt (fun τ => G τ V)
      (fderiv ℝ (fun z : ℝ × Ω => G z.1 z.2) (s, V) (1, 0)) s := fun s V => by
    have h := (hG.differentiable one_ne_zero (s, V)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s V))
    exact h
  have hc : Continuous fun V => deriv (fun τ => G τ V) s₀ := by
    simp_rw [fun V => (hd s₀ V).deriv]
    exact ((hG.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  refine hasDerivAt_moment hε (fun s _ V => (hd s V).differentiableAt.hasDerivAt)
    (fun s _ => ?_) hc.aestronglyMeasurable hφm hφ hb hwb hG0
  exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

end Joint

/-! ### All orders -/

/-- **Locally uniformly dominated families**: `G(·, V)` is smooth, its `p`-derivatives are
measurable in `V`, and for every order `n` and every `p₀` there are `ε > 0` and `b_n` with
`‖Dⁿ_p G(p, V)‖ ≤ b_n(V)` for `p ∈ B(p₀, ε)` and `w b_n ∈ L¹(μ)`. Moments against any `φ` with
`|φ| ≤ C w` are then `C^∞`, with derivatives under the integral. -/
structure LocDom (μ : Measure Ω) (w : Ω → ℝ) (G : P → Ω → ℝ) : Prop where
  /-- For every `V`, the map `fun p => G p V` is smooth. -/
  smooth : ∀ V, ContDiff ℝ ∞ fun p => G p V
  /-- For every `(n : ℕ) (p : P)`, `fun V => iteratedFDeriv ℝ n (fun q => G q V) p` is almost
  everywhere strongly measurable with respect to `μ`. -/
  aesm : ∀ (n : ℕ) (p : P),
    AEStronglyMeasurable (fun V => iteratedFDeriv ℝ n (fun q => G q V) p) μ
  /-- For every `(n : ℕ) (p₀ : P)`, there exists `ε > 0` such that there exists `b : Ω → ℝ` such
  that `fun V => w V * b V` is integrable with respect to `μ` and for every `p ∈ ball p₀ ε`, for
  every `V`, the norm of `iteratedFDeriv ℝ n (fun q => G q V) p` is bounded above by `b V`. -/
  dom : ∀ (n : ℕ) (p₀ : P), ∃ ε > 0, ∃ b : Ω → ℝ, Integrable (fun V => w V * b V) μ ∧
    ∀ p ∈ ball p₀ ε, ∀ V, ‖iteratedFDeriv ℝ n (fun q => G q V) p‖ ≤ b V

namespace LocDom

variable {w φ : Ω → ℝ} {G : P → Ω → ℝ} {C : ℝ}

/-- The candidate `n`-th derivative `∫ φ • Dⁿ_p G`. -/
def momD (μ : Measure Ω) (G : P → Ω → ℝ) (φ : Ω → ℝ) (n : ℕ) (p : P) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => P) ℝ :=
  ∫ V, φ V • iteratedFDeriv ℝ n (fun q => G q V) p ∂μ

/-- Assume `φ` is almost everywhere strongly measurable with respect to `μ`, `∀ V, |φ V| ≤ C * w
V`, and `LocDom μ w G`. Then `fun V => φ V • iteratedFDeriv ℝ n (fun q => G q V) p` is integrable
with respect to `μ`. -/
theorem integrable_smul (hG : LocDom μ w G) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ V, |φ V| ≤ C * w V) (n : ℕ) (p : P) :
    Integrable (fun V => φ V • iteratedFDeriv ℝ n (fun q => G q V) p) μ := by
  obtain ⟨ε, hε, b, hwb, hb⟩ := hG.dom n p
  exact (hwb.const_mul C).mono' (hφm.smul (hG.aesm n p))
    (ae_of_all _ fun V => norm_smul_le_of_dom hφ (hb p (mem_ball_self hε) V))

/-- Assume `φ` is almost everywhere strongly measurable with respect to `μ`, `∀ V, |φ V| ≤ C * w
V`, and `LocDom μ w G`. Then the Fréchet derivative of `momD μ G φ n` at `p₀` is
`continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => P) ℝ (momD μ G φ (n + 1) p₀)`. -/
theorem hasFDerivAt_momD (hG : LocDom μ w G) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ V, |φ V| ≤ C * w V) (n : ℕ) (p₀ : P) :
    HasFDerivAt (momD μ G φ n)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => P) ℝ
        (momD μ G φ (n + 1) p₀)) p₀ := by
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => P) ℝ
  obtain ⟨ε, hε, b, hwb, hb⟩ := hG.dom (n + 1) p₀
  have hd : ∀ p V, HasFDerivAt (fun q => iteratedFDeriv ℝ n (fun q => G q V) q)
      (e (iteratedFDeriv ℝ (n + 1) (fun q => G q V) p)) p := fun p V => by
    have h := ((hG.smooth V).differentiable_iteratedFDeriv (m := n)
      (by exact_mod_cast WithTop.coe_lt_top _) p).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at h
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun p V => φ V • iteratedFDeriv ℝ n (fun q => G q V) p)
    (F' := fun p V => φ V • e (iteratedFDeriv ℝ (n + 1) (fun q => G q V) p))
    (bound := fun V => C * (w V * b V)) (ball_mem_nhds p₀ hε)
    (Eventually.of_forall fun p => hφm.smul (hG.aesm n p)) (hG.integrable_smul hφm hφ n p₀)
    (hφm.smul (e.continuous.comp_aestronglyMeasurable (hG.aesm (n + 1) p₀)))
    (ae_of_all _ fun V p hp => by
      rw [norm_smul, e.norm_map, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul (hφ V) (hb p hp V) (norm_nonneg _) ((abs_nonneg _).trans (hφ V)))
    (hwb.const_mul C) (ae_of_all _ fun V p _ => (hd p V).const_smul (φ V))
  have he : ∫ V, φ V • e (iteratedFDeriv ℝ (n + 1) (fun q => G q V) p₀) ∂μ =
      e (momD μ G φ (n + 1) p₀) := by
    simp_rw [← map_smul]
    have h' := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => P) ℝ)
      (F := P →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => P) ℝ) e.toContinuousLinearEquiv
      (fun V => φ V • iteratedFDeriv ℝ (n + 1) (fun q => G q V) p₀)
    exact h'
  rw [he] at h
  exact h

/-- **Derivatives of all orders under the integral**: `Dⁿ_p ∫ G φ = ∫ φ • Dⁿ_p G`. -/
theorem iteratedFDeriv_moment (hG : LocDom μ w G) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ V, |φ V| ≤ C * w V) (n : ℕ) :
    iteratedFDeriv ℝ n (moment μ G φ) = momD μ G φ n := by
  induction n with
  | zero =>
    funext p
    ext m
    rw [iteratedFDeriv_zero_apply, momD,
      ContinuousMultilinearMap.integral_apply (hG.integrable_smul hφm hφ 0 p)]
    simp only [smul_apply, iteratedFDeriv_zero_apply, smul_eq_mul,
      moment, mul_comm]
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    funext p
    simp [(hG.hasFDerivAt_momD hφm hφ n p).fderiv]

/-- Assume `φ` is almost everywhere strongly measurable with respect to `μ`, `∀ V, |φ V| ≤ C * w
V`, and `LocDom μ w G`. Then `iteratedFDeriv ℝ n (moment μ G φ) p v` is the integral `∫ V,
iteratedFDeriv ℝ n (fun q => G q V) p v * φ V ∂μ`. -/
theorem iteratedFDeriv_moment_apply (hG : LocDom μ w G) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ V, |φ V| ≤ C * w V) (n : ℕ) (p : P) (v : Fin n → P) :
    iteratedFDeriv ℝ n (moment μ G φ) p v =
      ∫ V, iteratedFDeriv ℝ n (fun q => G q V) p v * φ V ∂μ := by
  rw [hG.iteratedFDeriv_moment hφm hφ, momD,
    ContinuousMultilinearMap.integral_apply (hG.integrable_smul hφm hφ n p)]
  simp only [smul_apply, smul_eq_mul, mul_comm]

/-- **Moments of locally dominated families are `C^∞`.** -/
theorem contDiff_moment (hG : LocDom μ w G) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ V, |φ V| ≤ C * w V) : ContDiff ℝ ∞ (moment μ G φ) :=
  contDiff_of_differentiable_iteratedFDeriv fun n _ => by
    rw [hG.iteratedFDeriv_moment hφm hφ]
    exact fun p => (hG.hasFDerivAt_momD hφm hφ n p).differentiableAt

/-- Assume `φ` is almost everywhere strongly measurable with respect to `μ`, `∀ V, |φ V| ≤ C * w
V`, and `LocDom μ w G`. Then the Fréchet derivative of `moment μ G φ` at `p` is `fderiv ℝ (moment
μ G φ) p`. -/
theorem hasFDerivAt_moment (hG : LocDom μ w G) (hφm : AEStronglyMeasurable φ μ)
    (hφ : ∀ V, |φ V| ≤ C * w V) (p : P) :
    HasFDerivAt (moment μ G φ) (fderiv ℝ (moment μ G φ) p) p :=
  ((hG.contDiff_moment hφm hφ).differentiable (by simp) p).hasFDerivAt

/-- Constructor from the joint derivatives: `G` jointly smooth on `P × Ω` and
`‖Dⁿ_{(p,V)} G‖ ≤ b_n(V)` locally uniformly in `p`, `w b_n ∈ L¹`. -/
theorem of_contDiff {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] {μ : Measure Ω} {w : Ω → ℝ}
    {G : P → Ω → ℝ} (hG : ContDiff ℝ ∞ fun z : P × Ω => G z.1 z.2)
    (hdom : ∀ (n : ℕ) (p₀ : P), ∃ ε > 0, ∃ b : Ω → ℝ, Integrable (fun V => w V * b V) μ ∧
      ∀ p ∈ ball p₀ ε, ∀ V, ‖iteratedFDeriv ℝ n (fun z : P × Ω => G z.1 z.2) (p, V)‖ ≤ b V) :
    LocDom μ w G where
  smooth V := hG.comp (contDiff_id.prodMk contDiff_const)
  aesm n p := (continuous_iteratedFDeriv_slice hG n p).aestronglyMeasurable
  dom n p₀ := by
    obtain ⟨ε, hε, b, hwb, hb⟩ := hdom n p₀
    exact ⟨ε, hε, b, hwb, fun p hp V =>
      (norm_iteratedFDeriv_slice_le (G := fun z : P × Ω => G z.1 z.2) hG n p V).trans
        (hb p hp V)⟩

end LocDom

end General

/-! ### Phase space -/

section PhaseSpace

variable {dx dv : ℕ}

/-- `∂_{X_{i₁}} ⋯ ∂_{X_{i_k}} g(·, V) = Dᵏ_X g(·, V)(e_{i₁}, …, e_{i_k})`. -/
theorem dXL_ofFn {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) {n : ℕ} (r : Fin n → Fin dx)
    (X : Vel dx) :
    dXL (List.ofFn r) w X =
      iteratedFDeriv ℝ n w X fun k => EuclideanSpace.single (r k) (1 : ℝ) := by
  induction n generalizing X with
  | zero => simp [dXL]
  | succ n ih =>
    have hfun : dXL (List.ofFn fun i : Fin n => r i.succ) w = fun Y =>
        iteratedFDeriv ℝ n w Y fun k => EuclideanSpace.single (r k.succ) (1 : ℝ) :=
      funext (ih _)
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ n w) X :=
      (hw.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) X
    rw [List.ofFn_succ]
    show fderiv ℝ (dXL _ w) X (EuclideanSpace.single (r 0) 1) = _
    rw [hfun, fderiv_continuousMultilinear_apply_const_apply hD, iteratedFDeriv_succ_apply_left]
    rfl

/-- Derivatives of `g` along `X`-directions are the derivatives of the slices `g(·, V)`. -/
theorem ddL_eX_eq_dXL {g : PhaseFun dx dv} (hg : Sm g) (t : List (Fin dx)) (X : Vel dx)
    (V : Vel dv) : ddL (t.map eX) g X V = dXL t (fun Y => g Y V) X := by
  induction t generalizing X with
  | nil => rfl
  | cons i t ih =>
    rw [List.map_cons, ddL_cons, ← pdX_eq (hg.ddLs _)]
    show fderiv ℝ (fun Y => ddL (t.map eX) g Y V) X _ = _
    rw [show (fun Y => ddL (t.map eX) g Y V) = dXL t (fun Y => g Y V) from funext ih]
    rfl

/-- `∂^α_X g(·, V) = ∂^α_X g` at `V`. -/
theorem dXL_lX_eq_pdXV {g : PhaseFun dx dv} (hg : Sm g) (α : Fin dx → ℕ) (X : Vel dx)
    (V : Vel dv) : dXL (lX α) (fun Y => g Y V) X = pdXV α 0 g X V := by
  rw [← ddL_eX_eq_dXL hg, pdXV_eq hg, lst_eq, lX_zero, List.map_nil, List.append_nil]

/-- If `g` is jointly smooth, then the map `fun Y => g Y V` is smooth. -/
theorem contDiff_slice {g : PhaseFun dx dv} (hg : Sm g) (V : Vel dv) :
    ContDiff ℝ ∞ fun Y => g Y V :=
  ContDiff.comp (g := jt g) hg (contDiff_id.prodMk contDiff_const)

/-- `‖Dⁿ_X g(·, V)(X)‖ ≤ Σ_{r} |∂^{cnt r}_X g(X, V)|` (sum over `r : Fin n → Fin dx`). -/
theorem norm_iteratedFDeriv_slice_le_sum {g : PhaseFun dx dv} (hg : Sm g) (n : ℕ) (X : Vel dx)
    (V : Vel dv) :
    ‖iteratedFDeriv ℝ n (fun Y => g Y V) X‖ ≤
      ∑ r : Fin n → Fin dx, |pdXV (cnt (List.ofFn r)) 0 g X V| := by
  refine (norm_le_sum_basis _).trans (Finset.sum_le_sum fun r _ => le_of_eq ?_)
  rw [← dXL_ofFn (contDiff_slice hg V), ← ddL_eX_eq_dXL hg, pdXV_eq hg, lst_eq, lX_zero,
    List.map_nil, List.append_nil]
  exact congrArg abs (congrFun (congrFun (ddL_perm hg ((perm_lX_cnt _).map eX)) X) V)

namespace LocDom

variable {w φ : Vel dv → ℝ} {g : PhaseFun dx dv} {C : ℝ}

/-- **`X`-derivatives of a moment**: `∂_{X_{i₁}} ⋯ ∂_{X_{i_k}} ∫ g φ = ∫ (∂_{X_{i₁}} ⋯ g) φ`. -/
theorem dXL_moment (hG : LocDom volume w g) (hφm : AEStronglyMeasurable φ volume)
    (hφ : ∀ V, |φ V| ≤ C * w V) (t : List (Fin dx)) (X : Vel dx) :
    dXL t (moment volume g φ) X = ∫ V, dXL t (fun Y => g Y V) X * φ V := by
  rw [dXL_eq (hG.contDiff_moment hφm hφ), hG.iteratedFDeriv_moment_apply hφm hφ]
  simp_rw [dXL_eq (hG.smooth _)]

/-- **`∂^α_X ∫ g φ dV = ∫ (∂^α_X g) φ dV`**. -/
theorem pdX_moment (hG : LocDom volume w g) (hg : Sm g) (hφm : AEStronglyMeasurable φ volume)
    (hφ : ∀ V, |φ V| ≤ C * w V) (α : Fin dx → ℕ) (X : Vel dx) :
    dXL (lX α) (moment volume g φ) X = ∫ V, pdXV α 0 g X V * φ V := by
  rw [hG.dXL_moment hφm hφ]
  simp_rw [dXL_lX_eq_pdXV hg]

/-- **Constructor from rapid decay**: `g` jointly smooth with `|∂^α_X g(X, V)| ≤ C ⟨V⟩^{−k}` for
`X ∈ B(X₀, 1)`, for all `α, X₀, k`; then `g` is `LocDom` for every polynomial weight `⟨V⟩ᵏ`. -/
theorem of_pdX_decay (hg : Sm g)
    (hdec : ∀ (α : Fin dx → ℕ) (X₀ : Vel dx) (k : ℝ), ∃ C : ℝ,
      ∀ X ∈ ball X₀ 1, ∀ V, |pdXV α 0 g X V| ≤ C * wt (-k) V) (k : ℝ) :
    LocDom volume (wt k) g where
  smooth V := contDiff_slice hg V
  aesm n p := (continuous_iteratedFDeriv_slice (G := jt g) hg n p).aestronglyMeasurable
  dom n X₀ := by
    choose Cr hCr using fun r : Fin n → Fin dx =>
      hdec (cnt (List.ofFn r)) X₀ (k + (dv + 1))
    refine ⟨1, one_pos, fun V => (∑ r, Cr r) * wt (-(k + (dv + 1))) V, ?_, fun X hX V => ?_⟩
    · have hi : Integrable (fun V : Vel dv => wt (-(dv + 1 : ℝ)) V) := by
        have := integrable_rpow_neg_one_add_norm_sq (E := Vel dv) (μ := volume)
          (r := dv + 1) (by rw [finrank_euclideanSpace_fin]; linarith)
        simpa [wt, neg_div] using this
      refine (hi.const_mul (∑ r, Cr r)).congr (ae_of_all _ fun V => ?_)
      have e : wt k V * wt (-(k + (dv + 1))) V = wt (-(dv + 1 : ℝ)) V := by
        rw [← wt_add]; ring_nf
      simp only
      rw [← e]; ring
    · refine (norm_iteratedFDeriv_slice_le_sum hg n X V).trans ?_
      dsimp only
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ => hCr r X hX V

end LocDom

end PhaseSpace

end KineticTheory.PhaseSpace
