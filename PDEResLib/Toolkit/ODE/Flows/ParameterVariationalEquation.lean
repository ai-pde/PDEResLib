import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear variational equations and parameter derivatives of ODE solutions

* `ODE.Variational.eq_of_linear` — **uniqueness** for the non-autonomous linear equation
  `z' = A(t) z + b(t)` with `A : ℝ → E →L[ℝ] E` continuous (Grönwall on compact intervals).
* `ODE.Variational.isUnit_fundamental` — a solution `M` of the **variational (matrix) equation**
  `M' = A(t) M`, `M(0) = 1` is invertible for every `t` (finite dimension: `M(t) q = 0` forces
  `q = 0` by uniqueness, and injective endomorphisms are bijective).
* `ODE.Variational.eq_fundamental_integral` — **variation of constants**: the solution of
  `z' = A(t) z + b(t)`, `z(0) = 0` is `z(t) = M(t) ∫₀ᵗ M(s)⁻¹ b(s) ds`
  (`M(s)⁻¹ = Ring.inverse (M s)`), i.e. `z(t) = ∫₀ᵗ 𝓤(t,s) b(s) ds` with the evolution operator
  `𝓤(t,s) = M(t) M(s)⁻¹`.
* `ODE.Variational.paramDeriv Φ t = ∂_ε Φ(t, ε)|_{ε=0}` for a `C¹` family `Φ` of solutions of
  `y' = f(y, ε u(t))`, `y(0) = y₀`; `hasDerivAt_paramDeriv` — it solves the **forced variational
  equation** `z' = Df(Φ(t,0), 0) (z, u(t)) = D₁f z + D₂f u(t)`, `z(0) = 0`
  (differentiation of the integral equation `Φ(t,ε) = y₀ + ∫₀ᵗ f(Φ(s,ε), ε u(s)) ds` under the
  integral sign, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

namespace ODE.Variational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `y ↦ A y + b` is `K`-Lipschitz as soon as `‖A‖₊ ≤ K`. -/
theorem lipschitzOnWith_affine (A : E →L[ℝ] E) (b : E) {K : NNReal} (hK : ‖A‖₊ ≤ K) :
    LipschitzOnWith K (fun y => A y + b) univ :=
  (LipschitzWith.of_dist_le_mul fun y₁ y₂ => by
    rw [dist_add_right]; exact (A.lipschitz.weaken hK).dist_le_mul y₁ y₂).lipschitzOnWith

/-- **Uniqueness for `z' = A(t) z + b(t)`** with continuous `A`: two global solutions agreeing at
one time coincide. -/
theorem eq_of_linear {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {b : ℝ → E} {z w : ℝ → E}
    (hz : ∀ t, HasDerivAt z (A t (z t) + b t) t) (hw : ∀ t, HasDerivAt w (A t (w t) + b t) t)
    {t₀ : ℝ} (h0 : z t₀ = w t₀) : z = w := by
  funext t
  set a := min t₀ t - 1 with ha_def
  set c := max t₀ t + 1 with hc_def
  have ha : a < t₀ := by linarith [min_le_left t₀ t]
  have hc : t₀ < c := by linarith [le_max_left t₀ t]
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.norm.continuousOn (s := Icc a c))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK t₀ ⟨ha.le, hc.le⟩)
  have hcz : ContinuousOn z (Icc a c) := fun s _ => (hz s).continuousAt.continuousWithinAt
  have hcw : ContinuousOn w (Icc a c) := fun s _ => (hw s).continuousAt.continuousWithinAt
  have h := ODE_solution_unique_of_mem_Icc (v := fun s y => A s y + b s) (s := fun _ => univ)
    (K := Real.toNNReal K) (a := a) (b := c) (t₀ := t₀)
    (fun s hs => lipschitzOnWith_affine (A s) (b s) (by
      rw [Real.le_toNNReal_iff_coe_le hK0, coe_nnnorm]
      have := hK s (Ioo_subset_Icc_self hs)
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at this))
    ⟨ha, hc⟩ hcz (fun s _ => hz s) (fun _ _ => trivial) hcw (fun s _ => hw s) (fun _ _ => trivial)
    h0
  exact h ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The fundamental solution is invertible.**  If `M' = A(t) M`, `M(0) = 1`, then `M(t)` is a
unit of `E →L[ℝ] E` for every `t`. -/
theorem isUnit_fundamental {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {M : ℝ → E →L[ℝ] E}
    (hM : ∀ t, HasDerivAt M ((A t).comp (M t)) t) (hM0 : M 0 = 1) (t : ℝ) : IsUnit (M t) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (M t) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hy : ∀ s, HasDerivAt (fun s => M s v) (A s (M s v) + 0) s := fun s => by
      have := (hM s).clm_apply (hasDerivAt_const s v)
      simpa using this
    have h0 : ∀ s, HasDerivAt (fun _ : ℝ => (0 : E)) (A s 0 + 0) s := fun s => by
      simpa using hasDerivAt_const s (0 : E)
    have := eq_of_linear hA hy h0 (t₀ := t) (by simpa using hv)
    have h := congrFun this 0
    simpa [hM0] using h
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := (M t : E →ₗ[ℝ] E)) |>.mp hinj⟩

/-- **Variation of constants with the fundamental solution.**  If `z' = A(t) z + b(t)`, `z(0) = 0`,
and `M' = A(t) M`, `M(0) = 1`, then `z(t) = M(t) ∫₀ᵗ M(s)⁻¹ b(s) ds`. -/
theorem eq_fundamental_integral {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {b : ℝ → E}
    (hb : Continuous b) {M : ℝ → E →L[ℝ] E} (hM : ∀ t, HasDerivAt M ((A t).comp (M t)) t)
    (hM0 : M 0 = 1) {z : ℝ → E} (hz : ∀ t, HasDerivAt z (A t (z t) + b t) t) (hz0 : z 0 = 0)
    (t : ℝ) : z t = M t (∫ s in (0:ℝ)..t, Ring.inverse (M s) (b s)) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hMc : Continuous M := continuous_iff_continuousAt.mpr fun s => (hM s).continuousAt
  have hN : Continuous fun s => Ring.inverse (M s) := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have h1 := NormedRing.inverse_continuousAt (isUnit_fundamental hA hM hM0 s).unit
    rw [IsUnit.unit_spec] at h1
    exact h1.comp hMc.continuousAt
  have hint : Continuous fun s => Ring.inverse (M s) (b s) := hN.clm_apply hb
  set g : ℝ → E := fun t => ∫ s in (0:ℝ)..t, Ring.inverse (M s) (b s) with hg_def
  have hg : ∀ t, HasDerivAt g (Ring.inverse (M t) (b t)) t := fun t =>
    integral_hasDerivAt_right (hint.intervalIntegrable _ _) (hint.stronglyMeasurableAtFilter _ _)
      hint.continuousAt
  have hw : ∀ t, HasDerivAt (fun t => M t (g t)) (A t (M t (g t)) + b t) t := fun t => by
    have := (hM t).clm_apply (hg t)
    refine this.congr_deriv ?_
    have hMN : M t * Ring.inverse (M t) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_fundamental hA hM hM0 t)
    have : M t (Ring.inverse (M t) (b t)) = b t := by
      rw [show M t (Ring.inverse (M t) (b t)) = (M t * Ring.inverse (M t)) (b t) from rfl, hMN]
      rfl
    rw [this]
    rfl
  have := eq_of_linear hA hz hw (t₀ := 0) (by simp [hz0, hg_def, hM0])
  exact congrFun this t

end FiniteDimensional

/-! ### Parameter derivative of a family of solutions -/

section Parameter

variable [CompleteSpace E] {f : E × ℝ → E} {u : ℝ → ℝ} {Φ : ℝ → ℝ → E} {y₀ : E}

/-- `∂_ε Φ(t, ε)|_{ε = 0}`, as the partial derivative of the joint map `(t, ε) ↦ Φ t ε`. -/
noncomputable def paramDeriv (Φ : ℝ → ℝ → E) (t : ℝ) : E :=
  fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (t, 0) (0, 1)

omit [CompleteSpace E] in
/-- For a jointly `C¹` family, `ε ↦ Φ t ε` is differentiable with derivative the partial
derivative of the joint map. -/
theorem hasDerivAt_param (hΦ : ContDiff ℝ 1 fun p : ℝ × ℝ => Φ p.1 p.2) (t ε : ℝ) :
    HasDerivAt (fun ε => Φ t ε) (fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (t, ε) (0, 1)) ε := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => Φ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (t, ε)) (t, ε) :=
    (hΦ.differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasDerivAt (fun ε : ℝ => ((t, ε) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) ε :=
    (hasDerivAt_const ε t).prodMk (hasDerivAt_id ε)
  exact h1.comp_hasDerivAt ε h2

omit [CompleteSpace E] in
theorem hasDerivAt_paramDeriv_param (hΦ : ContDiff ℝ 1 fun p : ℝ × ℝ => Φ p.1 p.2) (t : ℝ) :
    HasDerivAt (fun ε => Φ t ε) (paramDeriv Φ t) 0 :=
  hasDerivAt_param hΦ t 0

omit [CompleteSpace E] in
/-- The parameter derivative vanishes at `t = 0` when the initial value does not depend on `ε`. -/
theorem paramDeriv_zero (hΦ : ContDiff ℝ 1 fun p : ℝ × ℝ => Φ p.1 p.2)
    (hinit : ∀ ε, Φ 0 ε = y₀) : paramDeriv Φ 0 = 0 := by
  have h := hasDerivAt_paramDeriv_param hΦ 0
  have hc : (fun ε => Φ 0 ε) = fun _ => y₀ := funext hinit
  rw [hc] at h
  exact h.unique (hasDerivAt_const _ _)

/-- **The parameter derivative solves the forced variational equation.**  Let `f` be `C¹`, `u`
continuous, and `Φ` a jointly `C¹` family with `∂_t Φ(t,ε) = f(Φ(t,ε), ε u(t))`, `Φ(0,ε) = y₀`.
Then `z(t) = ∂_ε Φ(t,ε)|_{ε=0}` satisfies `z'(t) = Df(Φ(t,0), 0) (z(t), u(t))`. -/
theorem hasDerivAt_paramDeriv (hf : ContDiff ℝ 1 f) (hu : Continuous u)
    (hΦ : ContDiff ℝ 1 fun p : ℝ × ℝ => Φ p.1 p.2)
    (hode : ∀ t ε, HasDerivAt (fun t => Φ t ε) (f (Φ t ε, ε * u t)) t)
    (hinit : ∀ ε, Φ 0 ε = y₀) (t : ℝ) :
    HasDerivAt (paramDeriv Φ) (fderiv ℝ f (Φ t 0, 0) (paramDeriv Φ t, u t)) t := by
  set Ψ : ℝ × ℝ → E := fun p => Φ p.1 p.2 with hΨ
  set F : ℝ → ℝ → E := fun ε s => f (Φ s ε, ε * u s) with hF
  set F' : ℝ → ℝ → E := fun ε s =>
    fderiv ℝ f (Φ s ε, ε * u s) (fderiv ℝ Ψ (s, ε) (0, 1), u s) with hF'
  have hfc : Continuous f := hf.continuous
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hΨc : Continuous Ψ := hΦ.continuous
  have hΨd : Continuous (fderiv ℝ Ψ) := hΦ.continuous_fderiv one_ne_zero
  have hswap : Continuous fun p : ℝ × ℝ => ((p.2, p.1) : ℝ × ℝ) :=
    continuous_snd.prodMk continuous_fst
  have hinner : Continuous fun p : ℝ × ℝ => ((Φ p.2 p.1, p.1 * u p.2) : E × ℝ) :=
    (hΨc.comp hswap).prodMk (continuous_fst.mul (hu.comp continuous_snd))
  have hFc : Continuous fun p : ℝ × ℝ => F p.1 p.2 := hfc.comp hinner
  have hF'c : Continuous fun p : ℝ × ℝ => F' p.1 p.2 := by
    refine (hfd.comp hinner).clm_apply ?_
    exact ((hΨd.comp hswap).clm_apply continuous_const).prodMk (hu.comp continuous_snd)
  have hFε : ∀ ε, Continuous (F ε) := fun ε =>
    hFc.comp (continuous_const.prodMk continuous_id)
  have hF'ε : ∀ ε, Continuous (F' ε) := fun ε =>
    hF'c.comp (continuous_const.prodMk continuous_id)
  -- the parameter derivative is the integral of `F' 0`
  have key : ∀ t, paramDeriv Φ t = ∫ s in (0:ℝ)..t, F' 0 s := by
    intro t
    have hint_eq : ∀ ε, Φ t ε = y₀ + ∫ s in (0:ℝ)..t, F ε s := by
      intro ε
      have := integral_eq_sub_of_hasDerivAt (fun s _ => hode s ε) ((hFε ε).intervalIntegrable 0 t)
      rw [this, hinit]
      abel
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      (hF'c.continuousOn (s := Icc (-1:ℝ) 1 ×ˢ uIcc 0 t))
    have hdiff : HasDerivAt (fun ε => ∫ s in (0:ℝ)..t, F ε s) (∫ s in (0:ℝ)..t, F' 0 s) 0 := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
        (x₀ := 0) (s := Icc (-1) 1) (bound := fun _ => C) (a := 0) (b := t)
        (Icc_mem_nhds (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_).2
      · exact Eventually.of_forall fun ε => (hFε ε).aestronglyMeasurable
      · exact (hFε 0).intervalIntegrable 0 t
      · exact (hF'ε 0).aestronglyMeasurable
      · exact Eventually.of_forall fun s hs ε hε => hC (ε, s) ⟨hε, uIoc_subset_uIcc hs⟩
      · exact intervalIntegrable_const
      · refine Eventually.of_forall fun s _ ε _ => ?_
        have h1 : HasDerivAt (fun ε => ((Φ s ε, ε * u s) : E × ℝ))
            (fderiv ℝ Ψ (s, ε) (0, 1), u s) ε := by
          have ha := hasDerivAt_param hΦ s ε
          have hb : HasDerivAt (fun ε : ℝ => ε * u s) (u s) ε := by
            simpa using (hasDerivAt_id ε).mul_const (u s)
          exact ha.prodMk hb
        have h2 : HasFDerivAt f (fderiv ℝ f (Φ s ε, ε * u s)) (Φ s ε, ε * u s) :=
          (hf.differentiable one_ne_zero _).hasFDerivAt
        exact h2.comp_hasDerivAt ε h1
    have hc : (fun ε => Φ t ε) = fun ε => y₀ + ∫ s in (0:ℝ)..t, F ε s := funext hint_eq
    have h := hasDerivAt_paramDeriv_param hΦ t
    rw [hc] at h
    exact h.unique (hdiff.const_add y₀)
  -- identify the integrand and differentiate
  set G : ℝ → E := fun s => fderiv ℝ f (Φ s 0, 0) (paramDeriv Φ s, u s) with hG_def
  have hG : F' 0 = G := by
    funext s
    simp only [hF', hG_def, paramDeriv, hΨ, zero_mul]
  have key' : ∀ t, paramDeriv Φ t = ∫ s in (0:ℝ)..t, G s := fun t => by rw [key t, hG]
  have hcont : Continuous G := hG ▸ hF'ε 0
  have := integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun s => key' s)

end Parameter

end ODE.Variational
