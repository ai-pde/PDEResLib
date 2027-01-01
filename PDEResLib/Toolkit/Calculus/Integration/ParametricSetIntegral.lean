import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Parameter integrals over a set of finite measure: derivative and continuity

For an integrand `f : X → ℝ → ℝ`, `(x, τ) ↦ f x τ`, jointly continuous on `K' × I` where `K'` is a
compact set containing the integration set `K` (of finite `μ`-measure) and `I` a compact interval,

* `ParametricIntegral.hasDerivAt_setIntegral_of_continuousOn`: if `τ ↦ f x τ` has derivative
  `f' x τ` on `(t − δ, t + δ)` for `x ∈ K` and `f'` is jointly continuous on
  `K' × [t − δ, t + δ]`, then `τ ↦ ∫_K f(x, τ) dμ` has derivative `∫_K f'(x, t) dμ` at `t`
  (differentiation under the integral sign, dominated by the sup of `|f'|` on the compact set);
  `ParametricIntegral.hasDerivAt_setIntegral_of_continuousOn_of_isOpen` is the form for an open
  time set;
* `ParametricIntegral.continuousOn_setIntegral_of_continuousOn`: `τ ↦ ∫_K f(x, τ) dμ` is
  continuous on `I` (dominated convergence).

These are the measure-space-agnostic versions of the `EN m` lemmas used by the energy identities;
they apply in particular to balls in `EuclideanSpace ℝ (Fin n)` with Lebesgue measure.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ParametricIntegral

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {K K' : Set X}

/-- **Differentiation under the integral sign** over a set `K` of finite measure contained in a
compact set `K'` on which `f` and `f'` are jointly continuous. -/
theorem hasDerivAt_setIntegral_of_continuousOn (hK' : IsCompact K') (hKK' : K ⊆ K')
    (hKm : MeasurableSet K) (hμK : μ K ≠ ∞)
    {f f' : X → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (fun p : X × ℝ ↦ f p.1 p.2) (K' ×ˢ Icc (t - δ) (t + δ)))
    (hcont' : ContinuousOn (fun p : X × ℝ ↦ f' p.1 p.2) (K' ×ˢ Icc (t - δ) (t + δ)))
    (hderiv : ∀ x ∈ K, ∀ τ ∈ Ioo (t - δ) (t + δ), HasDerivAt (f x) (f' x τ) τ) :
    HasDerivAt (fun τ ↦ ∫ x in K, f x τ ∂μ) (∫ x in K, f' x t ∂μ) t := by
  have hs_mem : Ioo (t - δ) (t + δ) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hKI : IsCompact (K' ×ˢ Icc (t - δ) (t + δ)) := hK'.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hKI.exists_bound_of_continuousOn hcont'
  obtain ⟨M₀, hM₀⟩ := hKI.exists_bound_of_continuousOn hcont
  have hslice : ∀ τ ∈ Icc (t - δ) (t + δ), ContinuousOn (fun x ↦ f x τ) K := fun τ hτ ↦
    hcont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hKK' hx, hτ⟩
  have hslice' : ∀ τ ∈ Icc (t - δ) (t + δ), ContinuousOn (fun x ↦ f' x τ) K := fun τ hτ ↦
    hcont'.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hKK' hx, hτ⟩
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hμK
  have htI : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x ↦ f x τ) (F' := fun τ x ↦ f' x τ) (bound := fun _ ↦ M)
    (μ := μ.restrict K) hs_mem
    (by
      filter_upwards [hs_mem] with τ hτ
      exact (hslice τ (Ioo_subset_Icc_self hτ)).aestronglyMeasurable hKm)
    (by
      refine Integrable.of_bound ((hslice t htI).aestronglyMeasurable hKm) M₀ ?_
      filter_upwards [ae_restrict_mem hKm] with x hx
      exact hM₀ (x, t) ⟨hKK' hx, htI⟩)
    ((hslice' t htI).aestronglyMeasurable hKm)
    (by
      filter_upwards [ae_restrict_mem hKm] with x hx τ hτ
      exact hM (x, τ) ⟨hKK' hx, Ioo_subset_Icc_self hτ⟩)
    (integrable_const M)
    (by
      filter_upwards [ae_restrict_mem hKm] with x hx τ hτ
      exact hderiv x hx τ hτ)
  exact key.2

/-- **Differentiation under the integral sign on an open time set**: if `f` and `f'` are jointly
continuous on `K' × I` with `K'` compact, `K ⊆ K'` of finite measure and `I` open, and
`∂_τ f(x, τ) = f'(x, τ)` for `x ∈ K` and `τ ∈ I`, then `d/dt ∫_K f(x, t) dμ = ∫_K f'(x, t) dμ` for
every `t ∈ I`. -/
theorem hasDerivAt_setIntegral_of_continuousOn_of_isOpen (hK' : IsCompact K') (hKK' : K ⊆ K')
    (hKm : MeasurableSet K) (hμK : μ K ≠ ∞) {f f' : X → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hcont : ContinuousOn (fun p : X × ℝ ↦ f p.1 p.2) (K' ×ˢ I))
    (hcont' : ContinuousOn (fun p : X × ℝ ↦ f' p.1 p.2) (K' ×ˢ I))
    (hderiv : ∀ x ∈ K, ∀ τ ∈ I, HasDerivAt (f x) (f' x τ) τ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ ∫ x in K, f x τ ∂μ) (∫ x in K, f' x t ∂μ) t := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hI.mem_nhds ht)
  rw [Real.closedBall_eq_Icc] at hsub
  exact hasDerivAt_setIntegral_of_continuousOn hK' hKK' hKm hμK hδ
    (hcont.mono (prod_mono_right hsub)) (hcont'.mono (prod_mono_right hsub))
    fun x hx τ hτ ↦ hderiv x hx τ (hsub (Ioo_subset_Icc_self hτ))

/-- **Continuity of a parameter integral** over a set of finite measure inside a compact set on
which the integrand is jointly continuous. -/
theorem continuousOn_setIntegral_of_continuousOn (hK' : IsCompact K') (hKK' : K ⊆ K')
    (hKm : MeasurableSet K) (hμK : μ K ≠ ∞)
    {f : X → ℝ → ℝ} {I : Set ℝ} (hI : IsCompact I)
    (hcont : ContinuousOn (fun p : X × ℝ ↦ f p.1 p.2) (K' ×ˢ I)) :
    ContinuousOn (fun τ ↦ ∫ x in K, f x τ ∂μ) I := by
  obtain ⟨M, hM⟩ := (hK'.prod hI).exists_bound_of_continuousOn hcont
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hμK
  refine continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · intro τ hτ
    exact (hcont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hKK' hx, hτ⟩).aestronglyMeasurable hKm
  · intro τ hτ
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact hM (x, τ) ⟨hKK' hx, hτ⟩
  · filter_upwards [ae_restrict_mem hKm] with x hx
    exact hcont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hKK' hx, hτ⟩

end ParametricIntegral
