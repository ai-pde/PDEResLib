import PDE.Background.CalculusMeasureTheory.ShearChangeOfVariables
import PDE.Basics.Transport.TransportWeakSolution1D
import PDE.Equations.Hyperbolic.ConservationLawStrongWeak
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Travelling waves `g(x − ct)` are weak solutions of `u_t + c u_x = 0`

Coordinates `p = (x, t) ∈ ℝ × ℝ`; `φ_x = fderiv ℝ φ p (1,0)`, `φ_t = fderiv ℝ φ p (0,1)`.

For a *merely measurable and locally bounded* profile `g : ℝ → ℝ` (no differentiability), the
travelling wave `u(x,t) = g(x − ct)` satisfies

`∬_{ℝ²} g(x − ct) (φ_t + c φ_x) dx dt = 0` for every `φ ∈ C¹_c(ℝ²)`,

i.e. it is a weak solution of the transport equation `u_t + c u_x = 0` on `ℝ²`
(`Transport.isWeakTransportSolution_travelingWave`, in the sense of
`Transport.IsWeakTransportSolution` with the constant coefficient `a ≡ c`). The proof is the
change of variables `x = s + ct` (the measure-preserving shear
`ShearChangeOfVariables.integral_eq_integral_shearFst`): the integrand becomes
`g(s) · (d/dt) φ(s + ct, t)`, and the inner `t`-integral of a derivative of a compactly supported
function vanishes.

On the half-plane `{t > 0}` the same computation produces the boundary term at `t = 0`
(`integral_travelingWave_mul_adjoint_halfPlane`):

`∬_{t>0} g(x − ct) (φ_t + c φ_x) dx dt = − ∫ g(s) φ(s, 0) ds`,

which is the weak formulation of the initial value problem with data `u(·,0) = g`.

## Main declarations

* `Transport.LocallyBounded g` — `g` is bounded on every compact set (`locallyBounded_of_continuous`,
  `LocallyBounded.indicator`).
* `Transport.integrable_comp_mul` — `g(π p) Ψ(p)` is integrable for `g` measurable locally bounded,
  `π` continuous, `Ψ` continuous with compact support.
* `Transport.locallyIntegrable_comp` — `p ↦ g(π p)` is locally integrable on `ℝ²`.
* `Transport.hasDerivAt_comp_charLine` — `(d/dt) φ(s + ct, t) = φ_t + c φ_x`.
* `Transport.integral_deriv_eq_zero_of_hasCompactSupport`,
  `Transport.integral_Ioi_deriv_eq_neg_of_hasCompactSupport` — `∫_ℝ f' = 0`, `∫_{(0,∞)} f' = −f(0)`.
* `Transport.integral_travelingWave_mul_indicator` — the shear computation with a time cutoff `1_S(t)`.
* `Transport.integral_travelingWave_mul_adjoint`, `Transport.integral_travelingWave_mul_adjoint_halfPlane`.
* `Transport.isWeakTransportSolution_travelingWave`,
  `Transport.isWeakTransportSolution_travelingWave_of_continuous`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open PDE.Background.FunctionalAnalysis.TestFunctionPairingND
open Hyperbolic.GeneralConservationLaw

namespace Transport

/-! ## Locally bounded profiles -/

/-- A function `g : ℝ → ℝ` is **locally bounded** if it is bounded on every compact set. -/
def LocallyBounded (g : ℝ → ℝ) : Prop := ∀ K : Set ℝ, IsCompact K → ∃ M, ∀ s ∈ K, |g s| ≤ M

theorem locallyBounded_of_continuous {g : ℝ → ℝ} (hg : Continuous g) : LocallyBounded g := by
  intro K hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨M, fun s hs => by simpa [Real.norm_eq_abs] using hM s hs⟩

theorem LocallyBounded.indicator {g : ℝ → ℝ} (hg : LocallyBounded g) (S : Set ℝ) :
    LocallyBounded (S.indicator g) := by
  intro K hK
  obtain ⟨M, hM⟩ := hg K hK
  refine ⟨M, fun s hs => le_trans ?_ (hM s hs)⟩
  have := norm_indicator_le_norm_self (f := g) (s := S) (a := s)
  simpa [Real.norm_eq_abs] using this

/-- `g(π p) Ψ(p)` is integrable on `ℝ²` when `g` is measurable and locally bounded, `π` is
continuous and `Ψ` is continuous with compact support. -/
theorem integrable_comp_mul {g : ℝ → ℝ} (hgm : Measurable g) (hgb : LocallyBounded g)
    {π : ℝ × ℝ → ℝ} (hπ : Continuous π) {Ψ : ℝ × ℝ → ℝ} (hΨ : Continuous Ψ)
    (hΨc : HasCompactSupport Ψ) : Integrable (fun p => g (π p) * Ψ p) := by
  obtain ⟨M, hM⟩ := hgb (π '' tsupport Ψ) (hΨc.isCompact.image hπ)
  have hint : Integrable (fun p => M * ‖Ψ p‖) :=
    (hΨ.integrable_of_hasCompactSupport hΨc).norm.const_mul M
  refine hint.mono' ((hgm.comp hπ.measurable).mul hΨ.measurable).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ tsupport Ψ
  · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM _ ⟨p, hp, rfl⟩) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hp]
    simp

/-- `p ↦ g(π p)` is locally integrable on `ℝ²` for `g` measurable locally bounded, `π` continuous. -/
theorem locallyIntegrable_comp {g : ℝ → ℝ} (hgm : Measurable g) (hgb : LocallyBounded g)
    {π : ℝ × ℝ → ℝ} (hπ : Continuous π) : LocallyIntegrable (fun p : ℝ × ℝ => g (π p)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨M, hM⟩ := hgb (π '' K) (hK.image hπ)
  refine Measure.integrableOn_of_bounded hK.measure_lt_top.ne
    (hgm.comp hπ.measurable).aestronglyMeasurable (M := M) ?_
  refine (ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun p hp => ?_)
  rw [Real.norm_eq_abs]
  exact hM _ ⟨p, hp, rfl⟩

/-! ## One-variable calculus along a characteristic line -/

/-- **Chain rule along the characteristic line** `t ↦ (s + ct, t)`:
`(d/dt) φ(s + ct, t) = φ_t + c φ_x`. -/
theorem hasDerivAt_comp_charLine {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (c s t : ℝ) :
    HasDerivAt (fun t => φ (s + c * t, t))
      (fderiv ℝ φ (s + c * t, t) (0, 1) + c * fderiv ℝ φ (s + c * t, t) (1, 0)) t := by
  have hγ : HasDerivAt (fun t : ℝ => ((s + c * t, t) : ℝ × ℝ)) ((c, 1) : ℝ × ℝ) t := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id t)
    simpa using ((hasDerivAt_id t).const_mul c).const_add s
  have hd : DifferentiableAt ℝ φ (s + c * t, t) := (hφ.differentiable one_ne_zero) _
  have h := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((s + c * t, t) : ℝ × ℝ)) t
    hd.hasFDerivAt hγ
  have hlin : fderiv ℝ φ (s + c * t, t) ((c, 1) : ℝ × ℝ)
      = fderiv ℝ φ (s + c * t, t) (0, 1) + c * fderiv ℝ φ (s + c * t, t) (1, 0) := by
    have hsplit : ((c, 1) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    ring
  rw [hlin] at h
  exact h

/-- The restriction of a compactly supported function to a characteristic line is compactly
supported. -/
theorem hasCompactSupport_comp_charLine {φ : ℝ × ℝ → ℝ} (hφc : HasCompactSupport φ) (c s : ℝ) :
    HasCompactSupport (fun t => φ (s + c * t, t)) := by
  have hemb : Topology.IsClosedEmbedding (fun t : ℝ => ((s + c * t, t) : ℝ × ℝ)) :=
    Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun t => rfl) continuous_snd
      (by fun_prop)
  exact hφc.comp_isClosedEmbedding hemb

/-- `∫_ℝ f' = 0` for a `C¹` compactly supported `f`. -/
theorem integral_deriv_eq_zero_of_hasCompactSupport {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') (hfc : HasCompactSupport f) :
    ∫ t, f' t = 0 := by
  have hf'eq : f' = deriv f := funext fun t => ((hf t).deriv).symm
  have hf'c : HasCompactSupport f' := by rw [hf'eq]; exact hfc.deriv
  have hint : Integrable f' := hf'.integrable_of_hasCompactSupport hf'c
  have h1 : ∫ t in Iic (0 : ℝ), f' t = f 0 - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto (hf 0).continuousAt.continuousWithinAt
      (fun x _ => hf x) hint.integrableOn (tendsto_atBot_of_hasCompactSupport hfc)
  have h2 : ∫ t in Ioi (0 : ℝ), f' t = 0 - f 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto (hf 0).continuousAt.continuousWithinAt
      (fun x _ => hf x) hint.integrableOn (tendsto_atTop_of_hasCompactSupport hfc)
  have h3 := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint
  rw [compl_Iic, h1, h2] at h3
  linarith

/-- `∫_{(0,∞)} f' = −f(0)` for a `C¹` compactly supported `f`. -/
theorem integral_Ioi_deriv_eq_neg_of_hasCompactSupport {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') (hfc : HasCompactSupport f) :
    ∫ t in Ioi (0 : ℝ), f' t = -f 0 := by
  have hf'eq : f' = deriv f := funext fun t => ((hf t).deriv).symm
  have hf'c : HasCompactSupport f' := by rw [hf'eq]; exact hfc.deriv
  have hint : Integrable f' := hf'.integrable_of_hasCompactSupport hf'c
  have h2 : ∫ t in Ioi (0 : ℝ), f' t = 0 - f 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto (hf 0).continuousAt.continuousWithinAt
      (fun x _ => hf x) hint.integrableOn (tendsto_atTop_of_hasCompactSupport hfc)
  rw [h2, zero_sub]

/-! ## The adjoint symbol `φ_t + c φ_x` -/

theorem continuous_adjointSymbol {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (c : ℝ) :
    Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1) + c * fderiv ℝ φ p (1, 0)) :=
  (contDiff_dirDeriv (n := 0) hφ _).continuous.add
    (continuous_const.mul (contDiff_dirDeriv (n := 0) hφ _).continuous)

theorem hasCompactSupport_adjointSymbol {φ : ℝ × ℝ → ℝ} (hφc : HasCompactSupport φ) (c : ℝ) :
    HasCompactSupport (fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1) + c * fderiv ℝ φ p (1, 0)) :=
  (hasCompactSupport_dirDeriv hφc _).add ((hasCompactSupport_dirDeriv hφc _).mul_left)

/-- The chain rule along the characteristic line, for the adjoint symbol. -/
theorem hasDerivAt_comp_charLine' {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (c s t : ℝ) :
    HasDerivAt (fun t => φ (s + c * t, t))
      ((fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1) + c * fderiv ℝ φ p (1, 0)) (s + c * t, t)) t :=
  hasDerivAt_comp_charLine hφ c s t

/-! ## The shear computation -/

/-- **Shear computation with a time cutoff.** For `g` measurable and locally bounded,
`φ ∈ C¹_c(ℝ²)` and a measurable `S ⊆ ℝ`,
`∬ g(x − ct) (φ_t + c φ_x) 1_S(t) dx dt = ∫ g(s) (∫_S (φ_t + c φ_x)(s + ct, t) dt) ds`. -/
theorem integral_travelingWave_mul_indicator {g : ℝ → ℝ} (hgm : Measurable g)
    (hgb : LocallyBounded g) (c : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ p : ℝ × ℝ, g (p.1 - c * p.2) * (fderiv ℝ φ p (0, 1) + c * fderiv ℝ φ p (1, 0)) *
        S.indicator 1 p.2
      = ∫ s, g s * ∫ t in S,
          (fderiv ℝ φ (s + c * t, t) (0, 1) + c * fderiv ℝ φ (s + c * t, t) (1, 0)) := by
  set ψ : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1) + c * fderiv ℝ φ p (1, 0) with hψ
  have hψc : Continuous ψ := continuous_adjointSymbol hφ c
  have hψs : HasCompactSupport ψ := hasCompactSupport_adjointSymbol hφc c
  have hπ : Continuous (fun p : ℝ × ℝ => p.1 - c * p.2) := by fun_prop
  have hbase : Integrable (fun p : ℝ × ℝ => g (p.1 - c * p.2) * ψ p) :=
    integrable_comp_mul hgm hgb hπ hψc hψs
  have hF : Integrable (fun p : ℝ × ℝ => g (p.1 - c * p.2) * ψ p * S.indicator 1 p.2) := by
    have hb : ∀ p : ℝ × ℝ, ‖S.indicator (1 : ℝ → ℝ) p.2‖ ≤ 1 := fun p =>
      le_trans (norm_indicator_le_norm_self (1 : ℝ → ℝ) p.2) (by simp)
    have := hbase.bdd_mul (f := fun p : ℝ × ℝ => S.indicator (1 : ℝ → ℝ) p.2)
      ((measurable_const.indicator hS).comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall hb)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only
    ring
  have hmeas : Measurable (fun t : ℝ => c * t) := by fun_prop
  change ∫ p : ℝ × ℝ, g (p.1 - c * p.2) * ψ p * S.indicator 1 p.2
    = ∫ s, g s * ∫ t in S, ψ (s + c * t, t)
  rw [ShearChangeOfVariables.integral_eq_integral_shearFst hmeas hF]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  have hpt : ∀ t, g (s + c * t - c * t) * ψ (s + c * t, t) * S.indicator 1 t
      = g s * S.indicator (fun t => ψ (s + c * t, t)) t := by
    intro t
    rw [add_sub_cancel_right]
    by_cases ht : t ∈ S
    · simp [ht]
    · simp [ht]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, integral_indicator hS]

/-- **Travelling waves are weak solutions on `ℝ²`**: for `g` measurable and locally bounded and
`φ ∈ C¹_c(ℝ²)`, `∬ g(x − ct) (φ_t + c φ_x) dx dt = 0`. -/
theorem integral_travelingWave_mul_adjoint {g : ℝ → ℝ} (hgm : Measurable g)
    (hgb : LocallyBounded g) (c : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ p : ℝ × ℝ, g (p.1 - c * p.2) * (fderiv ℝ φ p (0, 1) + c * fderiv ℝ φ p (1, 0)) = 0 := by
  have h := integral_travelingWave_mul_indicator hgm hgb c hφ hφc (S := univ) MeasurableSet.univ
  simp only [indicator_univ, Pi.one_apply, mul_one, Measure.restrict_univ] at h
  rw [h]
  have hzero : ∀ s, ∫ t, (fderiv ℝ φ (s + c * t, t) (0, 1) + c * fderiv ℝ φ (s + c * t, t) (1, 0))
      = 0 := fun s =>
    integral_deriv_eq_zero_of_hasCompactSupport (hasDerivAt_comp_charLine' hφ c s)
      ((continuous_adjointSymbol hφ c).comp (by fun_prop))
      (hasCompactSupport_comp_charLine hφc c s)
  simp [hzero]

/-- **Travelling waves on the half-plane `{t > 0}`**: for `g` measurable and locally bounded and
`φ ∈ C¹_c(ℝ²)`, `∬_{t>0} g(x − ct) (φ_t + c φ_x) dx dt = −∫ g(s) φ(s, 0) ds` — the weak
formulation of the initial value problem `u_t + c u_x = 0`, `u(·,0) = g`. -/
theorem integral_travelingWave_mul_adjoint_halfPlane {g : ℝ → ℝ} (hgm : Measurable g)
    (hgb : LocallyBounded g) (c : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ p in halfPlane, g (p.1 - c * p.2) * (fderiv ℝ φ p (0, 1) + c * fderiv ℝ φ p (1, 0))
      = -∫ s, g s * φ (s, 0) := by
  set ψ : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1) + c * fderiv ℝ φ p (1, 0) with hψ
  have h := integral_travelingWave_mul_indicator hgm hgb c hφ hφc (S := Ioi 0) measurableSet_Ioi
  have heq : ∀ p : ℝ × ℝ, halfPlane.indicator (fun p : ℝ × ℝ => g (p.1 - c * p.2) * ψ p) p
      = g (p.1 - c * p.2) * ψ p * (Ioi (0 : ℝ)).indicator 1 p.2 := by
    intro p
    by_cases hp : 0 < p.2
    · rw [indicator_of_mem (show p ∈ halfPlane from hp), indicator_of_mem (mem_Ioi.mpr hp)]
      simp
    · rw [indicator_of_notMem (show p ∉ halfPlane from hp),
        indicator_of_notMem (show p.2 ∉ Ioi (0 : ℝ) from hp)]
      simp
  change ∫ p in halfPlane, g (p.1 - c * p.2) * ψ p = -∫ s, g s * φ (s, 0)
  rw [← integral_indicator measurableSet_halfPlane, integral_congr_ae (Eventually.of_forall heq), h,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [integral_Ioi_deriv_eq_neg_of_hasCompactSupport (hasDerivAt_comp_charLine' hφ c s)
    ((continuous_adjointSymbol hφ c).comp (by fun_prop)) (hasCompactSupport_comp_charLine hφc c s),
    mul_neg]
  simp

/-! ## Weak solutions of `u_t + c u_x = 0` -/

/-- **`g(x − ct)` is a weak solution of `u_t + c u_x = 0` on `ℝ²`** for every measurable locally
bounded profile `g` (in the sense of `Transport.IsWeakTransportSolution` with `a ≡ c`). -/
theorem isWeakTransportSolution_travelingWave {g : ℝ → ℝ} (hgm : Measurable g)
    (hgb : LocallyBounded g) (c : ℝ) :
    IsWeakTransportSolution (fun _ => c) univ (fun p : ℝ × ℝ => g (p.1 - c * p.2)) := by
  refine ⟨(locallyIntegrable_comp hgm hgb (by fun_prop)).locallyIntegrableOn univ,
    fun φ hφ hφc _ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  rw [Measure.restrict_univ]
  have hadj : ∀ p, adjointTransportOp (fun _ => c) φ p
      = fderiv ℝ φ p (0, 1) + c * fderiv ℝ φ p (1, 0) := by
    intro p
    unfold adjointTransportOp
    simp only
    rw [fderiv_const_mul ((hφ1.differentiable one_ne_zero) p) c]
    simp
  rw [integral_congr_ae (Eventually.of_forall fun p => by rw [hadj p])]
  exact integral_travelingWave_mul_adjoint hgm hgb c hφ1 hφc

/-- **`f(x − ct)` is a weak solution of `u_t + c u_x = 0` on `ℝ²`** for every continuous `f`. -/
theorem isWeakTransportSolution_travelingWave_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (c : ℝ) : IsWeakTransportSolution (fun _ => c) univ (fun p : ℝ × ℝ => f (p.1 - c * p.2)) :=
  isWeakTransportSolution_travelingWave hf.measurable (locallyBounded_of_continuous hf) c

end Transport
