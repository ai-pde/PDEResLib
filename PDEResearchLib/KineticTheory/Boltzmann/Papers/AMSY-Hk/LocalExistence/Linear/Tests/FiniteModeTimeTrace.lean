import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.IntegratedEnergyInequality
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # Scalar time derivatives and the initial trace for the projected equation -/

section

/-! ## The energy identity for a phase Sobolev field with a dual time derivative -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Scalar distributional identities on dense tests identify the dual time derivative. -/
theorem memW_of_dense_tests {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T : ℝ} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T)))
    {J : Type*} (j : J → V) (hj : DenseRange j)
    (h : ∀ x : J, HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun time => G.jι (u time) (j x)) 1 (fun time => w time (j x))) :
    G.MemW 0 T 2 2 u w := by
  let A := G.jι
  let f (time : ℝ) := A (u time)
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hm : MemLp f 2 (volume.restrict (Ioo 0 T)) :=
    (A.comp_memLp (hu.toLp _)).ae_eq (hu.coeFn_toLp.fun_comp A)
  have hf : LocallyIntegrableOn f Ω volume :=
    (show IntegrableOn f (Ioo 0 T) volume from hm.integrable (by norm_num)).locallyIntegrableOn
  have hg : LocallyIntegrableOn w Ω volume :=
    (show IntegrableOn w (Ioo 0 T) volume from hw.integrable (by norm_num)).locallyIntegrableOn
  refine ⟨hu, hw, hasWeakLineDeriv_iff_integral.mpr ⟨hf, hg, fun φ => ?_⟩⟩
  let P := ∫ x, fderiv ℝ φ x 1 • f x
  let Q := -(∫ x, φ x • w x)
  change P = Q
  apply ContinuousLinearMap.ext
  exact congrFun (hj.equalizer P.continuous Q.continuous (funext fun x => by
    unfold P Q
    simp only [Function.comp_apply]
    rw [ContinuousLinearMap.integral_apply (integrable_fderiv_testFunction_smul φ 1 hf),
      neg_apply,
      ContinuousLinearMap.integral_apply (integrable_testFunction_smul φ hg)]
    simpa only [smul_apply] using
      (hasWeakLineDeriv_iff_integral.mp (h x)).2.2 φ))

end KineticTheory.Boltzmann.AMSY
end

end

open MeasureTheory Set PDEResLib
open scoped SchwartzMap Interval ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The separated time tests in (7.4) identify the weak derivative in
the open interval. -/
theorem hasWeakLineDeriv_of_separated_time_tests {T x₀ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T))
    (h : ∀ η : 𝓢(ℝ, ℝ), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t * f t) + (∫ t in Ioo 0 T, η t * g t) = -η 0 * x₀) :
    HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩ f 1 g := by
  refine hasWeakLineDeriv_iff.2 ⟨hf.locallyIntegrableOn, hg.locallyIntegrableOn, ?_⟩
  intro φ hφ hcomp hs
  let η := hcomp.toSchwartzMap hφ
  have h₀ : η 0 = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (hs hx).1.false)
  have he := h η hcomp (fun x hx => (hs hx).2)
  rw [h₀, neg_zero, zero_mul] at he
  have hs' : (∫ t in Ioo 0 T, deriv η t * f t) = -(∫ t in Ioo 0 T, η t * g t) :=
    eq_neg_of_add_eq_zero_left he
  change (∫ t in Ioo 0 T, fderiv ℝ φ t 1 * f t) = -(∫ t in Ioo 0 T, φ t * g t)
  have hηφ : (η : ℝ → ℝ) = φ := rfl
  rw [hηφ] at hs'
  simpa only [fderiv_apply_one_eq_deriv] using hs'

/-- If `0 < T`, then there exists `η : 𝓢(ℝ, ℝ)` such that `η` has compact support and the
topological support of `η` is contained in `Iio T` and `η 0` equals one. -/
private theorem exists_time_endpoint_test {T : ℝ} (hT : 0 < T) :
    ∃ η : 𝓢(ℝ, ℝ), HasCompactSupport η ∧ tsupport η ⊆ Iio T ∧ η 0 = 1 := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := T / 4, rOut := T / 2, rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  let η := b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨η, b.hasCompactSupport, ?_, b.one_of_mem_closedBall ?_⟩
  · intro t ht
    change t ∈ tsupport b at ht
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
    change t < T
    change |t| ≤ T / 2 at ht
    have h := (le_abs_self t).trans ht
    linarith
  · exact Metric.mem_closedBall_self b.rIn_pos.le

/-- The endpoint term in the separated weak equation identifies the
initial trace of any continuous representative. -/
theorem initial_trace_of_separated_time_tests {T x₀ : ℝ} {f g f₁ : ℝ → ℝ}
    (hT : 0 < T) (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T))
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hff : f₁ =ᵐ[volume.restrict (Ioo 0 T)] f)
    (h : ∀ η : 𝓢(ℝ, ℝ), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t * f t) + (∫ t in Ioo 0 T, η t * g t) = -η 0 * x₀) :
    f₁ 0 = x₀ := by
  have hw := hasWeakLineDeriv_of_separated_time_tests hf hg h
  obtain ⟨f₂, hf₂, hff₂, hd⟩ := hw.exists_continuousOn_Icc hT hg
  have h12 := TimeDependent.eqOn_Icc_of_ae_eq hT hf₁ hf₂ (hff.trans hff₂.symm)
  obtain ⟨η, hη, hηs, hη₀⟩ := exists_time_endpoint_test hT
  have hηT : η T = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => lt_irrefl T (hηs hx))
  have hη' : Continuous (deriv (η : ℝ → ℝ)) := by
    convert (SchwartzMap.derivCLM ℝ ℝ η).continuous using 1
    exact funext (SchwartzMap.derivCLM_apply ℝ η)
  have hi : IntegrableOn (deriv (η : ℝ → ℝ)) (Ioo 0 T) := by
    exact (((hη'.intervalIntegrable 0 T))).1.mono_set Ioo_subset_Ioc_self
  have hηd : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (η t - η s) = ∫ τ in s..t, deriv (η : ℝ → ℝ) τ :=
    fun s _ t _ => (intervalIntegral.integral_deriv_eq_sub
      (fun x _ => η.differentiable x) (hη'.intervalIntegrable s t)).symm
  have hprod := TimeDependent.integral_eq_sub_of_bilinear (ContinuousLinearMap.mul ℝ ℝ)
    hi hg hηd hd (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  simp only [ContinuousLinearMap.mul_apply', hη₀, hηT, one_mul, zero_mul, zero_sub] at hprod
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hprod
  have hg' : IntegrableOn (fun t => η t * g t) (Ioo 0 T) :=
    hg.bdd_mul η.continuous.aestronglyMeasurable
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hf' : IntegrableOn (fun t => deriv (η : ℝ → ℝ) t * f₂ t) (Ioo 0 T) := by
    exact ((TimeDependent.intervalIntegrable_bilinear_of_sub_eq_integral hT.le
      (ContinuousLinearMap.mul ℝ ℝ) hi hg hd).1).mono_set Ioo_subset_Ioc_self
  rw [integral_add hf' hg'] at hprod
  have he := h η hη hηs
  rw [hη₀, neg_one_mul] at he
  have hswap : (∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t * f₂ t) =
      ∫ t in Ioo 0 T, deriv (η : ℝ → ℝ) t * f t :=
    integral_congr_ae (hff₂.mono fun t ht => congrArg (deriv (η : ℝ → ℝ) t * ·) ht)
  rw [hswap, he] at hprod
  exact (h12 (left_mem_Icc.2 hT.le)).trans (neg_injective hprod.symm)

/-- Separated weak equations on a dense set of tests recover both the
dual derivative and the initial value in the energy pivot. -/
theorem memW_and_trace_of_separated_tests {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T : ℝ} (hT : 0 < T) (u₀ : H)
    {u : ℝ → V} {w : ℝ → StrongDual ℝ V}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T)))
    {J : Type*} (j : J → V) (hj : DenseRange j)
    (h : ∀ x : J, ∀ η : 𝓢(ℝ, ℝ), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t * G.jι (u t) (j x)) +
        (∫ t in Ioo 0 T, η t * w t (j x)) = -η 0 * G.j u₀ (j x)) :
    G.MemW 0 T 2 2 u w ∧ G.continuousRep 0 T u 0 = u₀ := by
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let ev (x : J) : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (j x)
  have hi (x : J) : IntegrableOn (fun t => G.jι (u t) (j x)) (Ioo 0 T) :=
    ((ev x).comp G.jι |>.comp_memLp' hu).integrable (by norm_num)
  have hd (x : J) : IntegrableOn (fun t => w t (j x)) (Ioo 0 T) :=
    ((ev x).comp_memLp' hw).integrable (by norm_num)
  have hm : G.MemW 0 T 2 2 u w := memW_of_dense_tests G hu hw j hj fun x =>
    hasWeakLineDeriv_of_separated_time_tests (hi x) (hd x) (h x)
  refine ⟨hm, G.j_injective (ContinuousLinearMap.ext ?_)⟩
  refine congrFun (hj.equalizer (G.j _).continuous (G.j _).continuous (funext fun x => ?_))
  exact initial_trace_of_separated_time_tests hT (hi x) (hd x)
    (((ev x).comp G.j).continuous.comp_continuousOn (hm.continuousOn_continuousRep hT))
    ((hm.continuousRep_ae_eq hT).mono fun t ht =>
      (congrArg (fun y => G.j y (j x)) ht).trans
        (congrArg (fun L : StrongDual ℝ V => L (j x)) (G.jι_apply_eq (u t)).symm))
    (h x)

/-- Sum the individual weak tests before recovering the dual time derivative.
The separated identities include the initial term and the Maxwellian source. -/
theorem time_tests_of_sum_residual {ι : Type*} (A : Finset ι) {T η₀ m₀ : ℝ}
    {e w : ℝ → ℝ} {r q : ι → ℝ → ℝ} {d : ι → ℝ}
    (he : IntegrableOn e (Ioo 0 T)) (hw : IntegrableOn w (Ioo 0 T))
    (hr : ∀ n ∈ A, IntegrableOn (r n) (Ioo 0 T)) (hq : ∀ n ∈ A, IntegrableOn (q n) (Ioo 0 T))
    (h₀ : (∑ n ∈ A, d n) = m₀)
    (hI : ∀ n ∈ A, (∫ t in Ioo 0 T, r n t) = η₀ * d n + ∫ t in Ioo 0 T, q n t)
    (hsum : (fun t => ∑ n ∈ A, r n t) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t => -(e t + w t) + ∑ n ∈ A, q n t) :
    (∫ t in Ioo 0 T, e t) + (∫ t in Ioo 0 T, w t) = -η₀ * m₀ := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hqsum : Integrable (fun t => ∑ n ∈ A, q n t) ν := integrable_finsetSum _ hq
  have h := Finset.sum_congr rfl hI
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₀, ← integral_finsetSum _ hr,
    ← integral_finsetSum _ hq, integral_congr_ae hsum] at h
  have hneg : Integrable (fun t => -(e t + w t)) ν := (he.add hw).neg
  rw [integral_add hneg hqsum, integral_neg, integral_add he hw] at h
  linarith

/-- The forward energy inequality for a function in the viscous class
with its time derivative in the continuous dual. -/
theorem forward_energy_bound {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T : ℝ} (hT : 0 < T)
    {u : ℝ → V} {w : ℝ → StrongDual ℝ V} (hu : G.MemW 0 T 2 2 u w)
    {D F β : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 T)
    (hF : IntervalIntegrable F volume 0 T) (hβ : IntervalIntegrable β volume 0 T)
    (hD₀ : ∀ t ∈ Icc 0 T, 0 ≤ D t) (hF₀ : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hβ₀ : ∀ t ∈ Icc 0 T, 0 ≤ β t) :
    let E (t : ℝ) := ‖G.continuousRep 0 T u t‖ ^ 2 / 2
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), w t (u t) + D t ≤ β t * E t + F t) →
    ∀ t ∈ Icc 0 T, E t + (∫ τ in 0..t, D τ) ≤
      Real.exp (∫ τ in 0..T, β τ) * (E 0 + ∫ τ in 0..T, F τ) := by
  intro E h
  have h₀ := left_mem_Icc.2 hT.le
  have hE : ContinuousOn E (Icc 0 T) := by
    exact ((hu.continuousOn_continuousRep hT).norm.pow 2).div_const 2
  have hDE : ContinuousOn (fun t => ∫ τ in 0..t, D τ) (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff').mp hD)
  have hβE := hβ.mul_continuousOn (uIcc_of_le hT.le ▸ hE)
  have hβD := hβ.mul_continuousOn (uIcc_of_le hT.le ▸ hDE)
  apply energy_add_integral_dissipation_le_exp_integral
    hT.le hβ hD hF hβ₀ hD₀ hF₀ (by positivity) hβE hβD
  intro t ht
  have hsub : [[(0 : ℝ), t]] ⊆ [[(0 : ℝ), T]] := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2
  have hm := intervalIntegral.integral_mono_ae_restrict ht.1
    ((hu.intervalIntegrable_apply h₀ ht).add (hD.mono_set hsub))
    ((hβE.add hF).mono_set hsub) ?_
  · have he := hu.norm_continuousRep_sq_sub_eq hT h₀ ht
    rw [intervalIntegral.integral_const_mul] at he
    rw [intervalIntegral.integral_add (hu.intervalIntegrable_apply h₀ ht) (hD.mono_set hsub),
      intervalIntegral.integral_add (hβE.mono_set hsub) (hF.mono_set hsub)] at hm
    dsimp only [E]
    linarith
  · have hh : (fun τ => w τ (u τ) + D τ) ≤ᵐ[volume.restrict (Icc 0 T)]
        (fun τ => β τ * E τ + F τ) := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact h
    exact hh.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))

end KineticTheory.Boltzmann.AMSY
