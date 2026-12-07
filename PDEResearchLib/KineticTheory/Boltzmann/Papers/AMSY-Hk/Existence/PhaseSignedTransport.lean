import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseTransport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.RealPhaseCore
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.SignTransport
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp

/-! # Vanishing of transport against the signed energy test (7.15) -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Volume measure on `V`. -/
local notation "ν" => (volume : Measure V)
/-- The space of square-integrable functions `Lp ℝ 2 ν`. -/
local notation "L" => Lp ℝ 2 ν
/-- The space of square-integrable functions `Lp L 2 μ`. -/
local notation "P" => Lp L 2 μ
/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)

/-- Assume `f` is almost everywhere measurable with respect to `Measure.prod μ ν`, `g` is almost
everywhere measurable with respect to `Measure.prod μ ν`, and `∀ᵐ x ∂μ, ∀ᵐ v ∂ν, f (x, v) = g (x,
v)`. Then `f` agrees with `g` almost everywhere with respect to `Measure.prod μ ν`. -/
private theorem ae_eq_prod_of_sections {f g : Position × V → ℝ}
    (hf : AEMeasurable f (Measure.prod μ ν)) (hg : AEMeasurable g (Measure.prod μ ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, f (x, v) = g (x, v)) : f =ᵐ[Measure.prod μ ν] g := by
  have hmk : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, hf.mk f (x, v) = hg.mk g (x, v) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hg.ae_eq_mk, h] with x hf' hg' he
    filter_upwards [hf', hg', he] with v hf'' hg'' hv
    exact hf''.symm.trans (hv.trans hg'')
  let A := {z : Position × V | hf.mk f z ≠ hg.mk g z}
  have hA : MeasurableSet A := (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk).compl
  have hAz : (Measure.prod μ ν) A = 0 := (Measure.measure_prod_null hA).mpr <|
    hmk.mono fun x hx => (measure_eq_zero_iff_ae_notMem).mpr <|
      hx.mono fun _ hv hbad => hbad hv
  have hfg : hf.mk f =ᵐ[Measure.prod μ ν] hg.mk g :=
    ((measure_eq_zero_iff_ae_notMem).mp hAz).mono fun _ hz => Classical.not_not.mp hz
  exact hf.ae_eq_mk.trans (hfg.trans hg.ae_eq_mk.symm)

/-- Assume `a` is measurable, `b` is measurable, `∀ᵐ x ∂μ, ∀ᵐ v ∂ν, A x v = a (x, v)`, and `∀ᵐ x
∂μ, ∀ᵐ v ∂ν, B x v = b (x, v)`. Then `⟪A, B⟫_ℝ` is the integral `∫ v : V, ∫ x : Position, a (x, v)
* b (x, v)`. -/
private theorem inner_phase_eq_integral_swapped (A B : P) {a b : Position × V → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hA : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, A x v = a (x, v))
    (hB : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, B x v = b (x, v)) :
    ⟪A, B⟫_ℝ = ∫ v : V, ∫ x : Position, a (x, v) * b (x, v) := by
  let uncurry : P ≃ₗᵢ[ℝ] Lp ℝ 2 (Measure.prod μ ν) :=
    TimeDependent.lpUncurry ℝ ENNReal.ofNat_ne_top
  have h₁ : (uncurry A : Position × V → ℝ) =ᵐ[Measure.prod μ ν] a := by
    apply ae_eq_prod_of_sections (Lp.aestronglyMeasurable _).aemeasurable ha.aemeasurable
    filter_upwards [TimeDependent.lpUncurry_apply_ae ℝ ENNReal.ofNat_ne_top A, hA] with x h₁ h₂
    exact h₁.trans h₂
  have h₂ : (uncurry B : Position × V → ℝ) =ᵐ[Measure.prod μ ν] b := by
    apply ae_eq_prod_of_sections (Lp.aestronglyMeasurable _).aemeasurable hb.aemeasurable
    filter_upwards [TimeDependent.lpUncurry_apply_ae ℝ ENNReal.ofNat_ne_top B, hB] with x h₁ h₂
    exact h₁.trans h₂
  have hI := ((Lp.memLp (uncurry A)).integrable_mul (Lp.memLp (uncurry B))).congr (h₁.mul h₂)
  rw [← uncurry.inner_map_map A B, L2.inner_def]
  have h := integral_congr_ae ((h₁.mul h₂).mono fun z hz => by
    change uncurry B z * uncurry A z = a z * b z
    exact (mul_comm _ _).trans (show uncurry A z * uncurry B z = _ from hz))
  exact h.trans ((integral_prod _ hI).trans (integral_integral_swap hI))

/-- `∫ x : Position, min (finiteSchwartzField D φ x v).re 0 * (finiteSchwartzField D (fun n =>
SpatialDerivative.symbol a[i] n • φ n) x v).re` vanishes. -/
private theorem integral_finiteSchwartz_sign_transport (D : Finset Λ) (φ : Λ → S)
    (i : Fin 3) (v : V) :
    ∫ x : Position, min (finiteSchwartzField D φ x v).re 0 *
      (finiteSchwartzField D (fun n => SpatialDerivative.symbol a[i] n • φ n) x v).re = 0 := by
  let u : C(Position, ℝ) := ⟨fun x => (finiteSchwartzField D φ x v).re,
    by
      apply Complex.continuous_re.comp
      simp only [finiteSchwartzField, SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul]
      exact continuous_finsetSum D fun n _ =>
        (UnitAddTorus.mFourier n).continuous.mul continuous_const⟩
  let A : C(Position, ℝ) :=
    ⟨fun x => (finiteSchwartzField D (fun n => SpatialDerivative.symbol a[i] n • φ n) x v).re,
    by
      apply Complex.continuous_re.comp
      simp only [finiteSchwartzField, SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul]
      exact continuous_finsetSum D fun n _ =>
        (UnitAddTorus.mFourier n).continuous.mul continuous_const⟩
  have hu : ContDiff ℝ 1 (fun y : V => u (TorusSobolev.toTorus y)) := by
    change ContDiff ℝ 1 (fun y : V => (finiteSchwartzField D φ (TorusSobolev.toTorus y) v).re)
    simp only [finiteSchwartzField, sum_apply, smul_apply, smul_eq_mul]
    exact Complex.reCLM.contDiff.comp (ContDiff.sum (s := D) fun n _ =>
      ((TorusSobolev.contDiff_mFourier_toTorus n).of_le (by simp)).mul
        (contDiff_const (c := φ n v)))
  apply integral_signed_partial_torus_eq_zero i u A hu
  intro y
  have h (n : Λ) :=
    ((TorusSobolev.contDiff_mFourier_toTorus n).differentiable (by simp) y).hasFDerivAt
      |>.mul_const (φ n v)
  have hsum := HasFDerivAt.fun_sum (u := D) (fun n _ => h n)
  have hreal := (Complex.reCLM.hasFDerivAt (x := ∑ n ∈ D,
    UnitAddTorus.mFourier n (TorusSobolev.toTorus y) * φ n v)).comp y hsum
  have hfun : (fun z : V => u (TorusSobolev.toTorus z)) =
      Complex.reCLM ∘ (fun z => ∑ n ∈ D,
        UnitAddTorus.mFourier n (TorusSobolev.toTorus z) * φ n v) := by
    funext z
    simp only [u, ContinuousMap.coe_mk, finiteSchwartzField, sum_apply, smul_apply, smul_eq_mul,
      Function.comp_apply, Complex.reCLM_apply]
  rw [hfun, hreal.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, TorusSobolev.fderiv_mFourier_toTorus_single,
    A, ContinuousMap.coe_mk, finiteSchwartzField, SchwartzMap.sum_apply, SchwartzMap.smul_apply,
    smul_eq_mul, SpatialDerivative.symbol]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `w ≤ derivativeWeight m₀ k none`, `∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i]`,
and `f.IsReal`. Then `⟪phaseTransport m₀ k w h f, fiberNegativePartL2 (lowerRealPhasePivot hw
f)⟫_ℝ` vanishes. -/
theorem phaseTransport_inner_negativePart_eq_zero {m₀ : ℝ≥0} {k w : ℝ}
    (hw : w ≤ derivativeWeight m₀ k none) (h : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i])
    (f : WeightedJet 0 m₀ k) (hf : f.IsReal) :
    ⟪phaseTransport m₀ k w h f, fiberNegativePartL2 (lowerRealPhasePivot hw f)⟫_ℝ = 0 := by
  let R := WeightedJet.realSubmodule 0 m₀ k
  letI : NormedAddCommGroup R := R.normedAddCommGroup
  letI : NormedSpace ℝ R := (WeightedJet.realSubmoduleInnerProductSpace 0 m₀ k).toNormedSpace
  let U := (lowerRealPhasePivot hw).comp (Submodule.subtypeL R)
  let A := (phaseTransport m₀ k w h).comp (Submodule.subtypeL R)
  refine signed_transport_cancel_of_dense U A (dense_realPhaseSchwartzCore 0 m₀ k) ?_ ⟨f, hf⟩
  intro u hu
  obtain ⟨D, φ, hφ, hz⟩ := hu
  let Z := fiberNegativePartL2 (U u)
  let F (x : Position) (v : V) := (finiteSchwartzField D φ x v).re
  have hZ : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, Z x v = bracket v ^ w * min (F x v) 0 := by
    filter_upwards [coeFn_fiberNegativePartL2 (U u),
      ae_lowerRealPhasePivot hw u.val u.property,
      u.val.ae_perturbation_eq_real_finiteSchwartzField D hφ hz] with x h₁ h₂ h₃
    filter_upwards [coeFn_signedNegativePartL2 ((U u) x), h₂, h₃] with v hv h₂' h₃'
    rw [h₁, hv]
    change U u x v = _ at h₂'
    rw [h₂', h₃', mul_min_of_nonneg _ _ (bracket_rpow_nonneg _ _), mul_zero]
  have hZm : Measurable fun z : Position × V => bracket z.2 ^ w * min (F z.1 z.2) 0 :=
    ((continuous_bracket_rpow w).measurable.comp measurable_snd).mul
      ((measurable_uncurry_real_finiteSchwartzField D φ).min measurable_const)
  change ⟪phaseTransport m₀ k w h u.val, Z⟫_ℝ = 0
  rw [phaseTransport, sum_apply, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  let G (x : Position) (v : V) :=
    (finiteSchwartzField D (fun n => SpatialDerivative.symbol a[i] n • φ n) x v).re
  let B := (realVelocityCoordinateL2 w i).compLpL 2 μ (lowerRealPhaseComponent a[i] (h i) u.val)
  have hB : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, B x v = bracket v ^ w * (v i * G x v) := by
    filter_upwards [ae_phaseTransport_coordinate u.property i (h i),
      u.val.ae_component_finiteSchwartzField a[i] D hφ hz] with x h₁ h₂
    filter_upwards [h₁, velocityRepresentative_ofSchwartz
      (finiteSchwartzField D (fun n => SpatialDerivative.symbol a[i] n • φ n) x)] with v hv hv'
    rw [hv, h₂, hv']
  have hBm : Measurable fun z : Position × V => bracket z.2 ^ w * (z.2 i * G z.1 z.2) :=
    ((continuous_bracket_rpow w).measurable.comp measurable_snd).mul
      ((show Measurable (fun z : Position × V => z.2 i) from
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable.comp measurable_snd).mul
        (measurable_uncurry_real_finiteSchwartzField D
          (fun n => SpatialDerivative.symbol a[i] n • φ n)))
  change ⟪B, Z⟫_ℝ = _
  rw [inner_phase_eq_integral_swapped B Z hBm hZm hB hZ]
  apply integral_eq_zero_of_ae
  filter_upwards with v
  have hv : (fun x : Position => bracket v ^ w * (v i * G x v) *
      (bracket v ^ w * min (F x v) 0)) =
      fun x => (bracket v ^ w) ^ 2 * v i * (min (F x v) 0 * G x v) := by
    funext x
    ring
  rw [hv, integral_const_mul, integral_finiteSchwartz_sign_transport D φ i v, mul_zero]
  rfl

/-- `fiberNegativePartL2 u - fiberNegativePartL2 (-u)` equals `u`. -/
private theorem fiberNegativePart_sub_neg (u : P) :
    fiberNegativePartL2 u - fiberNegativePartL2 (-u) = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (fiberNegativePartL2 u) (fiberNegativePartL2 (-u)),
    Lp.coeFn_neg u, coeFn_fiberNegativePartL2 u, coeFn_fiberNegativePartL2 (-u)]
    with x hd hn h₁ h₂
  rw [hd, Pi.sub_apply, h₁, h₂, hn, Pi.neg_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (signedNegativePartL2 (u x)) (signedNegativePartL2 (-(u x))),
    Lp.coeFn_neg (u x), coeFn_signedNegativePartL2 (u x), coeFn_signedNegativePartL2 (-(u x))]
    with v hd hn h₁ h₂
  rw [hd, Pi.sub_apply, h₁, h₂, hn, Pi.neg_apply]
  by_cases h : 0 ≤ u x v
  · rw [min_eq_right h, min_eq_left (neg_nonpos.mpr h), zero_sub, neg_neg]
  · rw [min_eq_left (le_of_not_ge h), min_eq_right (neg_nonneg.mpr (le_of_not_ge h)), sub_zero]

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- Transport contributes zero to the ordinary energy at the lower weight. -/
theorem phaseTransport_inner_pivot_eq_zero {m₀ : ℝ≥0} {k w : ℝ}
    (hw : w ≤ derivativeWeight m₀ k none) (h : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i])
    (f : WeightedJet 0 m₀ k) (hf : f.IsReal) :
    ⟪phaseTransport m₀ k w h f, lowerRealPhasePivot hw f⟫_ℝ = 0 := by
  have hneg : (-f).IsReal := (WeightedJet.realSubmodule 0 m₀ k).neg_mem hf
  have hpos := phaseTransport_inner_negativePart_eq_zero hw h f hf
  have hn := phaseTransport_inner_negativePart_eq_zero hw h (-f) hneg
  rw [map_neg, map_neg, inner_neg_left, neg_eq_zero] at hn
  rw [← fiberNegativePart_sub_neg (lowerRealPhasePivot hw f), inner_sub_right, hpos, hn, sub_zero]

end KineticTheory.Boltzmann.AMSY
