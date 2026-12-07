import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseCollisionMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedCollision

/-! # The dual equation in the lower-weight energy pivot -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)

/-- Assume `a` is integrable on `Ioo 0 T`, `b` is integrable on `Ioo 0 T`, `r` is integrable on
`Ioo 0 T`, `(∫ t in Ioo 0 T, r t) = z`, and `∀ᵐ t ∂volume.restrict (Ioo 0 T), (star c * r t).re =
-(a t + b t)`. Then `(∫ t in Ioo 0 T, a t) + (∫ t in Ioo 0 T, b t)` equals `-(star c * z).re`. -/
private theorem combine_real_time_tests {T : ℝ} {a b : ℝ → ℝ} {r : ℝ → ℂ}
    (ha : IntegrableOn a (Ioo 0 T)) (hb : IntegrableOn b (Ioo 0 T))
    (hr : IntegrableOn r (Ioo 0 T))
    {z c : ℂ} (heq : (∫ t in Ioo 0 T, r t) = z)
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (star c * r t).re = -(a t + b t)) :
    (∫ t in Ioo 0 T, a t) + (∫ t in Ioo 0 T, b t) = -(star c * z).re := by
  have he := congrArg (fun v : ℂ => (star c * v).re) heq
  change (star c * ∫ t in Ioo 0 T, r t).re = _ at he
  rw [← integral_const_mul, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (hr.const_mul (star c))] at he
  have he' : (∫ t in Ioo 0 T, -(a t + b t)) = (star c * z).re :=
    (integral_congr_ae h).symm.trans he
  have he'' : -((∫ t in Ioo 0 T, a t) + ∫ t in Ioo 0 T, b t) = (star c * z).re :=
    ((congrArg Neg.neg (integral_add ha hb)).symm.trans (integral_neg ..).symm).trans he'
  simpa only [neg_neg] using congrArg (fun t : ℝ => -t) he''

/-- If `g` belongs to $L^\infty$ with respect to `ν` and `u` belongs to $L^2$ with respect to `ν`,
then the map `fun t => Q (g t) (u t)` belongs to $L^2$ with respect to `ν`. -/
private theorem memLp_bounded_collision {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ν : Measure ℝ}
    (Q : E →L[ℝ] F →L[ℝ] G) {g : ℝ → E} {u : ℝ → F}
    (hg : MemLp g ⊤ ν) (hu : MemLp u 2 ν) :
    MemLp (fun t => Q (g t) (u t)) 2 ν :=
  Q.memLp_of_bilin 2 hg hu

/-- `(star c * ((a : ℂ) * z)).re` equals `a * (star c * z).re`. -/
private theorem real_test_mul (a : ℝ) (c z : ℂ) :
    (star c * ((a : ℂ) * z)).re = a * (star c * z).re := by
  rw [mul_left_comm, Complex.re_ofReal_mul]

/-- `(star c * (-(a : ℂ) * z - (b : ℂ) * (y + q))).re` equals `-(a * (star c * z).re + b * ((star
c * q).re - (-(star c * y).re)))`. -/
private theorem real_test_residual (a b : ℝ) (c z y q : ℂ) :
    (star c * (-(a : ℂ) * z - (b : ℂ) * (y + q))).re =
      -(a * (star c * z).re + b * ((star c * q).re - (-(star c * y).re))) := by
  rw [mul_sub, Complex.sub_re, neg_mul, mul_neg, Complex.neg_re, real_test_mul, real_test_mul,
    mul_add, Complex.add_re]
  ring

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assume `g` belongs to $L^\infty$ with respect to `ν`, `u` belongs to $L^2$ with respect to
`ν`, and `v` belongs to $L^2$ with respect to `ν`. Then the map `fun t => B (g t) (u t) - v t`
belongs to $L^2$ with respect to `ν`. -/
private theorem memLp_phaseEquationRHS {s d e : ℝ}
    (B : Lp (Hᵣ 0 d) ⊤ μ →L[ℝ] Lp (Hᵣ s e) 2 μ →L[ℝ] StrongDual ℝ (Lp (Hᵣ s d) 2 μ))
    {ν : Measure ℝ} {g : ℝ → Lp (Hᵣ 0 d) ⊤ μ} {u : ℝ → Lp (Hᵣ s e) 2 μ}
    {v : ℝ → StrongDual ℝ (Lp (Hᵣ s d) 2 μ)}
    (hg : MemLp g ⊤ ν) (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    MemLp (fun t => B (g t) (u t) - v t) 2 ν := by
  let E := Lp (Hᵣ 0 d) ⊤ μ
  let F := Lp (Hᵣ s e) 2 μ
  let G := StrongDual ℝ (Lp (Hᵣ s d) 2 μ)
  letI : NormedAddCommGroup E := Lp.instNormedAddCommGroup
  letI : NormedSpace ℝ E := Lp.instNormedSpace
  letI : NormedAddCommGroup F := Lp.instNormedAddCommGroup
  letI : NormedSpace ℝ F := Lp.instNormedSpace
  letI : NormedAddCommGroup G := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ G := ContinuousLinearMap.toNormedSpace
  have h := memLp_bounded_collision (E := E) (F := F) (G := G) B hg hu
  exact h.sub hv

set_option maxHeartbeats 6600000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the energy pivot, the separated weak equation identifies the dual
derivative built from transport and the continuous collision form. -/
theorem phaseEnergyEquation_memW {K : CollisionKernel 3}
    {s γ w k l T : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w) (hT : 0 < T)
    (hwk : w ≤ derivativeWeight m₀ k none)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i])
    (f₀ : WeightedJet 0 m₀ k) (h₀ : f₀.IsReal) :
    let d := w + γ / 2
    let e := d + 2 * s
    let hwd : w ≤ d := le_add_of_nonneg_right (by positivity)
    let H := phaseSignGelfandBetween μ hs₀ hwd
    ∀ (hd : d ≤ k - 2 * (m₀ : ℝ)) (he : e ≤ derivativeWeight m₀ l none),
      let A := phaseTransport m₀ k w htr
      let J := lowerPhaseEnergyComponent (s := s) he
      let D := (realVelocityInclusion (s := s) le_rfl (show d ≤ e by dsimp [e]; linarith))
        |>.compLpL 2 μ
      let G := lowerBackgroundComponent (s := 0) hd
      let C := integrateVelocityForm μ Q.pairing
      ∀ (g f : ℝ → WeightedJet 0 m₀ k) (F : ℝ → WeightedJet s m₀ l),
      let ν := volume.restrict (Ioo 0 T)
      let U (t : ℝ) := D (J (F t))
      let W (t : ℝ) := C (G (g t)) (J (F t)) - H.j (A (f t))
      MemLp g ⊤ ν → MemLp f 2 ν → MemLp F 2 ν →
      (∀ᵐ t ∂ν, (g t).IsReal ∧ (f t).IsReal ∧ (F t).IsReal ∧ (f t).SameTopCoeffs (F t)) →
      (∀ (n : Λ) (φ : 𝓢(V, ℂ)) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
        let r (t : ℝ) := -((deriv η t : ℝ) : ℂ) * (f t).moment n φ -
          (η t : ℂ) * ((f t).moment n (transportTest n φ) +
            collisionMoment K n φ (g t).perturbation (f t).perturbation)
        Integrable r ν ∧ (∫ t, r t ∂ν) = (η 0 : ℂ) * f₀.moment n φ) →
      H.MemW 0 T 2 2 U W ∧ H.continuousRep 0 T U 0 = lowerRealPhasePivot hwk f₀ := by
  intro d e hwd H hd he A J D G C g f F ν U W hg hf hF hR heq
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hU : MemLp U 2 ν := (D.comp J).comp_memLp' hF
  have hf₁ : MemLp (fun t => J (F t)) 2 ν := J.comp_memLp' hF
  have hg₁ : MemLp (fun t => G (g t)) ⊤ ν := G.comp_memLp' hg
  have hTr : MemLp (fun t => H.j (A (f t))) 2 ν := (H.j.comp A).comp_memLp' hf
  have hW : MemLp W 2 ν := memLp_phaseEquationRHS C hg₁ hf₁ hTr
  refine phaseEnergy_memW_and_trace hs₀ hwd hT (lowerRealPhasePivot hwk f₀) hU hW ?_
  intro n c φ η hη hηT x
  let ψ := SchwartzMap.postcompCLM Complex.ofRealCLM
    (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
  obtain ⟨hr, hEq⟩ := heq n ψ η hη hηT
  let ev := ContinuousLinearMap.apply ℝ ℝ x
  have hηb : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hη' : MemLp (deriv (η : ℝ → ℝ)) ⊤ ν :=
    (memLp_top_of_bound (SchwartzMap.derivCLM ℝ ℝ η).continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ η)) (ae_of_all _
      (SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ η)))).ae_eq
        (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
  have hA : Integrable (fun t => deriv η t * H.jι (U t) x) ν :=
    (((ev.comp H.jι).comp_memLp' hU).integrable (by norm_num)).mul_of_top_right hη'
  have hB : Integrable (fun t => η t * W t x) ν :=
    ((ev.comp_memLp' hW).integrable (by norm_num)).mul_of_top_right hηb
  have hinit : H.j (lowerRealPhasePivot hwk f₀) x = (star c * f₀.moment n ψ).re :=
    (GelfandTriple.j_apply _ _ _).trans (lowerRealPhasePivot_inner_test hs₀ hwd hwk f₀ h₀ n c φ)
  have hCompat : ∀ᵐ t ∂ν, (star c *
      (-((deriv η t : ℝ) : ℂ) * (f t).moment n ψ -
        (η t : ℂ) * ((f t).moment n (transportTest n ψ) +
          collisionMoment K n ψ (g t).perturbation (f t).perturbation))).re =
        -(deriv η t * H.jι (U t) x + η t * W t x) := by
    filter_upwards [hR] with t ht
    obtain ⟨hg', hf', hF', hfu⟩ := ht
    have hp : H.ι (U t) = lowerRealPhasePivot hwk (f t) := by
      have hde : d ≤ e := by dsimp [e]; linarith
      change H.ι ((realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
        (lowerPhaseEnergyComponent he (F t))) = _
      rw [lowerPhaseEnergyComponent_weight_comp (s := s) (m₀ := m₀) (l := l) (d := d) (e := e) hde he (F t) hF']
      exact phaseSignGelfand_lowerPhaseEnergyComponent hs₀ hwd hwk (hde.trans he) hf' hF' hfu
    have htime : H.jι (U t) x = (star c * (f t).moment n ψ).re :=
      (GelfandTriple.jι_apply H (U t) x).trans
        ((congrArg (fun z : Lp L 2 μ => ⟪z, H.ι x⟫_ℝ) hp).trans
          (lowerRealPhasePivot_inner_test hs₀ hwd hwk (f t) hf' n c φ))
    let y := (f t).moment n (transportTest n ψ)
    let q := collisionMoment K n ψ (g t).perturbation (f t).perturbation
    have hcol : C (G (g t)) (J (F t)) x = (star c * q).re :=
      phaseCollision_eq_tested_moment hK hk hs₀ hs hγ hγ₁ hkin hw Q (g t) (f t)
        hg' hF' hfu hd he n c φ
    have htransport : ⟪A (f t), H.ι x⟫_ℝ = -(star c * y).re :=
      phaseTransport_inner_test hs₀ hwd htr (f t) hf' n c φ
    have hwx : W t x = (star c * q).re - (-(star c * y).re) :=
      congrArg₂ (· - ·) hcol htransport
    exact (real_test_residual (deriv η t) (η t) c ((f t).moment n ψ) y q).trans
      (congrArg Neg.neg (congrArg₂ (· + ·) (congrArg (deriv η t * ·) htime.symm)
        (congrArg (η t * ·) hwx.symm)))
  have hh := combine_real_time_tests hA hB hr (c := c) hEq hCompat
  exact hh.trans (((congrArg Neg.neg (real_test_mul (η 0) c (f₀.moment n ψ))).trans
    (neg_mul (η 0) _).symm).trans (congrArg (-(η 0) * ·) hinit.symm))


end KineticTheory.Boltzmann.AMSY
