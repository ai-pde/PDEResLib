import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalMomentTrace
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Calculus
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.BackwardEstimate

/-! # Extending separated time tests of the polynomial weak equation -/

open Filter MeasureTheory PDEResLib Set
open scoped SchwartzMap Interval InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

section SeparatedPrimitives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- Separated tests on a countable dense family identify the dual-valued primitive. -/
theorem ae_forward_dual_eq_primitive {T : ℝ} (hT : 0 < T) (z : StrongDual ℝ V)
    {u p : ℝ → StrongDual ℝ V} (hu : IntegrableOn u (Ioo 0 T))
    (hp : IntegrableOn p (Ioo 0 T)) (x : ℕ → V) (hx : DenseRange x)
    (h : ∀ n (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t * u t (x n)) + (∫ t in Ioo 0 T, η t * p t (x n)) =
        -η 0 * z (x n)) :
    u =ᵐ[volume.restrict (Ioo 0 T)] fun t => z + ∫ r in (0 : ℝ)..t, p r := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let E (n : ℕ) := ContinuousLinearMap.apply ℝ ℝ (x n)
  have he (n : ℕ) : ∀ᵐ t ∂ν,
      u t (x n) = z (x n) + ∫ r in (0 : ℝ)..t, p r (x n) :=
    ae_eq_initial_add_integral_of_separated_time_tests hT
      ((E n).integrable_comp hu) ((E n).integrable_comp hp) (h n)
  have hI : IntervalIntegrable p volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hp
  filter_upwards [ae_all_iff.mpr he, ae_restrict_mem measurableSet_Ioo] with t ht htT
  apply ContinuousLinearMap.ext
  intro v
  refine hx.induction_on v (isClosed_eq (u t).continuous
    (z + ∫ r in (0 : ℝ)..t, p r).continuous) fun n => ?_
  change u t (x n) = E n (z + ∫ r in (0 : ℝ)..t, p r)
  have hi : IntervalIntegrable p volume 0 t :=
    hI.mono_set (by simpa only [uIcc_of_le htT.1.le, uIcc_of_le hT.le] using
      Icc_subset_Icc_right htT.2.le)
  rw [map_add, ← (E n).intervalIntegral_comp_comm hi]
  exact ht n

open TimeDependent

/-- The dual primitive gives integration by parts on all backward tests of the framework. -/
theorem integral_forward_dual_apply_of_primitive {T : ℝ} (hT : 0 < T)
    (z : StrongDual ℝ V) {u p : ℝ → StrongDual ℝ V} (hp : IntegrableOn p (Ioo 0 T))
    (hu : u =ᵐ[volume.restrict (Ioo 0 T)] fun t => z + ∫ r in (0 : ℝ)..t, p r)
    {h : ℝ → V} (hh : h ∈ backwardTests V T) :
    (∫ t in Ioo 0 T, p t (h t) + u t (deriv h t)) = -z (h 0) := by
  let U (t : ℝ) := z + ∫ r in (0 : ℝ)..t, p r
  have hI : IntervalIntegrable p volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hp
  have hI' (t : ℝ) (ht : t ∈ Icc 0 T) : IntervalIntegrable p volume 0 t :=
    hI.mono_set (by simpa only [uIcc_of_le ht.1, uIcc_of_le hT.le] using
      Icc_subset_Icc_right ht.2)
  have hU (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) :
      U y - U x = ∫ r in x..y, p r := by
    dsimp only [U]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hI' y hy) (hI' x hx)]
  have hd (t : ℝ) : HasDerivAt h (deriv h t) t :=
    (differentiable_of_mem_backwardTests hh).differentiableAt.hasDerivAt
  have hc : Continuous (deriv h) := (contDiff_one_iff_deriv.1 hh.1).2
  have hq : IntegrableOn (deriv h) (Ioo 0 T) :=
    (hc.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hH (x : ℝ) (_ : x ∈ Icc 0 T) (y : ℝ) (_ : y ∈ Icc 0 T) :
      h y - h x = ∫ r in x..y, deriv h r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable x y)).symm
  let Eval := (ContinuousLinearMap.apply ℝ ℝ (E := V)).flip
  have he := integral_eq_sub_of_bilinear Eval hp hq hU hH
    (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  change (∫ t in (0 : ℝ)..T, p t (h t) + U t (deriv h t)) =
    U T (h T) - U 0 (h 0) at he
  rw [hh.2 T le_rfl, map_zero, show U 0 = z by simp [U], zero_sub] at he
  refine (integral_congr_ae (hu.mono fun t ht =>
    congrArg (fun q : StrongDual ℝ V => p t (h t) + q (deriv h t)) ht)).trans ?_
  change (∫ t in Ioo 0 T, p t (h t) + U t (deriv h t)) = _
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact (intervalIntegral.integral_of_le hT.le).symm.trans he

end SeparatedPrimitives

section Framework

open TimeDependent

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `A` belongs to $L^2$ with respect to `μ` and `u` belongs to $L^2$ with respect to `μ`, then
`fun t => A t (u t)` is integrable with respect to `μ`. -/
private theorem integrable_forward_eval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} {A : ℝ → E →L[ℝ] F} {u : ℝ → E}
    (hA : MemLp A 2 μ) (hu : MemLp u 2 μ) : Integrable (fun t => A t (u t)) μ :=
  (hA.norm.integrable_mul hu.norm).mono'
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂ hA.1 hu.1)
    (ae_of_all _ fun t => (A t).le_opNorm (u t))

/-- Write the right-hand side of the forward weak equation as a path in the trial dual. -/
def forwardWeakRhs (P : LinearEvolutionData V W H) (F : ℝ → StrongDual ℝ W) (u : ℝ → W)
    (t : ℝ) : StrongDual ℝ V :=
  (F t).comp P.incVW + P.skewForm.flip (P.incWH (u t)) - P.gardingForm t (u t)

set_option maxHeartbeats 900000 in
/-- Finite Fourier–Schwartz identities on a dense sequence imply the framework's weak equation
once the forms have been identified on those tests. -/
theorem forward_isWeakSolution_of_separated_tests (P : LinearEvolutionData V W H)
    (z : H) {F : ℝ → StrongDual ℝ W} {u : ℝ → W}
    (hu : MemLp u 2 P.μ) (hF : MemLp F 2 P.μ)
    (x : ℕ → V) (hx : DenseRange x)
    (h : ∀ n (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio P.T →
      (∫ t in Ioo 0 P.T, deriv η t * ⟪P.incWH (u t), P.ι (x n)⟫_ℝ) +
        (∫ t in Ioo 0 P.T, η t * forwardWeakRhs P F u t (x n)) =
        -η 0 * ⟪z, P.ι (x n)⟫_ℝ) : P.IsWeakSolution z F u := by
  let J := (ContinuousLinearMap.compL ℝ V H ℝ).flip P.ι
  let U (t : ℝ) := J ((innerSL ℝ) (P.incWH (u t)))
  let Z := J ((innerSL ℝ) z)
  let A := ((ContinuousLinearMap.compL ℝ V W ℝ).flip P.incVW)
  let B := P.skewForm.flip.comp P.incWH
  let R := forwardWeakRhs P F u
  haveI : IsFiniteMeasure P.μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hJ : IntegrableOn U (Ioo 0 P.T) :=
    (J.comp ((innerSL ℝ).comp P.incWH)).integrable_comp (hu.integrable one_le_two)
  have hA : IntegrableOn (fun t => A (F t)) (Ioo 0 P.T) :=
    A.integrable_comp (hF.integrable one_le_two)
  have hB : IntegrableOn (fun t => B (u t)) (Ioo 0 P.T) :=
    B.integrable_comp (hu.integrable one_le_two)
  have hC : IntegrableOn (fun t => P.gardingForm t (u t)) (Ioo 0 P.T) :=
    integrable_forward_eval P.memLp_gardingForm hu
  have hR : IntegrableOn R (Ioo 0 P.T) := (hA.add hB).sub hC
  have hU := ae_forward_dual_eq_primitive P.T_pos Z hJ hR x hx h
  intro v hv
  have he := integral_forward_dual_apply_of_primitive P.T_pos Z hR hU hv
  have hforce : IntegrableOn (fun t => F t (P.incVW (v t))) (Ioo 0 P.T) := by
    have hcv : ContinuousOn (fun t => P.incVW (v t)) (Icc 0 P.T) :=
      (P.incVW.continuous.comp hv.1.continuous).continuousOn
    have hv₂ : MemLp (fun t => P.incVW (v t)) 2 P.μ := memLp_of_continuousOn_Icc hcv
    exact integrable_forward_eval hF hv₂
  have hg : IntegrableOn (fun t => P.adjointDual v t (u t)) (Ioo 0 P.T) :=
    integrable_forward_eval (P.memLp_adjointDual hv) hu
  have hEq : (∫ t in Ioo 0 P.T, R t (v t) + U t (deriv v t)) =
      (∫ t in Ioo 0 P.T, F t (P.incVW (v t))) -
        ∫ t in Ioo 0 P.T, P.adjointDual v t (u t) := by
    rw [← integral_sub hforce hg]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    change R t (v t) + U t (deriv v t) = F t (P.incVW (v t)) - P.adjointDual v t (u t)
    rw [P.adjointDual_apply]
    simp only [R, forwardWeakRhs, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, U, J, ContinuousLinearMap.compL_apply, innerSL_apply_apply]
    ring
  rw [hEq] at he
  have he' : (∫ t in Ioo 0 P.T, P.adjointDual v t (u t)) = P.dataFunctional z F v := by
    unfold LinearEvolutionData.dataFunctional
    change _ = Z (v 0) + _
    linarith only [he]
  simpa only [P.adjointDual_apply] using he'

end Framework

open Function

/-- The forward exponential conjugation preserves compactly supported time tests. -/
theorem exists_weighted_separated_time_test (a T : ℝ) (η : 𝓢(ℝ, ℝ))
    (hη : HasCompactSupport η) (hsupp : tsupport η ⊆ Iio T) :
    ∃ θ : 𝓢(ℝ, ℝ), HasCompactSupport θ ∧ tsupport θ ⊆ Iio T ∧
      (∀ t, θ t = Real.exp (a * t) * η t) ∧
      ∀ t, deriv θ t = Real.exp (a * t) * deriv η t + a * (Real.exp (a * t) * η t) := by
  let w : ℝ → ℝ := fun t => Real.exp (a * t)
  let f : ℝ → ℝ := fun t => w t * η t
  have hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hsupport : support f ⊆ support η := by
    intro t ht hzero
    exact ht (by simp [f, hzero])
  have hcompact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hη (hsupport.trans (subset_tsupport _))
  let θ := hcompact.toSchwartzMap (hw.mul (η.smooth ⊤))
  refine ⟨θ, hcompact, (closure_mono hsupport).trans hsupp, fun _ => rfl, fun t => ?_⟩
  change deriv f t = _
  have hLinear : HasDerivAt (fun x : ℝ => a * x) a t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  have hwd : HasDerivAt w (Real.exp (a * t) * a) t :=
    (Real.hasDerivAt_exp (a * t)).comp t hLinear
  have hηd : HasDerivAt (η : ℝ → ℝ) (deriv η t) t :=
    η.differentiable.differentiableAt.hasDerivAt
  have hD : HasDerivAt f (Real.exp (a * t) * a * η t + w t * deriv η t) t :=
    hwd.mul hηd
  rw [hD.deriv]
  dsimp [w]
  ring


section

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `forwardWeakRhs P (fun t => a t • F t) (fun t => a t • u t) t v` equals `a t * forwardWeakRhs
P F u t v`. -/
private theorem forwardWeakRhs_scale (P : LinearEvolutionData V W H)
    (a : ℝ → ℝ) (F : ℝ → StrongDual ℝ W) (u : ℝ → W) (t : ℝ) (v : V) :
    forwardWeakRhs P (fun t => a t • F t) (fun t => a t • u t) t v =
      a t * forwardWeakRhs P F u t v := by
  simp only [forwardWeakRhs, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_smul,
    ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul]
  ring

/-- If `F` belongs to $L^2$ with respect to `P.μ` and `u` belongs to $L^2$ with respect to `P.μ`,
then `fun t => deriv η t * ⟪P.incWH (u t), P.ι v⟫_ℝ` is integrable on `Ioo 0 P.T` and `fun t => η
t * forwardWeakRhs P F u t v` is integrable on `Ioo 0 P.T`. -/
private theorem forward_test_time_integrable (P : LinearEvolutionData V W H)
    (F : ℝ → StrongDual ℝ W) (u : ℝ → W) (v : V) (η : 𝓢(ℝ, ℝ))
    (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ) :
    IntegrableOn (fun t => deriv η t * ⟪P.incWH (u t), P.ι v⟫_ℝ) (Ioo 0 P.T) ∧
      IntegrableOn (fun t => η t * forwardWeakRhs P F u t v) (Ioo 0 P.T) := by
  haveI : IsFiniteMeasure P.μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hη : MemLp η ⊤ P.μ := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  let χ := SchwartzMap.derivCLM ℝ ℝ η
  have hη' : MemLp (deriv (η : ℝ → ℝ)) ⊤ P.μ :=
    (memLp_top_of_bound χ.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 χ) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ χ))).ae_eq
      (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
  let E := (innerSL ℝ (P.ι v)).comp P.incWH
  have hE : Integrable (fun t => ⟪P.incWH (u t), P.ι v⟫_ℝ) P.μ :=
    ((E.comp_memLp' hu).integrable one_le_two).congr
      (ae_of_all _ (fun _ => real_inner_comm _ _))
  refine ⟨hE.mul_of_top_right hη', ?_⟩
  let L := ContinuousLinearMap.apply ℝ ℝ (P.incVW v)
  let S := (P.skewForm v).comp P.incWH
  let A (t : ℝ) := P.gardingForm t (u t)
  have hL := (L.comp_memLp' hF).integrable one_le_two
  have hS := (S.comp_memLp' hu).integrable one_le_two
  have hA : Integrable A P.μ := integrable_forward_eval P.memLp_gardingForm hu
  have hB := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hA
  have hR : Integrable (fun t => forwardWeakRhs P F u t v) P.μ :=
    ((hL.add hS).sub hB).congr (ae_of_all _ fun t => by
      simp only [forwardWeakRhs, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, L, S, A,
        Pi.add_apply, Pi.sub_apply, Function.comp_apply])
  exact hR.mul_of_top_right hη

/-- If `(∑ n ∈ A, m n) = p` and `R = (∑ n ∈ A, (b n - c n + f n)) + rate * p`, then `(∑ n ∈ A,
(-((d + rate * η) * m n + η * b n) + η * c n))` equals `-(d * p + η * R) + ∑ n ∈ A, η * f n`. -/
private theorem sum_weighted_forward_residual {ι : Type*} (A : Finset ι)
    (m b c f : ι → ℝ) (rate d η p R : ℝ)
    (hm : (∑ n ∈ A, m n) = p)
    (hR : R = (∑ n ∈ A, (b n - c n + f n)) + rate * p) :
    (∑ n ∈ A, (-((d + rate * η) * m n + η * b n) + η * c n)) =
      -(d * p + η * R) + ∑ n ∈ A, η * f n := by
  rw [hR]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hm]
  ring

set_option maxHeartbeats 850000 in
/-- The separated framework test follows by summing the physical modes after
multiplying the compactly supported time test by the forward time weight. -/
theorem forward_weighted_time_test_of_modes (P : LinearEvolutionData V W H)
    (z : H) (v : V) (F : ℝ → StrongDual ℝ W) (u : ℝ → W) (rate : ℝ)
    {ι : Type*} (A : Finset ι) (m b c f : ℝ → ι → ℝ) (d : ι → ℝ)
    (hMass : ∀ᵐ t ∂P.μ, (∑ n ∈ A, m t n) = ⟪P.incWH (u t), P.ι v⟫_ℝ)
    (hDatum : (∑ n ∈ A, d n) = ⟪z, P.ι v⟫_ℝ)
    (hRhs : ∀ᵐ t ∂P.μ, forwardWeakRhs P F u t v =
      (∑ n ∈ A, (b t n - c t n + f t n)) + rate * ⟪P.incWH (u t), P.ι v⟫_ℝ)
    (hTests : ∀ n ∈ A, ∀ (θ : 𝓢(ℝ, ℝ)), HasCompactSupport θ → tsupport θ ⊆ Iio P.T →
      let r t := -(deriv θ t * m t n + θ t * b t n) + θ t * c t n
      let q t := θ t * f t n
      IntegrableOn r (Ioo 0 P.T) ∧ IntegrableOn q (Ioo 0 P.T) ∧
        (∫ t in Ioo 0 P.T, r t) = θ 0 * d n + ∫ t in Ioo 0 P.T, q t) :
    let U t := Real.exp (rate * t) • u t
    let Q t := Real.exp (rate * t) • F t
    MemLp U 2 P.μ → MemLp Q 2 P.μ →
    ∀ (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio P.T →
      (∫ t in Ioo 0 P.T, deriv η t * ⟪P.incWH (U t), P.ι v⟫_ℝ) +
        (∫ t in Ioo 0 P.T, η t * forwardWeakRhs P Q U t v) =
        -η 0 * ⟪z, P.ι v⟫_ℝ := by
  intro U Q hU hQ η hη hSupp
  obtain ⟨θ, hθ, hθSupp, hVal, hDeriv⟩ :=
    exists_weighted_separated_time_test rate P.T η hη hSupp
  have h0 : θ 0 = η 0 := by rw [hVal]; simp
  obtain ⟨h1, h2⟩ := forward_test_time_integrable P Q U v η hQ hU
  have h := fun n hn => hTests n hn θ hθ hθSupp
  rw [← h0]
  refine time_tests_of_sum_residual A h1 h2 (fun n hn => (h n hn).1)
    (fun n hn => (h n hn).2.1) hDatum (fun n hn => (h n hn).2.2) ?_
  filter_upwards [hMass, hRhs] with t hm hR
  have hLinear : ⟪P.incWH (U t), P.ι v⟫_ℝ =
      Real.exp (rate * t) * ⟪P.incWH (u t), P.ι v⟫_ℝ := by
    simp only [U, map_smul, real_inner_smul_left]
  rw [hLinear, forwardWeakRhs_scale P (fun t => Real.exp (rate * t)) F u]
  simp only [hVal, hDeriv]
  have hScalar := sum_weighted_forward_residual A (m t) (b t) (c t) (f t)
    rate (Real.exp (rate * t) * deriv η t) (Real.exp (rate * t) * η t)
    (⟪P.incWH (u t), P.ι v⟫_ℝ) (forwardWeakRhs P F u t v) hm hR
  exact hScalar.trans (by ring)

end

end KineticTheory.Boltzmann.AMSY
