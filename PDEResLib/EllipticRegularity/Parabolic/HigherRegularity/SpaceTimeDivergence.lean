import PDEResLib.EllipticRegularity.Elliptic.Schauder.WeakDivergence
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.ParabolicSpace
import PDEResLib.EllipticRegularity.Parabolic.Schauder.ClassicalSolutions
import PDEResLib.EllipticRegularity.Parabolic.Schauder.FirstOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Continuous

/-!
# Parabolic equations as divergence equations in space-time

The equation `∂ₜu − ∇·(A ∇u − F) = g` says that the field `(−u, A ∇u − F)` of the space-time has
the divergence `−g`. In this form it needs no function space, it can be translated, and the
difference quotients in space of a solution solve an equation of the same form.

## Main definitions

* `parabolicFlux A F u`: the field `(−u, A ∇u − F)`.
* `spaceDiv F`: the divergence of a field in the space variables.

## Main results

* `weakForm_eq_dataForm_iff`: the relation to the weak formulation.
* `IsWeakSolution.isWeakNegDiv`, `isWeakSolution_of_isWeakNegDiv`: the relation to weak solutions.
* `IsWeakNegDiv.spaceDiffQuot_flux`: the equation for the difference quotients in space.
* `hasDerivAt_time_of_isWeakNegDiv`: if the flux is differentiable in space, then the solution is
  differentiable in time, and the equation holds at every point.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology Distributions

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **flux** `(−u, A ∇u − F)` of the equation `∂ₜu − ∇·(A ∇u − F) = g` in space-time. -/
def parabolicFlux (A : ℝ × E → E →L[ℝ] E) (F : ℝ × E → E) (u : ℝ × E → ℝ) (z : ℝ × E) : ℝ × E :=
  (-u z, A z (dualVector E (spaceFDeriv u z)) - F z)

/-- The **divergence in the space variables**. -/
def spaceDiv (F : ℝ × E → E) (z : ℝ × E) : ℝ := vectorDiv (fun x ↦ F (z.1, x)) z.2

variable {A : ℝ × E → E →L[ℝ] E} {b F G : ℝ × E → E} {f g u v : ℝ × E → ℝ}
  {Du : ℝ × E → E →L[ℝ] ℝ} {T₀ T₁ : ℝ} {Ω : Opens E}

/-- The flux is continuous. -/
theorem continuousOn_parabolicFlux {S : Set (ℝ × E)} (hA : ContinuousOn A S)
    (hF : ContinuousOn F S) (hu : ContinuousOn u S) (hDu : ContinuousOn (spaceFDeriv u) S) :
    ContinuousOn (parabolicFlux A F u) S :=
  hu.neg.prodMk ((hA.clm_apply ((dualVector E).continuous.comp_continuousOn hDu)).sub hF)

variable [MeasurableSpace E] [BorelSpace E]

/-- **The weak formulation as a divergence equation in space-time.** -/
theorem weakForm_eq_dataForm_iff {Q : Opens (ℝ × E)} (hA : ContinuousOn A Q)
    (hb : ContinuousOn b Q) (hf : ContinuousOn f Q) (hF : ContinuousOn F Q) (hu : ContinuousOn u Q)
    (hDu : ContinuousOn (spaceFDeriv u) Q) (φ : 𝓓(Q, ℝ)) :
    weakForm Q A b u (spaceFDeriv u) φ = dataForm Q f F φ ↔
      ∫ z, fderiv ℝ φ z (parabolicFlux A F u z) =
        ∫ z, (f z - spaceFDeriv u z (b z)) * φ z := by
  have hP := continuousOn_parabolicFlux hA continuousOn_const hu hDu (F := fun _ ↦ (0 : E))
  have hF' : ContinuousOn (fun z ↦ ((0 : ℝ), F z)) Q := continuousOn_const.prodMk hF
  have i1 := integrable_fderiv_testFunction_apply hP φ
  have i2 := integrable_fderiv_testFunction_apply hF' φ
  have i3 := integrable_mul_testFunction hf φ
  have i4 := integrable_mul_testFunction (hDu.clm_apply hb) φ
  have h0 : ∀ z ∉ (Q : Set (ℝ × E)), φ z = 0 ∧ fderiv ℝ φ z = 0 := fun z hz ↦
    have h3 : z ∉ tsupport φ := fun h ↦ hz (φ.tsupport_subset h)
    ⟨image_eq_zero_of_notMem_tsupport h3, fderiv_eq_zero_of_notMem_tsupport h3⟩
  have h1 : ∀ z, fderiv ℝ φ z (parabolicFlux A (fun _ ↦ 0) u z) =
      -(u z * fderiv ℝ φ z (1, 0)) + fderiv ℝ φ z (0, A z (gradOf (spaceFDeriv u z))) := fun z ↦ by
    have h2 : parabolicFlux A (fun _ ↦ 0) u z =
        (-u z) • ((1 : ℝ), (0 : E)) + (0, A z (gradOf (spaceFDeriv u z))) := by
      simp [parabolicFlux, gradOf, dualVector_apply]
    rw [h2, map_add, map_smul, smul_eq_mul, neg_mul]
  have h2 : ∀ z, fderiv ℝ φ z (parabolicFlux A F u z) =
      fderiv ℝ φ z (parabolicFlux A (fun _ ↦ 0) u z) - fderiv ℝ φ z (0, F z) := fun z ↦ by
    rw [← map_sub]
    simp [parabolicFlux]
  have e1 : weakForm Q A b u (spaceFDeriv u) φ =
      (∫ z, fderiv ℝ φ z (parabolicFlux A (fun _ ↦ 0) u z)) +
        ∫ z, spaceFDeriv u z (b z) * φ z := by
    rw [weakForm, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [h0 z hz],
      ← integral_add i1 i4]
    simp only [h1]
  have e2 : dataForm Q f F φ = (∫ z, f z * φ z) + ∫ z, fderiv ℝ φ z (0, F z) := by
    rw [dataForm, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [h0 z hz],
      ← integral_add i3 i2]
  simp only [h2, sub_mul]
  rw [e1, e2, integral_sub i1 i2, integral_sub i3 i4]
  constructor <;> intro h <;> linarith

/-- **The divergence equation of a weak solution** with a representative `v` which is
differentiable in space. -/
theorem IsWeakSolution.isWeakNegDiv (h : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (huv : u =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] v)
    (hDv : Du =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] spaceFDeriv v)
    (hA : ContinuousOn A (timeCylinder T₀ T₁ Ω)) (hb : ContinuousOn b (timeCylinder T₀ T₁ Ω))
    (hf : ContinuousOn f (timeCylinder T₀ T₁ Ω)) (hF : ContinuousOn F (timeCylinder T₀ T₁ Ω))
    (hv : ContinuousOn v (timeCylinder T₀ T₁ Ω))
    (hv1 : ContinuousOn (spaceFDeriv v) (timeCylinder T₀ T₁ Ω)) :
    IsWeakNegDiv (timeCylinder T₀ T₁ Ω) (parabolicFlux A F v)
      (fun z ↦ f z - spaceFDeriv v z (b z)) := fun φ ↦
  (weakForm_eq_dataForm_iff hA hb hf hF hv hv1 φ).1 ((h.congr_ae huv hDv).2 φ)

/-- A function which is differentiable in space, and bounded and continuous together with its
spatial differential, belongs to `L²(H¹)` on bounded cylinders. -/
theorem memL2H1_of_bound {N N' : ℝ} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hu : ContinuousOn u (timeCylinder T₀ T₁ Ω))
    (hd : ∀ z ∈ timeCylinder T₀ T₁ Ω, DifferentiableAt ℝ (fun x ↦ u (z.1, x)) z.2)
    (hDu : ContinuousOn (spaceFDeriv u) (timeCylinder T₀ T₁ Ω))
    (h0 : ∀ z ∈ timeCylinder T₀ T₁ Ω, |u z| ≤ N)
    (h1 : ∀ z ∈ timeCylinder T₀ T₁ Ω, ‖spaceFDeriv u z‖ ≤ N') :
    MemL2H1 T₀ T₁ Ω u (spaceFDeriv u) := by
  have hm := (timeCylinder T₀ T₁ Ω).isOpen.measurableSet
  have hK : IsCompact (Icc T₀ T₁ ×ˢ closure (Ω : Set E)) := isCompact_Icc.prod hΩ.isCompact_closure
  have hQK : (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ⊆ Icc T₀ T₁ ×ˢ closure (Ω : Set E) :=
    Set.prod_mono Ioo_subset_Icc_self subset_closure
  have : IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 ((measure_mono hQK).trans_lt hK.measure_lt_top).ne
  refine ⟨MemLp.of_bound (hu.aestronglyMeasurable hm) N ((ae_restrict_iff' hm).2 (ae_of_all _ h0)),
    MemLp.of_bound (hDu.aestronglyMeasurable hm) N' ((ae_restrict_iff' hm).2 (ae_of_all _ h1)), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hmaps : MapsTo (fun x : E ↦ (t, x)) Ω (timeCylinder T₀ T₁ Ω) := fun x hx ↦ ⟨ht, hx⟩
  have h2 : ContinuousOn (fun x ↦ spaceFDeriv u (t, x)) Ω := hDu.comp (by fun_prop) hmaps
  exact ⟨h2.locallyIntegrableOn Ω.isOpen.measurableSet, fun v ↦ hasWeakLineDeriv_of_hasLineDerivAt
    (hu.comp (by fun_prop) hmaps) (h2.clm_apply continuousOn_const) fun x hx ↦
      (hd (t, x) (hmaps hx)).hasFDerivAt.hasLineDerivAt v⟩

/-- **From the divergence equation to weak solutions.** -/
theorem isWeakSolution_of_isWeakNegDiv (hu : MemL2H1 T₀ T₁ Ω u (spaceFDeriv u))
    (huc : ContinuousOn u (timeCylinder T₀ T₁ Ω))
    (hDu : ContinuousOn (spaceFDeriv u) (timeCylinder T₀ T₁ Ω))
    (hA : ContinuousOn A (timeCylinder T₀ T₁ Ω)) (hF : ContinuousOn F (timeCylinder T₀ T₁ Ω))
    (hg : ContinuousOn g (timeCylinder T₀ T₁ Ω))
    (h : IsWeakNegDiv (timeCylinder T₀ T₁ Ω) (parabolicFlux A F u) g) :
    IsWeakSolution T₀ T₁ Ω A 0 g F u (spaceFDeriv u) :=
  ⟨hu, fun φ ↦ (weakForm_eq_dataForm_iff hA continuousOn_const hg hF huc hDu φ).2
    ((h φ).trans (integral_congr_ae (ae_of_all _ fun z ↦ by
      change g z * φ z = (g z - spaceFDeriv u z 0) * φ z
      rw [map_zero, sub_zero])))⟩

/-- **The equation for the difference quotients in space.** The difference quotient `w` of a
solution of `∂ₜu − ∇·(A ∇u − F) = g` solves `∂ₜw − ∇·(A ∇w − H) = 0`, where `H` contains the
difference quotients of `F` and `A` and the average of `g` over a segment. -/
theorem _root_.EllipticRegularity.IsWeakNegDiv.spaceDiffQuot_flux {Q T : Opens (ℝ × E)}
    (h : IsWeakNegDiv Q (parabolicFlux A F u) g) (hu : ContinuousOn u Q)
    (hd : ∀ z ∈ Q, DifferentiableAt ℝ (fun x ↦ u (z.1, x)) z.2)
    (hDu : ContinuousOn (spaceFDeriv u) Q) (hA : ContinuousOn A Q) (hF : ContinuousOn F Q)
    (hg : ContinuousOn g Q) {t : ℝ} {a : E} (ht : t ≠ 0)
    (hT : ∀ z ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, (z.1, z.2 + s • t • a) ∈ Q) :
    IsWeakNegDiv T (parabolicFlux A (fun z ↦ spaceDiffQuot t a F z -
      spaceDiffQuot t a A z (dualVector E (spaceFDeriv u (z.1, z.2 + t • a))) -
        segmentAverage (t • ((0 : ℝ), a)) g z • a) (spaceDiffQuot t a u)) 0 := by
  have hadd : ∀ (z : ℝ × E) (s : ℝ), z + s • t • ((0 : ℝ), a) = (z.1, z.2 + s • t • a) :=
    fun z s ↦ by ext <;> simp
  have hadd1 : ∀ z : ℝ × E, z + t • ((0 : ℝ), a) = (z.1, z.2 + t • a) :=
    fun z ↦ by ext <;> simp
  intro φ
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    (h.diffQuot (continuousOn_parabolicFlux hA hF hu hDu) hg ht (w := ((0 : ℝ), a))
      (fun z hz s hs ↦ by rw [hadd]; exact hT z hz s hs) φ)
  by_cases hz : z ∈ T
  · have h0 : z ∈ Q := by simpa using hT z hz 0 (by simp)
    have h1 : (z.1, z.2 + t • a) ∈ Q := by simpa using hT z hz 1 (by simp)
    have h2 : spaceFDeriv (spaceDiffQuot t a u) z = spaceDiffQuot t a (spaceFDeriv u) z :=
      fderiv_diffQuot (f := fun x ↦ u (z.1, x)) (hd _ h1) (hd _ h0)
    dsimp only
    congr 1
    rw [parabolicFlux, h2]
    ext1
    · simp only [spaceDiffQuot, diffQuot, parabolicFlux, hadd1, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sub, smul_eq_mul]
      ring
    · simp only [spaceDiffQuot, diffQuot, parabolicFlux, hadd1, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sub, map_smul, map_sub, smul_sub, smul_apply, sub_apply]
      abel
  · have h1 : z ∉ tsupport φ := fun h ↦ hz (φ.tsupport_subset h)
    simp [fderiv_eq_zero_of_notMem_tsupport h1]

/-- **The equation at every point.** If `∂ₜu − ∇·G = g` in the weak sense, where `G` is
differentiable in space and all functions are continuous, then `u` is differentiable in time, and
`∂ₜu = ∇·G + g`. -/
theorem hasDerivAt_time_of_isWeakNegDiv {Q : Opens (ℝ × E)}
    (h : IsWeakNegDiv Q (fun z ↦ (-u z, G z)) g) (hu : ContinuousOn u Q) (hG : ContinuousOn G Q)
    (hd : ∀ z ∈ Q, DifferentiableAt ℝ (fun x ↦ G (z.1, x)) z.2)
    (hDG : ContinuousOn (spaceFDeriv G) Q) (hg : ContinuousOn g Q) {z : ℝ × E} (hz : z ∈ Q) :
    HasDerivAt (fun s ↦ u (s, z.2)) (spaceDiv G z + g z) z.1 := by
  set e := stdOrthonormalBasis ℝ E with he
  have hdiv : ∀ z, spaceDiv G z = ∑ i, inner ℝ (e i) (spaceFDeriv G z (e i)) := fun _ ↦ rfl
  have hc : ∀ i, ContinuousOn (fun z ↦ inner ℝ (e i) (spaceFDeriv G z (e i))) Q := fun i ↦
    continuousOn_const.inner (hDG.clm_apply continuousOn_const)
  have hdivc : ContinuousOn (fun z ↦ spaceDiv G z + g z) Q := by
    simp only [hdiv]
    exact (continuousOn_finsetSum _ fun i _ ↦ hc i).add hg
  have w1 : ∀ i, HasWeakLineDeriv volume Q (fun z ↦ inner ℝ (e i) (G z)) (0, e i)
      fun z ↦ inner ℝ (e i) (spaceFDeriv G z (e i)) := fun i ↦ by
    refine hasWeakLineDeriv_of_hasLineDerivAt (continuousOn_const.inner hG) (hc i) fun z hz ↦ ?_
    have h1 := (innerSL ℝ (e i)).hasFDerivAt.comp z.2 (hd z hz).hasFDerivAt
    refine (hasLineDerivAt_space (u := fun z ↦ inner ℝ (e i) (G z)) h1.differentiableAt
      (e i)).congr_deriv ?_
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (e i)) h1.fderiv
  have w2 : HasWeakLineDeriv volume Q u (1, 0) (fun z ↦ spaceDiv G z + g z) := by
    refine ⟨hu.locallyIntegrableOn Q.isOpen.measurableSet,
      hdivc.locallyIntegrableOn Q.isOpen.measurableSet, fun φ ↦ ?_⟩
    have h0 : ∀ z ∉ (Q : Set (ℝ × E)), φ z = 0 ∧ fderiv ℝ φ z = 0 := fun z hz ↦
      have h3 : z ∉ tsupport φ := fun h ↦ hz (φ.tsupport_subset h)
      ⟨image_eq_zero_of_notMem_tsupport h3, fderiv_eq_zero_of_notMem_tsupport h3⟩
    have h1 : ∫ z in (Q : Set (ℝ × E)), fderiv ℝ φ z (-u z, G z) =
        ∫ z in (Q : Set (ℝ × E)), g z * φ z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [h0 z hz],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [h0 z hz]]
      exact h φ
    have h2 : ∀ z, fderiv ℝ φ z (-u z, G z) =
        ∑ i, fderiv ℝ φ z (0, e i) • inner ℝ (e i) (G z) - fderiv ℝ φ z (1, 0) • u z := fun z ↦ by
      have h3 : (-u z, G z) =
          ∑ i, inner ℝ (e i) (G z) • ((0 : ℝ), e i) - u z • ((1 : ℝ), (0 : E)) := by
        ext1
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, he, (stdOrthonormalBasis ℝ E).sum_repr' (G z)]
      rw [h3, map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm]
    have i1 := (integrable_fderiv_testFunction_smul (μ := volume) φ (1, 0)
      (hu.locallyIntegrableOn Q.isOpen.measurableSet)).restrict (s := (Q : Set (ℝ × E)))
    have i2 := (TestFunction.integrable_smul (μ := volume) φ
      (hg.locallyIntegrableOn Q.isOpen.measurableSet)).restrict (s := (Q : Set (ℝ × E)))
    have i3 := fun i ↦ (integrable_fderiv_testFunction_smul φ (0, e i) (w1 i).1).restrict
      (s := (Q : Set (ℝ × E)))
    have i4 := fun i ↦ (TestFunction.integrable_smul φ (w1 i).2.1).restrict
      (s := (Q : Set (ℝ × E)))
    simp only [h2] at h1
    rw [integral_sub (integrable_finsetSum _ fun i _ ↦ i3 i) i1,
      integral_finsetSum _ fun i _ ↦ i3 i, Finset.sum_congr rfl fun i _ ↦ (w1 i).2.2 φ,
      Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ i4 i] at h1
    simp only [hdiv, smul_add, Finset.smul_sum]
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ i4 i) i2]
    simp only [smul_eq_mul, mul_comm (g _)] at h1 ⊢
    linarith
  have h1 := w2.hasLineDerivAt hu hdivc hz
  have h2 : HasDerivAt (fun t : ℝ ↦ u (z + t • ((1 : ℝ), (0 : E)))) (spaceDiv G z + g z)
      (z.1 - z.1) := by
    rw [sub_self]
    exact h1
  refine (h2.comp_sub_const z.1 z.1).congr_of_eventuallyEq (.of_forall fun s ↦ congrArg u ?_)
  ext <;> simp

end EllipticRegularity.Parabolic
