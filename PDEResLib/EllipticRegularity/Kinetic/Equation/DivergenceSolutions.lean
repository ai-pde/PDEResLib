import PDEResLib.EllipticRegularity.Kinetic.Equation.Cutoff
import PDEResLib.EllipticRegularity.Kinetic.Equation.ChainRule
import PDEResLib.EllipticRegularity.Kinetic.Equation.Scaling
import PDEResLib.EllipticRegularity.Kinetic.Equation.WeakSolutions

/-!
# Weak solutions with a source in divergence form

Solutions of `(∂ₜ + v · ∇ₓ) f = ∇ᵥ · S + g` are functions for which `f` and `−f` are subsolutions.
This class is stable under the Galilean scaling and under the subtraction of affine functions of the
velocity, which solve the equation with every constant flux.

## Main results

* `IsDivergenceSolution`: weak solutions with a source in divergence form.
* `IsWeakSolution.isDivergenceSolution`: weak solutions of equations with coefficients.
* `IsDivergenceSolution.comp_map`, `IsDivergenceSolution.sub_affine`: scaling, and subtraction of
  affine functions.
* `IsDivergenceSolution.exists_approx`: approximation by smooth solutions on compact sets.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **Weak solutions** of `(∂ₜ + v · ∇ₓ) f = ∇ᵥ · S + g` on `U`, with the weak velocity gradient
`H` of `f`: both `f` and `−f` are subsolutions. -/
structure IsDivergenceSolution (U : Set (Phase d)) (f : Phase d → ℝ)
    (H S : Phase d → EuclideanSpace ℝ (Fin d)) (g : Phase d → ℝ) : Prop where
  /-- The function is a subsolution. -/
  sub : IsKineticSub U f H S g
  /-- The function is a supersolution. -/
  neg : IsKineticSub U (-f) (-H) (-S) (-g)
  /-- The source is locally square integrable. -/
  memLp_source : ∀ K ⊆ U, IsCompact K → MemLp g 2 (volume.restrict K)

variable {U V : Set (Phase d)} {f g f' g' : Phase d → ℝ}
  {H S H' S' : Phase d → EuclideanSpace ℝ (Fin d)}

/-- Weak solutions of kinetic equations solve an equation with the flux `A ∇ᵥ f`. -/
theorem IsWeakSolution.isDivergenceSolution {lam Lam M : ℝ}
    {A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsWeakSolution U A b g f H)
    (hA : IsEllipticCoeff U lam Lam A b) (hg : AEStronglyMeasurable g (volume.restrict U))
    (hgM : ∀ᵐ z ∂volume.restrict U, |g z| ≤ M) :
    IsDivergenceSolution U f H (fun z ↦ A z (H z)) fun z ↦ inner ℝ (b z) (H z) + g z := by
  refine ⟨h.isKineticSub hA hg hgM, ?_, fun K ↦ h.memLp_source hA hg hgM⟩
  convert h.neg.isKineticSub hA hg.neg (hgM.mono fun z hz ↦ by simpa using hz) using 1 <;>
    ext1 z <;> simp
  ring

/-- **The scaling of solutions** under the Galilean maps. -/
theorem IsDivergenceSolution.comp_map (h : IsDivergenceSolution U f H S g) {z : Phase d} {r : ℝ}
    (hr : 0 < r) (hV : MapsTo ((kinetic d).map z r) V U) :
    IsDivergenceSolution V (f ∘ (kinetic d).map z r) (fun y ↦ r • H ((kinetic d).map z r y))
      (fun y ↦ r • S ((kinetic d).map z r y)) fun y ↦ r ^ 2 * g ((kinetic d).map z r y) := by
  refine ⟨h.sub.comp_map hr hV, ?_, fun K hK hKc ↦ ((kinetic d).memLp_comp_map hr (mapsTo_image _ K)
    (h.memLp_source _ (hV.mono_left hK).image_subset
      (hKc.image (contDiff_kinetic_map z r).continuous))).const_mul _⟩
  convert h.neg.comp_map hr hV using 1 <;> ext1 y <;> simp

/-- The terms of the weak form of a subsolution are integrable. -/
private theorem IsKineticSub.integrable_test (h : IsKineticSub U f H S g) {φ : Phase d → ℝ}
    (hφ : IsTest U φ) :
    Integrable (fun z ↦ -(f z * transport φ z) + inner ℝ (S z) (vGrad φ z)) ∧
      Integrable fun z ↦ g z * φ z := by
  have hK := hφ.hasCompactSupport.isCompact
  have cφ := hφ.contDiff
  exact ⟨(integrable_mul_of_support hK (h.memLp _ hφ.tsupport_subset hK) (by fun_prop) fun z hz ↦
    transport_of_notMem_tsupport hz).neg.add (integrable_inner_of_support hK
      (h.memLp_flux _ hφ.tsupport_subset hK) (by fun_prop) fun z hz ↦ vGrad_of_notMem_tsupport hz),
    integrable_mul_of_integrableOn_support hK (h.integrableOn _ hφ.tsupport_subset hK)
      cφ.continuous fun z hz ↦ image_eq_zero_of_notMem_tsupport hz⟩

/-- The sum of two subsolutions. -/
theorem IsKineticSub.add (h : IsKineticSub U f H S g) (h' : IsKineticSub U f' H' S' g') :
    IsKineticSub U (f + f') (H + H') (S + S') (g + g') := by
  refine ⟨fun K hK hKc ↦ (h.memLp K hK hKc).add (h'.memLp K hK hKc),
    fun K hK hKc ↦ (h.memLp_grad K hK hKc).add (h'.memLp_grad K hK hKc),
    fun K hK hKc ↦ (h.memLp_flux K hK hKc).add (h'.memLp_flux K hK hKc),
    fun K hK hKc ↦ (h.integrableOn K hK hKc).add (h'.integrableOn K hK hKc), fun φ hφ w ↦ ?_,
    fun φ hφ h0 ↦ ?_⟩
  · have hK := hφ.hasCompactSupport.isCompact
    have cφ := hφ.contDiff
    have i {f} (hf : MemLp f 2 (volume.restrict (tsupport φ))) := integrable_mul_of_support hK hf
      (c := fun z ↦ inner ℝ (vGrad φ z) w) (by fun_prop)
        fun z hz ↦ by simp [vGrad_of_notMem_tsupport hz]
    have j {H : Phase d → EuclideanSpace ℝ (Fin d)}
        (hH : MemLp H 2 (volume.restrict (tsupport φ))) := integrable_inner_of_support hK hH
      (c := fun z ↦ φ z • w) (by fun_prop) fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
    simp only [real_inner_smul_right] at j
    simp only [Pi.add_apply, add_mul, inner_add_left, mul_add]
    rw [integral_add (i (h.memLp _ hφ.tsupport_subset hK)) (i (h'.memLp _ hφ.tsupport_subset hK)),
      integral_add (j (h.memLp_grad _ hφ.tsupport_subset hK))
        (j (h'.memLp_grad _ hφ.tsupport_subset hK)), h.weakGrad φ hφ w, h'.weakGrad φ hφ w, neg_add]
  · obtain ⟨i1, i2⟩ := h.integrable_test hφ
    obtain ⟨j1, j2⟩ := h'.integrable_test hφ
    refine Eq.trans_le ?_ ((add_le_add (h.le φ hφ h0) (h'.le φ hφ h0)).trans_eq ?_)
    · rw [← integral_add i1 j1]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [Pi.add_apply, inner_add_left]
      ring
    · rw [← integral_add i2 j2]
      simp only [Pi.add_apply, add_mul]

/-- Affine functions of the velocity solve the equation with every constant flux. -/
private theorem isKineticSub_affine (U : Set (Phase d)) (c : ℝ)
    (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (κ : EuclideanSpace ℝ (Fin d)) :
    IsKineticSub U (fun y ↦ c + l y.2.2) (fun _ ↦ (InnerProductSpace.toDual ℝ _).symm l)
      (fun _ ↦ κ) 0 := by
  have h1 (z : Phase d) : HasFDerivAt (fun y : Phase d ↦ c + l y.2.2) _ z :=
    (l.hasFDerivAt.comp z (hasFDerivAt_snd.comp z hasFDerivAt_snd)).const_add c
  have h2 : vGrad (fun y : Phase d ↦ c + l y.2.2) =
      fun _ ↦ (InnerProductSpace.toDual ℝ _).symm l := funext fun z ↦ by
    rw [vGrad, (h1 z).fderiv]
    rfl
  rw [← h2]
  refine isKineticSub_of_contDiff (by fun_prop) contDiff_const contDiff_const fun z _ ↦ ?_
  rw [transport, (h1 z).fderiv]
  simp [vDiv]

/-- **Affine functions of the velocity** may be subtracted from a solution, and constant vectors
from the flux. -/
theorem IsDivergenceSolution.sub_affine (h : IsDivergenceSolution U f H S g) (c : ℝ)
    (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (κ : EuclideanSpace ℝ (Fin d)) :
    IsDivergenceSolution U (fun y ↦ f y - (c + l y.2.2))
      (fun z ↦ H z - (InnerProductSpace.toDual ℝ _).symm l) (fun z ↦ S z - κ) g := by
  refine ⟨?_, ?_, h.memLp_source⟩
  · convert h.sub.add (isKineticSub_affine U (-c) (-l) (-κ)) using 1 <;> ext1 z <;> simp <;>
      first | ring | abel
  · convert h.neg.add (isKineticSub_affine U c l κ) using 1 <;> ext1 z <;> simp <;>
      first | ring | abel

/-- **Smooth approximation of solutions.** On a compact subset `K` of `U` a solution is the limit of
smooth functions which satisfy the equation pointwise on `K`. -/
theorem IsDivergenceSolution.exists_approx (h : IsDivergenceSolution U f H S g) (hU : IsOpen U)
    {K : Set (Phase d)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (F : ℕ → Phase d → ℝ) (S' : ℕ → Phase d → EuclideanSpace ℝ (Fin d)) (G : ℕ → Phase d → ℝ),
      (∀ n, ContDiff ℝ ∞ (F n)) ∧ (∀ n, ContDiff ℝ ∞ (S' n)) ∧ (∀ n, ContDiff ℝ ∞ (G n)) ∧
      (∀ n, ∀ z ∈ K, transport (F n) z = vDiv (S' n) z + G n z) ∧
      Tendsto (fun n ↦ eLpNorm (F n - f) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (vGrad (F n) - H) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (S' n - S) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (G n - g) 2 (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨L, N, ρ, hL, hLU, hρ, h0, h1, hz, hlim⟩ := exists_seq_mollify hU hK hKU
  have hV := h.sub.indicator hL.measurableSet interior_subset hLU
  have hV' := h.neg.indicator hL.measurableSet interior_subset hLU
  obtain ⟨hfi, hf⟩ := hlim one_le_two (by simp) h.sub.memLp
  obtain ⟨hHi, hH⟩ := hlim one_le_two (by simp) h.sub.memLp_grad
  obtain ⟨hSi, hS⟩ := hlim one_le_two (by simp) h.sub.memLp_flux
  obtain ⟨hgi, hg⟩ := hlim one_le_two (by simp) h.memLp_source
  have hs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Phase d → E}
      (hf : LocallyIntegrable f) (n : ℕ) : ContDiff ℝ ∞ (mollify (ρ n) f) :=
    contDiff_mollify (hρ n).contDiff (hρ n).hasCompactSupport hf
  have hn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Phase d → E) (n : ℕ) :
      mollify (ρ n) (-f) = -mollify (ρ n) f := funext fun z ↦ by simp [mollify, integral_neg]
  refine ⟨_, _, _, hs hfi, hs hSi, hs hgi, fun n z hzK ↦ le_antisymm
    (hV.transport_mollify_le (hρ n) (h0 n) (hz n z hzK) hfi hSi) ?_, hf, hH.congr fun n ↦
      eLpNorm_congr_ae ?_, hS, hg⟩
  · simp only [indicator_neg'] at hV'
    have h2 := hV'.transport_mollify_le (hρ n) (h0 n) (hz n z hzK) hfi.neg hSi.neg
    simp only [hn, transport, vDiv, fderiv_neg, neg_apply, PiLp.neg_apply, Pi.neg_apply,
      Finset.sum_neg_distrib] at h2 ⊢
    linarith
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hzK
    simp [hV.vGrad_mollify (hρ n) (hz n z hzK) hfi hHi]

end EllipticRegularity.Kinetic
