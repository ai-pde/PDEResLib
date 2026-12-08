import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.CompactPhaseFamily

/-! # Translated collision products in the energy graph

At fixed relative coordinates the cutoff gain and loss terms are products
`f(z + d₁) g(z + d₂) m(z + d₃)` of translated phase fields (`Adjoint/Cutoff/CutoffPairing.lean`).
When `f` is compact and smooth while `g`, `m` are smooth, such a product is again a compact test.
Its image in the weighted energy graph depends continuously on the shifts `d`.

## Main results

* `smoothPhaseDerivatives_add_right`: derivatives commute with translations.
* `shiftedPhaseProduct`: the product as an element of the test core.
* `continuous_smoothEnergyLinear_shiftedPhaseProduct`: continuity in `d`. This makes the integral
  over relative coordinates in `Adjoint/Cutoff/CutoffOutput.lean` a Bochner integral in the energy
  graph.
-/

open Filter Function MeasureTheory Metric PDEResLib Set
open scoped ContDiff Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "D" => smoothPhaseDerivatives

/-- A classical phase derivative commutes with translations: `∂^a (f(· + d))(z) = (∂^a f)(z + d)`.
-/
theorem smoothPhaseDerivatives_add_right {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (d : Phase) (a : A) (z : Phase) :
    D (fun z => f (z + d)) a z = D f a (z + d) := by
  obtain ⟨l, rfl⟩ := exists_phaseWordIndex_eq a
  have hg : ContDiff ℝ ∞ (fun z => f (z + d)) := hf.comp (contDiff_id.add contDiff_const)
  induction l generalizing z with
  | nil => simp [phaseWordIndex]
  | cons i l ih =>
    rw [phaseWordIndex, add_comm (Pi.single i 1),
      ← phaseDirectionalDerivative_coordinate_eq hg, ← phaseDirectionalDerivative_coordinate_eq hf]
    unfold phaseDirectionalDerivative
    rw [funext ih]
    change fderiv ℝ (fun x => D f (phaseWordIndex l) (x + d)) z (phaseDirection i) = _
    rw [fderiv_comp_add_right]

/-- If two smooth families have jointly continuous derivatives of all orders, so does their
pointwise product, by the Leibniz rule. -/
private theorem continuous_joint_phaseDerivative_mul {Y : Type*} [TopologicalSpace Y]
    {f g : Y → Phase → ℝ} (hf : ∀ x, ContDiff ℝ ∞ (f x)) (hg : ∀ x, ContDiff ℝ ∞ (g x))
    (hF : ∀ a, Continuous (fun y : Y × Phase => D (f y.1) a y.2))
    (hG : ∀ a, Continuous (fun y : Y × Phase => D (g y.1) a y.2)) :
    ∀ a, Continuous (fun y : Y × Phase => D (f y.1 * g y.1) a y.2) := by
  intro a
  simp_rw [smoothPhaseDerivatives_mul (hf _) (hg _)]
  exact continuous_finsetSum _ fun b _ => continuous_const.mul ((hF _).mul (hG _))

/-- The product `f(z + d₁) g(z + d₂) m(z + d₃)` of three shifted phase fields. It is a compact core
test when the factor `f` is compact; only this factor is used to control the support. -/
def shiftedPhaseProduct (f : S) {g m : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (hm : ContDiff ℝ ∞ m) (d : Phase × Phase × Phase) : S := by
  let F : Phase → ℝ := fun z => (f : Phase → ℝ) (z + d.1)
  let G : Phase → ℝ := fun z => g (z + d.2.1)
  let M : Phase → ℝ := fun z => m (z + d.2.2)
  have hF : ContDiff ℝ ∞ F := f.property.1.comp (contDiff_id.add contDiff_const)
  have hG : ContDiff ℝ ∞ G := hg.comp (contDiff_id.add contDiff_const)
  have hM : ContDiff ℝ ∞ M := hm.comp (contDiff_id.add contDiff_const)
  have hFc : HasCompactSupport F := f.property.2.comp_homeomorph (Homeomorph.addRight d.1)
  exact ⟨(F * G) * M, (hF.mul hG).mul hM, hFc.mul_right.mul_right⟩

/-- Pointwise value of `shiftedPhaseProduct`. -/
theorem shiftedPhaseProduct_apply (f : S) {g m : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (hm : ContDiff ℝ ∞ m) (d : Phase × Phase × Phase) (z : Phase) :
    (shiftedPhaseProduct f hg hm d : Phase → ℝ) z =
      (f : Phase → ℝ) (z + d.1) * g (z + d.2.1) * m (z + d.2.2) := rfl

/-- The energy graph representative of the translated product depends continuously on the shifts
`d = (d₁, d₂, d₃)`. It applies `continuous_smoothEnergyLinear_of_compactFamily`. The derivatives are
jointly continuous by `smoothPhaseDerivatives_add_right` and `continuous_joint_phaseDerivative_mul`.
For shifts near a given one, the supports lie in a fixed compact neighbourhood of `tsupport f - d₁`.
-/
theorem continuous_smoothEnergyLinear_shiftedPhaseProduct
    (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) {g m : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (hm : ContDiff ℝ ∞ m) :
    Continuous (fun d => smoothEnergyLinear I p (shiftedPhaseProduct f hg hm d)) := by
  let Y := Phase × Phase × Phase
  let F (d : Y) (z : Phase) := (f : Phase → ℝ) (z + d.1)
  let G (d : Y) (z : Phase) := g (z + d.2.1)
  let M (d : Y) (z : Phase) := m (z + d.2.2)
  have hf' (d : Y) : ContDiff ℝ ∞ (F d) := f.property.1.comp (contDiff_id.add contDiff_const)
  have hg' (d : Y) : ContDiff ℝ ∞ (G d) := hg.comp (contDiff_id.add contDiff_const)
  have hm' (d : Y) : ContDiff ℝ ∞ (M d) := hm.comp (contDiff_id.add contDiff_const)
  have hShift {h : Phase → ℝ} (hh : ContDiff ℝ ∞ h) {j : Y → Phase} (hj : Continuous j) :
      ∀ a, Continuous (fun q : Y × Phase => D (fun z => h (z + j q.1)) a q.2) := by
    intro a
    simp_rw [smoothPhaseDerivatives_add_right hh]
    exact (contDiff_smoothPhaseDerivatives hh a).continuous.comp
      (continuous_snd.add (hj.comp continuous_fst))
  have hJet := continuous_joint_phaseDerivative_mul (fun d => (hf' d).mul (hg' d)) hm'
    (continuous_joint_phaseDerivative_mul hf' hg' (hShift f.property.1 continuous_fst)
      (hShift hg continuous_snd.fst)) (hShift hm continuous_snd.snd)
  refine continuous_smoothEnergyLinear_of_compactFamily I p _ hJet ?_
  intro d
  obtain ⟨R, hR⟩ := f.property.2.isCompact.isBounded.subset_ball (0 : Phase)
  refine ⟨closedBall (0 : Phase) (R + ‖d.1‖ + 1), isCompact_closedBall _ _, ?_⟩
  have hd : ∀ᶠ e : Y in 𝓝 d, ‖e.1‖ < ‖d.1‖ + 1 :=
    (continuous_fst.norm.continuousAt.tendsto (x := d)).eventually
      (gt_mem_nhds (lt_add_one ‖d.1‖))
  filter_upwards [hd] with e he
  change ‖e.1‖ < ‖d.1‖ + 1 at he
  have hF : support (F e) ⊆ closedBall (0 : Phase) (R + ‖d.1‖ + 1) := by
    intro z hz
    have hfz : z + e.1 ∈ tsupport (f : Phase → ℝ) := subset_tsupport _ hz
    have hb := mem_ball_zero_iff.mp (hR hfz)
    apply mem_closedBall_zero_iff.mpr
    have h := norm_sub_le (z + e.1) e.1
    rw [add_sub_cancel_right] at h
    linarith
  exact closure_minimal ((support_mul_subset_left _ _).trans
    ((support_mul_subset_left _ _).trans hF)) isClosed_closedBall

end KineticTheory.Boltzmann.AMUXY.JFA
