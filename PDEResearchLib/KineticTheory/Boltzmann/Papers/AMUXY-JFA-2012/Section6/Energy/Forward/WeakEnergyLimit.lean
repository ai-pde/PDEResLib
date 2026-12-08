import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.EnergyLimit

/-!
# Passing a forward energy inequality to the weak limit

An inequality `‖J u(t)‖² + ∫₀ᵗ ‖D u‖² − ∫₀ᵗ F(u) ≤ E` defines a convex and closed set of time `L²`
fields, hence a weakly closed set. This file uses this to pass the forward energy inequality of the
viscous approximations to their weak limit.

## Main results

* `diagonal_convex`: convexity of a nonnegative quadratic form.
* `forwardEnergySet`: the set of fields satisfying the inequality at a given time.
* `ae_forwardEnergy_le_of_weakTendsto`: weak limits preserve the inequality.
-/

open Filter MeasureTheory Set WeakConv
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {W H : Type*} {Z : ℝ → Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [∀ t, NormedAddCommGroup (Z t)] [∀ t, NormedSpace ℝ (Z t)]
  {μ : Measure ℝ}

local notation "X" => Lp W 2 μ

/-- Convexity of the diagonal of a nonnegative bilinear energy form. -/
private theorem diagonal_convex (B : H →L[ℝ] H →L[ℝ] ℝ) (hB : ∀ x, 0 ≤ B x x)
    (x y : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    B (a • x + b • y) (a • x + b • y) ≤ a * B x x + b * B y y := by
  have h := mul_nonneg (mul_nonneg ha hb) (hB (x - y))
  simp only [map_sub, sub_apply] at h
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have ha' : a * a + a * b = a := by linear_combination a * hab
  have hb' : b * b + a * b = b := by linear_combination b * hab
  linear_combination h + ha' * B x x + hb' * B y y

/-- The pointwise energy plus the integrated dissipation, minus the
integrated forcing. The integral maps may depend on the endpoint. -/
private def forwardEnergySet (J : W →L[ℝ] H) (B : H →L[ℝ] H →L[ℝ] ℝ)
    (D : (t : ℝ) → X →L[ℝ] Z t) (F : ℝ → X →L[ℝ] ℝ) (E : ℝ) : Set X :=
  {u | ∀ᵐ t ∂μ, B (J (u t)) (J (u t)) + ‖D t u‖ ^ 2 ≤ E + F t u}

/-- Convexity of the squared norm: `‖a x + b y‖² ≤ a ‖x‖² + b ‖y‖²` for `a, b ≥ 0`, `a + b = 1`. -/
private theorem norm_smul_add_smul_sq_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (x y : Y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have h₀ : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  have h := pow_le_pow_left₀ (norm_nonneg _) h₀ 2
  have ha' : a * a + a * b = a := by linear_combination a * hab
  have hb' : b * b + a * b = b := by linear_combination b * hab
  calc
    _ ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := h
    _ ≤ _ := by
      linear_combination mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖)) +
        ha' * ‖x‖ ^ 2 + hb' * ‖y‖ ^ 2

omit [CompleteSpace W] in
/-- The forward energy set is convex. -/
private theorem convex_forwardEnergySet (J : W →L[ℝ] H)
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hB : ∀ x, 0 ≤ B x x)
    (D : (t : ℝ) → X →L[ℝ] Z t) (F : ℝ → X →L[ℝ] ℝ) (E : ℝ) :
    Convex ℝ (forwardEnergySet J B D F E) := by
  intro u hu v hv a b ha hb hab
  have he : (a • u + b • v : X) =ᵐ[μ] fun t => a • u t + b • v t := by
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
      with t ha₁ ha₂ ha₃
    rw [ha₁, Pi.add_apply, ha₂, ha₃, Pi.smul_apply, Pi.smul_apply]
  show ∀ᵐ t ∂μ, _
  filter_upwards [he, hu, hv] with t ht hu hv
  rw [ht, map_add J, map_smul J, map_smul J,
    map_add (D t), map_smul (D t), map_smul (D t),
    map_add (F t), map_smul (F t), map_smul (F t)]
  simp only [smul_eq_mul]
  have hJ := diagonal_convex B hB (J (u t)) (J (v t)) ha hb hab
  have hD := norm_smul_add_smul_sq_le (D t u) (D t v) ha hb hab
  linear_combination hJ + hD + a * hu + b * hv + E * hab

omit [CompleteSpace W] in
/-- The forward energy set is closed. -/
private theorem isClosed_forwardEnergySet (J : W →L[ℝ] H)
    (B : H →L[ℝ] H →L[ℝ] ℝ) (D : (t : ℝ) → X →L[ℝ] Z t) (F : ℝ → X →L[ℝ] ℝ) (E : ℝ) :
    IsClosed (forwardEnergySet J B D F E) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u ulim hu hlim
  have hsn := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u ulim).mp hlim
  have hm : TendstoInMeasure μ (fun n => ⇑(u n)) atTop ⇑ulim :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => Lp.aestronglyMeasurable (u n))
      (Lp.aestronglyMeasurable ulim) hsn
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  have hall : ∀ᵐ t ∂μ, ∀ n, B (J (u (ns n) t)) (J (u (ns n) t)) + ‖D t (u (ns n))‖ ^ 2 ≤
      E + F t (u (ns n)) := ae_all_iff.mpr (fun n => hu (ns n))
  show ∀ᵐ t ∂μ, _
  filter_upwards [hae, hall] with t ht hE
  have hJ := (J.continuous.tendsto _).comp ht
  have hB := ((B.continuous.clm_apply continuous_id).tendsto _).comp hJ
  have hDL := ((D t).continuous.tendsto _).comp (hlim.comp hns.tendsto_atTop)
  have hFL := ((F t).continuous.tendsto _).comp (hlim.comp hns.tendsto_atTop)
  exact le_of_tendsto_of_tendsto' (hB.add (hDL.norm.pow 2)) (hFL.const_add _) hE

/-- Weak limits preserve a forward energy inequality with nonnegative
quadratic instantaneous energy and dissipation, and linear forcing.
The integrated terms are continuous linear maps on the time Hilbert space
before squaring the dissipation norm. -/
theorem ae_forwardEnergy_le_of_weakTendsto (J : W →L[ℝ] H)
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hB : ∀ x, 0 ≤ B x x)
    (D : (t : ℝ) → X →L[ℝ] Z t) (F : ℝ → X →L[ℝ] ℝ) (E : ℝ)
    {u : ℕ → X} {ulim : X} (hconv : WeakTendsto u ulim)
    (hu : ∀ n, ∀ᵐ t ∂μ, B (J (u n t)) (J (u n t)) + ‖D t (u n)‖ ^ 2 ≤ E + F t (u n)) :
    ∀ᵐ t ∂μ, B (J (ulim t)) (J (ulim t)) + ‖D t ulim‖ ^ 2 ≤ E + F t ulim :=
  mem_of_weakTendsto_of_isClosed_convex (isClosed_forwardEnergySet J B D F E)
    (convex_forwardEnergySet J B hB D F E) hu hconv

end KineticTheory.Boltzmann.AMUXY.JFA
