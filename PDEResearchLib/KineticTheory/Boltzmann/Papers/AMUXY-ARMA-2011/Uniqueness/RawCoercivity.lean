import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CoerciveDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianGraphSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CollisionFamily
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Spatial localization of the raw coercivity hypotheses -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

theorem measurable_rawBackgroundSlice {F : ℝ → Phase → ℝ}
    (hF : Measurable (fun y : ℝ × Phase => F y.1 y.2)) (r t : ℝ) (x : V) :
    Measurable (gaussianWeightedSlice r (F t) x) := by
  unfold gaussianWeightedSlice
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_bracket.pow 2))).measurable.mul
    (hF.comp (show Measurable (fun v : V => (t, x, v)) by fun_prop))

/-- The global raw coercive bound tested on indicators of finite-measure spatial
sets times a compact Schwartz velocity test. This is the part of (4.1) and
(4.15) used by velocity localization. -/
def HasRawCoercivityOnCompactTests (K : CollisionKernel 3) (γ s T : ℝ)
    (F : ℝ → Phase → ℝ) (D : S → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    ∀ (ψ : S), HasCompactSupport (ψ : V → ℝ) →
    ∀ q : V → ℝ, (∀ᵐ x : V, Tendsto (fun ε => Cutoff.weakCollision
      (K.angularTruncation ε) (fun v => F t (x, v)) ψ ψ) (𝓝[>] 0) (𝓝 (q x))) →
    ∀ A : Set V, MeasurableSet A → volume A < ⊤ → IntegrableOn q A volume →
      (c * D ψ - C * (weightedVelocityEnergy (max (γ + 2 * s) 0) ψ).toReal) *
        (volume A).toReal ≤ -(∫ x in A, q x)

private theorem ae_le_of_localized_integrals {q : V → ℝ} {M b : ℝ}
    (hq : AEStronglyMeasurable q volume) (hN : ∀ᵐ x : V, ‖q x‖ ≤ M)
    (h : ∀ A : Set V, MeasurableSet A → volume A < ⊤ → IntegrableOn q A volume →
      b * (volume A).toReal ≤ -(∫ x in A, q x)) :
    ∀ᵐ x : V, b ≤ -q x := by
  have hInt (A : Set V) (hA : volume A < ⊤) : IntegrableOn q A volume := by
    haveI : IsFiniteMeasure ((volume : Measure V).restrict A) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hA⟩
    exact (integrable_const M).mono' (hq.mono_measure Measure.restrict_le_self)
      (ae_restrict_of_ae hN)
  have hPos : 0 ≤ᵐ[volume] (fun x => -q x - b) := by
    apply ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    · intro A hA hFin
      haveI : IsFiniteMeasure ((volume : Measure V).restrict A) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using hFin⟩
      exact (hInt A hFin).neg.sub (integrable_const b)
    · intro A hA hFin
      haveI : IsFiniteMeasure ((volume : Measure V).restrict A) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using hFin⟩
      change 0 ≤ ∫ x in A, (-q) x - b
      rw [integral_sub (hInt A hFin).neg (integrable_const b)]
      simp only [Pi.neg_apply, integral_neg, setIntegral_const, smul_eq_mul, Measure.real]
      linarith only [h A hA hFin (hInt A hFin)]
  exact hPos.mono fun _ hx => sub_nonneg.mp hx

/-- The raw bound holds on a common full-measure set of spatial points for any
countable family of compact velocity tests. -/
theorem HasRawCoercivityOnCompactTests.ae_countable
    {K : CollisionKernel 3} {s γ T ρ κ a ρ₀ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (hρT : 0 < ρ - κ * T) (hρ : ρ ≤ ρ₀) {F : ℝ → Phase → ℝ} {D : S → ℝ}
    (hF : HasGaussianVelocitySlices T a ρ₀ F) (h : HasRawCoercivityOnCompactTests K γ s T F D)
    {ι : Type*} [Countable ι] (ψ : ι → S) (hψ : ∀ i, HasCompactSupport (ψ i : V → ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V, ∀ i,
      ∃ q : ℝ, Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε)
        (fun v => F t (x, v)) (ψ i) (ψ i)) (𝓝[>] 0) (𝓝 q) ∧
        c * D (ψ i) - C * (weightedVelocityEnergy (max (γ + 2 * s) 0) (ψ i)).toReal ≤ -q := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  obtain ⟨M, u, hM, hum, hu⟩ := hF.exists_source_L2Field hκ hρ
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h, hu, hum.prodMk_left, ae_restrict_mem measurableSet_Ioo] with t ht hU hm hti
  apply ae_all_iff.mpr
  intro i
  obtain ⟨L, hL⟩ := exists_rawCompactDiagonal hK hγ hκ hT hρT
    (Ioo_subset_Icc_self hti) (ψ i) (hψ i)
  let q (x : V) := L (u (t, x))
  have hLim : ∀ᵐ x : V, Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε)
      (fun v => F t (x, v)) (ψ i) (ψ i)) (𝓝[>] 0) (𝓝 (q x)) := by
    filter_upwards [hU] with x hx
    have hMeas := measurable_rawBackgroundSlice hF.1 (ρ - κ * t) t x
    have he : (fun v => muKappa ρ κ t v * gaussianWeightedSlice (ρ - κ * t) (F t) x v) =
        fun v => F t (x, v) :=
      funext fun v => by
        rw [← gaussianProfile_eq_gaussianWeightedSlice]
        exact muKappa_mul_gaussianProfile ρ κ F t (x, v)
    simpa only [he] using hL hMeas hx.1
  have hq : AEStronglyMeasurable q volume := L.continuous.comp_aestronglyMeasurable hm
  have hqN : ∀ᵐ x : V, ‖q x‖ ≤ ‖L‖ * M :=
    hU.mono fun x hx => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _))
  exact (hLim.and (ae_le_of_localized_integrals hq hqN
    (ht (ψ i) (hψ i) q hLim))).mono fun x hx => ⟨q x, hx⟩

theorem exists_countable_dense_compactVelocitySobolev (s r : ℝ) :
    ∃ (ι : Type) (_ : Countable ι) (ψ : ι → S),
      (∀ i, HasCompactSupport (ψ i : V → ℝ)) ∧ DenseRange (fun i => jH s r (ψ i)) := by
  classical
  letI := secondCountableTopology_realWeightedSobolev s r
  let P := {ψ : S // HasCompactSupport (ψ : V → ℝ)}
  let e (ψ : P) := jH s r ψ.1
  have he : Dense (range e) := denseRange_compactVelocitySobolev s r
  obtain ⟨B, hB, hBc, hBd⟩ := he.exists_countable_dense_subset
  let ψ (i : B) : P := Classical.choose (hB i.2)
  refine ⟨B, hBc.to_subtype, (fun i => (ψ i).1), (fun i => (ψ i).2), hBd.mono ?_⟩
  intro y hy
  exact ⟨⟨y, hy⟩, Classical.choose_spec (hB hy)⟩

set_option maxHeartbeats 3200000 in
/-- Global strong raw coercivity bounds the modified diagonal on weighted
velocity slices after spending half of its dissipation. -/
theorem HasRawCoercivityOnCompactTests.exists_modifiedDiagonal_le
    {K : CollisionKernel 3} {s γ T ρ κ a ρ₀ w z r : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (hρT : 0 < ρ - κ * T) (hρ : ρ ≤ ρ₀)
    (hw : w ≤ r) (hz : z ≤ r) (hD : s + γ / 2 ≤ r) (hE : max (γ + 2 * s) 0 / 2 ≤ r)
    {F : ℝ → Phase → ℝ} (hF : HasGaussianVelocitySlices T a ρ₀ F)
    (h : HasRawCoercivityOnCompactTests K γ s T F (fun ψ => (nonIsotropicEnergy K ψ).toReal)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
      (∀ a b d : S, Γ (a.toLp 2) (jH s w b) (jH s z d) = modifiedWeakCollision K ρ κ t a b d) →
      ∀ f : L², (f : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) (F t) x →
      ∀ (u : L²) (U : Hᵣ s r) (W : Hᵣ s w) (Z : Hᵣ s z),
        U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
          TemperedDistribution V ℂ) →
        W.1.toDistribution = U.1.toDistribution → Z.1.toDistribution = U.1.toDistribution →
        Γ f W Z ≤ -c * (nonIsotropicEnergy K u).toReal +
          C * (weightedVelocityEnergy (max (γ + 2 * s) 0) u).toReal := by
  classical
  obtain ⟨ι, hι, ψ, hψc, hψ⟩ := exists_countable_dense_compactVelocitySobolev s r
  letI := hι
  obtain ⟨c, C, hc, hC, hQ⟩ :=
    h.ae_countable hK hγ hT hκ hρT hρ hF ψ hψc
  obtain ⟨M, v, _, _, hv⟩ := hF.exists_source_L2Field hκ hρ
  obtain ⟨A, hA, hTransfer⟩ := exists_modifiedDiagonal_le_of_rawCompactCoercivity
    (w := w) (z := z) (M := M) hK hγ hκ hT hρT (half_pos hc)
  refine ⟨c / 2, C + A, half_pos hc, add_nonneg hC hA, ?_⟩
  filter_upwards [hQ, hv, ae_restrict_mem measurableSet_Ioo] with t ht ht' hti
  filter_upwards [ht, ht'] with x hx hx'
  intro Γ hΓ f hf u U W Z hU hW hZ
  have hf' : f = v (t, x) := Lp.ext (hf.trans hx'.1.symm)
  have hMeas := measurable_rawBackgroundSlice hF.1 (ρ - κ * t) t x
  have hUmeas : Measurable (u : V → ℝ) := (Lp.stronglyMeasurable u).measurable
  have hEq (v : V) :
      muKappa ρ κ t v * gaussianWeightedSlice (ρ - κ * t) (F t) x v = F t (x, v) := by
    rw [← gaussianProfile_eq_gaussianWeightedSlice]
    exact muKappa_mul_gaussianProfile ρ κ F t (x, v)
  have hCompact (i : ι) : Γ f (jH s w (ψ i)) (jH s z (ψ i)) ≤
      -(c / 2) * (nonIsotropicEnergy K (ψ i)).toReal +
        (C + A) * (weightedVelocityEnergy (max (γ + 2 * s) 0) (ψ i)).toReal := by
    have hRaw : ∃ q : ℝ, Tendsto (fun η => Cutoff.weakCollision (K.angularTruncation η)
        (fun v => F t (x, v)) (ψ i) (ψ i)) (𝓝[>] 0) (𝓝 q) ∧
        c * (nonIsotropicEnergy K (ψ i)).toReal -
          C * (weightedVelocityEnergy (max (γ + 2 * s) 0) (ψ i)).toReal ≤ -q := hx i
    obtain ⟨q, hq, hcoer⟩ := hRaw
    have hq' : Tendsto (fun η => Cutoff.weakCollision (K.angularTruncation η)
        (fun v => muKappa ρ κ t v * gaussianWeightedSlice (ρ - κ * t) (F t) x v)
        (ψ i) (ψ i)) (𝓝[>] 0) (𝓝 q) := by
      simpa only [hEq] using hq
    simpa only [show c - c / 2 = c / 2 by ring] using
      hTransfer t (Ioo_subset_Icc_self hti) (ψ i) (hψc i) Γ hΓ hMeas f hf
        (hf' ▸ hx'.2) hq' hcoer
  exact modifiedDiagonal_le_of_compact_family hK hw hz hD hE ψ hψ
    (Γ f) hCompact hUmeas EventuallyEq.rfl U W Z hU hW hZ

end KineticTheory.Boltzmann.AMUXY.ARMA
