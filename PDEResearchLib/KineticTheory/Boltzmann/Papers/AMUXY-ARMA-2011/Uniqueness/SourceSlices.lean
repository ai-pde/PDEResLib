import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.ClassOperations
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CollisionFamily
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedSlices

/-! # Gaussian slice representatives for the weak collision source -/

open Filter MeasureTheory PDEResLib TemperedDistribution Set
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open NonCutoff JFA

local notation "V" => Vel 3
local notation "X" => ℝ × V
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "S" => 𝓢(V, ℝ)
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- The uniformly weighted Gaussian slices have measurable Sobolev representatives, with
the original time majorant up to a constant. -/
theorem HasGaussianVelocitySlices.exists_source_velocityField
    {a b ρ₀ ρ κ T : ℝ} {F : ℝ → Phase → ℝ}
    (hF : HasGaussianVelocitySlices T b ρ₀ F) (ha : 0 ≤ a) (hab : a ≤ b)
    (hκ : 0 ≤ κ) (hρ : ρ < ρ₀) (w : ℝ) :
    let μ : Measure X := (volume.restrict (Ioo 0 T)).prod volume
    ∃ (B : ℝ → ℝ) (U : X → Hᵣ a w), MemLp B 2 (volume.restrict (Ioo 0 T)) ∧
      AEStronglyMeasurable U μ ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V, ∃ u : L²,
        (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) (F t) x ∧
        (U (t, x)).1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
        ‖U (t, x)‖ ≤ B t := by
  intro μ
  obtain ⟨hm, M, B, hB, hS⟩ := hF
  let f (y : X × V) := gaussianWeightedSlice (ρ - κ * y.1.1) (F y.1.1) y.1.2 y.2
  have hf : Measurable f := by
    unfold f gaussianWeightedSlice bracket
    let j (y : X × V) : ℝ × Phase := (y.1.1, y.1.2, y.2)
    have hj : Measurable j := by unfold j; fun_prop
    have hM := hm.comp hj
    exact (by fun_prop : Measurable (fun y : X × V =>
      Real.exp ((ρ - κ * y.1.1) * (Real.sqrt (1 + ‖y.2‖ ^ 2)) ^ 2))).mul hM
  obtain ⟨C, hC, hLift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) hab hρ w
  obtain ⟨U, hU, he⟩ := exists_aestronglyMeasurable_weightedVelocityField hf ha (w := w) (μ := μ)
  refine ⟨C • B, U, hB.const_smul C, hU, ?_⟩
  filter_upwards [hS, ae_restrict_mem measurableSet_Ioo] with t ht hti
  filter_upwards [ht] with x hx
  have ht' : ρ - κ * t ∈ Icc (ρ - κ * T) ρ :=
    ⟨by gcongr; exact hti.2.le, sub_le_self _ (mul_nonneg hκ hti.1.le)⟩
  obtain ⟨u, Y, hu, hY, hB⟩ := hLift (ρ - κ * t) ht' hx.2
  have hy := he (t, x) Y ((weightedSobolevToL2_ae_of_real_repr ha hY).trans
    (hu.mono fun v hv => by simp only [f, hv]))
  rw [hy]
  exact ⟨u, hu, hY, hB⟩

private theorem measurable_gaussianWeightedSlice (ρ : ℝ) {p : Phase → ℝ}
    (hp : Measurable p) (x : V) : Measurable (gaussianWeightedSlice ρ p x) := by
  unfold gaussianWeightedSlice bracket
  have h : Measurable (fun v : V => Real.exp (ρ * (Real.sqrt (1 + ‖v‖ ^ 2)) ^ 2)) := by
    fun_prop
  exact h.mul (hp.comp (measurable_const.prodMk measurable_id))

private theorem exists_source_schwartz_approximation
    {a w ρ ρ₀ : ℝ} (ha : 0 ≤ a) (hρ : ρ < ρ₀)
    {f : Phase → ℝ} {x : V} {B : ℝ}
    (hf : VelocitySobolevBound a (gaussianWeightedSlice ρ₀ f x) B)
    {u : L²} (hu : (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice ρ f x)
    {U : Hᵣ a w}
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ))) :
    ∃ F : ℕ → S, Tendsto (fun n => (F n).toLp 2) atTop (𝓝 u) ∧
      Tendsto (fun n => jH a w (F n)) atTop (𝓝 U) ∧
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - gaussianWeightedSlice ρ f x) 2 volume)
        atTop (𝓝 0) := by
  obtain ⟨F, _, _, hF, _⟩ := exists_gaussianSlice_schwartz_approximation hρ hf 0 0
  obtain ⟨v, V', hv, hV, hF'⟩ := hF a le_rfl w
  obtain ⟨v₀, V₀, hv₀, hV₀, hF₀⟩ := hF 0 ha 0
  have hev : v = u := Lp.ext (hv.trans hu.symm)
  have hev₀ : v₀ = u := Lp.ext (hv₀.trans hu.symm)
  have heV : V' = U := Subtype.ext
    (WeightedBesselPotentialSpace.ext ((hev ▸ hV).trans hU.symm))
  refine ⟨F, hev₀ ▸ tendsto_toLp_of_schwartz hv₀ hV₀ hF₀, heV ▸ hF', ?_⟩
  change Tendsto (fun n => eLpNorm (fun v => F n v - gaussianWeightedSlice ρ f x v)
    2 volume) atTop (𝓝 0)
  simpa only [Real.rpow_zero, one_mul] using
    tendsto_eLpNorm_weighted_schwartz_sub le_rfl hv₀ hV₀ hF₀

/-- On compact velocity tests, the measurable Sobolev sections give the angular cutoff limit. -/
theorem modifiedCutoff_tendsto_of_source_repr
    {K : CollisionKernel 3} {s γ ρ κ T a b w z t ρ₀ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (ht : t ∈ Icc 0 T)
    (ha : 0 ≤ a) (hρ : ρ < ρ₀)
    (Γ : L² →L[ℝ] Hᵣ a w →L[ℝ] Hᵣ b z →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, Γ (f.toLp 2) (jH a w g) (jH b z h) =
      modifiedWeakCollision K ρ κ t f g h)
    {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (x : V) {A B : ℝ}
    (hfs : VelocitySobolevBound 0 (gaussianWeightedSlice ρ₀ f x) A)
    (hgs : VelocitySobolevBound a (gaussianWeightedSlice ρ₀ g x) B)
    {u v : L²} (hu : (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) f x)
    (hv : (v : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) g x)
    {U : Hᵣ a w}
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    (h : S) (hh : HasCompactSupport (h : V → ℝ)) :
    Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t
      (gaussianWeightedSlice (ρ - κ * t) f x) (gaussianWeightedSlice (ρ - κ * t) g x) h)
      (𝓝[>] 0) (𝓝 (Γ u U (jH b z h))) := by
  let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
  let g₀ := gaussianWeightedSlice (ρ - κ * t) g x
  have hδ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  have hρ' := (sub_le_self ρ (mul_nonneg hκ ht.1)).trans_lt hρ
  obtain ⟨F, _, _, hF, _⟩ := exists_gaussianSlice_schwartz_approximation hρ' hfs 0 0
  obtain ⟨u', U', hu', hU', hFu⟩ := hF 0 le_rfl 0
  have heu : u' = u := Lp.ext (hu'.trans hu.symm)
  obtain ⟨G, _, hG', hG₂⟩ := exists_source_schwartz_approximation ha hρ' hgs hv hU
  have hf₂ := (Lp.memLp u).ae_eq hu
  have hg₂ := (Lp.memLp v).ae_eq hv
  have hL : hf₂.toLp f₀ = u := Lp.ext (hf₂.coeFn_toLp.trans hu.symm)
  have hfm : Measurable f₀ := measurable_gaussianWeightedSlice (ρ - κ * t) hf x
  have hgm : Measurable g₀ := measurable_gaussianWeightedSlice (ρ - κ * t) hg x
  have hF' : Tendsto (fun n => (F n).toLp 2) atTop (𝓝 (hf₂.toLp f₀)) := by
    rw [hL, ← heu]
    exact tendsto_toLp_of_schwartz hu' hU' hFu
  change Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f₀ g₀ h)
    (𝓝[>] 0) (𝓝 (Γ u U (jH b z h)))
  rw [← hL]
  exact @tendsto_modifiedCutoffWeakCollision_eq_extension K s γ ρ κ T a b w z t
    hK hδ hκ hT₀ hT ht Γ hΓ f₀ g₀ hfm hgm hf₂ hg₂ U h hh F G hF' hG' hG₂

end KineticTheory.Boltzmann.AMUXY.ARMA
