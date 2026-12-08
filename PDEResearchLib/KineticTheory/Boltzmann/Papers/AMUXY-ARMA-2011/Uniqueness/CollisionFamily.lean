import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CollisionLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.MeasurableVelocity

/-! # The time-dependent continuous collision pairing -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

private theorem continuous_collision_eval {a b w z : ℝ}
    (Γ : L² →L[ℝ] Hᵣ a w →L[ℝ] Hᵣ b z →L[ℝ] ℝ) :
    Continuous (fun h : L² × Hᵣ a w × Hᵣ b z => Γ h.1 h.2.1 h.2.2) :=
  ((Γ.continuous.comp continuous_fst).clm_apply
    (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)

private theorem measurable_collision_eval {K : CollisionKernel 3}
    {s γ ρ κ T a b w z : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hδ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (Γ : Icc (0 : ℝ) T → L² →L[ℝ] Hᵣ a w →L[ℝ] Hᵣ b z →L[ℝ] ℝ)
    (hΓ : ∀ t (f g h : S), Γ t (f.toLp 2) (jH a w g) (jH b z h) =
      modifiedWeakCollision K ρ κ t f g h) (q : L² × Hᵣ a w × Hᵣ b z) :
    Measurable (fun t => Γ t q.1 q.2.1 q.2.2) := by
  let i := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)
  let j := Prod.map i (Prod.map (jH a w) (jH b z))
  have hi : DenseRange i := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hj : DenseRange j := hi.prodMap ((WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ
    a w).prodMap (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ b z))
  obtain ⟨r, hr, hlim⟩ := mem_closure_iff_seq_limit.mp (hj q)
  choose qn hqn using hr
  refine measurable_of_tendsto_metrizable (f := fun n t =>
    Γ t (r n).1 (r n).2.1 (r n).2.2) (fun n => ?_) (tendsto_pi_nhds.mpr fun t =>
      (continuous_collision_eval (Γ t)).continuousAt.tendsto.comp hlim)
  rw [← hqn n]
  change Measurable (fun t => Γ t ((qn n).1.toLp 2)
    (jH a w (qn n).2.1) (jH b z (qn n).2.2))
  simp_rw [hΓ]
  exact measurable_modifiedWeakCollision_time hK hδ hκ hT₀ hT _ _ _

theorem secondCountableTopology_realWeightedSobolev (a w : ℝ) :
    SecondCountableTopology (Hᵣ a w) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let E := (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ a w 2).trans
    (BesselPotentialSpace.besselLpₗᵢ V ℂ a 2)
  letI : SecondCountableTopology (WeightedBesselPotentialSpace V ℂ a w 2) :=
    E.isometry.isEmbedding.secondCountableTopology
  infer_instance

/-- The extensions of Lemma 4.7 can be chosen with a common bound and joint measurability
when evaluated at measurable time and strongly measurable velocity sections. -/
theorem exists_measurable_modifiedWeakCollision_extension
    {K : CollisionKernel 3} {s γ ρ κ T ℓ m : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ s) :
    let w := ℓ + max (γ + 2 * s) 0
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Γ : Icc (0 : ℝ) T → L² →L[ℝ] Hᵣ (s + m) w →L[ℝ] Hᵣ (s - m) (-ℓ)
      →L[ℝ] ℝ,
      (∀ t f g h, ‖Γ t f g h‖ ≤ C * ‖f‖ * ‖g‖ * ‖h‖) ∧
      (∀ t (f g h : S), Γ t (f.toLp 2) (jH (s + m) w g) (jH (s - m) (-ℓ) h) =
        modifiedWeakCollision K ρ κ t f g h) ∧
      ∀ {X : Type} [MeasurableSpace X] {μ : Measure X} {time : X → Icc (0 : ℝ) T}
        {f : X → L²} {g : X → Hᵣ (s + m) w} {h : X → Hᵣ (s - m) (-ℓ)},
        Measurable time → AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
        AEStronglyMeasurable h μ →
        AEStronglyMeasurable (fun x => Γ (time x) (f x) (g x) (h x)) μ := by
  intro w
  obtain ⟨C, hC, h⟩ := exists_uniform_modifiedWeakCollision_extension (ℓ := ℓ)
    hK hγ hκ hT₀ hT hm₀ hm₁
  let Γ (t : Icc (0 : ℝ) T) := (h t t.2).choose
  have hΓ (t : Icc (0 : ℝ) T) := (h t t.2).choose_spec
  refine ⟨C, hC, Γ, fun t => (hΓ t).1, fun t => (hΓ t).2, ?_⟩
  intro X _ μ time f g h ht hf hg hh
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : SecondCountableTopology (Hᵣ (s + m) w) := secondCountableTopology_realWeightedSobolev _ _
  letI : SecondCountableTopology (Hᵣ (s - m) (-ℓ)) :=
    secondCountableTopology_realWeightedSobolev _ _
  letI : MeasurableSpace L² := borel _
  letI : BorelSpace L² := ⟨rfl⟩
  letI : MeasurableSpace (Hᵣ (s + m) w) := borel _
  letI : BorelSpace (Hᵣ (s + m) w) := ⟨rfl⟩
  letI : MeasurableSpace (Hᵣ (s - m) (-ℓ)) := borel _
  letI : BorelSpace (Hᵣ (s - m) (-ℓ)) := ⟨rfl⟩
  have hδ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  have hm := measurable_uncurry_of_continuous_of_measurable (fun t => continuous_collision_eval
    (Γ t)) (measurable_collision_eval hK hδ hκ hT₀ hT Γ (fun t => (hΓ t).2))
  have ha := hf.aemeasurable.prodMk (hg.aemeasurable.prodMk hh.aemeasurable)
  exact (hm.comp_aemeasurable (ha.prodMk ht.aemeasurable)).aestronglyMeasurable

end KineticTheory.Boltzmann.AMUXY.ARMA
