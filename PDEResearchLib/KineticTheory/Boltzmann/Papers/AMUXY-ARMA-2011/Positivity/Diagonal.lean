import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.ExtensionSign
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.FrozenParticleDiagonal

/-! # Section 5 diagonal bounds on the sign-part Sobolev domain -/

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

local notation "q" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)

private theorem exists_schwartz_background_approximation {a : ℝ} (ha : 0 ≤ a)
    {u : L²} {B : Hᵣ a 0}
    (hB : B.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ))) :
    ∃ F : ℕ → S, Tendsto (fun n => (F n).toLp 2 volume) atTop (𝓝 u) ∧
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - (u : V → ℝ)) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖(BesselPotentialSpace.ofSchwartz
        ((F n).postcompCLM Complex.ofRealCLM) : BesselPotentialSpace V ℂ a 2)‖)
        atTop (𝓝 ‖B‖) := by
  let B₀ := velocitySobolevInclusion ha le_rfl B
  have hB₀ := toDistribution_velocitySobolevInclusion ha le_rfl B
  obtain ⟨F, hF⟩ := exists_schwartz_approximation_of_weightedSobolev B
  have hF₀ := hF 0 ha 0 le_rfl B₀ hB₀
  have hu' : (u : V → ℝ) =ᵐ[volume] u := Filter.EventuallyEq.rfl
  have hFL := tendsto_toLp_of_schwartz hu' (hB₀.trans hB) hF₀
  have hF₂ := tendsto_eLpNorm_weighted_schwartz_sub le_rfl hu' (hB₀.trans hB) hF₀
  simp only [Real.rpow_zero, one_mul] at hF₂
  refine ⟨F, hFL, hF₂, ?_⟩
  show Tendsto (fun n => ‖(BesselPotentialSpace.ofSchwartz
      ((F n).postcompCLM Complex.ofRealCLM) : BesselPotentialSpace V ℂ a 2)‖)
      atTop (𝓝 ‖B‖)
  refine (hF _ le_rfl 0 le_rfl B rfl).norm.congr fun n => ?_
  rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
    WeightedBesselPotentialSpace.norm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  congr 2
  ext x
  simp [bracketWeight_zero]

private theorem tendsto_trilinear_apply {D E H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (B : D →L[ℝ] E →L[ℝ] H →L[ℝ] ℝ)
    {f : ℕ → D} {g : ℕ → E} {h : ℕ → H} {x : D} {y : E} {z : H}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) (hh : Tendsto h atTop (𝓝 z)) :
    Tendsto (fun n => B (f n) (g n) (h n)) atTop (𝓝 (B x y z)) := by
  have hc : Continuous (fun p : D × E × H => B p.1 p.2.1 p.2.2) :=
    ((B.continuous.comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
  let eval (p : D × E × H) := B p.1 p.2.1 p.2.2
  let seq (n : ℕ) := (f n, g n, h n)
  have he : Tendsto eval (𝓝 (x, y, z)) (𝓝 (B x y z)) := hc.tendsto (x, y, z)
  have hseq : Tendsto seq atTop (𝓝 (x, y, z)) := hf.prodMk_nhds (hg.prodMk_nhds hh)
  change Tendsto (eval ∘ seq) atTop (𝓝 (B x y z))
  exact he.comp hseq

private theorem exists_schwartz_diagonal_approximation
    {K : CollisionKernel 3} {s γ ρ κ t s' w z W : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hss' : s' ≤ s) (hw : w ≤ W) (hz : z ≤ W)
    (hD : s + γ / 2 ≤ W)
    (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s z h) =
        modifiedWeakCollision K ρ κ t f g h)
    {F : ℕ → S} {u v : L²} (hFL : Tendsto (fun n => (F n).toLp 2 volume) atTop (𝓝 u))
    (G : Hᵣ s W) {g : V → ℝ} (hg : Measurable g) (hv : (v : V → ℝ) =ᵐ[volume] g)
    (hG : G.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ))) :
    let hD' : γ / 2 ≤ W := by linarith [hK.s_pos]
    ∃ H : ℕ → S, nonIsotropicEnergy K g ≠ ⊤ ∧
      Tendsto (fun n => nonIsotropicEnergy K ((H n : V → ℝ) - g)) atTop (𝓝 0) ∧
      Tendsto (fun n => modifiedWeakCollision K ρ κ t (F n) (H n) (H n))
        atTop (𝓝 (Γ u (velocitySobolevInclusion le_rfl hw G)
          (velocitySobolevInclusion le_rfl hz G))) ∧
      Tendsto (fun n => (weightedVelocityEnergy (γ + 2 * s) (H n)).toReal) atTop
        (𝓝 (weightedVelocityEnergy (γ + 2 * s) g).toReal) ∧
      Tendsto (fun n => ‖(WeightedBesselPotentialSpace.ofSchwartz
        ((H n).postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ ^ 2)
        atTop (𝓝 (‖velocitySobolevInclusion hss' hD' G‖ ^ 2)) := by
  intro hD'
  let ι := {h : S // HasCompactSupport (h : V → ℝ)}
  let core (h : ι) := h.1
  have hE : (γ + 2 * s) / 2 ≤ W := by linarith
  obtain ⟨j, hJ, hFin, hDlim, hM⟩ :=
    exists_approximation_of_compact_family hK hD hE core (denseRange_compactVelocitySobolev s W)
      hg hv G hG
  let H (n : ℕ) := core (j n)
  let Lw := velocitySobolevInclusion (a := s) le_rfl hw
  let Lz := velocitySobolevInclusion (a := s) le_rfl hz
  have hHw := hJ hw (toDistribution_velocitySobolevInclusion le_rfl hw G)
  have hHz := hJ hz (toDistribution_velocitySobolevInclusion le_rfl hz G)
  have hq : Tendsto (fun n => modifiedWeakCollision K ρ κ t (F n) (H n) (H n)) atTop
      (𝓝 (Γ u (Lw G) (Lz G))) :=
    (tendsto_trilinear_apply Γ hFL hHw hHz).congr (fun n => hΓ (F n) (H n) (H n))
  let L' := velocitySobolevInclusion hss' hD'
  have hHL : Tendsto (fun n => jH s' (γ / 2) (H n)) atTop (𝓝 (L' G)) :=
    ((L'.continuous.tendsto G).comp (hJ le_rfl rfl)).congr fun n =>
      velocitySobolevInclusion_ofRealSchwartz hss' hD' (H n)
  have ha := hHL.norm.pow 2
  simp only [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ] at ha
  exact ⟨H, hFin, hDlim, hq, hM, ha⟩

private theorem diagonal_remainder_le_moment {γ D C N B a w Q : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hB : 0 ≤ B) (hD : 0 ≤ D) (hw : 0 ≤ w)
    (hDiag : Q ≤ -(1 / 4 : ℝ) * D +
      C * (if -(3 / 2 : ℝ) < γ then N * w else min (N * (a + w)) (B * w))) :
    Q ≤ C * (N + B) * w := by
  have hR : (if -(3 / 2 : ℝ) < γ then N * w else min (N * (a + w)) (B * w)) ≤
      (N + B) * w := by
    split_ifs
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hw
    · exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hN) hw)
  have hZ : -(1 / 4 : ℝ) * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) hD
  exact hDiag.trans
    ((add_le_add hZ (mul_le_mul_of_nonneg_left hR hC)).trans_eq (by rw [zero_add, mul_assoc]))

private theorem transfer_diagonal_le_moment
    {K : CollisionKernel 3} {s γ ρ κ s' w z W : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hs' : 0 < s') (hss' : s' ≤ s)
    (hw : w ≤ W) (hz : z ≤ W) (hD : s + γ / 2 ≤ W) {C t : ℝ}
    (hC : 0 ≤ C)
    (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s z h) =
        modifiedWeakCollision K ρ κ t f g h)
    (u : L²) (B : Hᵣ (2 * s') 0)
    (hB : B.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    {g : V → ℝ} {v : L²} (G : Hᵣ s W) (hg : Measurable g) (hv : (v : V → ℝ) =ᵐ[volume] g)
    (hG : G.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    (hBound : ∀ (F H : ℕ → S) (Q M a b : ℝ),
      nonIsotropicEnergy K g ≠ ⊤ →
      Tendsto (fun n => eLpNorm ((F n : V → ℝ) - (u : V → ℝ)) 2 volume) atTop (𝓝 0) →
      Tendsto (fun n => nonIsotropicEnergy K ((H n : V → ℝ) - g)) atTop (𝓝 0) →
      Tendsto (fun n => modifiedWeakCollision K ρ κ t (F n) (H n) (H n)) atTop (𝓝 Q) →
      Tendsto (fun n => (weightedVelocityEnergy (γ + 2 * s) (H n)).toReal) atTop (𝓝 M) →
      Tendsto (fun n => ‖(WeightedBesselPotentialSpace.ofSchwartz
        ((H n).postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace V ℂ s' (γ / 2) 2)‖ ^ 2) atTop (𝓝 a) →
      Tendsto (fun n => ‖(BesselPotentialSpace.ofSchwartz ((F n).postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ (2 * s') 2)‖) atTop (𝓝 b) →
      Q ≤ -(1 / 4 : ℝ) *
        (collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |u v|) g).toReal +
        C * (if -(3 / 2 : ℝ) < γ then ‖u‖ * M else min (‖u‖ * (a + M)) (b * M))) :
    Γ u (velocitySobolevInclusion le_rfl hw G) (velocitySobolevInclusion le_rfl hz G) ≤
      C * (‖u‖ + ‖B‖) * (weightedVelocityEnergy (γ + 2 * s) g).toReal := by
  obtain ⟨F, hFL, hF₂, hFB⟩ := exists_schwartz_background_approximation (by positivity) hB
  obtain ⟨H, hFin, hDlim, hq, hM, ha⟩ := exists_schwartz_diagonal_approximation
    hK hss' hw hz hD Γ hΓ hFL G hg hv hG
  exact diagonal_remainder_le_moment hC (norm_nonneg u) (norm_nonneg B) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (hBound F H _ _ _ _ hFin hF₂ hDlim hq hM ha hFB)

/-- The background-order bound of Lemma 4.6 on the weighted form domain. -/
theorem exists_modified_diagonal_le_weighted_moment
    {K : CollisionKernel 3} {s γ ρ κ T s' w z W : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') (hw : w ≤ W) (hz : z ≤ W)
    (hD : s + γ / 2 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T,
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
      (∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s z h) =
        modifiedWeakCollision K ρ κ t f g h) →
      ∀ (u : L²) (B : Hᵣ (2 * s') 0), 0 ≤ᵐ[volume] (u : V → ℝ) →
      B.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) →
      ∀ {g : V → ℝ} {v : L²} (G : Hᵣ s W), Measurable g → (v : V → ℝ) =ᵐ[volume] g →
      G.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) →
      Γ u (velocitySobolevInclusion le_rfl hw G) (velocitySobolevInclusion le_rfl hz G) ≤
        C * (‖u‖ + ‖B‖) * (weightedVelocityEnergy (γ + 2 * s) g).toReal := by
  obtain ⟨C, hC, hBound⟩ := exists_modified_diagonal_le_of_strong_approximation
    hK hκ hT₀ hT hs' hss' hs'₃ hβ'
  refine ⟨C, hC, ?_⟩
  intro t ht Γ hΓ u B hu hB g v G hg hv hG
  apply transfer_diagonal_le_moment hK hs' hss'.le hw hz hD hC Γ hΓ u B hB G hg hv hG
  intro F H Q M a b hFin hF hH hQ hM ha hb
  exact hBound t ht (Lp.stronglyMeasurable u).measurable hg (Lp.memLp u) hu hFin
    F H Q M a b hF hH hQ hM ha hb

/-- The frozen perturbative coercive diagonal on the same weighted form domain. -/
theorem exists_frozen_diagonal_le_weighted
    {K : CollisionKernel 3} {s γ T w z W : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hT : 0 ≤ T) (hw : w ≤ W) (hz : z ≤ W)
    (hD : s + γ / 2 ≤ W) (hW : 0 ≤ W) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ t ∈ Icc 0 T,
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
      (∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s z h) =
        modifiedWeakCollision K (1 / 4) 0 t f g h) →
      ∀ (u : L²), ‖u - (frozenMaxwellianScale • q).toLp 2 volume‖ ≤ ε →
      ∀ {g : V → ℝ} {v : L²} (G : Hᵣ s W), Measurable g → (v : V → ℝ) =ᵐ[volume] g →
      G.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) →
      Γ u (velocitySobolevInclusion le_rfl hw G) (velocitySobolevInclusion le_rfl hz G) ≤
        -(1 / 40 : ℝ) * (nonIsotropicEnergy K g).toReal +
          C * (weightedVelocityEnergy 0 g).toReal := by
  obtain ⟨ε, C, hε, hC, hBound⟩ := exists_frozenPerturbativeDiagonal_le (w := w) (z := z) hK hγ hT
  refine ⟨ε, C, hε, hC, ?_⟩
  intro t ht Γ hΓ u hu g v G hg hv hG
  let ι := {h : S // HasCompactSupport (h : V → ℝ)}
  let core (h : ι) := h.1
  exact modifiedDiagonal_le_of_compact_family hK hw hz hD (by simpa only [zero_div] using hW)
    core (denseRange_compactVelocitySobolev s W) (Γ u)
    (fun i => by simpa only [neg_div] using hBound t ht Γ hΓ u hu (core i))
    hg hv G _ _ hG (toDistribution_velocitySobolevInclusion le_rfl hw G)
    (toDistribution_velocitySobolevInclusion le_rfl hz G)

end KineticTheory.Boltzmann.AMUXY.ARMA
