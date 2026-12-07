import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.LowerInstance

/-! # Lower uniqueness data on the local solution class -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)
/-- The space of square-integrable functions `Lp (WeightedBesselPotentialSpace.realSubmodule (Vel
3) s w) 2 μ`. -/
local notation "V₋[" s "," w "]" => Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s w) 2 μ
/-- The space of square-integrable functions `Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ`. -/
local notation "H₋" => Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The local solution's boundedness, realness and positivity give the
background hypothesis of the lower-weight uniqueness triple. -/
theorem IsLocalSolution.ae_lower_background_le {K : CollisionKernel 3}
    {s γ k T ρ ε A : ℝ} {m₀ : ℝ≥0}
    {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (hloc : IsLocalSolution K s γ T ρ f₀ f)
    (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hε : A * ρ ≤ ε) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (f t).IsReal ∧ (f t).HasNonnegativeDensity ∧ A * ‖f t‖ ≤ ε := by
  let ν := volume.restrict (Ioo 0 T)
  have hR : ∀ᵐ t ∂ν, ‖f t‖ ≤ ρ := by
    have hEss : ∀ᵐ t ∂ν, ‖f t‖ₑ ≤ eLpNormEssSup f ν := ae_le_eLpNormEssSup
    filter_upwards [hEss] with t ht
    have hb : eLpNormEssSup f ν ≤ ENNReal.ofReal ρ := hloc.bounded
    simpa only [toReal_enorm, ENNReal.toReal_ofReal hρ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans hb)
  filter_upwards [hloc.weak.2.1, hloc.nonnegative, hR] with t hr hn hsmall
  exact ⟨hr, hn, (mul_le_mul_of_nonneg_left hsmall hA).trans hε⟩

set_option maxHeartbeats 980000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- At all sufficiently large upper weights, a local background with small
radius supplies the unshifted lower uniqueness triple at one fixed weight. -/
theorem exists_amsy_lower_triple_of_local {K : CollisionKernel 3} {s γ k a c C : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hk₁ : 34 + 2 * (m₀ : ℝ) ≤ k) :
    let w : ℝ := 30
    let d := w + γ / 2
    let hd : d ≤ k - 2 * (m₀ : ℝ) := by dsimp [d, w]; linarith
    let he : d + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none :=
      (show d + 2 * s ≤ k + γ / 2 - 2 * (m₀ : ℝ) by dsimp [d, w]; linarith).trans
        (commonWeight_le m₀ (k + γ / 2) none)
    let hw : w ≤ derivativeWeight m₀ k none :=
      (show w ≤ k - 2 * (m₀ : ℝ) by dsimp [w]; linarith).trans (commonWeight_le m₀ k none)
    let hk₀ : 0 ≤ k - 2 * (m₀ : ℝ) := by linarith
    let htr (i : Fin 3) : w + 1 ≤ derivativeWeight m₀ k (some (.inl i)) :=
      (show w + 1 ≤ k - 2 * m₀ by dsimp [w]; linarith).trans (commonWeight_le m₀ k _)
    let hr : d ≤ derivativeWeight m₀ (k + γ / 2) none :=
      (show d ≤ d + 2 * s by linarith).trans he
    let H := phaseSignGelfandBetween μ hs.le (show w ≤ d by dsimp [d]; linarith)
    ∃ (δ : ℝ) (Q : RealWeightedCollisionForm K s γ w), 0 < δ ∧
      ∀ {T ρ : ℝ} (R : ℕ) {M : ℝ}, 0 ≤ M → 0 ≤ ρ → ρ ≤ δ →
      ∀ {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k},
        IsLocalSolution K s γ T ρ f₀ f →
        ∃ P : WeakerTriple W[s, γ, m₀, k] V₋[s, d] H₋ T,
          P.incW = forwardLowerInclusion hr ∧ P.inc = H.ι ∧
          P.skewForm = forwardLowerSkew hs.le hγ.le htr ∧
          P.gardingForm = fun t => forwardLowerCollision hs.le hγ.le Q hd he hw hk₀ R M (f t) := by
  intro w d hd he hw hk₀ htr hr H
  have hw₀ : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w := by
    have hm : max (4 + γ) (3 + γ + 2 * s) < (10 : ℝ) :=
      max_lt_iff.mpr ⟨by linarith, by linarith⟩
    dsimp [w]
    linarith
  have hweight : (24 : ℝ) ≤ w - (3 + γ) / 2 := by dsimp [w]; linarith
  have he₀ : w + γ / 2 + 2 * s ≤ k + γ / 2 - 2 * (m₀ : ℝ) := by dsimp [w]; linarith
  let make := @exists_continuous_collision_coercive_weightedL2 K s γ w a c C B
    hK hfwd hk hkin hs hs₁ hγ hγ₁ ha hc hC hang hw₀
  obtain ⟨Q⟩ := make
  let lower := @exists_forwardWeakerTriple K s γ k w B m₀
    hK hfwd hk hkin hs hs₁ hγ hγ₁ hw₀ hweight hd he₀ hk₀ htr Q
  obtain ⟨ε, hε, hlower⟩ := lower
  let A := lowerBackgroundBound 0 hd
  have hA : 0 < A := lowerBackgroundBound_pos 0 hd
  refine ⟨ε / A, Q.Q, div_pos hε hA, ?_⟩
  intro T ρ R M hM hρ hρδ f₀ f hLoc
  have hsmall : A * ρ ≤ ε := (mul_comm A ρ).le.trans ((le_div_iff₀ hA).mp hρδ)
  let hLocal := hLoc.ae_lower_background_le hρ hA.le hsmall
  exact hlower R hM f hLoc.weak.1 hLocal

end KineticTheory.Boltzmann.AMSY
