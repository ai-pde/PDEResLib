import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.JetProduct
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollision

/-! # The spatial collision commutator in the completed weighted jets -/

open PDEResLib
open scoped NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

variable {m₀ : ℝ≥0}

/-- If `θ ≤ 1`, then `(f.interpolatedDerivativeCoeff hθ a n).toDistribution` equals `a.symbol n •
(phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none)).toDistribution`. -/
private theorem toDistribution_interpolatedDerivativeCoeff {s k θ : ℝ}
    (f : WeightedJet s m₀ k) (hθ : θ ≤ 1) (a : SpatialDerivative) (n : Λ) :
    (f.interpolatedDerivativeCoeff hθ a n).toDistribution = a.symbol n •
      (phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none)).toDistribution := by
  simp only [WeightedJet.interpolatedDerivativeCoeff,
    WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight]

/-- Assume `s ≤ t`, `w ≤ v`, and `u.toDistribution = z.toDistribution`. Then
`spatialCollisionWeakInclusion hst hwv u` equals `z`. -/
private theorem inclusion_eq_of_toDistribution_eq {s t w v : ℝ}
    (hst : s ≤ t) (hwv : w ≤ v) (u : H t v 2) (z : H s w 2)
    (h : u.toDistribution = z.toDistribution) :
    spatialCollisionWeakInclusion hst hwv u = z := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [toDistribution_spatialCollisionWeakInclusion, h]

/-- If `v = w`, then the norm of `spatialCollisionWeakInclusion le_rfl he.symm.le u` equals the
norm of `u`. -/
private theorem norm_inclusion_eq_of_weight_eq {s v w : ℝ} (he : v = w) (u : H s v 2) :
    ‖spatialCollisionWeakInclusion le_rfl he.symm.le u‖ = ‖u‖ := by
  subst w
  have h := inclusion_eq_of_toDistribution_eq (s := s) (w := v) le_rfl le_rfl u u rfl
  rw [h]

/-- The velocity coordinates in each Fourier summand of the collision
commutator. The second input is assigned its extra 2s of velocity weight. -/
def spatialCollisionJetModes {s γ k : ℝ} (hms : 4 * s < (m₀ : ℝ)) (hs : 0 < s)
    (a b c : SpatialDerivative) (f g h : WeightedJet s m₀ (k + γ / 2)) (p : Λ × Λ) :
    H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 ×
      H s (k - 2 * (m₀ : ℝ) + γ / 2 + 2 * s) 2 × H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 := by
  let θ := s / (m₀ : ℝ)
  have hm : 0 < (m₀ : ℝ) := by linarith
  have hθ : θ ≤ 1 := (div_le_iff₀ hm).mpr (by linarith)
  have hw₀ : interpolatedJetWeight m₀ (k + γ / 2) 0 = k - 2 * (m₀ : ℝ) + γ / 2 := by
    rw [interpolatedJetWeight_eq]
    ring
  have hwθ : interpolatedJetWeight m₀ (k + γ / 2) θ =
      k - 2 * (m₀ : ℝ) + γ / 2 + 2 * s := by
    rw [interpolatedJetWeight_eq]
    unfold θ
    field_simp
    ring
  exact ⟨spatialCollisionWeakInclusion le_rfl hw₀.symm.le
      (f.interpolatedDerivativeCoeff (θ := 0) (by norm_num) a p.1),
    spatialCollisionWeakInclusion le_rfl hwθ.symm.le (g.interpolatedDerivativeCoeff hθ b p.2),
    spatialCollisionWeakInclusion le_rfl hw₀.symm.le
      (h.interpolatedDerivativeCoeff (θ := 0) (by norm_num) c (p.1 + p.2))⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Proposition 3.4 on completed weighted jets, for one Leibniz term.
The absolutely convergent sum is the Fourier extension of the tested
collision pairing from finite sums with Schwartz velocity coefficients. -/
theorem exists_spatial_collision_jet_term_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : 𝓢(V, ℂ), Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∀ (a b c : SpatialDerivative), 0 < a.order → a.order + b.order = 2 → c.order = 2 →
        ∃ D : ℝ, 0 ≤ D ∧ ∀ (f g : WeightedJet 0 m₀ k)
          (f' g' h : WeightedJet s m₀ (k + γ / 2)),
          f.SameTopCoeffs f' → g.SameTopCoeffs g' →
          let F (p : Λ × Λ) :=
            let z := spatialCollisionJetModes (γ := γ) hm₀ hs₀ a b c f' g' h p
            Q z.1 z.2.1 z.2.2
          Summable (fun p => ‖F p‖) ∧
            ‖∑' p, F p‖ ≤ D * (‖f‖ * ‖g'‖ + ‖f'‖ * ‖g‖) * ‖h‖ := by
  intro w d e
  let k' := k + γ / 2
  let θ := s / (m₀ : ℝ)
  have hm : 0 < (m₀ : ℝ) := by linarith
  have hθ₀ : 0 ≤ θ := div_nonneg hs₀.le hm.le
  have hθ₁ : θ < 1 := (div_lt_iff₀ hm).mpr (by linarith)
  obtain ⟨A, hA, Q, hQ, hEq⟩ :=
    exists_weightedCollisionFourierTest_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨Q, hEq, fun a b c ha hab hc => ?_⟩
  obtain ⟨hsa, hsbθ, hsumθ⟩ := spatial_commutator_orders hm hm₀ ha hab
  have hsb : 0 ≤ 2 - (b.order : ℝ) := by
    have hb₂ : (b.order : ℝ) ≤ 2 := by exact_mod_cast b.order_le_two
    linarith
  have hsum : (3 : ℝ) / 2 < (2 - (a.order : ℝ)) + (2 - b.order) := by
    have he : (a.order : ℝ) + (b.order : ℝ) = 2 := by exact_mod_cast hab
    linarith
  obtain ⟨B, hB, hB'⟩ := exists_tsum_interpolated_jet_triple_le
    (m₀ := m₀) (s₁ := 0) (s₂ := s) (s₃ := s) (k₁ := k) (k₂ := k') (k₃ := k')
    (θ₁ := 0) (θ₂ := 0) le_rfl (by norm_num) le_rfl (by norm_num) a b c hc
    (by simpa using hsa) (by simpa using hsb) (by simpa using hsum)
  obtain ⟨E, hE, hE'⟩ := exists_tsum_interpolated_jet_triple_le
    (m₀ := m₀) (s₁ := 0) (s₂ := s) (s₃ := s) (k₁ := k) (k₂ := k') (k₃ := k')
    (θ₁ := 0) (θ₂ := θ) le_rfl (by norm_num) hθ₀ hθ₁ a b c hc
    (by simpa using hsa) hsbθ (by simpa using hsumθ)
  obtain ⟨R, hR, hR'⟩ := exists_tsum_interpolated_jet_triple_le
    (m₀ := m₀) (s₁ := s) (s₂ := 0) (s₃ := s) (k₁ := k') (k₂ := k) (k₃ := k')
    (θ₁ := 0) (θ₂ := 0) le_rfl (by norm_num) le_rfl (by norm_num) a b c hc
    (by simpa using hsa) (by simpa using hsb) (by simpa using hsum)
  refine ⟨A * (B + E + R), by positivity, fun f g f' g' h hf hg => ?_⟩
  let fw (n : Λ) := f.interpolatedDerivativeCoeff (θ := 0) (by norm_num) a n
  let gw (n : Λ) := g.interpolatedDerivativeCoeff (θ := 0) (by norm_num) b n
  let fs (n : Λ) := f'.interpolatedDerivativeCoeff (θ := 0) (by norm_num) a n
  let gs (n : Λ) := g'.interpolatedDerivativeCoeff (θ := 0) (by norm_num) b n
  let ge (n : Λ) := g'.interpolatedDerivativeCoeff hθ₁.le b n
  let ht (n : Λ) := h.interpolatedDerivativeCoeff (θ := 0) (by norm_num) c n
  let U₁ (p : Λ × Λ) := ‖fw p.1‖ * ‖gs p.2‖ * ‖ht (p.1 + p.2)‖
  let U₂ (p : Λ × Λ) := ‖fw p.1‖ * ‖ge p.2‖ * ‖ht (p.1 + p.2)‖
  let U₃ (p : Λ × Λ) := ‖fs p.1‖ * ‖gw p.2‖ * ‖ht (p.1 + p.2)‖
  let F (p : Λ × Λ) : ℂ :=
    let z := spatialCollisionJetModes (γ := γ) hm₀ hs₀ a b c f' g' h p
    Q z.1 z.2.1 z.2.2
  have hweak : interpolatedJetWeight m₀ k 0 = w := by
    rw [interpolatedJetWeight_eq, mul_zero, add_zero]
  have hstrong : interpolatedJetWeight m₀ k' 0 = d := by
    rw [interpolatedJetWeight_eq, mul_zero, add_zero]
    unfold k' d w
    ring
  have hextra : interpolatedJetWeight m₀ k' θ = e := by
    rw [interpolatedJetWeight_eq]
    unfold k' e d w θ
    field_simp
    ring
  have h₁ : Summable U₁ ∧ ∑' p, U₁ p ≤ B * ‖f‖ * ‖g'‖ * ‖h‖ := hB' f g' h
  have h₂ : Summable U₂ ∧ ∑' p, U₂ p ≤ E * ‖f‖ * ‖g'‖ * ‖h‖ := hE' f g' h
  have h₃ : Summable U₃ ∧ ∑' p, U₃ p ≤ R * ‖f'‖ * ‖g‖ * ‖h‖ := hR' f' g h
  have hpoint (p : Λ × Λ) : ‖F p‖ ≤ A * ((U₁ p + U₂ p) + U₃ p) := by
    let ff := spatialCollisionWeakInclusion le_rfl hstrong.symm.le (fs p.1)
    let gg := spatialCollisionWeakInclusion le_rfl hextra.symm.le (ge p.2)
    let hh := spatialCollisionWeakInclusion le_rfl hstrong.symm.le (ht (p.1 + p.2))
    have hbase := hQ ff gg hh
    have hfN : ‖ff‖ = ‖fs p.1‖ := norm_inclusion_eq_of_weight_eq hstrong _
    have hgN : ‖gg‖ = ‖ge p.2‖ := norm_inclusion_eq_of_weight_eq hextra _
    have hhN : ‖hh‖ = ‖ht (p.1 + p.2)‖ := norm_inclusion_eq_of_weight_eq hstrong _
    -- Rewrite the projected coordinates by uniqueness of the velocity distribution.
    have hfW : ‖spatialCollisionWeakInclusion hs₀.le (show w ≤ d by dsimp [d]; linarith) ff‖ =
        ‖fw p.1‖ := by
      let P := spatialCollisionWeakInclusion hs₀.le (show w ≤ d by dsimp [d]; linarith)
      have hx : P ff = spatialCollisionWeakInclusion le_rfl hweak.symm.le (fw p.1) := by
        apply WeightedBesselPotentialSpace.toDistribution_injective
        unfold P ff fs fw
        simp only [toDistribution_spatialCollisionWeakInclusion,
          toDistribution_interpolatedDerivativeCoeff, hf p.1]
      exact (congrArg norm hx).trans (norm_inclusion_eq_of_weight_eq hweak _)
    have hgW : ‖spatialCollisionWeakInclusion hs₀.le
        (show w ≤ e by dsimp [e, d]; linarith) gg‖ = ‖gw p.2‖ := by
      let P := spatialCollisionWeakInclusion hs₀.le (show w ≤ e by dsimp [e, d]; linarith)
      have hx : P gg = spatialCollisionWeakInclusion le_rfl hweak.symm.le (gw p.2) := by
        apply WeightedBesselPotentialSpace.toDistribution_injective
        unfold P gg ge gw
        simp only [toDistribution_spatialCollisionWeakInclusion,
          toDistribution_interpolatedDerivativeCoeff, hg p.2]
      exact (congrArg norm hx).trans (norm_inclusion_eq_of_weight_eq hweak _)
    have hgS : ‖spatialCollisionWeakInclusion le_rfl (show d ≤ e by dsimp [e]; linarith) gg‖ =
        ‖gs p.2‖ := by
      let P := spatialCollisionWeakInclusion (s := s) le_rfl (show d ≤ e by dsimp [e]; linarith)
      have hx : P gg = spatialCollisionWeakInclusion le_rfl hstrong.symm.le (gs p.2) := by
        apply WeightedBesselPotentialSpace.toDistribution_injective
        unfold P gg ge gs
        simp only [toDistribution_spatialCollisionWeakInclusion,
          toDistribution_interpolatedDerivativeCoeff]
      exact (congrArg norm hx).trans (norm_inclusion_eq_of_weight_eq hstrong _)
    change ‖Q ff gg hh‖ ≤ _
    change ‖Q ff gg hh‖ ≤ A * (‖spatialCollisionWeakInclusion hs₀.le _ ff‖ *
      (‖spatialCollisionWeakInclusion le_rfl _ gg‖ + ‖gg‖) +
        ‖ff‖ * ‖spatialCollisionWeakInclusion hs₀.le _ gg‖) * ‖hh‖ at hbase
    rw [hfW, hgW, hgS, hfN, hgN, hhN] at hbase
    exact hbase.trans_eq (by unfold U₁ U₂ U₃; ring)
  have hb := ((h₁.1.add h₂.1).add h₃.1).mul_left A
  have hF : Summable (fun p => ‖F p‖) := hb.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hF, (norm_tsum_le_tsum_norm hF).trans ((hF.tsum_le_tsum hpoint hb).trans ?_)⟩
  rw [tsum_mul_left, (h₁.1.add h₂.1).tsum_add h₃.1, h₁.1.tsum_add h₂.1]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁.2 h₂.2) h₃.2) hA).trans ?_
  have hnon : 0 ≤ A * (R * ‖f‖ * ‖g'‖ * ‖h‖ + (B + E) * ‖f'‖ * ‖g‖ * ‖h‖) :=
    by positivity
  nlinarith only [hnon]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The bound (3.26) on completed weighted jets for the local-existence
weight range. The sum has the three second-order Leibniz contributions.
The velocity form agrees with the weak collision on the real Schwartz core. -/
theorem exists_spatial_collision_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : 𝓢(V, ℂ), Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∀ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
        ∃ D : ℝ, 0 ≤ D ∧ ∀ (f g : WeightedJet 0 m₀ k)
          (f' g' h : WeightedJet s m₀ (k + γ / 2)),
          f.SameTopCoeffs f' → g.SameTopCoeffs g' →
          let a : SpatialDerivative := some (.inr ij)
          let i : SpatialDerivative := some (.inl ij.val.1)
          let j : SpatialDerivative := some (.inl ij.val.2)
          let L (b c : SpatialDerivative) (p : Λ × Λ) :=
            let z := spatialCollisionJetModes (γ := γ) hm₀ hs₀ b c a f' g' h p
            Q z.1 z.2.1 z.2.2
          let F (p : Λ × Λ) := (L a none p + L i j p) + L j i p
          Summable (fun p => ‖F p‖) ∧
            ‖∑' p, F p‖ ≤ D * (‖f‖ * ‖g'‖ + ‖f'‖ * ‖g‖) * ‖h‖ := by
  intro w d e
  obtain ⟨Q, hEq, hQ⟩ := exists_spatial_collision_jet_term_le
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ hw
  refine ⟨Q, hEq, fun ij => ?_⟩
  let a : SpatialDerivative := some (.inr ij)
  let i : SpatialDerivative := some (.inl ij.val.1)
  let j : SpatialDerivative := some (.inl ij.val.2)
  have ha : a.order = 2 := rfl
  have hi : i.order = 1 := rfl
  have hj : j.order = 1 := rfl
  obtain ⟨A, hA, h₁⟩ := hQ a none a (by omega) (by simpa only [ha]) ha
  obtain ⟨B, hB, h₂⟩ := hQ i j a (by omega) (by simp only [hi, hj]) ha
  obtain ⟨C, hC, h₃⟩ := hQ j i a (by omega) (by simp only [hi, hj]) ha
  refine ⟨A + B + C, by positivity, fun f g f' g' h hf hg => ?_⟩
  let L (b c : SpatialDerivative) (p : Λ × Λ) :=
    let z := spatialCollisionJetModes (γ := γ) hm₀ hs₀ b c a f' g' h p
    Q z.1 z.2.1 z.2.2
  let F (p : Λ × Λ) := (L a none p + L i j p) + L j i p
  obtain ⟨hs₁, hb₁⟩ := h₁ f g f' g' h hf hg
  obtain ⟨hs₂, hb₂⟩ := h₂ f g f' g' h hf hg
  obtain ⟨hs₃, hb₃⟩ := h₃ f g f' g' h hf hg
  have hsum : Summable (fun p => ‖L a none p‖ + ‖L i j p‖ + ‖L j i p‖) :=
    (hs₁.add hs₂).add hs₃
  have hF : Summable (fun p => ‖F p‖) := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine ⟨hF, ?_⟩
  change ‖∑' p, F p‖ ≤ _
  have htsum : (∑' p, F p) = (∑' p, L a none p) + (∑' p, L i j p) + ∑' p, L j i p :=
    ((hs₁.of_norm.hasSum.add hs₂.of_norm.hasSum).add hs₃.of_norm.hasSum).tsum_eq
  rw [htsum]
  refine (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hb₁ hb₂)) hb₃).trans_eq ?_)
  ring

set_option maxHeartbeats 800000 in
/-- On finitely supported Schwartz data the three collision slots are represented by the
corresponding velocity modes and the Fourier differentiation symbol. -/
private theorem spatialCollisionJetModes_ofSchwartz {s γ k : ℝ}
    (hm : 4 * s < (m₀ : ℝ)) (hs : 0 < s) (a b c : SpatialDerivative)
    {f g h : WeightedJet s m₀ (k + γ / 2)} {F G J : Λ → 𝓢(V, ℂ)}
    (hf : HasSchwartzTopCoeffs f F) (hg : HasSchwartzTopCoeffs g G)
    (hh : HasSchwartzTopCoeffs h J) (p : Λ × Λ) :
    let z := spatialCollisionJetModes (γ := γ) hm hs a b c f g h p
    z.1 = WeightedBesselPotentialSpace.ofSchwartz (a.symbol p.1 • F p.1) ∧
      z.2.1 = WeightedBesselPotentialSpace.ofSchwartz (b.symbol p.2 • G p.2) ∧
      z.2.2 = WeightedBesselPotentialSpace.ofSchwartz (c.symbol (p.1 + p.2) • J (p.1 + p.2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    apply WeightedBesselPotentialSpace.toDistribution_injective
  · simp only [spatialCollisionJetModes, toDistribution_spatialCollisionWeakInclusion,
      toDistribution_interpolatedDerivativeCoeff, hf p.1,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_smul]
  · simp only [spatialCollisionJetModes, toDistribution_spatialCollisionWeakInclusion,
      toDistribution_interpolatedDerivativeCoeff, hg p.2,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_smul]
  · simp only [spatialCollisionJetModes, toDistribution_spatialCollisionWeakInclusion,
      toDistribution_interpolatedDerivativeCoeff, hh (p.1 + p.2),
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_smul]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The completed-jet pairing agrees with the spatial commutator on
finite Fourier expansions with Schwartz velocity coefficients. -/
theorem tsum_spatialCollisionCommutator_eq_finite {K : CollisionKernel 3} {s γ k : ℝ}
    (hm : 4 * s < (m₀ : ℝ)) (hs : 0 < s)
    (Q : H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 →L[ℝ]
      H s (k - 2 * (m₀ : ℝ) + γ / 2 + 2 * s) 2 →L[ℝ]
        H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 →L[ℝ] ℂ)
    (hQ : ∀ f g h : 𝓢(V, ℂ), Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K (k - 2 * (m₀ : ℝ)) f g h)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2})
    (S₁ S₂ S₃ : Finset Λ) {F G J : Λ → 𝓢(V, ℂ)}
    (hF : ∀ n ∉ S₁, F n = 0) (hG : ∀ n ∉ S₂, G n = 0) (hJ : ∀ n ∉ S₃, J n = 0)
    {f g h : WeightedJet s m₀ (k + γ / 2)}
    (hf : HasSchwartzTopCoeffs f F) (hg : HasSchwartzTopCoeffs g G)
    (hh : HasSchwartzTopCoeffs h J) :
    let a : SpatialDerivative := some (.inr ij)
    let i : SpatialDerivative := some (.inl ij.val.1)
    let j : SpatialDerivative := some (.inl ij.val.2)
    let L (b c : SpatialDerivative) (p : Λ × Λ) :=
      let z := spatialCollisionJetModes (γ := γ) hm hs b c a f g h p
      Q z.1 z.2.1 z.2.2
    (∑' p, ((L a none p + L i j p) + L j i p)) =
      finiteWeightedSpatialCommutator K (k - 2 * (m₀ : ℝ)) ij S₁ S₂ S₃ F G J := by
  classical
  intro a i j L
  have he (b c : SpatialDerivative) (p : Λ × Λ) :
      L b c p = weightedCollisionFourierTest K (k - 2 * (m₀ : ℝ))
        (b.symbol p.1 • F p.1) (c.symbol p.2 • G p.2) (a.symbol (p.1 + p.2) • J (p.1 + p.2)) := by
    obtain ⟨h₁, h₂, h₃⟩ := spatialCollisionJetModes_ofSchwartz hm hs b c a hf hg hh p
    unfold L
    dsimp only
    rw [h₁, h₂, h₃, hQ]
  let T := (S₁ ×ˢ S₂).filter fun p : Λ × Λ => p.1 + p.2 ∈ S₃
  let M (p : Λ × Λ) := (L a none p + L i j p) + L j i p
  change (∑' p, M p) = _
  have hzero (w : ℝ) : (WeightedBesselPotentialSpace.ofSchwartz (0 : 𝓢(V, ℂ)) :
      H s w 2) = 0 := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_zero,
      WeightedBesselPotentialSpace.toDistribution_zero]
  rw [tsum_eq_sum (s := T) (f := M)]
  · have hnone (n : Λ) : SpatialDerivative.symbol none n = 1 := rfl
    simp only [M, T, Finset.sum_filter, Finset.sum_product, he, finiteWeightedSpatialCommutator,
      hnone, one_smul, a, i, j]
  · intro p hp
    by_cases h₁ : p.1 ∈ S₁
    · by_cases h₂ : p.2 ∈ S₂
      · have h₃ : p.1 + p.2 ∉ S₃ :=
          fun h₃ => hp (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, h₃⟩)
        simp only [M, he, hJ _ h₃, smul_zero, ← hQ, hzero,
          map_zero, add_zero]
      · simp only [M, he, hG _ h₂, smul_zero, ← hQ, hzero,
          map_zero, zero_apply, add_zero]
    · simp only [M, he, hF _ h₁, smul_zero, ← hQ, hzero,
        map_zero, zero_apply, add_zero]

end KineticTheory.Boltzmann.AMSY

namespace KineticTheory.Boltzmann.AMSY

open PDEResLib NonCutoff
open scoped NNReal SchwartzMap

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

set_option synthInstance.maxHeartbeats 120000 in
/-- The contraction coefficient included at the velocity weight used in the collision pairing. -/
private def contractionCoeff {s k w : ℝ} {m₀ : ℝ≥0}
    (hw : w = k - 2 * (m₀ : ℝ)) (a : SpatialDerivative)
    (f : WeightedJet s m₀ k) (n : Λ) : H s w 2 :=
  spatialCollisionWeakInclusion le_rfl
    (by rw [interpolatedJetWeight_eq, hw, mul_zero, add_zero])
    (f.interpolatedDerivativeCoeff (θ := 0) (by norm_num) a n)

/-- The contraction coefficient and the interpolated derivative coefficient at parameter zero have
the same norm. -/
private theorem norm_contractionCoeff {s k w : ℝ} {m₀ : ℝ≥0}
    (hw : w = k - 2 * (m₀ : ℝ)) (a : SpatialDerivative)
    (f : WeightedJet s m₀ k) (n : Λ) :
    ‖contractionCoeff hw a f n‖ =
      ‖f.interpolatedDerivativeCoeff (θ := 0) (by norm_num) a n‖ := by
  apply norm_inclusion_eq_of_weight_eq
  rw [interpolatedJetWeight_eq, hw, mul_zero, add_zero]

set_option synthInstance.maxHeartbeats 120000 in
/-- Assume `0 ≤ s`, `w ≤ v`, `w = k - 2 * (m₀ : ℝ)`, `v = k' - 2 * (m₀ : ℝ)`, and `f.SameTopCoeffs
F`. Then `spatialCollisionWeakInclusion hs hvw (contractionCoeff hv a F n)` equals
`contractionCoeff hw a f n`. -/
private theorem contractionCoeff_inclusion_eq {s k k' w v : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hvw : w ≤ v)
    (hw : w = k - 2 * (m₀ : ℝ)) (hv : v = k' - 2 * (m₀ : ℝ))
    (a : SpatialDerivative) (f : WeightedJet 0 m₀ k) (F : WeightedJet s m₀ k')
    (hF : f.SameTopCoeffs F) (n : Λ) :
    spatialCollisionWeakInclusion hs hvw (contractionCoeff hv a F n) =
      contractionCoeff hw a f n := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simp only [contractionCoeff, toDistribution_spatialCollisionWeakInclusion,
    toDistribution_interpolatedDerivativeCoeff, hF n]

/-- Assume `0 ≤ A`, `0 ≤ C`, `U` is summable, `Z` is summable, `(∑' p, U p) ≤ M`, `(∑' p, Z p) ≤
N`, and `∀ p, ‖P p‖ ≤ A * (C * U p + Z p)`. Then the map `fun p => ‖P p‖` is summable and the norm
of `∑' p, P p` is bounded above by `A * (C * M + N)`. -/
private theorem bound_contraction_pair_sum {P : Λ × Λ → ℂ} {U Z : Λ × Λ → ℝ}
    {A C M N : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hU : Summable U) (hV : Summable Z) (hu : (∑' p, U p) ≤ M) (hv : (∑' p, Z p) ≤ N)
    (hP : ∀ p, ‖P p‖ ≤ A * (C * U p + Z p)) :
    Summable (fun p => ‖P p‖) ∧ ‖∑' p, P p‖ ≤ A * (C * M + N) := by
  have hs := ((hU.mul_left C).add hV).mul_left A
  have hp := hs.of_nonneg_of_le (fun p => norm_nonneg (P p)) hP
  refine ⟨hp, (norm_tsum_le_tsum_norm hp).trans ((hp.tsum_le_tsum hP hs).trans ?_)⟩
  rw [tsum_mul_left, (hU.mul_left C).tsum_add hV, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu hC) hv) hA

set_option synthInstance.maxHeartbeats 150000 in
/-- Fourier coefficient of one contraction term tested against a
second derivative at the lower weight of (7.21). -/
def secondIterationCollisionTerm {s γ k : ℝ} {m₀ : ℝ≥0}
    (Q : let w := k - 2 * (m₀ : ℝ)
      H s (w + γ / 2) 2 →L[ℝ] H s (w + γ / 2 + 2 * s) 2 →L[ℝ] H s (w + γ / 2) 2 →L[ℝ] ℂ)
    (a b c : SpatialDerivative)
    (F : WeightedJet s m₀ (k + γ / 2)) (G : WeightedJet s m₀ (k + γ / 2 + 2 * s))
    (h : WeightedJet s m₀ (k + γ / 2)) (p : Λ × Λ) : ℂ :=
  let d := k - 2 * (m₀ : ℝ) + γ / 2
  let hd : d = k + γ / 2 - 2 * (m₀ : ℝ) := by unfold d; ring
  let he : d + 2 * s = k + γ / 2 + 2 * s - 2 * (m₀ : ℝ) := by unfold d; ring
  Q (contractionCoeff hd a F p.1) (contractionCoeff he b G p.2)
    (contractionCoeff hd c h (p.1 + p.2))

/-- Assume `0 ≤ A`, `0 ≤ x`, `0 ≤ z`, and `D ≤ C * y`. Then `A * (x * (D + y) + R) * z` is bounded
above by `A * ((C + 1) * (x * y * z) + R * z)`. -/
private theorem second_iteration_profile_arithmetic {A C x y z R D : ℝ}
    (hA : 0 ≤ A) (hx : 0 ≤ x) (hz : 0 ≤ z) (hD : D ≤ C * y) :
    A * (x * (D + y) + R) * z ≤ A * ((C + 1) * (x * y * z) + R * z) := by
  calc
    _ ≤ A * (x * (C * y + y) + R) * z := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The second-derivative estimate (7.22) before integration in time.
The stronger weight on the second input supplies the extra 2s directly,
including the Leibniz term with both derivatives on that input. -/
theorem exists_secondIterationCollisionTerm_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : 𝓢(V, ℂ), Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∀ (a b c : SpatialDerivative), a.order + b.order = 2 → c.order = 2 →
        ∃ D : ℝ, 0 ≤ D ∧ ∀ (f g : WeightedJet 0 m₀ k)
          (F : WeightedJet s m₀ (k + γ / 2)) (G : WeightedJet s m₀ (k + γ / 2 + 2 * s))
          (h : WeightedJet s m₀ (k + γ / 2)),
          f.SameTopCoeffs F → g.SameTopCoeffs G →
          let P := secondIterationCollisionTerm Q a b c F G h
          Summable (fun p => ‖P p‖) ∧ ‖∑' p, P p‖ ≤ D * (‖f‖ * ‖G‖ + ‖F‖ * ‖g‖) * ‖h‖ := by
  intro w d e
  obtain ⟨A, hA, Q, hQ, hSchwartz⟩ :=
    exists_weightedCollisionFourierTest_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  let L : H s e 2 →L[ℂ] H s d 2 := spatialCollisionWeakInclusion le_rfl (by dsimp [e]; linarith)
  refine ⟨Q, hSchwartz, fun a b c hab hc => ?_⟩
  have hsa : 0 ≤ 2 - (a.order : ℝ) := sub_nonneg.mpr (by exact_mod_cast a.order_le_two)
  have hsb : 0 ≤ 2 - (b.order : ℝ) := sub_nonneg.mpr (by exact_mod_cast b.order_le_two)
  have hsum : (3 : ℝ) / 2 < (2 - (a.order : ℝ)) + (2 - b.order) := by
    have he : (a.order : ℝ) + (b.order : ℝ) = 2 := by exact_mod_cast hab
    linarith
  obtain ⟨B, hB, hB'⟩ := exists_tsum_interpolated_jet_triple_le
    (m₀ := m₀) (s₁ := 0) (s₂ := s) (s₃ := s) (k₁ := k) (k₂ := k + γ / 2 + 2 * s)
    (k₃ := k + γ / 2) (θ₁ := 0) (θ₂ := 0) le_rfl (by norm_num) le_rfl (by norm_num)
    a b c hc (by simpa using hsa) (by simpa using hsb) (by simpa using hsum)
  obtain ⟨R, hR, hR'⟩ := exists_tsum_interpolated_jet_triple_le
    (m₀ := m₀) (s₁ := s) (s₂ := 0) (s₃ := s) (k₁ := k + γ / 2) (k₂ := k)
    (k₃ := k + γ / 2) (θ₁ := 0) (θ₂ := 0) le_rfl (by norm_num) le_rfl (by norm_num)
    a b c hc (by simpa using hsa) (by simpa using hsb) (by simpa using hsum)
  let C₀ := ‖L‖ + 1
  refine ⟨A * (C₀ * B + R), by positivity, fun f g F G h hf hg => ?_⟩
  have hd : d = k + γ / 2 - 2 * (m₀ : ℝ) := by unfold d w; ring
  have he : e = k + γ / 2 + 2 * s - 2 * (m₀ : ℝ) := by unfold e d w; ring
  let U (p : Λ × Λ) :=
    ‖contractionCoeff rfl a f p.1‖ * ‖contractionCoeff he b G p.2‖ *
      ‖contractionCoeff hd c h (p.1 + p.2)‖
  let Z (p : Λ × Λ) :=
    ‖contractionCoeff hd a F p.1‖ * ‖contractionCoeff rfl b g p.2‖ *
      ‖contractionCoeff hd c h (p.1 + p.2)‖
  have hU : Summable U ∧ ∑' p, U p ≤ B * ‖f‖ * ‖G‖ * ‖h‖ := by
    simpa only [U, norm_contractionCoeff] using hB' f G h
  have hV : Summable Z ∧ ∑' p, Z p ≤ R * ‖F‖ * ‖g‖ * ‖h‖ := by
    simpa only [Z, norm_contractionCoeff] using hR' F g h
  have hP (p : Λ × Λ) : ‖secondIterationCollisionTerm Q a b c F G h p‖ ≤
      A * (C₀ * U p + Z p) := by
    let x := contractionCoeff hd a F p.1
    let y := contractionCoeff he b G p.2
    let z := contractionCoeff hd c h (p.1 + p.2)
    have hx := contractionCoeff_inclusion_eq hs₀.le
      (show w ≤ d by dsimp [d]; linarith) rfl hd a f F hf p.1
    have hy := contractionCoeff_inclusion_eq hs₀.le
      (show w ≤ e by dsimp [d, e]; linarith) rfl he b g G hg p.2
    have hbase := hQ x y z
    change ‖Q x y z‖ ≤ A * (‖_‖ * (‖L y‖ + ‖y‖) + ‖x‖ * ‖_‖) * ‖z‖ at hbase
    dsimp only [x, y] at hbase
    rw [hx, hy] at hbase
    exact hbase.trans (second_iteration_profile_arithmetic hA (norm_nonneg _)
      (norm_nonneg z) (L.le_opNorm y))
  obtain ⟨hPi, hp⟩ := bound_contraction_pair_sum hA (by positivity : 0 ≤ C₀)
    hU.1 hV.1 hU.2 hV.2 hP
  refine ⟨hPi, hp.trans ?_⟩
  have hz : 0 ≤ A * (C₀ * B * ‖F‖ * ‖g‖ * ‖h‖ + R * ‖f‖ * ‖G‖ * ‖h‖) := by positivity
  nlinarith only [hz]

end KineticTheory.Boltzmann.AMSY
