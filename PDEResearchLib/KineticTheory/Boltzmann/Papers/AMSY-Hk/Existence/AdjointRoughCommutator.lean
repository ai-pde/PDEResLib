import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionForm

/-! # Restricting the rough-background commutator to the smooth test frequencies -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The frozen Fourier coefficient in the common second-derivative weight. -/
def adjointFrozenCoeff {s γ k : ℝ} {m₀ : ℝ≥0}
    (hm₀ : 4 * s < (m₀ : ℝ)) (hs : 0 < s) (G : WeightedJet s m₀ (k + γ / 2))
    (p : Λ) : H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 :=
  (spatialCollisionJetModes (γ := γ) hm₀ hs none none none G G G (p, 0)).1

/-- The continuous inclusion of the adjoint velocity component into the weaker weighted velocity
space. -/
private def adjointFrozenVelocityInclusion (s γ k : ℝ) (m₀ : ℝ≥0) :
    H s (derivativeWeight m₀ (k + γ / 2) none) 2 →L[ℂ]
      H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 :=
  spatialCollisionWeakInclusion le_rfl (by
    simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
    have h : k - 2 * (m₀ : ℝ) ≤ k :=
      sub_le_self k (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m₀.property)
    exact add_le_add h le_rfl)

/-- The top frozen phase field realized in the common velocity weight
of the second-order collision pairings. -/
def adjointFrozenPhase {s γ k : ℝ} {m₀ : ℝ≥0} (G : WeightedJet s m₀ (k + γ / 2)) :
    PhaseL2 s (k - 2 * (m₀ : ℝ) + γ / 2) :=
  (adjointFrozenVelocityInclusion s γ k m₀).compLpL 2 volume (G.component none)

/-- The common-weight realization of the frozen background has the
same velocity distribution as the top component. -/
theorem adjointFrozenPhase_toDistribution {s γ k : ℝ} {m₀ : ℝ≥0}
    (G : WeightedJet s m₀ (k + γ / 2)) :
    ∀ᵐ x : Position ∂volume, ((adjointFrozenPhase G) x).toDistribution =
      (G.component none x).toDistribution := by
  let J := adjointFrozenVelocityInclusion s γ k m₀
  filter_upwards [J.coeFn_compLpL (G.component none)] with x hx
  change ((J.compLpL 2 volume (G.component none)) x).toDistribution = _
  rw [hx]
  exact toDistribution_spatialCollisionWeakInclusion _ _ _

/-- Weakening the top velocity weight preserves reality of the frozen field. -/
theorem adjointFrozenPhase_isReal {s γ k : ℝ} {m₀ : ℝ≥0}
    (G : WeightedJet s m₀ (k + γ / 2)) (hG : G.IsReal) :
    ∀ᵐ x : Position ∂volume, ((adjointFrozenPhase G) x).toDistribution.IsReal := by
  filter_upwards [adjointFrozenPhase_toDistribution G, hG none] with x hx hReal
  rw [hx]
  exact hReal

/-- `phaseFourierCoeff s d n (A.compLpL 2 volume f)` equals `A (phaseFourierCoeff s w n f)`. -/
private theorem phaseFourierCoeff_clm {s w d : ℝ} (A : H s w 2 →L[ℂ] H s d 2)
    (f : PhaseL2 s w) (n : Λ) :
    phaseFourierCoeff s d n (A.compLpL 2 volume f) = A (phaseFourierCoeff s w n f) := by
  rw [phaseFourierCoeff_eq, phaseFourierCoeff_eq]
  unfold UnitAddTorus.mFourierCoeff
  let χ := UnitAddTorus.mFourier (-n)
  have hf : Integrable (f : Position → H s w 2) := (Lp.memLp f).integrable (by norm_num)
  have hi : Integrable (fun x : Position => χ x • f x) := by
    refine hf.norm.mono' (χ.continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((χ.norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le)
  rw [← A.integral_comp_comm hi]
  refine integral_congr_ae ?_
  filter_upwards [A.coeFn_compLpL f] with x hx
  change χ x • (A.compLpL 2 volume f) x = A (χ x • f x)
  rw [hx, map_smul]

/-- The phase field fed to the weak pairing has the frozen coefficients
used in the rough-background spatial estimate. -/
theorem phaseFourierCoeff_adjointFrozenPhase {s γ k : ℝ} {m₀ : ℝ≥0}
    (hm₀ : 4 * s < (m₀ : ℝ)) (hs : 0 < s)
    (G : WeightedJet s m₀ (k + γ / 2)) (n : Λ) :
    phaseFourierCoeff s (k - 2 * (m₀ : ℝ) + γ / 2) n (adjointFrozenPhase G) =
      adjointFrozenCoeff hm₀ hs G n := by
  rw [adjointFrozenPhase, phaseFourierCoeff_clm]
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simp only [adjointFrozenVelocityInclusion, toDistribution_spatialCollisionWeakInclusion,
    adjointFrozenCoeff, spatialCollisionJetModes,
      WeightedJet.interpolatedDerivativeCoeff,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight, SpatialDerivative.symbol, one_smul]

/-- On finitely supported Schwartz data the three collision slots are represented by the
corresponding velocity modes and the Fourier differentiation symbol. -/
private theorem spatialCollisionJetModes_smooth_slots {s γ k : ℝ} {m₀ : ℝ≥0}
    (hm₀ : 4 * s < (m₀ : ℝ)) (hs : 0 < s) (a b c : SpatialDerivative)
    (G U : WeightedJet s m₀ (k + γ / 2)) {P : Λ → S}
    (hU : HasSchwartzTopCoeffs U P) (p : Λ × Λ) :
    let z := spatialCollisionJetModes (γ := γ) hm₀ hs a b c G U U p
    z.1 = a.symbol p.1 • adjointFrozenCoeff hm₀ hs G p.1 ∧
      z.2.1 = WeightedBesselPotentialSpace.ofSchwartz (b.symbol p.2 • P p.2) ∧
      z.2.2 = WeightedBesselPotentialSpace.ofSchwartz (c.symbol (p.1 + p.2) • P (p.1 + p.2)) := by
  intro z
  refine ⟨?_, ?_, ?_⟩ <;>
    apply WeightedBesselPotentialSpace.toDistribution_injective
  · simp only [z, adjointFrozenCoeff, spatialCollisionJetModes,
      WeightedJet.interpolatedDerivativeCoeff,
      toDistribution_spatialCollisionWeakInclusion,
      WeightedBesselPotentialSpace.toDistribution_smul,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight, SpatialDerivative.symbol,
      one_smul]
  · simp only [z, spatialCollisionJetModes, WeightedJet.interpolatedDerivativeCoeff,
      toDistribution_spatialCollisionWeakInclusion,
      WeightedBesselPotentialSpace.toDistribution_smul,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight, hU p.2,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_smul]
  · simp only [z, spatialCollisionJetModes, WeightedJet.interpolatedDerivativeCoeff,
      toDistribution_spatialCollisionWeakInclusion,
      WeightedBesselPotentialSpace.toDistribution_smul,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight, hU (p.1 + p.2),
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_smul]

/-- `(WeightedBesselPotentialSpace.ofSchwartz (0 : S) : H s w 2)` vanishes. -/
private theorem ofSchwartz_zero_coeff (s w : ℝ) :
    (WeightedBesselPotentialSpace.ofSchwartz (0 : S) : H s w 2) = 0 := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_zero, map_zero]

/-- Only input and output test frequencies are needed in the commutator
sum. The frozen background can have infinitely many spatial frequencies. -/
theorem tsum_adjoint_rough_commutator_eq_finite_tests {s γ k : ℝ} {m₀ : ℝ≥0}
    (hm₀ : 4 * s < (m₀ : ℝ)) (hs : 0 < s)
    (Q : H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 →L[ℝ]
      H s (k - 2 * (m₀ : ℝ) + γ / 2 + 2 * s) 2 →L[ℝ]
        H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 →L[ℝ] ℂ)
    (a b c : SpatialDerivative) (G U : WeightedJet s m₀ (k + γ / 2))
    (D : Finset Λ) {P : Λ → S} (hU : HasSchwartzTopCoeffs U P) (hP : ∀ n ∉ D, P n = 0) :
    let L (p : Λ × Λ) :=
      let z := spatialCollisionJetModes (γ := γ) hm₀ hs a b c G U U p
      Q z.1 z.2.1 z.2.2
    Summable L ∧ (∑' p, L p) =
      ∑ n ∈ D, ∑ m ∈ D, Q (a.symbol (m - n) • adjointFrozenCoeff hm₀ hs G (m - n))
        (WeightedBesselPotentialSpace.ofSchwartz (b.symbol n • P n))
        (WeightedBesselPotentialSpace.ofSchwartz (c.symbol m • P m)) := by
  classical
  intro L
  let J : Λ × Λ ↪ Λ × Λ :=
    ⟨fun p => (p.2 - p.1, p.1), fun x y h => Prod.ext (congrArg Prod.snd h) (by
      have h₁ := congrArg Prod.snd h
      have h₂ := congrArg Prod.fst h
      change x.2 - x.1 = y.2 - y.1 at h₂
      change x.1 = y.1 at h₁
      rw [h₁] at h₂
      simpa only [sub_add_cancel] using congrArg (· + y.1) h₂)⟩
  let T := (D ×ˢ D).map J
  have he (p : Λ × Λ) : L p =
      Q (a.symbol p.1 • adjointFrozenCoeff hm₀ hs G p.1)
        (WeightedBesselPotentialSpace.ofSchwartz (b.symbol p.2 • P p.2))
        (WeightedBesselPotentialSpace.ofSchwartz (c.symbol (p.1 + p.2) • P (p.1 + p.2))) := by
    obtain ⟨h₁, h₂, h₃⟩ := spatialCollisionJetModes_smooth_slots hm₀ hs a b c G U hU p
    dsimp only [L]
    rw [h₁, h₂, h₃]
  have hzero : ∀ p ∉ T, L p = 0 := by
    intro p hp
    rw [he]
    by_cases hn : p.2 ∈ D
    · have hm : p.1 + p.2 ∉ D := by
        intro h
        apply hp
        refine Finset.mem_map.mpr ⟨(p.2, p.1 + p.2), Finset.mem_product.mpr ⟨hn, h⟩, ?_⟩
        exact Prod.ext (add_sub_cancel_right _ _) rfl
      simp only [hP _ hm, smul_zero, ofSchwartz_zero_coeff, map_zero]
    · simp only [hP _ hn, smul_zero, ofSchwartz_zero_coeff, map_zero, zero_apply]

  refine ⟨(hasSum_sum_of_ne_finset_zero hzero).summable, ?_⟩
  rw [tsum_eq_sum hzero]
  rw [Finset.sum_map, Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  change L (m - n, n) = _
  rw [he]
  simp only [sub_add_cancel]

/-- The rough-background commutator in the finite test frequencies. -/
def roughAdjointLeibnizPairing {s γ k : ℝ} {m₀ : ℝ≥0}
    (hm₀ : 4 * s < (m₀ : ℝ)) (hs : 0 < s)
    (Q : H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 →L[ℝ]
      H s (k - 2 * (m₀ : ℝ) + γ / 2 + 2 * s) 2 →L[ℝ]
        H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 →L[ℝ] ℂ)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2})
    (G : WeightedJet s m₀ (k + γ / 2)) (D : Finset Λ) (P : Λ → S) : ℂ :=
  let a : SpatialDerivative := some (.inr ij)
  let i : SpatialDerivative := some (.inl ij.val.1)
  let j : SpatialDerivative := some (.inl ij.val.2)
  let L (b c : SpatialDerivative) (n m : Λ) :=
    Q (b.symbol (m - n) • adjointFrozenCoeff hm₀ hs G (m - n))
      (WeightedBesselPotentialSpace.ofSchwartz (c.symbol n • P n))
      (WeightedBesselPotentialSpace.ofSchwartz (a.symbol m • P m))
  ∑ n ∈ D, ∑ m ∈ D, ((L a none n m + L i j n m) + L j i n m)

open NonCutoff

/-- The mixed spatial estimate for the adjoint with an arbitrary frozen
jet and smooth tests in finitely many Fourier modes. -/
theorem exists_sum_adjoint_rough_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (g h : WeightedJet 0 m₀ k)
        (G U : WeightedJet s m₀ (k + γ / 2)), g.SameTopCoeffs G → h.SameTopCoeffs U →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        ∀ ε > 0, ‖∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          roughAdjointLeibnizPairing hm₀ hs₀ Q ij G D P‖ ≤
            (A * ‖g.val‖ + ε) * ‖U.val‖ ^ 2 + A ^ 2 / (4 * ε) * ‖G.val‖ ^ 2 * ‖h.val‖ ^ 2 := by
  intro w d e
  obtain ⟨Q, hQ, A, hA, hb⟩ :=
    exists_sum_adjoint_commutator_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ hw
  refine ⟨Q, hQ, A, hA, fun g h G U hg hh D P hU hP ε hε => ?_⟩
  let L (b c a : SpatialDerivative) (p : Λ × Λ) :=
    let z := spatialCollisionJetModes (γ := γ) hm₀ hs₀ b c a G U U p
    Q z.1 z.2.1 z.2.2
  have he (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) :
      let a : SpatialDerivative := some (.inr ij)
      let i : SpatialDerivative := some (.inl ij.val.1)
      let j : SpatialDerivative := some (.inl ij.val.2)
      (∑' p, ((L a none a p + L i j a p) + L j i a p)) =
        roughAdjointLeibnizPairing hm₀ hs₀ Q ij G D P := by
    intro a i j
    have hterm := fun b c => tsum_adjoint_rough_commutator_eq_finite_tests hm₀ hs₀ Q
      b c a G U D hU hP
    rw [(((hterm a none).1.hasSum.add (hterm i j).1.hasSum).add
      (hterm j i).1.hasSum).tsum_eq]
    rw [(hterm a none).2, (hterm i j).2, (hterm j i).2]
    simp only [roughAdjointLeibnizPairing, Finset.sum_add_distrib]
    rfl
  have hbound := (hb g h G U hg hh).2 ε hε
  simp only [← he]
  exact hbound

/-- The physical second-derivative pairing splits into its diagonal part
and the controlled commutator for a rough frozen background. -/
theorem integral_adjoint_rough_commutator_split {K : CollisionKernel 3} {s γ k : ℝ}
    {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ)
    (hw : 0 ≤ k - 2 * (m₀ : ℝ)) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (Q : H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 →L[ℝ]
      H s (k - 2 * (m₀ : ℝ) + γ / 2 + 2 * s) 2 →L[ℝ]
        H s (k - 2 * (m₀ : ℝ) + γ / 2) 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : S, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K (k - 2 * (m₀ : ℝ)) F f h)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2})
    (G : WeightedJet s m₀ (k + γ / 2))
    (D : Finset Λ) (P : Λ → S) :
    let F := adjointFrozenPhase G
    let a : SpatialDerivative := some (.inr ij)
    let J (n : Λ) := ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n
    (∫ x : Position, Q (F x)
      (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))
      (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D J x))) =
      (∫ x : Position, Q (F x)
        (WeightedBesselPotentialSpace.ofSchwartz
          (finiteSchwartzField D (fun n => a.symbol n • P n) x))
        (WeightedBesselPotentialSpace.ofSchwartz
          (finiteSchwartzField D (fun n => a.symbol n • P n) x)))
      + roughAdjointLeibnizPairing hm₀ hs₀ Q ij G D P := by
  intro F a J
  have hF (p : Λ) : phaseFourierCoeff s _ p F = adjointFrozenCoeff hm₀ hs₀ G p :=
    phaseFourierCoeff_adjointFrozenPhase hm₀ hs₀ G p
  rw [integral_adjoint_collision_finite_tests hK hfwd hs₀ hs hγ hw hkin Q hQ,
    integral_adjoint_collision_finite_tests hK hfwd hs₀ hs hγ hw hkin Q hQ,
    roughAdjointLeibnizPairing]
  simp only [hF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  let u := adjointFrozenCoeff hm₀ hs₀ G (m - n)
  have hS := adjoint_collision_shift_smooth_slots hK hfwd hs₀ hs hγ hw hkin Q hQ
    (P n) (P m) 1 ((‖a.symbol m‖ ^ 2 : ℝ) : ℂ) u
  simp only [one_smul, one_mul, Complex.conj_ofReal] at hS
  rw [show J m = ((‖a.symbol m‖ ^ 2 : ℝ) : ℂ) • P m from rfl, hS]
  have hL := adjoint_collision_mode_pair_leibniz hK hfwd hs₀ hs hγ hw hkin Q hQ ij u
    (P n) (P m) (m - n) n
  simp only [sub_add_cancel, one_smul] at hL
  rw [hL]
  simp only [show SpatialDerivative.symbol none n = 1 from rfl, one_smul, u, a]
  abel

/-- The integrated adjoint pairing differs from its diagonal part by
the mixed spatial bound, on finite smooth tests with a rough frozen jet. -/
theorem exists_sum_integral_adjoint_rough_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (g h : WeightedJet 0 m₀ k)
        (G U : WeightedJet s m₀ (k + γ / 2)), g.SameTopCoeffs G → h.SameTopCoeffs U →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        let F := adjointFrozenPhase G
        let B (a : SpatialDerivative) :=
          (∫ x : Position, Q (F x)
            (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))
            (WeightedBesselPotentialSpace.ofSchwartz
              (finiteSchwartzField D (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n) x))) -
          (∫ x : Position, Q (F x)
            (WeightedBesselPotentialSpace.ofSchwartz
              (finiteSchwartzField D (fun n => a.symbol n • P n) x))
            (WeightedBesselPotentialSpace.ofSchwartz
              (finiteSchwartzField D (fun n => a.symbol n • P n) x)))
        ∀ ε > 0, ‖∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, B (some (.inr ij))‖ ≤
          (A * ‖g.val‖ + ε) * ‖U.val‖ ^ 2 + A ^ 2 / (4 * ε) * ‖G.val‖ ^ 2 * ‖h.val‖ ^ 2 := by
  intro w d e
  obtain ⟨Q, hQ, A, hA, hbound⟩ :=
    exists_sum_adjoint_rough_commutator_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ hw
  refine ⟨Q, hQ, A, hA, fun g h G U hg hh D P hU hP => ?_⟩
  intro F B ε hε
  have hw₀ : 0 ≤ k - 2 * (m₀ : ℝ) := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have he (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) :
      B (some (.inr ij)) = roughAdjointLeibnizPairing hm₀ hs₀ Q ij G D P := by
    dsimp only [B, F]
    rw [integral_adjoint_rough_commutator_split hK hfwd hs₀ hs hγ hw₀ hkin hm₀ Q hQ]
    abel
  simp only [he]
  exact hbound g h G U hg hh D P hU hP ε hε

end KineticTheory.Boltzmann.AMSY
