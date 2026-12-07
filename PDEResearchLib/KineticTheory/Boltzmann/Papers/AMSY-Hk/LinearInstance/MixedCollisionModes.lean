import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialMixedSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.SpatialDerivativeProduct

/-! # Second-order energy tests of the mixed source in (E1) -/

open PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- Integer frequency vectors for spatial Fourier modes on the three-torus. -/
private abbrev Modes := Fin 3 → ℤ

set_option maxHeartbeats 650000 in
/-- The four Leibniz terms in the mixed source sum to the squared test multiplier. -/
theorem mixedCollision_second_mode {K : CollisionKernel 3} {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) (n m : Modes) (f g h : S) :
    let a : SpatialDerivative := some (.inr ij)
    let i : SpatialDerivative := some (.inl ij.val.1)
    let j : SpatialDerivative := some (.inl ij.val.2)
    let test := a.symbol (n + m) • h
    weightedCollisionFourierTest K w (a.symbol n • f) g test +
      weightedCollisionFourierTest K w (i.symbol n • f) (j.symbol m • g) test +
      weightedCollisionFourierTest K w (j.symbol n • f) (i.symbol m • g) test +
      weightedCollisionFourierTest K w f (a.symbol m • g) test =
      (‖a.symbol (n + m)‖ ^ 2 : ℝ) * weightedCollisionFourierTest K w f g h := by
  intro a i j test
  let z := a.symbol (n + m)
  let q := weightedCollisionFourierTest K w f g h
  change weightedCollisionFourierTest K w (a.symbol n • f) g (z • h) +
      weightedCollisionFourierTest K w (i.symbol n • f) (j.symbol m • g) (z • h) +
      weightedCollisionFourierTest K w (j.symbol n • f) (i.symbol m • g) (z • h) +
      weightedCollisionFourierTest K w f (a.symbol m • g) (z • h) = (‖z‖ ^ 2 : ℝ) * q
  have hf₁ := weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin
    (a.symbol n) 1 z f g h
  have hg₁ := weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin
    1 (a.symbol m) z f g h
  simp only [one_smul, one_mul, mul_one] at hf₁ hg₁
  rw [hf₁, hg₁, weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin,
    weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin]
  change _ = (‖z‖ ^ 2 : ℝ) * q
  have hsum : a.symbol n + i.symbol n * j.symbol m + j.symbol n * i.symbol m +
      a.symbol m = z := by
    have he := spatial_second_symbol_commutator ij n m
    change z - a.symbol m = _ at he
    linear_combination -he
  calc
    _ = (a.symbol n + i.symbol n * j.symbol m + j.symbol n * i.symbol m +
          a.symbol m) * (starRingEnd ℂ) z * q := by ring
    _ = _ := by rw [hsum, Complex.mul_conj, Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 800000 in
/-- Summing the mixed source over the mode pairs gives the physical second-order test. -/
theorem tsum_mixedCollision_second_mode {K : CollisionKernel 3} {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2})
    (A C D : Finset Modes) (F G H : Modes → S)
    (hF : ∀ n ∉ A, F n = 0) (hG : ∀ n ∉ C, G n = 0) (hH : ∀ n ∉ D, H n = 0) :
    let a : SpatialDerivative := some (.inr ij)
    let i : SpatialDerivative := some (.inl ij.val.1)
    let j : SpatialDerivative := some (.inl ij.val.2)
    let B (p : Modes × Modes) (b c : SpatialDerivative) := weightedCollisionFourierTest K w
      (b.symbol p.1 • F p.1) (c.symbol p.2 • G p.2)
      (a.symbol (p.1 + p.2) • H (p.1 + p.2))
    tsum (fun p : Modes × Modes => B p a none + B p i j + B p j i + B p none a) =
      ∑ n ∈ A, ∑ m ∈ C with n + m ∈ D, (‖a.symbol (n + m)‖ ^ 2 : ℝ) *
        weightedCollisionFourierTest K w (F n) (G m) (H (n + m)) := by
  classical
  intro a i j B₀
  let P (p : Modes × Modes) := (‖a.symbol (p.1 + p.2)‖ ^ 2 : ℝ) *
    weightedCollisionFourierTest K w (F p.1) (G p.2) (H (p.1 + p.2))
  have hp (p : Modes × Modes) : B₀ p a none + B₀ p i j + B₀ p j i + B₀ p none a = P p := by
    simpa only [B₀, P, SpatialDerivative.symbol, one_smul] using
      mixedCollision_second_mode hK hfwd hs₀ hs hγ hw hkin ij p.1 p.2
        (F p.1) (G p.2) (H (p.1 + p.2))
  calc
    _ = tsum P := tsum_congr hp
    _ = _ := ?_
  obtain ⟨Q, hQ⟩ := exists_weightedCollisionFourierTest_trilinear hK hfwd hs₀ hs hγ hw hkin
  rw [tsum_eq_sum (s := A ×ˢ C)]
  · rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : n + m ∈ D
    · simp only [h, if_true]
    · simp only [h, if_false, hH _ h, ← hQ, map_zero, mul_zero]
  · intro p hp
    by_cases h : p.1 ∈ A
    · have hm : p.2 ∉ C := fun hm => hp (Finset.mem_product.mpr ⟨h, hm⟩)
      simp only [hG _ hm, ← hQ, map_zero, LinearMap.zero_apply, mul_zero]
    · simp only [hF _ h, ← hQ, map_zero, LinearMap.zero_apply, mul_zero]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The high-order mixed Fourier estimate on the smooth core of the forward equation. -/
theorem exists_mixedCollision_second_mode_bound {K : CollisionKernel 3} {s γ k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) :
    ∃ C ≥ (0 : ℝ), ∀ (f g : WeightedJet 0 m₀ k) (F : WeightedJet s m₀ (k + γ / 2))
        (G : WeightedJet s m₀ (k + γ / 2 + 2 * s)) (h : WeightedJet s m₀ (k + γ / 2)),
      f.SameTopCoeffs F → g.SameTopCoeffs G →
      ∀ (A₁ A₂ A₃ : Finset Modes) (φ ψ ζ : Modes → S),
        HasSchwartzTopCoeffs F φ → HasSchwartzTopCoeffs G ψ → HasSchwartzTopCoeffs h ζ →
        (∀ n ∉ A₁, φ n = 0) → (∀ n ∉ A₂, ψ n = 0) → (∀ n ∉ A₃, ζ n = 0) →
        let a : SpatialDerivative := some (.inr ij)
        ‖∑ n ∈ A₁, ∑ m ∈ A₂ with n + m ∈ A₃, (‖a.symbol (n + m)‖ ^ 2 : ℝ) *
            weightedCollisionFourierTest K (k - 2 * m₀) (φ n) (ψ m) (ζ (n + m))‖ ≤
          C * ((‖f‖ * ‖G‖ + ‖F‖ * ‖g‖) * ‖h‖) := by
  obtain ⟨Q, hQ, hB⟩ := exists_polynomialSource_second_fourier_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  obtain ⟨C, hC, hbound⟩ := hB ij
  refine ⟨C, hC, ?_⟩
  intro f g F G h hf hg A₁ A₂ A₃ φ ψ ζ hF hG hh hA₁ hA₂ hA₃ a
  let w := k - 2 * (m₀ : ℝ)
  let i : SpatialDerivative := some (.inl ij.val.1)
  let j : SpatialDerivative := some (.inl ij.val.2)
  let L (b c : SpatialDerivative) := secondIterationCollisionTerm Q b c a F G h
  let M (p : Modes × Modes) (b c : SpatialDerivative) := weightedCollisionFourierTest K w
    (b.symbol p.1 • φ p.1) (c.symbol p.2 • ψ p.2) (a.symbol (p.1 + p.2) • ζ (p.1 + p.2))
  have hM (p : Modes × Modes) (b c : SpatialDerivative) : L b c p = M p b c :=
    polynomialSource_mode_eq_schwartz Q hQ b c a F G h hF hG hh p
  have hw₀ : 0 ≤ w := by dsimp [w]; linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hSum := tsum_mixedCollision_second_mode hK hfwd hs₀ hs hγ hw₀ hkin
    ij A₁ A₂ A₃ φ ψ ζ hA₁ hA₂ hA₃
  have he : tsum (fun p : Modes × Modes => L a none p + L i j p + L j i p + L none a p) =
      ∑ n ∈ A₁, ∑ m ∈ A₂ with n + m ∈ A₃, (‖a.symbol (n + m)‖ ^ 2 : ℝ) *
        weightedCollisionFourierTest K w (φ n) (ψ m) (ζ (n + m)) := by
    refine (tsum_congr (L := SummationFilter.unconditional _) ?_).trans hSum
    intro p
    rw [hM, hM, hM, hM]
  exact (congrArg norm he.symm).le.trans (hbound f g F G h hf hg).2

end KineticTheory.Boltzmann.AMSY
