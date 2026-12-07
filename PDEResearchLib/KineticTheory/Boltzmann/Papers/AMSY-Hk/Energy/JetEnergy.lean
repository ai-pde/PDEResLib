import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeightInterpolation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace

/-! # The weighted energy used in AMSY (6.3) -/

open PDEResLib
open scoped ENNReal NNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The sum of the squares of the components tested in (6.3).
The first spatial derivatives follow by interpolation between orders zero and two. -/
def WeightedJet.energy {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} (f : WeightedJet s m₀ k) : ℝ :=
  ‖f.component none‖ ^ 2 + ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
    ‖f.component (some (.inr ij))‖ ^ 2

/-- If `a = b`, then `((h ▸ u : WeightedBesselPotentialSpace (Vel 3) ℂ s b 2)).toDistribution`
equals `u.toDistribution`. -/
private theorem toDistribution_weight_cast {s a b : ℝ} (h : a = b)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s a 2) :
    ((h ▸ u : WeightedBesselPotentialSpace (Vel 3) ℂ s b 2)).toDistribution =
      u.toDistribution := by
  subst b
  rfl

/-- If `a = b`, then the norm of `(h ▸ u : WeightedBesselPotentialSpace (Vel 3) ℂ s b 2)` equals
the norm of `u`. -/
private theorem norm_weight_cast {s a b : ℝ} (h : a = b)
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ s a 2) :
    ‖(h ▸ u : WeightedBesselPotentialSpace (Vel 3) ℂ s b 2)‖ = ‖u‖ := by
  subst b
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- There exists `D : ℝ` such that `D` is nonnegative and for every `(f : WeightedJet s m₀ k) (i :
Fin 3)`, the squared norm of `f.component (some (.inl i))` is bounded above by `D * (‖f.component
none‖ ^ 2 + ‖f.component (some (.inr ⟨(i, i), le_rfl⟩))‖ ^ 2)`. -/
private theorem exists_norm_sq_first_le {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : WeightedJet s m₀ k) (i : Fin 3),
      ‖f.component (some (.inl i))‖ ^ 2 ≤ D *
        (‖f.component none‖ ^ 2 +
          ‖f.component (some (.inr ⟨(i, i), le_rfl⟩))‖ ^ 2) := by
  let H (w : ℝ) := WeightedBesselPotentialSpace (Vel 3) ℂ s w 2
  let a := derivativeWeight m₀ k none
  let b := k - 2 * (m₀ : ℝ)
  have hab : b ≤ a := commonWeight_le m₀ k none
  let c := (1 / 2 : ℝ) * a + (1 - 1 / 2) * b
  have hac : c ≤ a := by dsimp [c]; linarith
  obtain ⟨C, hC, hI⟩ := exists_enorm_inclusionWeight_interpolate s a b hab
    (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C.toReal ^ 2, sq_nonneg _, fun f i => ?_⟩
  let j : SpatialDerivative := some (.inl i)
  let jj : SpatialDerivative := some (.inr ⟨(i, i), le_rfl⟩)
  have hc : c = derivativeWeight m₀ k j := by
    simp only [c, a, b, j, derivativeWeight, SpatialDerivative.order, Nat.cast_zero,
      Nat.cast_one, mul_zero, sub_zero, mul_one]
    ring
  have hb : b = derivativeWeight m₀ k jj := by
    simp only [b, jj, derivativeWeight, SpatialDerivative.order, Nat.cast_ofNat]
    ring
  let coeff (d : SpatialDerivative) (n : Fin 3 → ℤ) :=
    phaseFourierCoeff s (derivativeWeight m₀ k d) n (f.component d)
  have hpoint (n : Fin 3 → ℤ) :
      ‖coeff j n‖ ^ 2 ≤ C.toReal ^ 2 * (‖coeff none n‖ ^ 2 + ‖coeff jj n‖ ^ 2) := by
    let x := coeff none n
    let y : H c := WeightedBesselPotentialSpace.inclusionWeight ℂ hac x
    let z : H b := WeightedBesselPotentialSpace.inclusionWeight ℂ hab x
    have hf : C * ‖x‖ₑ ^ (1 / 2 : ℝ) * ‖z‖ₑ ^ (1 - 1 / 2 : ℝ) ≠ ⊤ := by
      finiteness
    have hi := ENNReal.toReal_mono hf (hI x)
    change ‖y‖ₑ.toReal ≤ _ at hi
    have hi' : ‖y‖ ≤ C.toReal * Real.sqrt ‖x‖ * Real.sqrt ‖z‖ := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hi
      simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm,
        ← Real.sqrt_eq_rpow] using hi
    have hj : hc ▸ (j.symbol n • y) = coeff j n := by
      apply WeightedBesselPotentialSpace.toDistribution_injective
      simp only [toDistribution_weight_cast, coeff, y, x]
      exact (f.toDistribution_phaseFourierCoeff_component j n).symm
    have hjj : hb ▸ (jj.symbol n • z) = coeff jj n := by
      apply WeightedBesselPotentialSpace.toDistribution_injective
      simp only [toDistribution_weight_cast, coeff, z, x]
      exact (f.toDistribution_phaseFourierCoeff_component jj n).symm
    have hn₁ : ‖coeff j n‖ = ‖j.symbol n‖ * ‖y‖ := by
      rw [← hj, norm_weight_cast, norm_smul]
    have hn₂ : ‖coeff jj n‖ = ‖j.symbol n‖ ^ 2 * ‖z‖ := by
      rw [← hjj, norm_weight_cast, norm_smul]
      congr 1
      change ‖j.symbol n * j.symbol n‖ = _
      rw [norm_mul, pow_two]
    rw [hn₁, hn₂]
    change (‖j.symbol n‖ * ‖y‖) ^ 2 ≤
      C.toReal ^ 2 * (‖x‖ ^ 2 + (‖j.symbol n‖ ^ 2 * ‖z‖) ^ 2)
    calc
      _ ≤ (‖j.symbol n‖ * (C.toReal * Real.sqrt ‖x‖ * Real.sqrt ‖z‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi' (norm_nonneg _)) 2
      _ = C.toReal ^ 2 * (‖x‖ * (‖j.symbol n‖ ^ 2 * ‖z‖)) := by
        simp only [mul_pow, Real.sq_sqrt (norm_nonneg x), Real.sq_sqrt (norm_nonneg z)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (‖x‖ - ‖j.symbol n‖ ^ 2 * ‖z‖),
          mul_nonneg (norm_nonneg x) (show 0 ≤ ‖j.symbol n‖ ^ 2 * ‖z‖ by positivity)])
        (sq_nonneg _)
  have hp (d : SpatialDerivative) :
      HasSum (fun n => ‖coeff d n‖ ^ 2) (‖f.component d‖ ^ 2) := by
    simpa only [coeff, phaseFourierCoeff_eq] using
      UnitAddTorus.hasSum_sq_norm_mFourierCoeff (f.component d)
  have hsum := (hp j).summable.tsum_le_tsum hpoint
    (((hp none).summable.add (hp jj).summable).mul_left _)
  rwa [tsum_mul_left, (hp none).summable.tsum_add (hp jj).summable,
    (hp j).tsum_eq, (hp none).tsum_eq, (hp jj).tsum_eq] at hsum

set_option synthInstance.maxHeartbeats 130000 in
/-- The order-zero and order-two energy is equivalent to the full jet norm
for both the energy space and the velocity dissipation space. -/
theorem exists_norm_sq_le_energy {s : ℝ} {m₀ : ℝ≥0} {k : ℝ} :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : WeightedJet s m₀ k,
      f.energy ≤ ‖f‖ ^ 2 ∧ ‖f‖ ^ 2 ≤ C * f.energy := by
  classical
  obtain ⟨D, hD, hfirst⟩ := exists_norm_sq_first_le (s := s) (m₀ := m₀) (k := k)
  refine ⟨1 + 3 * D, by linarith, fun f => ?_⟩
  have hsplit : ‖f‖ ^ 2 = f.energy + ∑ i : Fin 3, ‖f.component (some (.inl i))‖ ^ 2 := by
    rw [f.norm_sq_eq, Fintype.sum_option, Fintype.sum_sum_type]
    unfold WeightedJet.energy
    ring
  have h₁ (i : Fin 3) : ‖f.component (some (.inl i))‖ ^ 2 ≤ D * f.energy := by
    refine (hfirst f i).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hD)
    exact Finset.single_le_sum (f := fun ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2} =>
      ‖f.component (some (.inr ij))‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (⟨(i, i), le_rfl⟩ : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  rw [hsplit]
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _), by linarith⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The time derivative in (6.3), for the component derivatives of a
regularized solution. The real part is taken in the complex Hilbert space
used for the velocity and spatial Fourier representations. -/
theorem hasDerivAt_half_jetEnergy {s : ℝ} {m₀ : ℝ≥0} {k t : ℝ}
    {f : ℝ → WeightedJet s m₀ k}
    (g : ∀ a : SpatialDerivative, PhaseL2 s (derivativeWeight m₀ k a))
    (h₀ : HasDerivAt (fun τ => (f τ).component none) (g none) t)
    (h₂ : ∀ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
      HasDerivAt (fun τ => (f τ).component (some (.inr ij))) (g (some (.inr ij))) t) :
    HasDerivAt (fun τ => (f τ).energy / 2)
      ((⟪(f t).component none, g none⟫_ℂ).re +
        ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          (⟪(f t).component (some (.inr ij)), g (some (.inr ij))⟫_ℂ).re) t := by
  letI (w : ℝ) : InnerProductSpace ℝ (PhaseL2 s w) := InnerProductSpace.complexToReal
  let J := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}
  let E (τ : ℝ) (a : SpatialDerivative) := ‖(f τ).component a‖ ^ 2
  let R (a : SpatialDerivative) := (⟪(f t).component a, g a⟫_ℂ).re
  let a (ij : J) : SpatialDerivative := some (.inr ij)
  have h₀' : HasDerivAt (fun τ => E τ none) (2 * R none) t := by
    exact h₀.norm_sq
  have h₂' (ij : J) : HasDerivAt (fun τ => E τ (a ij)) (2 * R (a ij)) t := by
    exact (h₂ ij).norm_sq
  have hsum : HasDerivAt (fun τ => ∑ ij : J, E τ (a ij)) (2 * ∑ ij : J, R (a ij)) t := by
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum fun ij _ => h₂' ij
  have h := (h₀'.add hsum).div_const (2 : ℝ)
  have he : (2 * R none + 2 * ∑ ij : J, R (a ij)) / 2 = R none + ∑ ij : J, R (a ij) := by
    ring
  rw [he] at h
  exact h

end KineticTheory.Boltzmann.AMSY
