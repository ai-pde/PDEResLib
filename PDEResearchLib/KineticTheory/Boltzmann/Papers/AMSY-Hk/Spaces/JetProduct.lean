import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.JetEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.TorusProduct

/-! # The mixed spatial and velocity estimate for the Leibniz terms in (3.26) -/

open MeasureTheory PDEResLib
open scoped NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

variable {m₀ : ℝ≥0}

/-- The velocity weight after trading a fraction of the spatial regularity
in the weighted jet. -/
def interpolatedJetWeight (m₀ : ℝ≥0) (k θ : ℝ) : ℝ :=
  θ * derivativeWeight m₀ k none + (1 - θ) * (k - 2 * (m₀ : ℝ))

/-- The interpolation weight increases by 2m₀θ from the common jet weight. -/
theorem interpolatedJetWeight_eq (m₀ : ℝ≥0) (k θ : ℝ) :
    interpolatedJetWeight m₀ k θ = k - 2 * (m₀ : ℝ) + 2 * (m₀ : ℝ) * θ := by
  simp only [interpolatedJetWeight, derivativeWeight, SpatialDerivative.order, Nat.cast_zero,
    mul_zero, sub_zero]
  ring

/-- If `θ ≤ 1`, then `interpolatedJetWeight m₀ k θ` is bounded above by `derivativeWeight m₀ k
none`. -/
private theorem interpolatedJetWeight_le_top (k : ℝ) {θ : ℝ} (hθ : θ ≤ 1) :
    interpolatedJetWeight m₀ k θ ≤ derivativeWeight m₀ k none := by
  unfold interpolatedJetWeight
  nlinarith [mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr (commonWeight_le m₀ k none))]

/-- The coefficient of the velocity-weighted spatial derivative at a
velocity weight obtained from interpolation of the jet. -/
def WeightedJet.interpolatedDerivativeCoeff {s k θ : ℝ} (hθ : θ ≤ 1)
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (n : Λ) :
    WeightedBesselPotentialSpace (Vel 3) ℂ s (interpolatedJetWeight m₀ k θ) 2 :=
  a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ
    (interpolatedJetWeight_le_top k hθ)
    (phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none))

set_option synthInstance.maxHeartbeats 120000 in
/-- If `0 ≤ θ` and `θ < 1`, then there exists `D : ℝ` such that `D` is nonnegative and for every
`(f : WeightedJet s m₀ k) (S : Finset Λ)`, the square root of `(∑ n ∈ S, TorusSobolev.bracket n ^
(2 * (2 - 2 * θ - a.order)) * ‖f.interpolatedDerivativeCoeff hθ₁.le a n‖ ^ 2)` is bounded above by
`D * ‖f‖`. -/
private theorem sqrt_sum_interpolatedDerivativeCoeff_le {s k θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (a : SpatialDerivative) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : WeightedJet s m₀ k) (S : Finset Λ),
      Real.sqrt (∑ n ∈ S, TorusSobolev.bracket n ^ (2 * (2 - 2 * θ - a.order)) *
        ‖f.interpolatedDerivativeCoeff hθ₁.le a n‖ ^ 2) ≤ D * ‖f‖ := by
  obtain ⟨C, hC, h⟩ := WeightedJet.exists_sum_sq_interpolated_derivative_coeff_le
    (m₀ := m₀) (s := s) (k := k) hθ₀ hθ₁ a
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun f S => ?_⟩
  have hb := Real.sqrt_le_sqrt (h f S)
  rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)] at hb
  exact hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Integrating a spatial Leibniz term bounded by the velocity norms of
three jet coefficients gives a product of the three jet norms. The
condition on the first two exponents is strict as in the use of m₀ > 4s. -/
theorem exists_norm_integral_interpolated_jet_triple_le {s₁ s₂ s₃ k₁ k₂ k₃ θ₁ θ₂ : ℝ}
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁₁ : θ₁ < 1) (hθ₂₀ : 0 ≤ θ₂) (hθ₂₁ : θ₂ < 1)
    (a b c : SpatialDerivative) (hc : c.order = 2)
    (ha : 0 ≤ 2 - 2 * θ₁ - a.order) (hb : 0 ≤ 2 - 2 * θ₂ - b.order)
    (hab : (3 : ℝ) / 2 < (2 - 2 * θ₁ - a.order) + (2 - 2 * θ₂ - b.order)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : WeightedJet s₁ m₀ k₁) (g : WeightedJet s₂ m₀ k₂)
      (h : WeightedJet s₃ m₀ k₃) (S T U : Finset Λ) (F : Λ → Λ → Λ → ℂ),
      (∀ n m k, ‖F n m k‖ ≤
        ‖f.interpolatedDerivativeCoeff hθ₁₁.le a n‖ *
        ‖g.interpolatedDerivativeCoeff hθ₂₁.le b m‖ *
        ‖h.interpolatedDerivativeCoeff (θ := 0) (by norm_num) c k‖) →
      ‖∫ x : Position, ∑ n ∈ S, ∑ m ∈ T, ∑ k ∈ U,
        (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
          UnitAddTorus.mFourier (-k) x) * F n m k‖ ≤ D * ‖f‖ * ‖g‖ * ‖h‖ := by
  obtain ⟨A, hA, hfa⟩ := sqrt_sum_interpolatedDerivativeCoeff_le
    (m₀ := m₀) (s := s₁) (k := k₁) hθ₁₀ hθ₁₁ a
  obtain ⟨B, hB, hgb⟩ := sqrt_sum_interpolatedDerivativeCoeff_le
    (m₀ := m₀) (s := s₂) (k := k₂) hθ₂₀ hθ₂₁ b
  obtain ⟨C, hC, hhc⟩ := sqrt_sum_interpolatedDerivativeCoeff_le
    (m₀ := m₀) (s := s₃) (k := k₃) (θ := 0) le_rfl (by norm_num) c
  obtain ⟨M, hM, hm⟩ := exists_norm_integral_finset_sum_mFourier_triple_le
    (d := Fin 3) ha hb (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using hab)
  refine ⟨M * A * B * C, by positivity, fun f g h S T U F hF => ?_⟩
  let u (n : Λ) := ‖f.interpolatedDerivativeCoeff hθ₁₁.le a n‖
  let v (n : Λ) := ‖g.interpolatedDerivativeCoeff hθ₂₁.le b n‖
  let w (n : Λ) := ‖h.interpolatedDerivativeCoeff (θ := 0) (by norm_num) c n‖
  have hc' : Real.sqrt (∑ n ∈ U, w n ^ 2) ≤ C * ‖h‖ := by
    have he : 2 * (2 - 2 * (0 : ℝ) - c.order) = 0 := by simp [hc]
    simpa only [w, he, Real.rpow_zero, one_mul] using hhc h U
  refine (hm S T U u v w F (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hF).trans ?_
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hfa f S) hM)
    (hgb g T) (Real.sqrt_nonneg _) (mul_nonneg hM (mul_nonneg hA (norm_nonneg _))))
    hc' (Real.sqrt_nonneg _) (mul_nonneg
      (mul_nonneg hM (mul_nonneg hA (norm_nonneg _))) (mul_nonneg hB (norm_nonneg _)))).trans_eq ?_
  ring


set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The positive Fourier sum version, for applying more than one velocity
bound to the same collision coefficient. -/
theorem exists_finset_sum_interpolated_jet_triple_le {s₁ s₂ s₃ k₁ k₂ k₃ θ₁ θ₂ : ℝ}
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁₁ : θ₁ < 1) (hθ₂₀ : 0 ≤ θ₂) (hθ₂₁ : θ₂ < 1)
    (a b c : SpatialDerivative) (hc : c.order = 2)
    (ha : 0 ≤ 2 - 2 * θ₁ - a.order) (hb : 0 ≤ 2 - 2 * θ₂ - b.order)
    (hab : (3 : ℝ) / 2 < (2 - 2 * θ₁ - a.order) + (2 - 2 * θ₂ - b.order)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : WeightedJet s₁ m₀ k₁) (g : WeightedJet s₂ m₀ k₂)
      (h : WeightedJet s₃ m₀ k₃) (S T U : Finset Λ),
      (∑ n ∈ S, ∑ m ∈ T with n + m ∈ U,
        ‖f.interpolatedDerivativeCoeff hθ₁₁.le a n‖ *
          ‖g.interpolatedDerivativeCoeff hθ₂₁.le b m‖ *
          ‖h.interpolatedDerivativeCoeff (θ := 0) (by norm_num) c (n + m)‖) ≤
        D * ‖f‖ * ‖g‖ * ‖h‖ := by
  classical
  obtain ⟨D, hD, hbound⟩ := exists_norm_integral_interpolated_jet_triple_le
    (m₀ := m₀) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
    hθ₁₀ hθ₁₁ hθ₂₀ hθ₂₁ a b c hc ha hb hab
  refine ⟨D, hD, fun f g h S T U => ?_⟩
  let W (n m k : Λ) : ℝ := ‖f.interpolatedDerivativeCoeff hθ₁₁.le a n‖ *
    ‖g.interpolatedDerivativeCoeff hθ₂₁.le b m‖ *
    ‖h.interpolatedDerivativeCoeff (θ := 0) (by norm_num) c k‖
  have hW (n m k : Λ) : 0 ≤ W n m k :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have he := hbound f g h S T U (fun n m k => (W n m k : ℂ)) fun n m k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hW n m k)]
  rw [integral_finset_sum_mFourier_triple] at he
  have hn := (Complex.abs_re_le_norm _).trans he
  simp only [Complex.re_sum, Complex.ofReal_re] at hn
  exact (le_abs_self _).trans hn

/-- At the spatial orders in (3.27) and (3.28), trading 2s of velocity
weight preserves the strict regularity condition for the torus product. -/
theorem spatial_commutator_orders {s m : ℝ} (hm : 0 < m) (hms : 4 * s < m)
    {a b : SpatialDerivative} (ha : 0 < a.order) (hab : a.order + b.order = 2) :
    0 ≤ 2 - (a.order : ℝ) ∧
      0 ≤ 2 - 2 * (s / m) - (b.order : ℝ) ∧
      (3 : ℝ) / 2 < (2 - (a.order : ℝ)) + (2 - 2 * (s / m) - (b.order : ℝ)) := by
  have ha₂ : (a.order : ℝ) ≤ 2 := by exact_mod_cast a.order_le_two
  have hb₁ : (b.order : ℝ) ≤ 1 := by
    have hh : b.order ≤ 1 := by omega
    exact_mod_cast hh
  have hab' : (a.order : ℝ) + (b.order : ℝ) = 2 := by exact_mod_cast hab
  have hc : s / m < 1 / 4 := (div_lt_iff₀ hm).mpr (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩


/-- If `∀ p, 0 ≤ u p` and `∀ S T : Finset Λ, (∑ n ∈ S, ∑ m ∈ T, u (n, m)) ≤ D`, then `u` is
summable and `∑' p, u p` is bounded above by `D`. -/
private theorem summable_pairProduct_of_rect_bounds
    {u : Λ × Λ → ℝ} (hu : ∀ p, 0 ≤ u p) {D : ℝ}
    (h : ∀ S T : Finset Λ, (∑ n ∈ S, ∑ m ∈ T, u (n, m)) ≤ D) :
    Summable u ∧ ∑' p, u p ≤ D := by
  classical
  have hf (S : Finset (Λ × Λ)) : ∑ p ∈ S, u p ≤ D := by
    have hST : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := by
      intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hST (fun p _ _ => hu p)).trans ?_
    rw [Finset.sum_product]
    exact h _ _
  have hsum := summable_of_sum_le hu hf
  exact ⟨hsum, hsum.tsum_le_of_sum_le hf⟩

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Absolute summability of the product of the three mode norm profiles
that occur in the spatial collision pairing. -/
theorem exists_tsum_interpolated_jet_triple_le {s₁ s₂ s₃ k₁ k₂ k₃ θ₁ θ₂ : ℝ}
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁₁ : θ₁ < 1) (hθ₂₀ : 0 ≤ θ₂) (hθ₂₁ : θ₂ < 1)
    (a b c : SpatialDerivative) (hc : c.order = 2)
    (ha : 0 ≤ 2 - 2 * θ₁ - a.order) (hb : 0 ≤ 2 - 2 * θ₂ - b.order)
    (hab : (3 : ℝ) / 2 < (2 - 2 * θ₁ - a.order) + (2 - 2 * θ₂ - b.order)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : WeightedJet s₁ m₀ k₁) (g : WeightedJet s₂ m₀ k₂)
      (h : WeightedJet s₃ m₀ k₃),
      let U (p : Λ × Λ) := ‖f.interpolatedDerivativeCoeff hθ₁₁.le a p.1‖ *
        ‖g.interpolatedDerivativeCoeff hθ₂₁.le b p.2‖ *
        ‖h.interpolatedDerivativeCoeff (θ := 0) (by norm_num) c (p.1 + p.2)‖
      Summable U ∧ ∑' p, U p ≤ D * ‖f‖ * ‖g‖ * ‖h‖ := by
  classical
  obtain ⟨D, hD, hbound⟩ := exists_finset_sum_interpolated_jet_triple_le
    (m₀ := m₀) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
    hθ₁₀ hθ₁₁ hθ₂₀ hθ₂₁ a b c hc ha hb hab
  refine ⟨D, hD, fun f g h => ?_⟩
  dsimp only
  refine summable_pairProduct_of_rect_bounds
    (fun _ => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) ?_
  intro S T
  let U := (S ×ˢ T).image fun p => p.1 + p.2
  have he (n : Λ) (hn : n ∈ S) : (T.filter fun m => n + m ∈ U) = T :=
    Finset.filter_eq_self.mpr fun m hm => by
      have hp : (n, m) ∈ S ×ˢ T := Finset.mem_product.mpr ⟨hn, hm⟩
      exact Finset.mem_image_of_mem (fun p : Λ × Λ => p.1 + p.2) hp
  have h := hbound f g h S T U
  refine le_trans ?_ h
  apply le_of_eq
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [he n hn]

/-- The square root of `(∑ n ∈ D, ‖phaseFourierCoeff s w n F‖ ^ 2)` is bounded above by the norm
of `F`. -/
private theorem sqrt_sum_phase_coeff_le {s w : ℝ} (F : PhaseL2 s w) (D : Finset Λ) :
    Real.sqrt (∑ n ∈ D, ‖phaseFourierCoeff s w n F‖ ^ 2) ≤ ‖F‖ := by
  have h : HasSum (fun n => ‖phaseFourierCoeff s w n F‖ ^ 2) (‖F‖ ^ 2) := by
    simpa only [phaseFourierCoeff_eq] using UnitAddTorus.hasSum_sq_norm_mFourierCoeff F
  have hb := (h.summable.sum_le_tsum D (fun n _ =>
    sq_nonneg ‖phaseFourierCoeff s w n F‖)).trans_eq h.tsum_eq
  exact (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq (norm_nonneg F))

set_option maxHeartbeats 480000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The top term of (7.22) puts all the spatial regularity on the
higher-weight partner. The other two factors carry only their
phase-space L² norms. -/
theorem exists_tsum_top_contraction_profiles_le {s₁ s₂ s₃ w₁ k₂ w₃ θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1 / 4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : PhaseL2 s₁ w₁) (g : WeightedJet s₂ m₀ k₂) (h : PhaseL2 s₃ w₃),
      let P (p : Λ × Λ) := ‖phaseFourierCoeff s₁ w₁ p.1 f‖ *
        ‖g.interpolatedDerivativeCoeff (show θ ≤ 1 by linarith) none p.2‖ *
        ‖phaseFourierCoeff s₃ w₃ (p.1 + p.2) h‖
      Summable P ∧ ∑' p, P p ≤ D * ‖f‖ * ‖g‖ * ‖h‖ := by
  classical
  have hθ₂ : θ < 1 := by linarith
  obtain ⟨C, hC, hb⟩ := sqrt_sum_interpolatedDerivativeCoeff_le
    (m₀ := m₀) (s := s₂) (k := k₂) hθ₀ hθ₂ none
  obtain ⟨M, hM, hm⟩ := exists_finset_sum_frequency_product_le
    (d := Fin 3) (r := 0) (t := 2 - 2 * θ) le_rfl (by linarith)
    (by simp only [Fintype.card_fin, Nat.cast_ofNat, zero_add]; linarith)
  refine ⟨M * C, mul_nonneg hM hC, fun f g h => ?_⟩
  dsimp only
  let U₀ (n : Λ) := ‖phaseFourierCoeff s₁ w₁ n f‖
  let U₁ (m : Λ) := ‖g.interpolatedDerivativeCoeff hθ₂.le none m‖
  let U₂ (n : Λ) := ‖phaseFourierCoeff s₃ w₃ n h‖
  refine summable_pairProduct_of_rect_bounds
    (fun p => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) ?_
  intro S T
  let W := (S ×ˢ T).image fun p => p.1 + p.2
  have hf (n : Λ) (hn : n ∈ S) : T.filter (fun m => n + m ∈ W) = T :=
    Finset.filter_eq_self.mpr fun m hm => by
      have hp : (n, m) ∈ S ×ˢ T := Finset.mem_product.mpr ⟨hn, hm⟩
      exact Finset.mem_image_of_mem (fun p : Λ × Λ => p.1 + p.2) hp
  have hW := hm S T W U₀ U₁ U₂ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)
  simp only [mul_zero, Real.rpow_zero, one_mul] at hW
  have hmid : Real.sqrt (∑ n ∈ T, TorusSobolev.bracket n ^ (2 * (2 - 2 * θ)) *
      U₁ n ^ 2) ≤ C * ‖g‖ := by
    simpa only [U₁, SpatialDerivative.order, Nat.cast_zero, sub_zero] using hb g T
  calc
    _ = ∑ n ∈ S, ∑ m ∈ T with n + m ∈ W, U₀ n * U₁ m * U₂ (n + m) := by
      exact Finset.sum_congr rfl fun n hn => by rw [hf n hn]
    _ ≤ _ := hW.trans (by
      have h₀ := sqrt_sum_phase_coeff_le f S
      have h₂ := sqrt_sum_phase_coeff_le h W
      have hr := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₀ hM)
        hmid (Real.sqrt_nonneg _) (by positivity)) h₂ (Real.sqrt_nonneg _) (by positivity)
      exact hr.trans_eq (by ring))

end KineticTheory.Boltzmann.AMSY
