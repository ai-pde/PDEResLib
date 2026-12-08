import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.CollisionEnergyLowerBound
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.SmoothTestDiagonalCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel

/-! # The collision contribution to the duality estimate in §7 -/

section

/-! ## Combining the diagonal bounds for the energy in the adjoint problem -/

open MeasureTheory PDEResLib
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

private theorem adjoint_error_profile_rate_le {g G A B : ℝ}
    (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * (1 + g) + B * (1 + G) ^ 2 ≤ (A + B) * (1 + g + (1 + G) ^ 2) := by
  nlinarith only [mul_nonneg hA (sq_nonneg (1 + G)),
    mul_nonneg hB (show 0 ≤ 1 + g by linarith)]

/-- In the second spatial derivatives, the coefficient depending on the
frozen perturbation is integrable in time under the energy and dissipation bounds. -/
theorem adjoint_second_diagonal_of_norm_bounds {Q α β A C₀ C₁ g G y z X : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hg : 0 ≤ g) (hG : 0 ≤ G) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : Q + α * z ^ 2 + β * X ≤ A * (1 + (C₀ * g + 1)) * y ^ 2 +
      A * (C₁ * G + 1) * y * z) :
    Q + β * X ≤
      (A * (2 + C₀) + (A * (1 + C₁)) ^ 2 / (4 * α)) * (1 + g + (1 + G) ^ 2) * y ^ 2 := by
  have h₀ : 1 + (C₀ * g + 1) ≤ (2 + C₀) * (1 + g) := by
    nlinarith only [hg, hC₀]
  have h₁ : C₁ * G + 1 ≤ (1 + C₁) * (1 + G) := by nlinarith only [hG, hC₁]
  have h₂ : A * (1 + (C₀ * g + 1)) * y ^ 2 ≤
      (A * (2 + C₀)) * (1 + g) * y ^ 2 := by
    rw [mul_assoc A (2 + C₀)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hA) (sq_nonneg _)
  have h₃ : A * (C₁ * G + 1) * y * z ≤ (A * (1 + C₁)) * (1 + G) * y * z := by
    rw [mul_assoc A (1 + C₁)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ hA) hy) hz
  have hA₀ : 0 ≤ A * (2 + C₀) := by positivity
  have hB : 0 ≤ (A * (1 + C₁)) ^ 2 / (4 * α) := by positivity
  have hb := adjoint_diagonal_le_of_error_profiles
    (B := A * (2 + C₀)) (A := A * (1 + C₁)) (G := 1 + G) (g := g) hα
    (show Q + α * z ^ 2 + β * X ≤
        (A * (1 + C₁)) * (1 + G) * y * z + (A * (2 + C₀)) * (1 + g) * y ^ 2 from
      le_trans h (by linarith only [h₂, h₃]))
  exact hb.trans (mul_le_mul_of_nonneg_right (adjoint_error_profile_rate_le hg hA₀ hB)
    (sq_nonneg _))

/-- The zeroth-order error has the same time-integrable coefficient.
Only the test's low moment uses the norm of its full spatial field. -/
theorem adjoint_top_diagonal_of_norm_bounds {Q α β A L g G Y y z X M M₀ M₁ : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hg : 0 ≤ g) (_hG : 0 ≤ G) (hY : 0 ≤ Y) (hy : Y ≤ y) (hz : 0 ≤ z)
    (_hM : 0 ≤ M) (hMb : M ≤ L * y) (hM₀ : 0 ≤ M₀) (hM₀b : M₀ ≤ g + 1)
    (hM₁ : 0 ≤ M₁) (hM₁b : M₁ ≤ G + 1)
    (h : Q + α * z ^ 2 + β * X ≤ A * (Y ^ 2 + M * M₀ * Y + M * M₁ * z)) :
    Q + β * X ≤
      (A * (1 + L) + (A * L) ^ 2 / (4 * α)) * (1 + g + (1 + G) ^ 2) * y ^ 2 := by
  have hy₀ : 0 ≤ y := hY.trans hy
  have h₀ : Y ^ 2 ≤ (1 + g) * y ^ 2 :=
    (pow_le_pow_left₀ hY hy _).trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  have h₁ : M * M₀ * Y ≤ L * (1 + g) * y ^ 2 := calc
    _ ≤ (L * y) * (g + 1) * y := mul_le_mul
      (mul_le_mul hMb hM₀b hM₀ (mul_nonneg hL hy₀)) hy hY (by positivity)
    _ = _ := by ring
  have h₂ : M * M₁ * z ≤ L * (1 + G) * y * z := calc
    _ ≤ (L * y) * (G + 1) * z :=
      mul_le_mul_of_nonneg_right (mul_le_mul hMb hM₁b hM₁ (mul_nonneg hL hy₀)) hz
    _ = _ := by ring
  have hA₀ : 0 ≤ A * (1 + L) := by positivity
  have hB : 0 ≤ (A * L) ^ 2 / (4 * α) := by positivity
  have hsum : A * (Y ^ 2 + M * M₀ * Y + M * M₁ * z) ≤
      (A * L) * (1 + G) * y * z + (A * (1 + L)) * (1 + g) * y ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) h₂) hA]
  have hb := adjoint_diagonal_le_of_error_profiles
    (B := A * (1 + L)) (A := A * L) (G := 1 + G) (g := g) hα (h.trans hsum)
  exact hb.trans (mul_le_mul_of_nonneg_right (adjoint_error_profile_rate_le hg hA₀ hB)
    (sq_nonneg _))

/-- Combine the undifferentiated and second-derivative diagonal bounds,
and retain a positive fraction of the fractional dissipation after
absorbing the spatial commutator. -/
theorem exists_adjoint_sum_diagonal_with_dissipation_le {A β₀ β₂ C : ℝ}
    (hA : 0 ≤ A) (hβ₀ : 0 < β₀) (hβ₂ : 0 < β₂) (hC : 1 ≤ C) :
    ∃ δ ε β : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < β ∧
      ∀ {z g G R₀ R₂ y e d₀ U : ℝ} {R D W : Second → ℝ},
        0 ≤ g → g ≤ δ → 0 ≤ U → 0 ≤ d₀ → (∀ i, 0 ≤ D i) →
        U ≤ C * (d₀ + ∑ i, D i) →
        R₀ + β₀ * d₀ ≤ e →
        (∀ i, R i + β₂ * D i ≤ R₂ * W i) →
        z ≤ R₀ + (∑ i, R i) + (A * g + ε) * U + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 →
        z + β * (d₀ + ∑ i, D i) ≤ e + R₂ * (∑ i, W i) + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 := by
  let β := min β₀ β₂ / 2
  have hβ : 0 < β := half_pos (lt_min hβ₀ hβ₂)
  obtain ⟨δ, ε, hδ, hε, habsorb⟩ := exists_adjoint_smallness_of_diagonal_commutator hA hβ hC
  refine ⟨δ, ε, β, hδ, hε, hβ, ?_⟩
  intro z g G R₀ R₂ y e d₀ U R D W hg hgs hU hd₀ hD hreg h₀ h₂ hbound
  have h₀' := (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left β₀ β₂) hd₀) R₀).trans h₀
  have h₂' := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_right β₀ β₂) (hD i)) (R i)).trans (h₂ i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h₂'
  have hd : R₀ + (∑ i, R i) + β * (d₀ + ∑ i, D i) ≤
      e + R₂ * (∑ i, W i) - β * (d₀ + ∑ i, D i) := by
    dsimp [β]
    linarith only [h₀', h₂']
  have h := habsorb hU hg hgs hreg hd hbound
  linarith only [h]

end KineticTheory.Boltzmann.AMSY
end

end

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- The top test profiles have almost-everywhere velocity moment bounds at orders `γ` and `1 + γ`,
uniform in the jet. -/
private theorem exists_ae_top_test_moments_le {γ k : ℝ} {m₀ : ℝ≥0}
    (hw : 5 / 2 + γ < k - 2 * (m₀ : ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (h : PhaseSobolev 0 m₀ k) (D : Finset Λ) (P : Λ → S),
      HasSchwartzTopCoeffs h P → (∀ n ∉ D, P n = 0) →
      let f (x : Position) := (finiteSchwartzField D P x).postcompCLM Complex.reCLM
      ∀ᵐ x : Position ∂volume,
        n[γ,1,f x] ≤ L * ‖h.val‖ ∧ n[1 + γ,1,f x] ≤ L * ‖h.val‖ := by
  obtain ⟨L₁, hL₁, h₁⟩ := exists_ae_low_velocity_moment_le
    (m₀ := m₀) (k := k) (p := γ) (by linarith)
  obtain ⟨L₂, hL₂, h₂⟩ := exists_ae_low_velocity_moment_le
    (m₀ := m₀) (k := k) (p := 1 + γ) (by linarith)
  let L := max L₁ L₂
  refine ⟨L, hL₁.trans (le_max_left _ _), ?_⟩
  intro h D P hP hD f
  filter_upwards [h₁ h, h₂ h, h.ae_perturbation_eq_real_finiteSchwartzField D hP hD]
    with x hx hy he
  have hnorm (r : ℝ) : n[r,1,h.perturbation x] = n[r,1,f x] := by
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [he] with v hv
    exact congrArg (bracket v ^ r * ·) hv
  exact ⟨(hnorm γ).symm.trans_le (hx.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg h.val))),
    (hnorm (1 + γ)).symm.trans_le (hy.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (norm_nonneg h.val)))⟩

/-- The adjoint background yields almost-everywhere smallness and two weighted velocity profiles
controlling its perturbation. -/
private theorem ae_adjoint_top_background_profiles {s γ k δ : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s)
    (g : PhaseSobolev 0 m₀ k) (G : PhaseSobolev s m₀ (k + γ / 2)) (hg : g.SameFunction G)
    (hδ : ∀ᵐ x : Position ∂volume, n[3 + γ + 2 * s,1,g.perturbation x] < δ) :
    ∃ M₀ M₁ : Position → ℝ, (∀ x, 0 ≤ M₀ x) ∧ (∀ x, 0 ≤ M₁ x) ∧
      MemLp M₀ 2 volume ∧ MemLp M₁ 2 volume ∧
      (eLpNorm M₀ 2 volume).toReal ≤ ‖g.val‖ + 1 ∧
      (eLpNorm M₁ 2 volume).toReal ≤ ‖G.val‖ + 1 ∧
      (∀ᵐ x : Position ∂volume, n[3 + γ + 2 * s,1,g.perturbation x] < δ ∧
        n[k,2,g.perturbation x] < M₀ x ∧ n[k + γ / 2,2,g.perturbation x] < M₁ x) := by
  let M₀ (x : Position) := n[k,2,g.perturbation x] + 1
  let M₁ (x : Position) := n[k + γ / 2,2,g.perturbation x] + 1
  obtain ⟨h₀p, h₀b⟩ := g.memLp_top_velocity_profile
  obtain ⟨h₁p, h₁b⟩ := hg.memLp_dissipation_velocity_profile hs₀
  obtain ⟨hM₀p, hM₀b⟩ := memLp_one_add_velocity_profile h₀p
  obtain ⟨hM₁p, hM₁b⟩ := memLp_one_add_velocity_profile h₁p
  have hM₀ (x : Position) : 0 ≤ M₀ x := by unfold M₀; positivity
  have hM₁ (x : Position) : 0 ≤ M₁ x := by unfold M₁; positivity
  have hB₀ := hM₀b.trans (add_le_add_left (h₀b.trans (g.norm_derivative_le none)) 1)
  have hB₁ := hM₁b.trans (add_le_add_left (h₁b.trans
    ((G.norm_derivative_inclusion_order_le hs₀ none).trans (G.norm_derivative_le none))) 1)
  refine ⟨M₀, M₁, hM₀, hM₁, hM₀p, hM₁p, hB₀, hB₁, ?_⟩
  filter_upwards [hδ] with x hx
  exact ⟨hx, lt_add_one _, lt_add_one _⟩

/-- If `q + a * z + B ≤ R`, then `q + (a / 2) * z + (a / 2) * z + B` is bounded above by `R`. -/
private theorem retain_half_profile_bound {a q z B R : ℝ} (h : q + a * z + B ≤ R) :
    q + (a / 2) * z + (a / 2) * z + B ≤ R := by
  linarith only [h]

private theorem top_adjoint_diagonal_bound_of_fourier_test {K : CollisionKernel 3}
    {s γ k δ α β A L : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s)
    (hα : 0 < α) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hdiag : AdjointTopDiagonalBound K hs₀ γ k m₀ δ α β A)
    (Q : AdjointDiagonalForm s γ k)
    (hQ : ∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K k f g h)
    (g h : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2))
    (hg : g.SameFunction G) (hh : h.SameFunction U) (hG : G.IsReal) (hU : U.IsReal)
    (hpos : g.HasNonnegativeDensity) (D : Finset Λ) (P : Λ → S)
    (hP : HasSchwartzTopCoeffs U P) (hD : ∀ n ∉ D, P n = 0)
    (hδ : ∀ᵐ x : Position ∂volume, n[3 + γ + 2 * s,1,g.perturbation x] < δ) :
    let f (x : Position) := (finiteSchwartzField D P x).postcompCLM Complex.reCLM
    (∀ᵐ x : Position ∂volume, n[γ,1,f x] ≤ L * ‖h.val‖ ∧ n[1 + γ,1,f x] ≤ L * ‖h.val‖) →
    let F := adjointTopPhase G + maxwellianPhaseAt s (k + γ / 2)
    adjointDiagonalIntegral Q F D P + (α / 2) *
      ‖(PhaseSobolev.inclusion hs₀ le_rfl U).derivative none‖ ^ 2 + β * ‖U.derivative none‖ ^ 2 ≤
      (A * (1 + L) + (A * L) ^ 2 / (4 * (α / 2))) *
        (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) * ‖h.val‖ ^ 2 := by
  intro f hMom F
  obtain ⟨M₀, M₁, hM₀, hM₁, hM₀p, hM₁p, hB₀, hB₁, hMm⟩ :=
    ae_adjoint_top_background_profiles hs₀ g G hg hδ
  have hM : 0 ≤ L * ‖h.val‖ := mul_nonneg hL (norm_nonneg h.val)
  have hbound := hdiag Q hQ g h G U hg hh hG hU hpos D P hP hD M₀ M₁ hM₀ hM₁ hM₀p hM₁p
    hMm hM hMom
  let z := ‖(PhaseSobolev.inclusion hs₀ le_rfl U).derivative none‖
  have hb := adjoint_top_diagonal_of_norm_bounds
    (Q := adjointDiagonalIntegral Q F D P + (α / 2) * z ^ 2)
    (show 0 < α / 2 by positivity) hA hL (norm_nonneg g.val) (norm_nonneg G.val)
    (norm_nonneg (h.derivative none)) (h.norm_derivative_le none)
    (norm_nonneg ((PhaseSobolev.inclusion hs₀ le_rfl U).derivative none)) hM le_rfl
    ENNReal.toReal_nonneg hB₀ ENNReal.toReal_nonneg hB₁ (retain_half_profile_bound hbound)
  exact hb

private theorem second_adjoint_diagonal_bound_of_fourier_test {K : CollisionKernel 3}
    {s γ k δ α β A C₀ C₁ : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s)
    (hα : 0 < α) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hdiag : AdjointSecondDiagonalBound K hs₀ γ k m₀ δ α β A)
    (Q : AdjointDiagonalForm s γ (k - 2 * (m₀ : ℝ)))
    (hQ : ∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K (k - 2 * (m₀ : ℝ)) f g h)
    (g h : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2))
    (hg : g.SameFunction G) (hh : h.SameFunction U) (hG : G.IsReal) (hU : U.IsReal)
    (hpos : g.HasNonnegativeDensity) (D : Finset Λ) (P : Λ → S)
    (hP : HasSchwartzTopCoeffs U P) (hD : ∀ n ∉ D, P n = 0)
    (hδ : ∀ᵐ x : Position ∂volume, n[3 + γ + 2 * s,1,g.perturbation x] < δ)
    (hB : ∀ᵐ x : Position ∂volume,
      n[k - 2 * (m₀ : ℝ),2,g.perturbation x] ≤ C₀ * ‖g.val‖ ∧
      n[k - 2 * (m₀ : ℝ) + γ / 2,2,g.perturbation x] ≤ C₁ * ‖G.val‖) (ij : Second) :
    let j : SpatialDerivative := some (.inr ij)
    adjointSecondDiagonalIntegral Q G D P ij + (α / 2) *
      ‖(PhaseSobolev.inclusion hs₀ le_rfl U).derivative j‖ ^ 2 + β * ‖U.derivative j‖ ^ 2 ≤
      (A * (2 + C₀) + (A * (1 + C₁)) ^ 2 / (4 * (α / 2))) *
        (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) * ‖h.derivative j‖ ^ 2 := by
  intro j
  have hMb (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) : 0 ≤ C * r + 1 := by positivity
  have hMm : ∀ᵐ x : Position ∂volume, n[3 + γ + 2 * s,1,g.perturbation x] < δ ∧
      n[k - 2 * (m₀ : ℝ),2,g.perturbation x] < C₀ * ‖g.val‖ + 1 ∧
      n[k - 2 * (m₀ : ℝ) + γ / 2,2,g.perturbation x] < C₁ * ‖G.val‖ + 1 := by
    filter_upwards [hδ, hB] with x hx ⟨hy, hz⟩
    exact ⟨hx, hy.trans_lt (lt_add_one _), hz.trans_lt (lt_add_one _)⟩
  have hb := hdiag Q hQ g h G U hg hh hG hU hpos D P hP hD
    (hMb _ _ hC₀ (norm_nonneg g.val)) (hMb _ _ hC₁ (norm_nonneg G.val)) hMm ij
  let z := ‖(PhaseSobolev.inclusion hs₀ le_rfl U).derivative j‖
  exact adjoint_second_diagonal_of_norm_bounds
    (Q := adjointSecondDiagonalIntegral Q G D P ij + (α / 2) * z ^ 2)
    (show 0 < α / 2 by positivity) hA hC₀ hC₁ (norm_nonneg g.val) (norm_nonneg G.val)
    (norm_nonneg (h.derivative j))
    (norm_nonneg ((PhaseSobolev.inclusion hs₀ le_rfl U).derivative j)) (retain_half_profile_bound
        hb)

/-- The real velocity density `g + μ` of a frozen background, slice by slice in position. -/
def adjointDensity {m₀ : ℝ≥0} {k : ℝ} (g : PhaseSobolev 0 m₀ k) : Position → V → ℝ :=
  let F := g.derivative none + maxwellianPhase (derivativeWeight m₀ k none)
  fun x v => (velocityRepresentative (F x) v).re

/-- Assume `HasAngularTailBound K s B`, `K.kin` is measurable, `∀ r ≥ 0, K.kin r = r ^ γ`, `s <
1`, `0 ≤ γ`, `γ ≤ 1`, and `9 / 2 < derivativeWeight m₀ k none`. Then `collisionMoment K n φ
(adjointDensity g) h.perturbation` equals `collisionMoment K n φ g.density h.perturbation`. -/
theorem adjointCollisionMoment_eq_of_density {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g h : PhaseSobolev 0 m₀ k) (n : Λ) (φ : S) :
    collisionMoment K n φ (adjointDensity g) h.perturbation =
      collisionMoment K n φ g.density h.perturbation := by
  obtain ⟨J₀, hJ₀⟩ := exists_weighted_velocity_moment _ hw
  let F := g.derivative none + maxwellianPhase (derivativeWeight m₀ k none)
  apply integral_congr_ae
  filter_upwards [ae_velocityRepresentative_add_maxwellianPhase
    (derivativeWeight m₀ k none) (g.derivative none)] with x hx
  have hmem (f : PhaseL2 0 (derivativeWeight m₀ k none)) :
      MemLp (fun v : V => bracket v ^ (3 : ℕ) * (velocityRepresentative (f x) v).re)
        1 volume := (Lp.memLp (J₀ (f x))).ae_eq (hJ₀ (f x))
  have he := weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin hx
    Filter.EventuallyEq.rfl (hmem F) (hmem (h.derivative none)) φ
  exact congrArg (UnitAddTorus.mFourier (-n) x * ·) he

/-- The real finite-mode adjoint collision moment splits into the zeroth component and the sum of
the second-order components. -/
private theorem sum_adjoint_collisionMoment_re_eq {K : CollisionKernel 3} {s γ k : ℝ}
    {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g h : PhaseSobolev 0 m₀ k) (D : Finset Λ) (P : Λ → S) :
    let L (a : SpatialDerivative) :=
      ∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n))
        (adjointDensity g) h.perturbation
    (∑ n ∈ D, (collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
      g.density h.perturbation).re) = (L none).re + ∑ ij : Second, (L (some (.inr ij))).re := by
  intro L
  simp_rw [← adjointCollisionMoment_eq_of_density hK hk hkin hs hγ hγ₁ hw g h]
  rw [← Complex.re_sum]
  have he := sum_collisionMoment_weightedAdjointModeTest (m₀ := m₀) (k := k)
    hK hk hs hγ hγ₁ hkin hw (g.derivative none + maxwellianPhase _) (h.derivative none) D P
  change (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
    (adjointDensity g) h.perturbation) = L none + ∑ ij : Second, L (some (.inr ij)) at he
  rw [he, Complex.add_re, Complex.re_sum, Complex.re_sum]

/-- The adjoint diagonal integral is the real part of the spatial integral of the velocity form on
the reconstructed Schwartz fields. -/
private theorem adjointDiagonalIntegral_eq_re_integral {K : CollisionKernel 3}
    {s γ k : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ k)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : AdjointDiagonalForm s γ k)
    (hQ : ∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K k f g h)
    (F : PhaseL2 s (k + γ / 2)) (D : Finset Λ) (P : Λ → S) :
    adjointDiagonalIntegral Q F D P =
      (∫ x : Position, Q (F x)
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))).re := by
  unfold adjointDiagonalIntegral
  exact integral_re (integrable_and_integral_adjoint_collision_finite_tests hK hfwd hs₀ hs hγ hw
    hkin Q hQ F D D P P).1


/-- The adjoint collision energy moment summed over the finite set of spatial Fourier modes. -/
private def adjointCollisionEnergyMoment (K : CollisionKernel 3) {k : ℝ} {m₀ : ℝ≥0}
    (g h : PhaseSobolev 0 m₀ k) (D : Finset Λ) (P : Λ → S) : ℝ :=
  ∑ n ∈ D, (collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
    g.density h.perturbation).re

/-- A bound splitting the finite-mode adjoint collision energy moment into diagonal contributions
and error terms. -/
private def AdjointCollisionSplitBound (K : CollisionKernel 3) {s γ k : ℝ} {m₀ : ℝ≥0}
    (Q₀ : AdjointDiagonalForm s γ k)
    (Q₂ : AdjointDiagonalForm s γ (k - 2 * (m₀ : ℝ))) (A : ℝ) : Prop :=
  ∀ (g h : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2)),
    g.SameFunction G → h.SameFunction U → G.IsReal → U.IsReal →
    ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
    ∀ ε > 0,
      adjointCollisionEnergyMoment K g h D P ≤
        adjointDiagonalIntegral Q₀ (adjointTopPhase G + maxwellianPhaseAt s (k + γ / 2)) D P +
          (∑ ij : Second, adjointSecondDiagonalIntegral Q₂ G D P ij) +
          (A * ‖g.val‖ + ε) * ‖U.val‖ ^ 2 + A ^ 2 / (4 * ε) * ‖G.val‖ ^ 2 * ‖h.val‖ ^ 2

/-- The weighted collision tests admit forms satisfying the adjoint diagonal splitting estimate.
-/
private theorem exists_adjoint_collision_split_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    ∃ (Q₀ : AdjointDiagonalForm s γ k) (Q₂ : AdjointDiagonalForm s γ w) (A : ℝ),
      0 ≤ A ∧
      (∀ f g h : S, Q₀ (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K k f g h) ∧
      (∀ f g h : S, Q₂ (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      AdjointCollisionSplitBound (m₀ := m₀) K Q₀ Q₂ A := by
  intro w
  have hkw : w ≤ k := by dsimp [w]; linarith [m₀.property]
  have hw₀ : 9 / 2 < w := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hk₀ := hw₀.trans_le hkw
  have hk' : 9 / 2 < derivativeWeight m₀ k none := by
    simpa only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
      using hk₀
  obtain ⟨_, _, Q₀, _, hQ₀⟩ :=
    exists_weightedCollisionFourierTest_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ (hw.trans_le hkw)
  obtain ⟨Q₂, hQ₂, A, hA, hcomm⟩ :=
    exists_second_adjoint_collisionMoment_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ hw
  refine ⟨Q₀, Q₂, A, hA, hQ₀, hQ₂, ?_⟩
  intro g h G U hg hh hG hU D P hP hD ε hε
  let F := adjointTopPhase G + maxwellianPhaseAt s (k + γ / 2)
  let F₂ := adjointFrozenPhase G + maxwellianPhaseAt s (w + γ / 2)
  let L (a : SpatialDerivative) :=
    ∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n))
      (adjointDensity g) h.perturbation
  let R (ij : Second) := adjointSecondDiagonalIntegral Q₂ G D P ij
  have hsplit := sum_adjoint_collisionMoment_re_eq hK hk hkin hs hγ.le hγ₁ hk' g h D P
  have htopEq := sum_top_adjoint_collisionMoment_eq hK hfwd hk hs₀ hs hγ hγ₁ hkin hk₀
    Q₀ hQ₀ g h G U hg hh hG hU D P hP hD
  have hdiag₀ := adjointDiagonalIntegral_eq_re_integral hK hfwd hs₀ hs hγ
    (by linarith : 0 ≤ k) hkin Q₀ hQ₀ F D P
  have htop : (L none).re = adjointDiagonalIntegral Q₀ F D P :=
    (congrArg Complex.re htopEq).trans hdiag₀.symm
  have hdiag₂ (ij : Second) :
      R ij = (∫ x : Position, Q₂ (F₂ x)
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D
          (fun n => SpatialDerivative.symbol (some (.inr ij)) n • P n) x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D
          (fun n => SpatialDerivative.symbol (some (.inr ij)) n • P n) x))).re :=
    adjointDiagonalIntegral_eq_re_integral hK hfwd hs₀ hs hγ
      (by linarith : 0 ≤ w) hkin Q₂ hQ₂ F₂ D _
  have hcomm' := hcomm g h G U hg hh hG hU D P hP hD ε hε
  have hc : (∑ ij : Second, (L (some (.inr ij))).re) ≤
      (∑ ij : Second, R ij) + (A * ‖g.val‖ + ε) * ‖U.val‖ ^ 2 +
        A ^ 2 / (4 * ε) * ‖G.val‖ ^ 2 * ‖h.val‖ ^ 2 := by
    rw [show (∑ ij, R ij) = _ from Finset.sum_congr rfl fun ij _ => hdiag₂ ij]
    exact hcomm'
  change adjointCollisionEnergyMoment K g h D P = (L none).re + _ at hsplit
  change adjointCollisionEnergyMoment K g h D P ≤ adjointDiagonalIntegral Q₀ F D P + _ + _ + _
  rw [hsplit, htop]
  linarith only [hc]

/-- The spatial collision bound in the energy of §6 with a positive
fraction of the fractional dissipation retained. -/
def CollisionEnergyDissipationBound (K : CollisionKernel 3) {s : ℝ} (hs : 0 ≤ s)
    (γ k δ α β A : ℝ) (m₀ : ℝ≥0) : Prop :=
  ∀ (g h : PhaseSobolev 0 m₀ k) (G U : PhaseSobolev s m₀ (k + γ / 2)),
    g.SameFunction G → h.SameFunction U → G.IsReal → U.IsReal → g.HasNonnegativeDensity →
    ‖g.val‖ ≤ δ → ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P →
    (∀ n ∉ D, P n = 0) →
    (∑ n ∈ D, (collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
      g.density h.perturbation).re) + α * (PhaseSobolev.inclusion hs le_rfl U).energy +
      β * U.energy ≤ A * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) * h.energy

/-- Combining the zeroth-order, second-order, and remainder bounds gives a single adjoint energy
rate proportional to `r * E`. -/
private theorem adjoint_energy_rate_le {r g G z wSum C D A₀ A₂ h E : ℝ}
    (hg : 0 ≤ g) (hG : 0 ≤ G) (_hS : 0 ≤ wSum) (hh : 0 ≤ h) (hSh : wSum ≤ h)
    (hE : h ≤ C * E) (_hC : 0 ≤ C)
    (hD : 0 ≤ D) (hA₀ : 0 ≤ A₀) (hA₂ : 0 ≤ A₂)
    (hr : r = 1 + g + (1 + G) ^ 2)
    (hz : z ≤ A₀ * r * h + (A₂ * r) * wSum + D * G ^ 2 * h) :
    z ≤ ((A₀ + A₂ + D) * C) * r * E := by
  have hr₀ : 0 ≤ r := by rw [hr]; positivity
  have hG₂ : G ^ 2 ≤ r := by rw [hr]; nlinarith only [hg, hG]
  have h₂ := mul_le_mul_of_nonneg_left hSh (mul_nonneg hA₂ hr₀)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂ hD) hh
  have he := mul_le_mul_of_nonneg_left hE (mul_nonneg
    (add_nonneg (add_nonneg hA₀ hA₂) hD) hr₀)
  linarith only [hz, h₂, h₃, he]

/-- A sufficiently small background jet norm gives simultaneous almost-everywhere smallness at the
two adjoint thresholds. -/
private theorem exists_ae_adjoint_smallness_of_norm {p k δ₀ δ₂ δ₃ : ℝ} {m₀ : ℝ≥0}
    (hw : 3 / 2 + p < k - 2 * (m₀ : ℝ)) (h₀ : 0 < δ₀) (h₂ : 0 < δ₂) (h₃ : 0 < δ₃) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₃ ∧ ∀ (g : PhaseSobolev 0 m₀ k), ‖g.val‖ ≤ δ →
      ∀ᵐ x : Position ∂volume,
        n[p,1,g.perturbation x] < δ₀ ∧ n[p,1,g.perturbation x] < δ₂ := by
  obtain ⟨B, hB, hb⟩ := exists_ae_low_velocity_moment_le (m₀ := m₀) hw
  let a := min δ₀ δ₂
  let r := a / (2 * (1 + B))
  have ha : 0 < a := lt_min h₀ h₂
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min r δ₃, lt_min hr h₃, min_le_right _ _, fun g hg => ?_⟩
  have hle : B * ‖g.val‖ ≤ a / 2 := calc
    _ ≤ (1 + B) * r := mul_le_mul
      (show B ≤ 1 + B by linarith) (hg.trans (min_le_left _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [r]; field_simp
  have hlt : B * ‖g.val‖ < a := hle.trans_lt (by linarith)
  exact (hb g).mono fun _ hx =>
    ⟨(hx.trans_lt hlt).trans_le (min_le_left _ _), (hx.trans_lt hlt).trans_le (min_le_right _ _)⟩

/-- The collision part of (7.6) is bounded above by the energy of the
smooth adjoint test times a time-integrable function of the frozen background. -/
theorem exists_collision_energy_dissipation_bound {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ : ℝ≥0} (hK : AMSYKernel K s γ)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    ∃ δ α β A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 ≤ A ∧ α = angularCosineLoss K 2 / 32 ∧
      CollisionEnergyDissipationBound K hK.s_pos.le γ k δ α β A m₀ := by
  obtain ⟨⟨_, hKt⟩, hfwd, hk, hkin, hs₀, hs, hγ, hγ₁, ⟨a, _, _, _, _, _, _⟩⟩ := id hK
  let w := k - 2 * (m₀ : ℝ)
  have hkw : w ≤ k := by dsimp [w]; linarith [m₀.property]
  have hkp := hw.trans_le hkw
  obtain ⟨δ₀, α₀, β₀, A₀, hδ₀, hα₀, hβ₀, hA₀, hα₀eq, htop⟩ :=
    exists_integral_adjoint_top_diagonal_le (m₀ := m₀) hK hkp
  obtain ⟨δ₂, α₂, β₂, A₂, hδ₂, hα₂, hβ₂, hA₂, hα₂eq, hsecond⟩ :=
    exists_integral_adjoint_second_diagonal_le hK hw
  obtain ⟨Q₀, Q₂, A, hA, hQ₀, hQ₂, hsplit⟩ :=
    exists_adjoint_collision_split_le hKt hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ hw
  obtain ⟨Cᵤ, hCᵤ, hNu⟩ :=
    exists_norm_sq_le_energy (m₀ := m₀) (k := k + γ / 2) (s := s)
  obtain ⟨Cₑ, hCₑ, hNe⟩ := exists_norm_sq_le_energy (m₀ := m₀) (k := k) (s := 0)
  obtain ⟨δ₃, ε, β, hδ₃, hε, hβ, hsum⟩ :=
    exists_adjoint_sum_diagonal_with_dissipation_le hA hβ₀ hβ₂ hCᵤ
  obtain ⟨δ, hδ, hδ', hsmall⟩ := exists_ae_adjoint_smallness_of_norm
    (p := 3 + γ + 2 * s) (m₀ := m₀) (k := k)
    (by linarith [le_max_right (4 + γ) (3 + γ + 2 * s)]) hδ₀ hδ₂ hδ₃
  obtain ⟨L, hL, hmom⟩ := exists_ae_top_test_moments_le (m₀ := m₀) (γ := γ) (k := k)
    (by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)])
  obtain ⟨C₀, C₁, hC₀, hC₁, hprofiles⟩ :=
    exists_ae_frozen_common_profiles_le (m₀ := m₀) (k := k) (γ := γ) hs₀.le
  let B₀ := A₀ * (1 + L) + (A₀ * L) ^ 2 / (4 * (α₀ / 2))
  let B₂ := A₂ * (2 + C₀) + (A₂ * (1 + C₁)) ^ 2 / (4 * (α₂ / 2))
  let B₃ := A ^ 2 / (4 * ε)
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  have hB₂ : 0 ≤ B₂ := by unfold B₂; positivity
  have hB₃ : 0 ≤ B₃ := by unfold B₃; positivity
  let α := α₀ / 2
  have hαeq : α = angularCosineLoss K 2 / 32 := by unfold α; rw [hα₀eq]; ring
  have hα₂' : α₂ / 2 = α := by unfold α; rw [hα₂eq, hα₀eq]
  refine ⟨δ, α, β, (B₀ + B₂ + B₃) * Cₑ, hδ, by unfold α; positivity,
    hβ, by positivity, hαeq, ?_⟩
  intro g h G U hg hh hG hU hpos hgn D P hP hD
  let F := adjointTopPhase G + maxwellianPhaseAt s (k + γ / 2)
  let r := 1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2
  let U₀ := PhaseSobolev.inclusion hs₀.le le_rfl U
  let Z₀ := ‖U₀.derivative none‖ ^ 2
  let Z (ij : Second) := ‖U₀.derivative (some (.inr ij))‖ ^ 2
  let R (ij : Second) := adjointSecondDiagonalIntegral Q₂ G D P ij + α * Z ij
  let R₀ := adjointDiagonalIntegral Q₀ F D P + α * Z₀
  let X (ij : Second) := ‖U.derivative (some (.inr ij))‖ ^ 2
  let W (ij : Second) := ‖h.derivative (some (.inr ij))‖ ^ 2
  let z := adjointCollisionEnergyMoment K g h D P + α * U₀.energy
  have hδ₀' := (hsmall g hgn).mono fun _ hx => hx.1
  have hδ₂' := (hsmall g hgn).mono fun _ hx => hx.2
  have hM := hmom h D P (fun n => (hh n).trans (hP n)) hD
  have ht := top_adjoint_diagonal_bound_of_fourier_test hs₀.le hα₀ hA₀.le hL htop Q₀ hQ₀
    g h G U hg hh hG hU hpos D P hP hD hδ₀' hM
  have hsec (ij : Second) : R ij + β₂ * X ij ≤ (B₂ * r) * W ij := by
    have hi := second_adjoint_diagonal_bound_of_fourier_test hs₀.le hα₂ hA₂.le hC₀ hC₁ hsecond
      Q₂ hQ₂ g h G U hg hh hG hU hpos D P hP hD hδ₂' (hprofiles g G hg) ij
    dsimp only at hi
    unfold R X
    rw [← hα₂']
    exact hi
  have hz₀ := hsplit g h G U hg hh hG hU D P hP hD ε hε
  have hz : z ≤ R₀ + (∑ ij, R ij) + (A * ‖g.val‖ + ε) * ‖U.val‖ ^ 2 +
      A ^ 2 / (4 * ε) * ‖G.val‖ ^ 2 * ‖h.val‖ ^ 2 := by
    unfold z R₀ R Z₀ Z PhaseSobolev.energy
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [hz₀]
  have hb := hsum (R := R) (D := X) (W := W) (z := z) (R₀ := R₀)
    (norm_nonneg g.val) (hgn.trans hδ') (sq_nonneg ‖U.val‖) (sq_nonneg ‖U.derivative none‖)
    (fun _ => sq_nonneg _) (hNu U).2 ht hsec hz
  have hW : (∑ ij, W ij) ≤ ‖h.val‖ ^ 2 := by
    exact (le_add_of_nonneg_left (sq_nonneg ‖h.derivative none‖)).trans (hNe h).1
  exact adjoint_energy_rate_le (norm_nonneg g.val) (norm_nonneg G.val)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _) hW (hNe h).2
    (by linarith) hB₃ hB₀ hB₂ rfl hb



end KineticTheory.Boltzmann.AMSY
