import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedCollisionModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedZeroth

/-! # Bounds on the physical mixed collision moments for the forward source -/

open Filter MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- The weighted jet space `WeightedJet s m w`. -/
local notation "J[" s "," m "," w "]" => WeightedJet s m w
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => Fin 3 → ℤ
/-- Ordered coordinate pairs indexing distinct second-order partial derivatives in dimension
three. -/
private abbrev MixedSecond := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `φ` represents the top spatial Fourier coefficients of `F` by Schwartz functions, `∀ n
∉ A, φ n = 0`, and `f.SameTopCoeffs F`. Then for almost every `x : Position` with respect to
`volume`, `((f.component none) x).toDistribution` equals `(finiteSchwartzField A φ x : 𝓢'(Vel 3,
ℂ))`. -/
private theorem ae_mixed_trial_top_finite {r s w : ℝ} {m₀ : ℝ≥0}
    (f : J[0, m₀, r]) (F : J[s, m₀, w]) (hTop : f.SameTopCoeffs F)
    (A : Finset Modes) (φ : Modes → S)
    (hφ : HasSchwartzTopCoeffs F φ) (hA : ∀ n ∉ A, φ n = 0) :
    ∀ᵐ x : Position ∂volume, ((f.component none) x).toDistribution =
      (finiteSchwartzField A φ x : 𝓢'(Vel 3, ℂ)) := by
  have hf := hTop.ae_component_toDistribution_eq none
  filter_upwards [hf, F.ae_component_finiteSchwartzField none A hφ hA] with x h₁ h₂
  rw [h₁, h₂, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  simp only [SpatialDerivative.symbol, one_smul]

set_option maxHeartbeats 925000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The second-derivative mixed bound on the physical adjoint moment, for finite modes. -/
theorem exists_mixedCollision_second_physical_bound {K : CollisionKernel 3} {s γ k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (ij : MixedSecond) :
    ∃ C ≥ (0 : ℝ), ∀ (f g : J[0, m₀, k]) (F : J[s, m₀, k + γ / 2])
        (G : J[s, m₀, k + γ / 2 + 2 * s]) (h : J[s, m₀, k + γ / 2]),
      F.IsReal → G.IsReal → f.SameTopCoeffs F → g.SameTopCoeffs G →
      ∀ (A₁ A₂ A₃ : Finset Modes) (φ ψ ζ : Modes → S),
        HasSchwartzTopCoeffs F φ → HasSchwartzTopCoeffs G ψ → HasSchwartzTopCoeffs h ζ →
        (∀ n ∉ A₁, φ n = 0) → (∀ n ∉ A₂, ψ n = 0) → (∀ n ∉ A₃, ζ n = 0) →
        |∑ n ∈ A₃, (collisionMoment K n (adjointComponentTest m₀ k (some (.inr ij)) n (ζ n))
          f.perturbation g.perturbation).re| ≤ C * ((‖f‖ * ‖G‖ + ‖F‖ * ‖g‖) * ‖h‖) := by
  obtain ⟨C, hC, bound⟩ := @exists_mixedCollision_second_mode_bound K s γ k B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw ij
  refine ⟨C, hC, ?_⟩
  intro f g F G h hFReal hGReal hf hg A₁ A₂ A₃ φ ψ ζ hφ hψ hζ hA₁ hA₂ hA₃
  let a : SpatialDerivative := some (.inr ij)
  have hWeight : derivativeWeight m₀ k a = k - 2 * (m₀ : ℝ) := by
    simp only [a, derivativeWeight, SpatialDerivative.order, Nat.cast_ofNat]
    ring
  have hk₂ : 0 ≤ derivativeWeight m₀ k a := by
    rw [hWeight]
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hk₀ : 9 / 2 < derivativeWeight m₀ k none := by
    simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s), m₀.coe_nonneg]
  let pf := ae_mixed_trial_top_finite f F hf A₁ φ hφ hA₁
  let pg := ae_mixed_trial_top_finite g G hg A₂ ψ hψ hA₂
  have hReal : ∀ᵐ x : Position ∂volume,
      (∀ v, (finiteSchwartzField A₁ φ x v).im = 0) ∧
        (∀ v, (finiteSchwartzField A₂ ψ x v).im = 0) := by
    simpa only [SpatialDerivative.symbol, one_smul] using
      (F.ae_real_finiteSchwartzField hFReal none A₁ hφ hA₁).and
        (G.ae_real_finiteSchwartzField hGReal none A₂ hψ hA₂)
  let formula := @sum_adjointComponent_collisionMoment_finite_modes K s γ
    (derivativeWeight m₀ k none) k B m₀ hK hfwd hk hs₀ hs hγ hγ₁ hk₀ a hk₂ hkin
  have hEq := formula (f.component none) (g.component none) A₁ A₂ A₃ φ ψ ζ pf pg hReal
  have hMode := bound f g F G h hf hg A₁ A₂ A₃ φ ψ ζ hφ hψ hζ hA₁ hA₂ hA₃
  rw [hWeight] at hEq
  have hRe := congrArg (fun z : ℂ => |z.re|) hEq
  unfold WeightedJet.perturbation
  simpa only [a, Complex.re_sum] using hRe.le.trans ((Complex.abs_re_le_norm _).trans hMode)

open scoped ProjectedSpace

/-- The real weighted jet space `WeightedJet.realSubmodule s m w`. -/
local notation "Y[" s "," m "," w "]" => WeightedJet.realSubmodule s m w

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical zeroth adjoint moment equals the mixed spatial pairing on finite modes. -/
theorem mixedCollision_zeroth_physical_eq {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hk₀ : 9 / 2 < k) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : RealWeightedCollisionForm K s γ k)
    (F H : Y[s, m₀, k + γ / 2]) (G : Y[s, m₀, k + γ / 2 + 2 * s + 2 * m₀])
    (f g : J[0, m₀, k]) (hf : f.SameTopCoeffs F.val) (hg : g.SameTopCoeffs G.val)
    (A C D : Finset Modes) (φ ψ ζ : Modes → S)
    (hF : HasSchwartzTopCoeffs F.val φ) (hG : HasSchwartzTopCoeffs G.val ψ)
    (hH : HasSchwartzTopCoeffs H.val ζ)
    (hφ : ∀ n ∉ A, φ n = 0) (hψ : ∀ n ∉ C, ψ n = 0) (hζ : ∀ n ∉ D, ζ n = 0) :
    let d := k + γ / 2
    let e := d + 2 * s
    let hd : d ≤ derivativeWeight m₀ d none := by simp [derivativeWeight, SpatialDerivative.order]
    let he : e ≤ e + 2 * (m₀ : ℝ) - 2 * m₀ := by linarith
    let J := realVelocityInclusion (t := s) (v := d) (w := d) hs₀.le le_rfl
    let μ := (volume : Measure Position)
    (∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k none n (ζ n))
      f.perturbation g.perturbation) =
      ∫ x, Q.pairing (J (forwardSquareComponent le_rfl none hd F x))
        (forwardBoundedComponent le_rfl he G x) (forwardSquareComponent le_rfl none hd H x)
        ∂μ := by
  intro d e hd he J μ
  have hkNonneg : 0 ≤ k := by linarith
  have hdw : derivativeWeight m₀ k none = k := by simp [derivativeWeight, SpatialDerivative.order]
  have hwd : 9 / 2 < derivativeWeight m₀ k none := by rw [hdw]; exact hk₀
  have hwd₀ : 0 ≤ derivativeWeight m₀ k none := by rw [hdw]; exact hkNonneg
  let pf := ae_mixed_trial_top_finite f F.val hf A φ hF hφ
  let pg := ae_mixed_trial_top_finite g G.val hg C ψ hG hψ
  have hReal : ∀ᵐ x : Position ∂volume,
      (∀ v, (finiteSchwartzField A φ x v).im = 0) ∧
        (∀ v, (finiteSchwartzField C ψ x v).im = 0) := by
    simpa only [SpatialDerivative.symbol, one_smul] using
      (F.val.ae_real_finiteSchwartzField F.property none A hF hφ).and
        (G.val.ae_real_finiteSchwartzField G.property none C hG hψ)
  let finite := @sum_adjointComponent_collisionMoment_finite_modes K s γ
    (derivativeWeight m₀ k none) k B m₀ hK hfwd hk hs₀ hs hγ hγ₁ hwd none hwd₀ hkin
  have hFinite := finite (f.component none) (g.component none) A C D φ ψ ζ pf pg hReal
  let pairingEq := @mixedCollision_zeroth_component_eq_fourier K s γ k B m₀
    hK hfwd hs₀ hs hγ hkNonneg hkin Q
  let hPairing := pairingEq F H G A C D φ ψ ζ hF hG hH hφ hψ hζ
  unfold WeightedJet.perturbation
  refine Eq.trans ?_ hPairing.symm
  simpa only [hdw, SpatialDerivative.symbol, norm_one, one_pow, Complex.ofReal_one, one_mul]
    using hFinite

/-- The zeroth-order mixed estimate rescales with the larger of the two products of inclusion
constants. -/
private theorem mixed_zeroth_scale_bound {b nF nH nG n₀ n : ℝ}
    {dF dH dG d₀ xF xH xG x₀ xg Z : ℝ}
    (hb : 0 ≤ b) (hn : 0 ≤ n) (hxg : 0 ≤ xg)
    (hF : 0 ≤ nF) (hH : 0 ≤ nH) (hG : 0 ≤ nG) (h₀ : 0 ≤ n₀)
    (hDF : nF ≤ dF * xF) (hDH : nH ≤ dH * xH)
    (hDG : nG ≤ dG * xG) (hD₀ : n₀ ≤ d₀ * x₀)
    (hxF : 0 ≤ xF) (hxG : 0 ≤ xG) (hx₀ : 0 ≤ x₀)
    (hZ : 0 ≤ d₀) (h : Z ≤ b * (nG * n₀ + n * xg * nF) * nH) :
    Z ≤ (b * (max (d₀ * dG) (n * dF)) * dH) * (x₀ * xG + xF * xg) * xH := by
  have h1 := mul_le_mul hD₀ hDG hG (mul_nonneg hZ hx₀)
  have h2 := mul_le_mul_of_nonneg_left hDF (mul_nonneg hn hxg)
  have hfirst : nG * n₀ ≤ max (d₀ * dG) (n * dF) * (x₀ * xG) := by
    calc
      nG * n₀ = n₀ * nG := mul_comm _ _
      _ ≤ (d₀ * x₀) * (dG * xG) := h1
      _ = (d₀ * dG) * (x₀ * xG) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hx₀ hxG)
  have hsecond : n * xg * nF ≤ max (d₀ * dG) (n * dF) * (xF * xg) := by
    calc
      _ ≤ n * xg * (dF * xF) := h2
      _ = (n * dF) * (xF * xg) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hxF hxg)
  let budget := max (d₀ * dG) (n * dF) * (x₀ * xG + xF * xg)
  have hS : nG * n₀ + n * xg * nF ≤ budget := by
    dsimp [budget]
    rw [mul_add]
    exact add_le_add hfirst hsecond
  have hpos : 0 ≤ budget :=
    (add_nonneg (mul_nonneg hG h₀) (mul_nonneg (mul_nonneg hn hxg) hF)).trans hS
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hS hb) hDH hH
    (mul_nonneg hb hpos)).trans_eq ?_)
  dsimp [budget]
  ring

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The zeroth-component inequality, expressed in the full low and high profile norms. -/
theorem exists_mixedCollision_zeroth_profile_bound {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k)
    (Q : RealWeightedCollisionForm K s γ k) :
    let d := k + γ / 2
    let e := d + 2 * s
    let hd : d ≤ derivativeWeight m₀ d none := by simp [derivativeWeight, SpatialDerivative.order]
    let he : e ≤ e + 2 * (m₀ : ℝ) - 2 * m₀ := by linarith
    let J := realVelocityInclusion (t := s) (v := d) (w := d) hs₀.le le_rfl
    let I := forwardRealInclusion (m₀ := m₀) hs₀.le (show k ≤ d by dsimp [d]; linarith)
    ∃ C ≥ (0 : ℝ), ∀ (F H : Y[s, m₀, d]) (G : Y[s, m₀, e + 2 * m₀])
      (g : Y[0, m₀, k + 2 * m₀]), g.val.SameTopCoeffs G.val →
      |(∫ x, Q.pairing (J (forwardSquareComponent le_rfl none hd F x))
        (forwardBoundedComponent le_rfl he G x) (forwardSquareComponent le_rfl none hd H x)
        ∂(volume : Measure Position)).re| ≤
        C * (‖(I F).val‖ * ‖G.val‖ + ‖F.val‖ * ‖g.val‖) * ‖H.val‖ := by
  intro d e hd he J I
  let hk₀ : k ≤ derivativeWeight m₀ k none := by simp [derivativeWeight, SpatialDerivative.order]
  let hk₁ : k ≤ k + 2 * (m₀ : ℝ) - 2 * m₀ := by linarith
  let L := forwardSquareComponent (s := s) (t := s) le_rfl none hd
  let L₀ := forwardSquareComponent (s := 0) (t := 0) le_rfl none hk₀
  let U := forwardBoundedComponent (s := s) (t := s) le_rfl he
  let N := lowerBackgroundBound 0 hk₁
  have hN : 0 ≤ N := (lowerBackgroundBound_pos 0 hk₁).le
  let estimate := @exists_mixedCollision_zeroth_component_bound K s γ k B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw Q
  obtain ⟨b, hb, hB⟩ := estimate
  refine ⟨b * max (‖L₀‖ * ‖U‖) (N * ‖L‖) * ‖L‖, ?_, ?_⟩
  · have hMax : 0 ≤ max (‖L₀‖ * ‖U‖) (N * ‖L‖) :=
      (mul_nonneg (norm_nonneg L₀) (norm_nonneg U)).trans (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hb hMax) (norm_nonneg L)
  · intro F H G g hg
    let bound := hB F H G g hg
    apply mixed_zeroth_scale_bound hb hN (norm_nonneg _)
      (norm_nonneg (L F)) (norm_nonneg (L H)) (norm_nonneg (U G)) (norm_nonneg (L₀ (I F)))
      (L.le_opNorm F) (L.le_opNorm H) (U.le_opNorm G) (L₀.le_opNorm (I F))
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg L₀)
    exact bound

/-- Assume `z = a + ∑ i, b i`, `|a| ≤ C₀ * D`, and `∀ i, |b i| ≤ C i * D`. Then the absolute value
of `z` is bounded above by `(C₀ + ∑ i, C i) * D`. -/
private theorem abs_sum_mixed_components {ι : Type*} [Fintype ι] {z a D C₀ : ℝ} {b C : ι → ℝ}
    (he : z = a + ∑ i, b i) (ha : |a| ≤ C₀ * D) (hb : ∀ i, |b i| ≤ C i * D) :
    |z| ≤ (C₀ + ∑ i, C i) * D := by
  rw [he, add_mul, Finset.sum_mul]
  exact (abs_add_le _ _).trans (add_le_add ha
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i)))

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the physical weighted adjoint moment, the sharp mixed bound sums
the zeroth and the three-dimensional second-order spatial contributions. -/
theorem exists_finite_mixed_physical_bound {K : CollisionKernel 3} {s γ k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let d := k + γ / 2
    let e := d + 2 * s
    let hkd : k ≤ d := by dsimp [d]; linarith
    let hke : k ≤ e := by dsimp [e, d]; linarith
    let hge : k + 2 * (m₀ : ℝ) ≤ e + 2 * m₀ := add_le_add_left hke _
    let I := forwardRealInclusion (m₀ := m₀) hs₀.le hkd
    let L := forwardRealInclusion (m₀ := m₀) hs₀.le hge
    let U := forwardRealInclusion (s := 0) (t := 0) le_rfl
      (show k ≤ k + 2 * (m₀ : ℝ) by linarith [m₀.coe_nonneg])
    ∃ C ≥ (0 : ℝ), ∀ (F H : Y[s, m₀, d]) (G : Y[s, m₀, e + 2 * m₀])
      (A₁ A₂ A₃ : Finset Modes) (φ ψ ζ : Modes → S),
      HasSchwartzTopCoeffs F.val φ → HasSchwartzTopCoeffs G.val ψ →
      HasSchwartzTopCoeffs H.val ζ →
      (∀ n ∉ A₁, φ n = 0) → (∀ n ∉ A₂, ψ n = 0) → (∀ n ∉ A₃, ζ n = 0) →
      |∑ n ∈ A₃, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ζ n))
        (I F).val.perturbation (U (L G)).val.perturbation).re| ≤
        C * ((‖(I F).val‖ * ‖G.val‖ + ‖F.val‖ * ‖(L G).val‖) * ‖H.val‖) := by
  intro d e hkd hke hge I L U
  have hw' : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k :=
    hw.trans_le (sub_le_self _ (by positivity))
  have hk₀ : 9 / 2 < k := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  let he : e ≤ e + 2 * (m₀ : ℝ) := by linarith [m₀.coe_nonneg]
  let J := forwardRealInclusion (m₀ := m₀) (s := s) (t := s) le_rfl he
  obtain ⟨Q⟩ := @exists_weightedCollision_real_weightedL2_extension K s γ k B
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw'
  let zeroBound := @exists_mixedCollision_zeroth_profile_bound K s γ k B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw' Q
  obtain ⟨C₀, hC₀, hZero⟩ := zeroBound
  let secondBound := @exists_mixedCollision_second_physical_bound K s γ k B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  choose C₂ hC₂ hSecond using secondBound
  let N := max ‖U‖ ‖J‖
  have hN : 0 ≤ N := (norm_nonneg U).trans (le_max_left _ _)
  refine ⟨C₀ + ∑ i : MixedSecond, C₂ i * N,
    add_nonneg hC₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hC₂ i) hN), ?_⟩
  intro F H G A₁ A₂ A₃ φ ψ ζ hF hG hH hφ hψ hζ
  let f := (I F).val
  let g := (U (L G)).val
  let hFtop : f.SameTopCoeffs F.val := fun n =>
    F.val.toDistribution_coeff_inclusion hs₀.le hkd none n
  let hLtop : (L G).val.SameTopCoeffs G.val := fun n =>
    G.val.toDistribution_coeff_inclusion hs₀.le hge none n
  let hUtop : g.SameTopCoeffs (L G).val := fun n =>
    (L G).val.toDistribution_coeff_inclusion le_rfl
      (show k ≤ k + 2 * (m₀ : ℝ) by linarith [m₀.coe_nonneg]) none n
  let hGtop : g.SameTopCoeffs G.val := fun n => (hUtop n).trans (hLtop n)
  let moment (a : SpatialDerivative) :=
    ∑ n ∈ A₃, (collisionMoment K n (adjointComponentTest m₀ k a n (ζ n))
      f.perturbation g.perturbation).re
  let budget := (‖f‖ * ‖G.val‖ + ‖F.val‖ * ‖(L G).val‖) * ‖H.val‖
  let splitting := @sum_polynomialMixedTest_eq_components K s γ k B m₀
    hK hk hs hγ.le hγ₁ hkin (hk₀.trans_le (by simp [derivativeWeight, SpatialDerivative.order]))
  refine abs_sum_mixed_components (splitting A₃ f g ζ) ?_ ?_
  · let physical := @mixedCollision_zeroth_physical_eq K s γ k B m₀
      hK hfwd hk hs₀ hs hγ hγ₁ hk₀ hkin Q
    let heq := physical F H G f g hFtop hGtop A₁ A₂ A₃ φ ψ ζ hF hG hH hφ hψ hζ
    have hRe := congrArg (fun z : ℂ => |z.re|) heq
    have h := hZero F H G (L G) hLtop
    have h' := hRe.le.trans (h.trans_eq (mul_assoc C₀ _ _))
    simpa only [Complex.re_sum] using h'
  · intro i
    let hTop : g.SameTopCoeffs (J G).val := fun n => (hGtop n).trans
      ((G.val.toDistribution_coeff_inclusion le_rfl he none n).symm)
    let hJG := hasSchwartzTopCoeffs_inclusion le_rfl he hG
    let bound := hSecond i f g F.val (J G).val H.val F.property (J G).property hFtop hTop
    have heq := bound A₁ A₂ A₃ φ ψ ζ hF hJG hH hφ hψ hζ
    have hN₁ : ‖(J G).val‖ ≤ N * ‖G.val‖ :=
      (J.le_opNorm G).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hN₂ : ‖g‖ ≤ N * ‖(L G).val‖ :=
      (U.le_opNorm (L G)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hN₁ (norm_nonneg f))
      (mul_le_mul_of_nonneg_left hN₂ (norm_nonneg F.val))
    refine heq.trans (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsum (norm_nonneg H.val)) (hC₂ i)) ?_)
    change _ ≤ (C₂ i * N) * budget
    dsimp only [budget]
    ring_nf
    rfl

end KineticTheory.Boltzmann.AMSY
