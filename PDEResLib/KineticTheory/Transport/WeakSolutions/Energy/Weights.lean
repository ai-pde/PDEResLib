import PDEResLib.KineticTheory.Transport.WeakSolutions.Energy.DampedEnergy

/-! # Weighted solutions of the transport equation

If `f` solves `∂ₜf + v·∇ₓf = S` weakly and `w` is a smooth phase weight, then `w f` solves the
equation with source `S(w ·) + (v·∇ₓw) f`. When `w > 0` this is the phase potential
`c = (v·∇ₓw) / w`, and when `|v·∇ₓw| ≤ C w` (a bounded commutator, as for the weights
`(1 + |x|² + |v|²)^{-k}`) the energy identity of `w f` holds with no further hypothesis.

## Main results

* `HasWeakTransportEquation.congr_ae`: the weak equation only sees a.e. classes.
* `HasWeakTransportEquation.mul_weight`.
* `TransportEnergySpace.isWeakSolution_of_mul_weight`: `w f` as a weak solution with potential
  `(v·∇ₓw) / w`.
* `TransportEnergySpace.ae_energy_eq_of_mul_weight`: `|v·∇ₓw| ≤ m(v) w` with `∫∫ m w² f² < ∞`.
* `TransportEnergySpace.ae_energy_eq_of_mul_weight_of_bounded`: `|v·∇ₓw| ≤ C w`.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- The free transport derivative of a smooth weight is smooth. -/
theorem contDiff_transportDeriv {w : Vel d × Vel d → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (transportDeriv w) := by
  rw [show transportDeriv w = fun p ↦ fderiv ℝ w p (p.2, 0) from
    funext (transportDeriv_eq_fderiv (hw.differentiable (by simp)))]
  exact (hw.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_snd.prodMk contDiff_const)

variable {T : ℝ} {f₀ : Vel d × Vel d → ℝ} {f : ℝ → Vel d × Vel d → ℝ}
  {source : ℝ → phaseTestFunctions d → ℝ}

/-- The weak equation depends only on the a.e. classes of the data and on the source for a.e.
time. -/
theorem HasWeakTransportEquation.congr_ae {g₀ : Vel d × Vel d → ℝ} {g : ℝ → Vel d × Vel d → ℝ}
    {source' : ℝ → phaseTestFunctions d → ℝ} (h : HasWeakTransportEquation T f₀ f source)
    (h₀ : f₀ =ᵐ[volume] g₀) (hfg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t =ᵐ[volume] g t)
    (hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ, source t φ = source' t φ) :
    HasWeakTransportEquation T g₀ g source' := by
  intro φ η hη hηc hτ
  have e := h φ η hη hηc hτ
  have hi {a b : Vel d × Vel d → ℝ} (hab : a =ᵐ[volume] b) (ψ : Vel d × Vel d → ℝ) :
      ∫ z, a z * ψ z = ∫ z, b z * ψ z :=
    integral_congr_ae (hab.mono fun z hz ↦ by simp only [hz])
  have hl : ∫ t in Ioo 0 T, (∫ z, f t z * φ.val z) * deriv η t =
      ∫ t in Ioo 0 T, (∫ z, g t z * φ.val z) * deriv η t :=
    setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
      (hfg.mono fun t ht ↦ by rw [hi ht]))
  have hr : ∫ t in Ioo 0 T, (source t φ + ∫ z, f t z * transportDeriv φ.val z) * η t =
      ∫ t in Ioo 0 T, (source' t φ + ∫ z, g t z * transportDeriv φ.val z) * η t :=
    setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
      ((hfg.and hs).mono fun t ht ↦ by rw [hi ht.1, ht.2 φ]))
  rwa [hl, hr, hi h₀] at e

/-- **Weighted equation**: `w f` solves the transport equation with source
`S(w φ) + ∫ (v·∇ₓw) f φ`. -/
theorem HasWeakTransportEquation.mul_weight (h : HasWeakTransportEquation T f₀ f source)
    {w : Vel d × Vel d → ℝ} (hw : ContDiff ℝ ∞ w)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), LocallyIntegrable (f t) volume) :
    HasWeakTransportEquation T (fun z ↦ w z * f₀ z) (fun t z ↦ w z * f t z)
      (fun t φ ↦ source t (phaseTestMul hw φ) + ∫ z, transportDeriv w z * f t z * φ.val z) := by
  intro φ η hη hηc hτ
  have e := h (phaseTestMul hw φ) η hη hηc hτ
  have hwd : Differentiable ℝ w := hw.differentiable (by simp)
  have hφd : Differentiable ℝ φ.val := φ.property.1.differentiable (by simp)
  have hm (a : Vel d × Vel d → ℝ) :
      ∫ z, a z * (phaseTestMul hw φ).val z = ∫ z, w z * a z * φ.val z :=
    integral_congr_ae (ae_of_all _ fun z ↦ by simp only [phaseTestMul_apply]; ring)
  have h₂ : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∫ z, f t z * transportDeriv (phaseTestMul hw φ).val z =
        (∫ z, transportDeriv w z * f t z * φ.val z) + ∫ z,
        w z * f t z * transportDeriv φ.val z := by
    filter_upwards [hf] with t ht
    have i₁ : Integrable (fun z ↦ transportDeriv w z * f t z * φ.val z) volume :=
      (ht.integrable_smul_right_of_hasCompactSupport
        ((contDiff_transportDeriv hw).continuous.mul φ.property.1.continuous)
        φ.property.2.mul_left).congr
        (ae_of_all _ fun z ↦ by simp only [smul_eq_mul, Pi.mul_apply]; ring)
    have i₂ : Integrable (fun z ↦ w z * f t z * transportDeriv φ.val z) volume :=
      (ht.integrable_smul_right_of_hasCompactSupport
        (hw.continuous.mul φ.property.transportDeriv.1.continuous)
        φ.property.transportDeriv.2.mul_left).congr
        (ae_of_all _ fun z ↦ by simp only [smul_eq_mul, Pi.mul_apply]; ring)
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans (integral_add i₁ i₂)
    change f t z * transportDeriv (w * φ.val) z =
      transportDeriv w z * f t z * φ.val z + w z * f t z * transportDeriv φ.val z
    rw [transportDeriv_mul hwd hφd]
    ring
  have hr : ∫ t in Ioo 0 T,
      (source t (phaseTestMul hw φ) + ∫ z, f t z * transportDeriv (phaseTestMul hw φ).val z) * η t =
        ∫ t in Ioo 0 T,
        (source t (phaseTestMul hw φ) + (∫ z, transportDeriv w z * f t z * φ.val z) +
          ∫ z, w z * f t z * transportDeriv φ.val z) * η t :=
    setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
      (h₂.mono fun t ht ↦ by rw [ht, add_assoc]))
  simp only [hm] at e
  rw [hr] at e
  beta_reduce
  exact e

namespace TransportEnergySpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (E : TransportEnergySpace d W) {w : Vel d × Vel d → ℝ} {F : ℝ → StrongDual ℝ W} {u : ℝ → W}

/-- If `u` represents `w f` for a positive weight `w` and the weighted source is `F ∈ W'`, then `u`
is a weak solution with the phase potential `(v·∇ₓw) / w`. -/
theorem isWeakSolution_of_mul_weight {u₀ : L²} (h : HasWeakTransportEquation T f₀ f source)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), LocallyIntegrable (f t) volume)
    (hw : ContDiff ℝ ∞ w) (hwpos : ∀ z, 0 < w z)
    (hu₀ : (u₀ : Vel d × Vel d → ℝ) =ᵐ[volume] fun z ↦ w z * f₀ z)
    (hut : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (E.toL2 (u t) : Vel d × Vel d → ℝ) =ᵐ[volume] fun z ↦ w z * f t z)
    (hsource : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ φ, source t (phaseTestMul hw φ) = F t (E.ofTest φ)) :
    E.IsWeakSolution T (fun z ↦ transportDeriv w z / w z) F u₀ u := by
  refine (h.mul_weight hw hf).congr_ae hu₀.symm (hut.mono fun t ht ↦ ht.symm) ?_
  filter_upwards [hut, hsource] with t ht hs
  intro φ
  rw [hs φ]
  congr 1
  refine integral_congr_ae (ht.mono fun z hz ↦ ?_)
  simp only [hz]
  field_simp [(hwpos z).ne']

/-- The logarithmic transport derivative of a positive smooth weight is continuous. -/
theorem continuous_transportDeriv_div (hw : ContDiff ℝ ∞ w) (hwpos : ∀ z, 0 < w z) :
    Continuous fun z ↦ transportDeriv w z / w z :=
  (contDiff_transportDeriv hw).continuous.div hw.continuous fun z ↦ (hwpos z).ne'

/-- **Weighted energy identity** for `|v·∇ₓw| ≤ m(v) w`, `m` continuous, under
`∫₀ᵀ∫ m(v) (w f)² < ∞`. -/
theorem ae_energy_eq_of_mul_weight {u₀ : L²} (h : HasWeakTransportEquation T f₀ f source)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), LocallyIntegrable (f t) volume)
    (hw : ContDiff ℝ ∞ w) (hwpos : ∀ z, 0 < w z) {m : Vel d → ℝ} (hm : Continuous m)
    (hTw : ∀ z, |transportDeriv w z| ≤ m z.2 * w z)
    (hu₀ : (u₀ : Vel d × Vel d → ℝ) =ᵐ[volume] fun z ↦ w z * f₀ z)
    (hut : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (E.toL2 (u t) : Vel d × Vel d → ℝ) =ᵐ[volume] fun z ↦ w z * f t z)
    (hsource : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ φ, source t (phaseTestMul hw φ) = F t (E.ofTest φ))
    (hT : 0 < T) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hDt : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun z ↦ m z.2 * E.toL2 (u t) z ^ 2) volume)
    (hD : IntegrableOn (fun t ↦ ∫ z, m z.2 * E.toL2 (u t) z ^ 2) (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖E.toL2 (u t)‖ ^ 2 = ‖u₀‖ ^ 2 +
      2 * ∫ τ in 0..t, (F τ (u τ) + ∫ z, transportDeriv w z / w z * E.toL2 (u τ) z ^ 2) := by
  have hcm (z : Vel d × Vel d) : |transportDeriv w z / w z| ≤ m z.2 := by
    rw [abs_div, abs_of_pos (hwpos z), div_le_iff₀ (hwpos z)]
    exact hTw z
  exact (E.isWeakSolution_of_mul_weight h hf hw hwpos hu₀ hut hsource).ae_energy_eq_of_damping E
    (continuous_transportDeriv_div hw hwpos).aestronglyMeasurable hm hcm hT hu hF hDt hD

/-- **Weighted energy identity for a bounded commutator** `|v·∇ₓw| ≤ C w`. -/
theorem ae_energy_eq_of_mul_weight_of_bounded {u₀ : L²} (h : HasWeakTransportEquation T f₀ f source)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), LocallyIntegrable (f t) volume)
    (hw : ContDiff ℝ ∞ w) (hwpos : ∀ z, 0 < w z) {C : ℝ}
    (hTw : ∀ z, |transportDeriv w z| ≤ C * w z)
    (hu₀ : (u₀ : Vel d × Vel d → ℝ) =ᵐ[volume] fun z ↦ w z * f₀ z)
    (hut : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (E.toL2 (u t) : Vel d × Vel d → ℝ) =ᵐ[volume] fun z ↦ w z * f t z)
    (hsource : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ φ, source t (phaseTestMul hw φ) = F t (E.ofTest φ))
    (hT : 0 < T) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖E.toL2 (u t)‖ ^ 2 = ‖u₀‖ ^ 2 +
      2 * ∫ τ in 0..t, (F τ (u τ) + ∫ z, transportDeriv w z / w z * E.toL2 (u τ) z ^ 2) := by
  have hcm (z : Vel d × Vel d) : |transportDeriv w z / w z| ≤ C := by
    rw [abs_div, abs_of_pos (hwpos z), div_le_iff₀ (hwpos z)]
    exact hTw z
  exact
    (E.isWeakSolution_of_mul_weight h hf hw hwpos hu₀ hut hsource).ae_energy_eq_of_bounded_damping
    E (continuous_transportDeriv_div hw hwpos).aestronglyMeasurable hT hu hF hcm

end TransportEnergySpace

end KineticTheory
