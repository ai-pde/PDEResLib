import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Holder
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Holder
import PDEResLib.EllipticRegularity.Kinetic.Equation.Scaling
import PDEResLib.EllipticRegularity.Kinetic.Equation.WeakSolutions
import PDEResLib.EllipticRegularity.Kinetic.Regularity.MeasureToPointwise

/-!
# Hölder continuity of weak solutions of kinetic equations

The measure-to-pointwise estimate improves the oscillation of a solution by a fixed factor from
`T_{z,s}(B_R)` to `T_{z,s}(B_r)`. Since `T_{z,τs}(B_R) ⊆ T_{z,s}(B_r)` for `τ = r/R`, iteration
gives geometric decay of the oscillation, and hence a Hölder continuous representative.

## Main results

* `exists_oscillation_decay_of_isEllipticSub`: the decay of the oscillation on `T_{z,s}(B_R)`.
* `exists_holder_of_isEllipticSub`: **Hölder continuity** with a bound by the `L²` norm.
* `IsWeakSolution.exists_holder`: the same for weak solutions of the equation with coefficients.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **One step of oscillation decay**: an interval of length `L` that contains the values of `f` on
`B_R` can be replaced on `B_r` by one of length `(1 - θ/2) L`, if the source is small. -/
private theorem exists_decay_step (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ} (hLam : 0 ≤ Lam) :
    ∃ R r θ δ : ℝ, 10 ≤ R ∧ 0 < r ∧ r ≤ 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ ∀ (f : Phase d → ℝ)
      (H S H' S' : Phase d → EuclideanSpace ℝ (Fin d)) (A a L : ℝ), 0 ≤ A → 0 ≤ L →
      2 * A ≤ δ * L → IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) →
      IsEllipticSub (ball 0 R) lam Lam (-f) H' S' (fun _ ↦ A) →
      (∀ᵐ z ∂volume.restrict (ball 0 R), a ≤ f z ∧ f z ≤ a + L) →
      ∃ a', ∀ᵐ z ∂volume.restrict (ball 0 r), a' ≤ f z ∧ f z ≤ a' + (1 - θ / 2) * L := by
  obtain ⟨R, r, θ, δ, hR, hr, hr1, hθ, hθ1, hδ, hMP⟩ :=
    exists_ae_le_one_sub_of_isEllipticSub d hlam hLam
  refine ⟨R, r, θ, δ, hR, hr, hr1, hθ, hθ1, hδ, fun f H S H' S' A a L hA hL hAL h h' hf ↦ ?_⟩
  have hsub : (ball 0 r : Set (Phase d)) ⊆ ball 0 R := ball_subset_ball (by linarith)
  rcases hL.eq_or_lt with rfl | hL
  · exact ⟨a, by simpa using ae_restrict_of_ae_restrict_of_subset hsub hf⟩
  have hA' : 2 / L * A ≤ δ := by rwa [div_mul_eq_mul_div, div_le_iff₀ hL]
  have hv := h.const_mul_add (a := 2 / L) (by positivity) (-(a + (a + L)) / L)
  have hv' := h'.const_mul_add (a := 2 / L) (by positivity) ((a + (a + L)) / L)
  have e (y) : 2 / L * (-f) y + (a + (a + L)) / L = -(2 / L * f y + -(a + (a + L)) / L) := by
    simp only [Pi.neg_apply]; ring
  simp only [e] at hv'
  refine (ae_mem_subinterval_of_dichotomy (θ := θ) (v := fun y ↦ 2 / L * f y + -(a + (a + L)) / L)
    hsub (by linarith) (fun y ↦ by field_simp; ring) hf fun h1 ↦ ?_).elim
    (fun hw ↦ ⟨a, hw.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩⟩)
    fun hw ↦ ⟨_, hw.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩⟩
  have half {m M : ℝ≥0∞} (hm : ENNReal.ofReal (1 / 2) * M ≤ m) : M ≤ 2 * m := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at hm
    simpa [← mul_assoc, ENNReal.mul_inv_cancel] using mul_le_mul_right hm 2
  exact (le_measure_nonpos_or_le_measure_neg_nonpos volume le_rfl _ _).imp
    (fun hm ↦ hMP _ _ _ _ (by positivity) hA' hv (h1.mono fun _ h ↦ h.1) (half hm))
    fun hm ↦ hMP _ _ _ _ (by positivity) hA' hv' (h1.mono fun _ h ↦ h.2) (half hm)

/-- **Geometric decay of the oscillation**: if the values of `f` on `T_{z,s}(B_R)` lie in an
interval of length `L`, then those on `T_{z,τᵏs}(B_R)` lie in an interval of length `ηᵏ L`. -/
theorem exists_oscillation_decay_of_isEllipticSub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ R τ η δ : ℝ, 1 ≤ R ∧ 0 < τ ∧ τ < 1 ∧ 0 < η ∧ η < 1 ∧ 0 < δ ∧ ∀ (U : Set (Phase d))
      (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A a L : ℝ) (z : Phase d)
      (s : ℝ), 0 ≤ A → 0 ≤ L → 2 * A ≤ δ * L → IsEllipticSub U lam Lam f H S (fun _ ↦ A) →
      IsEllipticSub U lam Lam (-f) (-H) (-S) (fun _ ↦ A) → 0 < s → s ≤ 1 →
      (∀ r, 0 < r → r ≤ s → MapsTo ((kinetic d).map z r) (ball 0 R) U) →
      (∀ᵐ y ∂volume.restrict (ball 0 R),
        a ≤ f ((kinetic d).map z s y) ∧ f ((kinetic d).map z s y) ≤ a + L) →
      ∀ k : ℕ, ∃ b, ∀ᵐ y ∂volume.restrict (ball 0 R),
        b ≤ f ((kinetic d).map z (s * τ ^ k) y) ∧
          f ((kinetic d).map z (s * τ ^ k) y) ≤ b + η ^ k * L := by
  obtain ⟨R, r, θ, δ, hR, hr, hr1, hθ, hθ1, hδ, hstep⟩ := exists_decay_step d hlam hLam
  have hR0 : 0 < R := by linarith
  have hτ0 : 0 < r / R := by positivity
  have hτ : r / R ≤ 1 / 2 := by rw [div_le_iff₀ hR0]; linarith
  have hη : 0 < 1 - θ / 2 := by linarith
  refine ⟨R, r / R, 1 - θ / 2, δ, by linarith, hτ0, by linarith, hη, by linarith, hδ,
    fun U f H S A a L z s hA hL hAL h h' hs hs1 hU h0 k ↦ ?_⟩
  induction k with
  | zero => exact ⟨a, by simpa using h0⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    have hp : (r / R) ^ k ≤ 1 := pow_le_one₀ hτ0.le (by linarith)
    have hρ : 0 < s * (r / R) ^ k := by positivity
    have hρs : s * (r / R) ^ k ≤ s := mul_le_of_le_one_right hs.le hp
    have hρ2 : (s * (r / R) ^ k) ^ 2 ≤ (1 - θ / 2) ^ k := calc
      _ ≤ s * (r / R) ^ k := by nlinarith
      _ ≤ (r / R) ^ k := mul_le_of_le_one_left (by positivity) hs1
      _ ≤ _ := pow_le_pow_left₀ hτ0.le (by linarith) k
    obtain ⟨b', hb'⟩ := hstep _ _ _ _ _ _ b ((1 - θ / 2) ^ k * L) (by positivity) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right hρ2 hA,
        mul_le_mul_of_nonneg_left hAL (pow_nonneg hη.le k)])
      (h.comp_map hLam hρ (hρs.trans hs1) (hU _ hρ hρs))
      (h'.comp_map hLam hρ (hρs.trans hs1) (hU _ hρ hρs)) hb
    have hT : MapsTo ((kinetic d).map 0 (r / R)) (ball 0 R) (ball 0 r) := by
      simpa [hR0.ne'] using mapsTo_kinetic_map_ball hτ0 (by linarith) norm_zero.le R
    refine ⟨b', ((kinetic d).ae_restrict_comp_map hτ0 hT hb').mono fun y hy ↦ ?_⟩
    simp only [Function.comp_apply, kinetic_map_map_zero, mul_assoc, ← pow_succ] at hy
    rwa [pow_succ' (1 - θ / 2), mul_assoc]

/-- The absolute value of a solution is bounded by its `L²` norm on a larger ball. -/
private theorem exists_ae_abs_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ} (hLam : 0 ≤ Lam)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ),
      0 ≤ A → IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) →
      IsEllipticSub (ball 0 R) lam Lam (-f) (-H) (-S) (fun _ ↦ A) →
      MemLp f 2 (volume.restrict (ball 0 R)) → ∀ᵐ z ∂volume.restrict (ball 0 (R / 2)),
        |f z| ≤ C * ((eLpNorm f 2 (volume.restrict (ball 0 R))).toReal + A) := by
  obtain ⟨C, hC, hb⟩ := exists_ae_le_of_isEllipticSub d hlam hLam hR
  have key {f : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)} {A : ℝ} (hA : 0 ≤ A)
      (h : IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A))
      (hf : MemLp f 2 (volume.restrict (ball 0 R))) : ∀ᵐ z ∂volume.restrict (ball 0 (R / 2)),
        f z ≤ C * ((eLpNorm f 2 (volume.restrict (ball 0 R))).toReal + A) := by
    refine (hb f H S A hA h hf.pos_part).mono fun z hz ↦ hz.trans ?_
    gcongr
    · exact hf.eLpNorm_ne_top
    · exact eLpNorm_mono hf.pos_part.aestronglyMeasurable fun y ↦
        (abs_of_nonneg (le_max_right _ _)).trans_le (max_le (le_abs_self _) (abs_nonneg _))
  refine ⟨C, hC, fun f H S A hA h h' hf ↦ ?_⟩
  filter_upwards [key hA h hf, key hA h' hf.neg] with z h1 h2
  rw [eLpNorm_neg] at h2
  exact abs_le'.2 ⟨h1, h2⟩

/-- **Oscillation on balls**: near the origin, a solution is within `C ϱ^α` of a constant on every
small ball of radius `ϱ`. -/
private theorem exists_ae_abs_sub_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ} (hLam : 0 ≤ Lam)
    {R : ℝ} (hR : 0 < R) :
    ∃ α C s δ : ℝ, 0 < α ∧ 0 < C ∧ 0 < s ∧ 0 < δ ∧ ∀ (f : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A M : ℝ), 0 ≤ A → 0 ≤ M → A ≤ δ * M →
      IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) →
      IsEllipticSub (ball 0 R) lam Lam (-f) (-H) (-S) (fun _ ↦ A) →
      (∀ᵐ z ∂volume.restrict (ball 0 (R / 2)), |f z| ≤ M) →
      ∀ z ∈ ball 0 (R / 4), ∀ r, 0 < r → r ≤ s →
        ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball z r), |f y - c| ≤ C * M * r ^ α := by
  obtain ⟨R₁, τ, η, δ, hR₁, hτ, hτ1, hη, hη1, hδ, hdecay⟩ :=
    exists_oscillation_decay_of_isEllipticSub d hlam hLam
  obtain ⟨α, C, hα, hC, hgeo⟩ := exists_ae_abs_sub_le_of_geometric (X := Phase d)
    (pow_pos hτ 3) (pow_lt_one₀ hτ.le hτ1 three_ne_zero) hη hη1
  set s₀ := R / (4 * (1 + R) * R₁) with hs₀
  have hs0 : 0 < s₀ := by positivity
  have hs1 : s₀ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have hs2 : s₀ * (1 + R) * R₁ = R / 4 := by rw [hs₀]; field_simp
  set ϱ := s₀ ^ 3 * (R₁ / (1 + R)) with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  refine ⟨α, C * (2 / ϱ ^ α), ϱ, δ, hα, by positivity, hϱ0, hδ,
    fun f H S A M hA hM hAM h h' hf z hz r hr hrs ↦ ?_⟩
  have hz' : ‖z‖ < R / 4 := mem_ball_zero_iff.1 hz
  have hzR : ‖z‖ ≤ R := by linarith
  have hmaps (t : ℝ) (ht : 0 < t) (hts : t ≤ s₀) :
      MapsTo ((kinetic d).map z t) (ball 0 R₁) (ball 0 (R / 2)) := by
    refine (mapsTo_kinetic_map_ball ht (hts.trans hs1) hzR R₁).mono_right (ball_subset_ball' ?_)
    have : t * (1 + R) * R₁ ≤ s₀ * (1 + R) * R₁ := by gcongr
    linarith [dist_zero_right z]
  have hk := hdecay (ball 0 R) f H S A (-M) (2 * M) z s₀ hA (by positivity) (by linarith) h h' hs0
    hs1 (fun t ht hts ↦ (hmaps t ht hts).mono_right (ball_subset_ball (by linarith)))
    (((kinetic d).ae_restrict_comp_map hs0 (hmaps s₀ hs0 le_rfl) hf).mono fun y hy ↦
      ⟨(abs_le.1 hy).1, by linarith [(abs_le.1 hy).2]⟩)
  refine (hgeo (μ := volume) f (ball z) ϱ (2 * M) hϱ0 (by positivity)
    (fun _ _ ↦ ball_subset_ball) (fun k ↦ ?_) r hr hrs).imp fun c hc ↦ hc.mono fun y hy ↦
      hy.trans_eq (by rw [Real.div_rpow hr.le hϱ0.le]; ring)
  obtain ⟨b, hb⟩ := hk k
  have ht1 : s₀ * τ ^ k ≤ 1 :=
    (mul_le_of_le_one_right hs0.le (pow_le_one₀ hτ.le hτ1.le)).trans hs1
  refine ⟨b, b + η ^ k * (2 * M), by linarith,
    (kinetic d).ae_restrict_of_comp_map (by positivity) ?_ hb⟩
  rw [show (τ ^ 3) ^ k * ϱ = (s₀ * τ ^ k) ^ 3 * (R₁ / (1 + R)) by rw [hϱ]; ring]
  exact preimage_kinetic_map_ball_subset (by positivity) ht1 hzR R₁

/-- **Hölder continuity (De Giorgi)**: if `f` and `-f` are subsolutions with an elliptic flux and a
bounded source, then `f` has a Hölder continuous representative, with a bound by its `L²` norm. -/
theorem exists_holder_of_isEllipticSub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) {R : ℝ} (hR : 0 < R) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d))
      (A : ℝ), 0 ≤ A → IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) →
      IsEllipticSub (ball 0 R) lam Lam (-f) (-H) (-S) (fun _ ↦ A) →
      MemLp f 2 (volume.restrict (ball 0 R)) →
      ∃ u : Phase d → ℝ, f =ᵐ[volume.restrict (ball 0 (R / 4))] u ∧
        ∀ y ∈ ball 0 (R / 4), ∀ z ∈ ball 0 (R / 4), |u y - u z| ≤
          C * ((eLpNorm f 2 (volume.restrict (ball 0 R))).toReal + A) * dist y z ^ α := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_ae_abs_le d hlam hLam hR
  obtain ⟨α, C₂, s, δ, hα, hC₂, hs, hδ, hosc⟩ := exists_ae_abs_sub_le d hlam hLam hR
  refine ⟨α, 2 * (C₂ + 1 / s ^ α) * 3 ^ α * (C₁ + 1 / δ), hα, by positivity,
    fun f H S A hA h h' hf ↦ ?_⟩
  set N := (eLpNorm f 2 (volume.restrict (ball 0 R))).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hM : ∀ᵐ z ∂volume.restrict (ball 0 (R / 2)), |f z| ≤ (C₁ + 1 / δ) * (N + A) :=
    (hbd f H S A hA h h' hf).mono fun z hz ↦ hz.trans (by gcongr; simp [hδ.le])
  have hAM : A ≤ δ * ((C₁ + 1 / δ) * (N + A)) := by
    have : δ * ((C₁ + 1 / δ) * (N + A)) = δ * C₁ * (N + A) + N + A := by field_simp; ring
    rw [this]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨u, hu, huh⟩ := exists_holderOnWith_of_oscillation_decay (μ := volume) isOpen_ball
    (by positivity) (by positivity) hα hs
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hM)
    (hosc f H S A _ hA (by positivity) hAM h h' hM)
  exact ⟨u, hu, fun y hy z hz ↦ (huh y hy z hz).trans_eq (by ring)⟩

/-- **Hölder continuity of weak solutions** of `(∂ₜ + v · ∇ₓ) f = ∇ᵥ · (A ∇ᵥ f) + b · ∇ᵥ f + g` with
measurable elliptic coefficients, a bounded drift and a bounded source. -/
theorem IsWeakSolution.exists_holder (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) {R : ℝ} (hR : 0 < R) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) (b H : Phase d → EuclideanSpace ℝ (Fin d)) (g f : Phase d → ℝ)
      (M : ℝ), 0 ≤ M → IsEllipticCoeff (ball 0 R) lam Lam A b →
      AEStronglyMeasurable g (volume.restrict (ball 0 R)) →
      (∀ᵐ z ∂volume.restrict (ball 0 R), |g z| ≤ M) → IsWeakSolution (ball 0 R) A b g f H →
      MemLp f 2 (volume.restrict (ball 0 R)) →
      ∃ u : Phase d → ℝ, f =ᵐ[volume.restrict (ball 0 (R / 4))] u ∧
        ∀ y ∈ ball 0 (R / 4), ∀ z ∈ ball 0 (R / 4), |u y - u z| ≤
          C * ((eLpNorm f 2 (volume.restrict (ball 0 R))).toReal + M) * dist y z ^ α := by
  obtain ⟨α, C, hα, hC, hH⟩ := exists_holder_of_isEllipticSub d hlam hLam hR
  refine ⟨α, C, hα, hC, fun A b H g f M hM hA hg hgM h hf ↦
    hH f H _ M hM (h.isEllipticSub hA hg hgM) ?_ hf⟩
  convert h.neg.isEllipticSub hA hg.neg (hgM.mono fun z hz ↦ by simpa using hz) using 2 with z
  simp

end EllipticRegularity.Kinetic
