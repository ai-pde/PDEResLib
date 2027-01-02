import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.ClassSource
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Dirichlet.Existence
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Affine
import PDEResLib.EllipticRegularity.Elliptic.Schauder.ConstantCoefficients
import PDEResLib.EllipticRegularity.Elliptic.Schauder.FrozenComparison
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Zero

/-!
# One step of the decay towards affine functions

On a ball `B_r(z)` on which the coefficients are nearly constant, a weak solution is close to an
affine function on the smaller balls `B_{θr}(z)`. The error is `θ²` times the size of the solution,
plus a term which is small with the oscillation of the coefficients and the data.

## Main results

* `exists_eLpNorm_weakFDeriv_le`: the Caccioppoli inequality for a given Sobolev inequality.
* `exists_eLpNorm_weakFDeriv_avg_le`: the Caccioppoli inequality for averages.
* `exists_frozen_comparison`: the comparison with frozen coefficients for averages.
* `exists_affine_decay`: one step of the decay.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-! ### Averages and volumes -/

/-- The `L²` average in terms of the `L²` norm on the ball. -/
theorem eLpNorm_two_avgMeasure {G : Type*} [NormedAddCommGroup G] (g : (𝔼 d) → G) (z : 𝔼 d)
    (r : ℝ) :
    eLpNorm g 2 ((euclidean d).avgMeasure z r) =
      volume (ball z r) ^ (-(1 / 2 : ℝ)) * eLpNorm g 2 (volume.restrict (ball z r)) := by
  change eLpNorm g 2 ((volume (ball z r))⁻¹ • volume.restrict (ball z r)) = _
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.2 measure_ball_lt_top.ne), smul_eq_mul,
    ENNReal.inv_rpow, ENNReal.rpow_neg]
  simp

/-- The power of the volume of a ball which appears with the `L^q` norm of the source term. -/
theorem volume_ball_rpow_mul (z : 𝔼 d) {r q : ℝ} (hr : 0 < r) :
    volume (ball z r) ^ (-(1 / 2 : ℝ)) * volume (ball z r) ^ (1 / (d : ℝ) + 1 / 2 - 1 / q) =
      ENNReal.ofReal (volume.real (ball (0 : 𝔼 d) 1) ^ (1 / (d : ℝ) - 1 / q)) *
        ENNReal.ofReal (r ^ (1 - (d : ℝ) / q)) := by
  have hv := volume_real_ball_pos (d := (d : ℕ))
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  rw [← ENNReal.rpow_add _ _ (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne,
    volume_ball_eq z hr, ENNReal.ofReal_rpow_of_pos (by positivity),
    Real.mul_rpow (by positivity) hv.le, ← ENNReal.ofReal_mul (by positivity), mul_comm,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 3
  · ring
  · field_simp
    ring

/-- The volume of the ball with half the radius, to the power `−1/2`. -/
theorem volume_ball_half_rpow (z : 𝔼 d) {r : ℝ} (hr : 0 < r) :
    volume (ball z (r / 2)) ^ (-(1 / 2 : ℝ)) =
      ENNReal.ofReal √(2 ^ (d : ℕ)) * volume (ball z r) ^ (-(1 / 2 : ℝ)) := by
  have h := CylinderGeometry.measure_cyl_half_rpow (G := euclidean d) z hr
  change _ = ENNReal.ofReal √(2 ^ ((d : ℕ) : ℝ)) * _ at h
  rwa [Real.rpow_natCast] at h

/-! ### The Caccioppoli inequality -/

/-- Two terms with different constants are bounded by the larger constant times their sum. -/
private theorem add_mul_le_one_add_mul (a c e : ℝ≥0∞) : a + c * e ≤ (1 + c) * (a + e) := by
  rw [add_mul, one_mul]
  exact add_le_add le_self_add (mul_le_mul_right le_add_self c)

/-- The Caccioppoli inequality for a subsolution on the set where it is positive, with the norms on
the balls. -/
private theorem exists_lintegral_weakFDeriv_pos_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : 𝔼 d) (r : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d)
      (f w : (𝔼 d) → ℝ) (B : ℝ) {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] {S : ℝ≥0} {θ : ℝ},
      0 ≤ θ → (∀ v : (𝔼 d) → ℝ, MemWkpZero volume ⟨ball z r, isOpen_ball⟩ 2 1 v →
        ∀ V : Set (𝔼 d), (∀ᵐ x ∂volume.restrict (ball z r), x ∉ V → v x = 0) →
        eLpNorm v p (volume.restrict (ball z r)) ≤ S * volume V ^ θ *
          eLpNorm (weakFDeriv volume ⟨ball z r, isOpen_ball⟩ v) 2 (volume.restrict (ball z r))) →
      0 < r → IsWeakSubsolution ⟨ball z r, isOpen_ball⟩ A b f F w →
      IsEllipticCoeff ⟨ball z r, isOpen_ball⟩ lam Lam A →
      AEStronglyMeasurable b (volume.restrict (ball z r)) →
      (∀ᵐ x ∂volume.restrict (ball z r), ‖b x‖ ≤ B) → 0 ≤ B → B * r ≤ κ →
      MemLp f q (volume.restrict (ball z r)) → MemLp F 2 (volume.restrict (ball z r)) →
      ∫⁻ y in ball z (r / 2) ∩ {y | 0 < w y},
        ‖weakFDeriv volume ⟨ball z r, isOpen_ball⟩ w y‖ₑ ^ 2 ≤ ENNReal.ofReal C *
          (ENNReal.ofReal r⁻¹ * eLpNorm w 2 (volume.restrict (ball z r)) +
            eLpNorm F 2 (volume.restrict (ball z r)) +
            S * volume (ball z r) ^ θ * eLpNorm f q (volume.restrict (ball z r))) ^ 2 := by
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := 𝔼 d)
  set a := 4 * Lam ^ 2 / lam + lam / 8 + 1
  set m := (lam / 4)⁻¹ * (a * C₀ ^ 2 + κ ^ 2 / lam)
  refine ⟨m * 4 + (lam / 4)⁻¹ * ((2 / lam + 1) + 4 / lam), by positivity,
    fun z r A b F f w B p q _ S θ hθ hS hr hw hA hb hB hB0 hκ hf hF ↦ ?_⟩
  set Ω : Opens (𝔼 d) := ⟨ball z r, isOpen_ball⟩
  have hΩt : volume (Ω : Set (𝔼 d)) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨η, hη, hηc, hηR, hη1, hηI, hDη⟩ := hcut z (by positivity : 0 ≤ r / 2) (half_lt_self hr)
  have hball := lintegral_ball_le_of_energy hw.1 (by positivity) (by positivity) (by positivity)
    (sq_mul_sq_div_le hlam hB0 hr.le hκ) (le_refl (ball z r)) (half_pos hr) (half_lt_self hr) hη1
    hηI hDη 0 (hw.lintegral_energy_estimate_source (r := p) (q := q) (s := 2) le_rfl hθ
      hS hΩt hA hb hB hf hF hη hηc hηR hηI 0)
  simp only [Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hball
  set nw := eLpNorm w 2 (volume.restrict (ball z r)) with hnw
  set nF := eLpNorm F 2 (volume.restrict (ball z r))
  set V := S * volume (ball z r) ^ θ
  set nf := eLpNorm f q (volume.restrict (ball z r))
  set T := ENNReal.ofReal r⁻¹ * nw + nF + V * nf
  have h1 : ∫⁻ y in ball z r, ENNReal.ofReal (max (w y - 0) 0 ^ 2) ≤ nw ^ 2 := by
    have h2 : AEStronglyMeasurable w (volume.restrict (ball z r)) :=
      hw.1.memLp.aestronglyMeasurable
    rw [hnw, eLpNorm_two_sq_eq_lintegral h2]
    refine lintegral_mono fun y ↦ ?_
    rw [sub_zero, ENNReal.ofReal_pow (le_max_right _ _), ← ofReal_norm]
    gcongr
    exact max_le (le_abs_self _) (abs_nonneg _)
  have h2 : ENNReal.ofReal (m * (r - r / 2) ^ (-2 : ℝ)) =
      ENNReal.ofReal (m * 4) * ENNReal.ofReal r⁻¹ ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), sub_half,
      Real.rpow_neg (by positivity), Real.rpow_two]
    congr 1
    field_simp
    ring
  refine hball.trans ?_
  calc _ ≤ ENNReal.ofReal (m * 4) * (ENNReal.ofReal r⁻¹ * nw) ^ 2 + ENNReal.ofReal (lam / 4)⁻¹ *
        (ENNReal.ofReal (2 / lam + 1) * nF ^ 2 + ENNReal.ofReal (4 / lam) * (V * nf) ^ 2) := by
        refine add_le_add ?_ (mul_le_mul_right (add_le_add (le_of_eq (by simp; rfl)) ?_) _)
        · rw [h2, mul_assoc, mul_pow]
          gcongr
        · exact mul_le_mul_right (pow_le_pow_left (mul_le_mul' (mul_le_mul_right
            (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) hθ) _) le_rfl) 2) _
    _ ≤ ENNReal.ofReal (m * 4) * T ^ 2 + ENNReal.ofReal (lam / 4)⁻¹ *
        (ENNReal.ofReal (2 / lam + 1) * T ^ 2 + ENNReal.ofReal (4 / lam) * T ^ 2) := by
        gcongr
        · exact le_self_add.trans le_self_add
        · exact le_add_self.trans le_self_add
        · exact le_add_self
    _ = _ := by
        rw [ENNReal.ofReal_add (p := m * 4) (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := (lam / 4)⁻¹) (by positivity),
          ENNReal.ofReal_add (q := 4 / lam) (by positivity) (by positivity)]
        ring

/-- **The Caccioppoli inequality for a given Sobolev inequality.** If
`‖v‖_{L^p} ≤ S |V|^θ ‖∇v‖_{L²}` for `v ∈ W₀^{1,2}(B_r(z))` vanishing off `V`, `1/p + 1/q = 1`, then
`‖∇w‖_{L²(B_{r/2})} ≤ C (r⁻¹ ‖w‖_{L²(B_r)} + ‖F‖_{L²(B_r)} + S |B_r|^θ ‖f‖_{L^q(B_r)})` for weak
solutions `w` in `B_r(z)`, where `C` does not depend on `S`. -/
theorem exists_eLpNorm_weakFDeriv_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : 𝔼 d) (r : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d)
      (f w : (𝔼 d) → ℝ) (B : ℝ) {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] {S : ℝ≥0} {θ : ℝ},
      0 ≤ θ → (∀ v : (𝔼 d) → ℝ, MemWkpZero volume ⟨ball z r, isOpen_ball⟩ 2 1 v →
        ∀ V : Set (𝔼 d), (∀ᵐ x ∂volume.restrict (ball z r), x ∉ V → v x = 0) →
        eLpNorm v p (volume.restrict (ball z r)) ≤ S * volume V ^ θ *
          eLpNorm (weakFDeriv volume ⟨ball z r, isOpen_ball⟩ v) 2 (volume.restrict (ball z r))) →
      0 < r → IsWeakSolution ⟨ball z r, isOpen_ball⟩ A b f F w →
      IsEllipticCoeff ⟨ball z r, isOpen_ball⟩ lam Lam A →
      AEStronglyMeasurable b (volume.restrict (ball z r)) →
      (∀ᵐ x ∂volume.restrict (ball z r), ‖b x‖ ≤ B) → 0 ≤ B → B * r ≤ κ →
      MemLp f q (volume.restrict (ball z r)) → MemLp F 2 (volume.restrict (ball z r)) →
      eLpNorm (weakFDeriv volume ⟨ball z r, isOpen_ball⟩ w) 2 (volume.restrict (ball z (r / 2))) ≤
        ENNReal.ofReal C * (ENNReal.ofReal r⁻¹ * eLpNorm w 2 (volume.restrict (ball z r)) +
          eLpNorm F 2 (volume.restrict (ball z r)) +
          S * volume (ball z r) ^ θ * eLpNorm f q (volume.restrict (ball z r))) := by
  obtain ⟨M, hM, H⟩ := exists_lintegral_weakFDeriv_pos_le d hlam Lam κ
  refine ⟨√(2 * M), by positivity,
    fun z r A b F f w B p q _ S θ hθ hS hr hw hA hb hB hB0 hκ hf hF ↦ ?_⟩
  have hsub : ball z (r / 2) ⊆ ball z r := ball_subset_ball (half_le_self hr.le)
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure (𝔼 d)))
  have hD := hw.1.hasWeakFDeriv_weakFDeriv le_rfl
  have hpos := H z r A b F f w B hθ hS hr hw.isWeakSubsolution hA hb hB hB0 hκ hf hF
  have hneg := H z r A b (-F) (-f) (-w) B hθ hS hr hw.neg.isWeakSubsolution hA hb hB hB0 hκ hf.neg
    hF.neg
  rw [eLpNorm_neg, eLpNorm_neg, eLpNorm_neg] at hneg
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [eLpNorm_two_sq_eq_lintegral
    ((hw.1.memLp_weakFDeriv le_rfl).mono_measure hm).aestronglyMeasurable, mul_pow,
    ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity), two_mul,
    ENNReal.ofReal_add hM.le hM.le, add_mul]
  refine (setLIntegral_le_add_neg
    (hw.1.memLp.mono_measure hm).aestronglyMeasurable.aemeasurable ?_).trans
      (add_le_add hpos (le_trans (le_of_eq (lintegral_congr_ae ?_)) hneg))
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hD.ae_eq_zero_of_eq 0)] with y hy h
    simp [hy h]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans hsub)
      hD.neg.weakFDeriv_ae_eq] with y hy
    rw [show weakFDeriv volume ⟨ball z r, isOpen_ball⟩ (-w) y =
      -weakFDeriv volume ⟨ball z r, isOpen_ball⟩ w y from hy, eNorm_neg]

/-- **The Caccioppoli inequality for averages.** The gradient of a weak solution in `B_{r/2}(z)` is
bounded by `r⁻¹` times the solution in `B_r(z)` and by the data. -/
theorem exists_eLpNorm_weakFDeriv_avg_le (d : ℕ+) {q : ℝ≥0} (hq : 1 < q) (hdq : (d : ℝ) < 2 * q)
    {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : 𝔼 d) (r : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d)
      (f w : (𝔼 d) → ℝ) (B : ℝ), 0 < r → IsWeakSolution ⟨ball z r, isOpen_ball⟩ A b f F w →
      IsEllipticCoeff ⟨ball z r, isOpen_ball⟩ lam Lam A →
      AEStronglyMeasurable b (volume.restrict (ball z r)) →
      (∀ᵐ x ∂volume.restrict (ball z r), ‖b x‖ ≤ B) → 0 ≤ B → B * r ≤ κ →
      MemLp f q (volume.restrict (ball z r)) → MemLp F 2 (volume.restrict (ball z r)) →
      eLpNorm (weakFDeriv volume ⟨ball z r, isOpen_ball⟩ w) 2
        ((euclidean d).avgMeasure z (r / 2)) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal r⁻¹ * eLpNorm w 2 ((euclidean d).avgMeasure z r) +
            eLpNorm F 2 ((euclidean d).avgMeasure z r) +
            ENNReal.ofReal (r ^ (1 - (d : ℝ) / q)) * eLpNorm f q (volume.restrict (ball z r))) := by
  obtain ⟨M, hM, H⟩ := exists_eLpNorm_weakFDeriv_le d hlam Lam κ
  obtain ⟨p, S, hpq, hθ, hS⟩ := exists_sobolev_dual d hq hdq
  set v₁ := volume.real (ball (0 : 𝔼 d) 1) ^ (1 / (d : ℝ) - 1 / (q : ℝ))
  refine ⟨√(2 ^ (d : ℕ)) * M * (1 + S * v₁), by positivity,
    fun z r A b F f w B hr hw hA hb hB hB0 hκ hf hF ↦ ?_⟩
  have h := H z r A b F f w B hθ (hS ⟨ball z r, isOpen_ball⟩ measure_ball_lt_top.ne) hr hw hA hb
    hB hB0 hκ hf hF
  simp only [eLpNorm_two_avgMeasure, volume_ball_half_rpow z hr]
  set k := volume (ball z r) ^ (-(1 / 2 : ℝ))
  set V := volume (ball z r) ^ (1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ))
  have hvol : k * V = ENNReal.ofReal v₁ * ENNReal.ofReal (r ^ (1 - (d : ℝ) / q)) :=
    volume_ball_rpow_mul z hr
  calc _ ≤ ENNReal.ofReal √(2 ^ (d : ℕ)) * k * (ENNReal.ofReal M * _) := mul_le_mul' le_rfl h
    _ = ENNReal.ofReal √(2 ^ (d : ℕ)) * ENNReal.ofReal M *
        (ENNReal.ofReal r⁻¹ * (k * eLpNorm w 2 (volume.restrict (ball z r))) +
          k * eLpNorm F 2 (volume.restrict (ball z r)) +
          S * (k * V) * eLpNorm f q (volume.restrict (ball z r))) := by ring
    _ ≤ _ := by
        rw [hvol, ← mul_assoc (S : ℝ≥0∞), mul_assoc (S * ENNReal.ofReal v₁),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul S.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          mul_assoc _ (1 + S * ENNReal.ofReal v₁)]
        exact mul_le_mul_right (add_mul_le_one_add_mul _ _ _) _

/-! ### The comparison -/

/-- **Comparison with frozen coefficients for averages.** If `|A − A₀| ≤ ω` in `B_r(z)`, then a weak
solution `w` in `B_r(z)` has the distance `C r (|data| + (ω + B r) |∇w|)` from a solution of
`∇·(A₀ ∇h) = 0`. -/
theorem exists_frozen_comparison (d : ℕ+) {q : ℝ≥0} (hq : 1 < q) (hdq : (d : ℝ) < 2 * q)
    {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : 𝔼 d) (r : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d)
      (b F : (𝔼 d) → 𝔼 d) (f w : (𝔼 d) → ℝ) (B ω : ℝ), 0 < r →
      IsWeakSolution ⟨ball z r, isOpen_ball⟩ A b f F w →
      IsEllipticCoeff ⟨ball z r, isOpen_ball⟩ lam Lam A →
      IsEllipticCoeff ⟨ball z r, isOpen_ball⟩ lam Lam (fun _ ↦ A₀) →
      (∀ᵐ x ∂volume.restrict (ball z r), ‖A x - A₀‖ ≤ ω) → 0 ≤ ω →
      AEStronglyMeasurable b (volume.restrict (ball z r)) →
      (∀ᵐ x ∂volume.restrict (ball z r), ‖b x‖ ≤ B) → 0 ≤ B →
      MemLp f q (volume.restrict (ball z r)) → MemLp F 2 (volume.restrict (ball z r)) →
      ∃ h : (𝔼 d) → ℝ, IsWeakSolution ⟨ball z r, isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 h ∧
        eLpNorm (fun x ↦ w x - h x) 2 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal (C * r) *
          (eLpNorm F 2 ((euclidean d).avgMeasure z r) +
            ENNReal.ofReal (r ^ (1 - (d : ℝ) / q)) * eLpNorm f q (volume.restrict (ball z r)) +
            ENNReal.ofReal (ω + B * r) * eLpNorm (weakFDeriv volume ⟨ball z r, isOpen_ball⟩ w) 2
              ((euclidean d).avgMeasure z r)) := by
  obtain ⟨p, S, hpq, hθ, hS⟩ := exists_sobolev_dual d hq hdq
  set v₁ := volume.real (ball (0 : 𝔼 d) 1) ^ (1 / (d : ℝ) - 1 / (q : ℝ))
  refine ⟨2 * lam⁻¹ * (1 + S * v₁) * 2, by positivity,
    fun z r A A₀ b F f w B ω hr hw hA hA₀ hω hω0 hb hB hB0 hf hF ↦ ?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
  have : Nontrivial (𝔼 d) := inferInstance
  set Ω : Opens (𝔼 d) := ⟨ball z r, isOpen_ball⟩
  set V := volume (ball z r) ^ (1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ))
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hθ measure_ball_lt_top.ne
  have hS1 : ∀ v : (𝔼 d) → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v p (volume.restrict Ω) ≤
      (S * V.toNNReal : ℝ≥0) * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω) :=
    fun v hv ↦ by
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hV]
      exact hS Ω measure_ball_lt_top.ne v hv (ball z r)
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx hx' ↦ absurd hx hx')
  have hP : ∀ v : (𝔼 d) → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v 2 (volume.restrict Ω) ≤
      (Real.toNNReal (2 * r) : ℝ≥0) * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω) :=
    fun v hv ↦ by
      rw [eLpNorm_weakFDeriv]
      exact hv.eLpNorm_le_of_subset_closedBall one_le_two ball_subset_closedBall
  obtain ⟨h, hh, hz⟩ := exists_isWeakSolution_sub_memWkpZero (r := 2) (q := 2) (S := 1) (B := 0)
    (fun v _ ↦ by simp) isBounded_ball hA₀ (b := 0) aestronglyMeasurable_zero
    (ae_of_all _ fun _ ↦ by simp) (f := 0) MemLp.zero (F := 0) MemLp.zero hw.1
  have hz' : MemWkpZero volume Ω 2 1 fun x ↦ w x - h x :=
    hz.neg.congr_ae (ae_of_all _ fun x ↦ by simp)
  refine ⟨h, hh, ?_⟩
  have hmain := hw.toReal_eLpNorm_weakFDeriv_sub_le hS1 hP hh hA hA₀ hω hω0 hb hB hB0 hf hF hz'
  have hP' := hP _ hz'
  have tD := (hz'.memWkp.memLp_weakFDeriv le_rfl).eLpNorm_ne_top
  have tw := (hw.1.memLp_weakFDeriv le_rfl).eLpNorm_ne_top
  have tF := hF.eLpNorm_ne_top
  have tf := hf.eLpNorm_ne_top
  simp only [eLpNorm_two_avgMeasure _ z r]
  set k := volume (ball z r) ^ (-(1 / 2 : ℝ))
  have hvol : k * V = ENNReal.ofReal v₁ * ENNReal.ofReal (r ^ (1 - (d : ℝ) / q)) :=
    volume_ball_rpow_mul z hr
  set nF := eLpNorm F 2 (volume.restrict (ball z r))
  set nf := eLpNorm f q (volume.restrict (ball z r))
  set nD := eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict (ball z r))
  set nG := eLpNorm (weakFDeriv volume Ω fun x ↦ w x - h x) 2 (volume.restrict Ω)
  set ρ := ENNReal.ofReal (r ^ (1 - (d : ℝ) / q))
  -- the comparison estimate with values in `[0, ∞]`
  have h1 : nG ≤ ENNReal.ofReal lam⁻¹ *
      (nF + S * V * nf + ENNReal.ofReal (ω + B * (2 * r)) * nD) := by
    rw [← ENNReal.toReal_le_toReal tD (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ← div_eq_inv_mul, le_div_iff₀' hlam]
    rwa [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * r)] at hmain
  have h2 : ENNReal.ofReal (ω + B * (2 * r)) ≤ 2 * ENNReal.ofReal (ω + B * r) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc k * eLpNorm (fun x ↦ w x - h x) 2 (volume.restrict (ball z r)) ≤
        k * (ENNReal.ofReal (2 * r) * (ENNReal.ofReal lam⁻¹ *
          (nF + S * V * nf + 2 * ENNReal.ofReal (ω + B * r) * nD))) := by
        gcongr
        exact hP'.trans (mul_le_mul_right (h1.trans (by gcongr)) _)
    _ = ENNReal.ofReal (2 * r) * ENNReal.ofReal lam⁻¹ *
          (k * nF + 2 * (ENNReal.ofReal (ω + B * r) * (k * nD)) + S * (k * V) * nf) := by ring
    _ ≤ ENNReal.ofReal (2 * r) * ENNReal.ofReal lam⁻¹ * ((1 + S * ENNReal.ofReal v₁) *
          (2 * (k * nF + ρ * nf + ENNReal.ofReal (ω + B * r) * (k * nD)))) := by
        rw [hvol, ← mul_assoc (S : ℝ≥0∞), mul_assoc _ ρ]
        refine mul_le_mul_right ((add_mul_le_one_add_mul _ _ _).trans (mul_le_mul_right ?_ _)) _
        rw [mul_add, mul_add, add_right_comm]
        have h3 : ∀ x : ℝ≥0∞, x ≤ 2 * x := fun x ↦ le_mul_of_one_le_left zero_le one_le_two
        exact add_le_add (add_le_add (h3 _) (h3 _)) le_rfl
    _ = _ := by
        rw [show 2 * lam⁻¹ * (1 + S * v₁) * 2 * r = 2 * r * lam⁻¹ * (1 + S * v₁) * 2 by ring,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (q := 2) (by positivity),
          ENNReal.ofReal_mul (q := 1 + S * v₁) (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul S.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat]
        ring

/-! ### One step -/

/-- The error of the comparison and the error of the approximation in one decay step, combined. -/
theorem decay_combination_le {D a b c t X P : ℝ} (ht : 0 ≤ t) (htD : t ≤ D) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hX : 0 ≤ X) (hP : 0 ≤ P) :
    D * (a * P) + b * (c * X + a * P) * t ≤ (b * c + (1 + b) * a) * (t * X + D * P) := by
  have hD := ht.trans htD
  have h : 0 ≤ b * c * (D * P) + (1 + b) * a * (t * X) + a * b * P * (D - t) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.2 htD))
  linarith

/-- The size of the comparison error in one decay step, where `a` is the size of the data and `τ`
the size of the perturbation. -/
theorem comparison_combination_le {C₁ C₂ E κ τ X a : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hE : 0 ≤ E)
    (hτ : 0 ≤ τ) (hκ : τ ≤ κ) (hX : 0 ≤ X) (ha : 0 ≤ a) :
    C₂ * (E * a + τ * (C₁ * (X + a))) ≤ C₂ * (E + C₁ + C₁ * |κ|) * (τ * X + a) := by
  have h1 : τ ≤ |κ| := hκ.trans (le_abs_self κ)
  have h2 : a ≤ τ * X + a := le_add_of_nonneg_left (by positivity)
  have h3 : τ * X ≤ τ * X + a := le_add_of_nonneg_right ha
  calc _ = C₂ * (E * a + C₁ * (τ * X) + C₁ * τ * a) := by ring
    _ ≤ C₂ * (E * (τ * X + a) + C₁ * (τ * X + a) + C₁ * |κ| * (τ * X + a)) := by gcongr
    _ = _ := by ring

/-- **One step of the decay.** Let `w` be a weak solution in `B_r(z)` with `L²` average at most `X`
and data of size `δ`, and let `|A − A₀| ≤ ω`. Then there is an affine function `ℓ` such that the
`L²` average of `w − ℓ` over `B_{θr}(z)` is at most `C (θ² X + θ^{-d} ((ω + B r) X + r δ))`, for all
small `θ`. -/
theorem exists_affine_decay (d : ℕ+) {q : ℝ≥0} (hq : 1 < q) (hdq : (d : ℝ) < 2 * q)
    {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C θ₁ : ℝ, 0 < C ∧ 0 < θ₁ ∧ θ₁ < 1 ∧
      ∀ (z : 𝔼 d) (r : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d)
      (b F : (𝔼 d) → 𝔼 d) (f w : (𝔼 d) → ℝ) (B ω X δ : ℝ), 0 < r →
      IsWeakSolution ⟨ball z r, isOpen_ball⟩ A b f F w →
      IsEllipticCoeff ⟨ball z r, isOpen_ball⟩ lam Lam A →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ x ∂volume.restrict (ball z r), ‖A x - A₀‖ ≤ ω) → 0 ≤ ω →
      AEStronglyMeasurable b (volume.restrict (ball z r)) →
      (∀ᵐ x ∂volume.restrict (ball z r), ‖b x‖ ≤ B) → 0 ≤ B → ω + B * r ≤ κ →
      MemLp f q (volume.restrict (ball z r)) → MemLp F 2 (volume.restrict (ball z r)) →
      0 ≤ X → 0 ≤ δ → eLpNorm w 2 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal X →
      eLpNorm F 2 ((euclidean d).avgMeasure z r) + ENNReal.ofReal (r ^ (1 - (d : ℝ) / q)) *
        eLpNorm f q (volume.restrict (ball z r)) ≤ ENNReal.ofReal δ →
      ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ θ, 0 < θ → θ ≤ θ₁ →
        eLpNorm (fun y ↦ w y - (c + l (y - z))) 2 ((euclidean d).avgMeasure z (θ * r)) ≤
          ENNReal.ofReal (C * (θ ^ 2 * X + (1 / θ) ^ (d : ℕ) * ((ω + B * r) * X + r * δ))) := by
  obtain ⟨C₁, hC₁, hcacc⟩ := exists_eLpNorm_weakFDeriv_avg_le d hq hdq hlam Lam κ
  obtain ⟨C₂, hC₂, hcomp⟩ := exists_frozen_comparison d hq hdq hlam Lam
  obtain ⟨C₄, θ₀, hC₄, hθ₀, hθ₀1, happ⟩ := exists_affine_approx_of_const (d : ℕ) hlam Lam
  set e : ℝ := 1 - (d : ℝ) / q
  set m : ℝ := 2 ^ ((d : ℕ) : ℝ)
  set E : ℝ := m + (1 / 2) ^ e
  set C₃ := C₂ * (E + C₁ + C₁ * |κ|)
  refine ⟨4 * C₄ * m + (1 + 4 * C₄) * C₃, θ₀ / 2, by positivity, by positivity, by linarith,
    fun z r A A₀ b F f w B ω X δ hr hw hA hlow hup hω hω0 hb hB hB0 hκ hf hF hX hδ hwX hdata ↦ ?_⟩
  have hBr : 0 ≤ B * r := by positivity
  have hρ0 : 0 < r / 2 := half_pos hr
  have hρr : r / 2 ≤ r := half_le_self hr.le
  have hsub : ball z (r / 2) ⊆ ball z r := ball_subset_ball hρr
  have hΩ : (⟨ball z (r / 2), isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball z r, isOpen_ball⟩ := hsub
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure (𝔼 d)))
  have hhalf : ∀ {G : Type} [NormedAddCommGroup G] (g : (𝔼 d) → G),
      eLpNorm g 2 ((euclidean d).avgMeasure z (r / 2)) ≤
        ENNReal.ofReal m * eLpNorm g 2 ((euclidean d).avgMeasure z r) := fun g ↦
    CylinderGeometry.eLpNorm_avgMeasure_half_le (G := euclidean d) one_le_two g z hr
  -- the gradient and the data on the half ball
  have hgrad : eLpNorm (weakFDeriv volume ⟨ball z (r / 2), isOpen_ball⟩ w) 2
      ((euclidean d).avgMeasure z (r / 2)) ≤ ENNReal.ofReal (C₁ * (r⁻¹ * X + δ)) := by
    rw [eLpNorm_congr_ae ((CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) z hρ0).2
      (weakFDeriv_ae_eq_of_le hw.1 hΩ)), ENNReal.ofReal_mul hC₁.le,
      ENNReal.ofReal_add (by positivity) hδ, ENNReal.ofReal_mul (by positivity)]
    refine (hcacc z r A b F f w B hr hw hA hb hB hB0 (by linarith) hf hF).trans ?_
    rw [add_assoc]
    gcongr
  have hdata' : eLpNorm F 2 ((euclidean d).avgMeasure z (r / 2)) + ENNReal.ofReal ((r / 2) ^ e) *
      eLpNorm f q (volume.restrict (ball z (r / 2))) ≤ ENNReal.ofReal (E * δ) := by
    have h1 : (r / 2) ^ e = (1 / 2) ^ e * r ^ e := by
      rw [← Real.mul_rpow (by norm_num) hr.le, one_div_mul_eq_div]
    rw [h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine le_trans (add_le_add ((hhalf F).trans ?_) ?_)
      ((mul_add _ _ _).symm.trans_le (mul_le_mul_right hdata _))
    · gcongr
      exact le_add_of_nonneg_right (by positivity)
    · gcongr
      exact le_add_of_nonneg_left (by positivity)
  -- the comparison on the half ball
  have hA₀ : IsEllipticCoeff ⟨ball z (r / 2), isOpen_ball⟩ lam Lam fun _ : 𝔼 d ↦ A₀ :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup⟩
  obtain ⟨h, hh, hwh⟩ := hcomp z (r / 2) A A₀ b F f w B ω hρ0 (hw.mono hΩ) (hA.mono hΩ) hA₀
    (ae_restrict_of_ae_restrict_of_subset hsub hω) hω0 (hb.mono_measure hm)
    (ae_restrict_of_ae_restrict_of_subset hsub hB) hB0 (hf.mono_measure hm) (hF.mono_measure hm)
  set P := (ω + B * r) * X + r * δ with hP
  have hP0 : 0 ≤ P := by positivity
  have hg : eLpNorm (w - h) 2 ((euclidean d).avgMeasure z (r / 2)) ≤ ENNReal.ofReal (C₃ * P) := by
    refine hwh.trans ((mul_le_mul_right (add_le_add hdata' (mul_le_mul' le_rfl hgrad)) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (comparison_combination_le hC₁.le hC₂.le
      (by positivity) (by positivity) hκ hX (by positivity)))
    calc _ ≤ C₂ * r * (E * δ + (ω + B * r) * (C₁ * (r⁻¹ * X + δ))) := by gcongr
      _ = _ := by field_simp
  -- the solution with constant coefficients
  set N := m * X + C₃ * P with hN
  have hhN : eLpNorm h 2 ((euclidean d).avgMeasure z (r / 2)) ≤ ENNReal.ofReal N := by
    rw [← sub_sub_cancel w h, hN, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    exact (eLpNorm_sub_le one_le_two).trans
      (add_le_add ((hhalf w).trans (mul_le_mul_right hwX _)) hg)
  obtain ⟨c, l, hcl⟩ := happ A₀ hlow hup z (r / 2) N h hρ0 (by positivity) hh hhN
  refine ⟨c, l, fun θ hθ hθ1 ↦ ?_⟩
  have hθr : 0 < θ * r := by positivity
  have hθρ : θ * r ≤ θ₀ * (r / 2) := by linarith [mul_le_mul_of_nonneg_right hθ1 hr.le]
  have hθρ1 : θ * r ≤ r / 2 := hθρ.trans (mul_le_of_le_one_left hρ0.le hθ₀1.le)
  have hθ1' : θ ≤ 1 := by linarith
  have h5 : ∀ᵐ y ∂volume.restrict (ball z (θ * r)),
      ‖h y - (c + l (y - z))‖ ≤ 4 * C₄ * N * θ ^ 2 := by
    filter_upwards [ae_restrict_of_ae hcl, ae_restrict_mem measurableSet_ball] with y hy hyz
    refine (hy (ball_subset_ball hθρ hyz)).trans ?_
    have h6 : ‖y - z‖ / (r / 2) ≤ 2 * θ := by
      rw [div_le_iff₀ hρ0]
      linarith [mem_ball_iff_norm.1 hyz]
    calc C₄ * N * (‖y - z‖ / (r / 2)) ^ 2 ≤ C₄ * N * (2 * θ) ^ 2 := by gcongr
      _ = _ := by ring
  have hhm : AEStronglyMeasurable (h - fun y ↦ c + l (y - z)) (volume.restrict (ball z (θ * r))) :=
    (hh.1.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      (ball_subset_ball hθρ1) le_rfl)).sub (Continuous.aestronglyMeasurable (by fun_prop))
  refine (CylinderGeometry.eLpNorm_sub_avgMeasure_le_of_ae_bound (G := euclidean d) one_le_two hθr
    hθρ1 (by positivity) (by positivity) hhm hg h5).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (decay_combination_le (sq_nonneg θ) ((pow_le_one₀ hθ.le hθ1').trans
    (one_le_pow₀ ((one_le_div hθ).2 hθ1'))) (by positivity) (by positivity) (by positivity) hX hP0)
  gcongr
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow (by positivity) ?_ (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ hθr hθ]
  linarith

end EllipticRegularity
