import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.ClassSource
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Dirichlet.Existence
import PDEResLib.EllipticRegularity.Elliptic.Schauder.ConstantCoefficients
import PDEResLib.EllipticRegularity.Elliptic.Schauder.FrozenComparison
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Zero

/-!
# One step of the decay towards affine functions

On a ball `B_r(z)` on which the coefficients are nearly constant, a weak solution is close to an
affine function on the smaller balls `B_{θr}(z)`. The error is `θ²` times the size of the solution,
plus a term which is small with the oscillation of the coefficients and the data.

## Main results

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
  have h1 : volume (ball z r) = ENNReal.ofReal (2 ^ (d : ℕ)) * volume (ball z (r / 2)) := by
    rw [volume_ball_eq z hr, volume_ball_eq z (half_pos hr), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow]
    field_simp
  have h2 : (0 : ℝ) < 2 ^ (d : ℕ) := by positivity
  rw [h1, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne, ← mul_assoc,
    ENNReal.ofReal_rpow_of_pos h2, ← ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_add h2, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-! ### The Caccioppoli inequality -/

/-- The square of an `L²` norm as an integral. -/
private theorem eLpNorm_two_sq {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {ν : Measure X} {g : X → G} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g 2 ν ^ 2 = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 : ℝ)) ∂ν := by
  have h := eLpNorm_ofReal_rpow two_pos hg.norm fun x ↦ norm_nonneg (g x)
  rw [← h, eLpNorm_norm _ hg, ENNReal.ofReal_ofNat, ENNReal.rpow_two]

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
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := 𝔼 d)
  obtain ⟨p, S, hpq, hθ, hS⟩ := exists_sobolev_dual d hq hdq
  set v₁ := volume.real (ball (0 : 𝔼 d) 1) ^ (1 / (d : ℝ) - 1 / (q : ℝ)) with hv₁
  have hv₁0 : 0 ≤ v₁ := by positivity
  set a := 4 * Lam ^ 2 / lam + lam / 8 + 1 with ha
  have ha0 : 0 ≤ a := by positivity
  set M := (lam / 4)⁻¹ * (a * C₀ ^ 2 + κ ^ 2 / lam) * 4 + (lam / 4)⁻¹ * (2 / lam + 1) +
    (lam / 4)⁻¹ * (4 / lam) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨√(2 ^ (d : ℕ)) * √(2 * M) * (1 + S * v₁), by positivity,
    fun z r A b F f w B hr hw hA hb hB hB0 hκ hf hF ↦ ?_⟩
  set Ω : Opens (𝔼 d) := ⟨ball z r, isOpen_ball⟩ with hΩ
  have hΩt : volume (Ω : Set (𝔼 d)) ≠ ⊤ := measure_ball_lt_top.ne
  set V := volume (ball z r) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ hr).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set θ : ℝ := 1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ) with hθd
  set T : ℝ≥0∞ := ENNReal.ofReal r⁻¹ * eLpNorm w 2 (volume.restrict (ball z r)) +
    eLpNorm F 2 (volume.restrict (ball z r)) +
    S * V ^ θ * eLpNorm f q (volume.restrict (ball z r)) with hT
  have hr2 : r - r / 2 = r / 2 := by ring
  have hsub : ball z (r / 2) ⊆ ball z r := ball_subset_ball (by linarith)
  -- the energy inequality for the positive part of a subsolution
  have key : ∀ (w' f' : (𝔼 d) → ℝ) (F' : (𝔼 d) → 𝔼 d), IsWeakSubsolution Ω A b f' F' w' →
      MemLp f' q (volume.restrict (ball z r)) → MemLp F' 2 (volume.restrict (ball z r)) →
      ENNReal.ofReal r⁻¹ * eLpNorm w' 2 (volume.restrict (ball z r)) +
        eLpNorm F' 2 (volume.restrict (ball z r)) +
        S * V ^ θ * eLpNorm f' q (volume.restrict (ball z r)) = T →
      ∫⁻ y in ball z (r / 2) ∩ {y | 0 < w' y}, ENNReal.ofReal
        (‖weakFDeriv volume Ω w' y‖ ^ (2 : ℝ)) ≤ ENNReal.ofReal M * T ^ 2 := by
    intro w' f' F' hw' hf' hF' hT'
    obtain ⟨η, hη, hηc, hηR, hη1, hηI, hDη⟩ := hcut z (by positivity : 0 ≤ r / 2) (half_lt_self hr)
    have hE := hw'.lintegral_energy_estimate_source (r := p) (q := q) (s := 2) le_rfl hθ
      (hS Ω hΩt) hΩt hA hb hB hf' hF' hη hηc hηR hηI 0
    have hball := lintegral_ball_le_of_energy hw'.1 (by positivity) ha0 (by positivity)
      (sq_mul_sq_div_le hlam hB0 hr.le hκ) (le_refl (ball z r)) (by positivity : 0 < r / 2)
      (half_lt_self hr) hη1 hηI hDη 0 hE
    refine hball.trans ?_
    set nw := eLpNorm w' 2 (volume.restrict (ball z r)) with hnw
    set nF := eLpNorm F' 2 (volume.restrict (ball z r)) with hnF
    set nf := eLpNorm f' q (volume.restrict (ball z r)) with hnf
    have b1 : ∫⁻ y in ball z r, ENNReal.ofReal (max (w' y - 0) 0 ^ (2 : ℝ)) ≤ nw ^ 2 := by
      have h1 : AEStronglyMeasurable w' (volume.restrict (ball z r)) :=
        hw'.1.memLp.aestronglyMeasurable
      rw [hnw, eLpNorm_two_sq h1]
      refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
      rw [sub_zero]
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) two_pos.le
    have b2 : ENNReal.ofReal ((lam / 4)⁻¹ * (a * C₀ ^ 2 + κ ^ 2 / lam) * (r - r / 2) ^ (-2 : ℝ)) =
        ENNReal.ofReal ((lam / 4)⁻¹ * (a * C₀ ^ 2 + κ ^ 2 / lam) * 4) *
          ENNReal.ofReal r⁻¹ ^ 2 := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), hr2,
        Real.rpow_neg (by positivity), Real.rpow_two]
      have h1 : ((r / 2) ^ 2)⁻¹ = 4 * r⁻¹ ^ 2 := by
        field_simp
        norm_num
      rw [h1]
      congr 1
      ring
    have b3 : volume ((Ω : Set (𝔼 d)) ∩ {x | 0 < w' x}) ^ θ ≤ V ^ θ :=
      ENNReal.rpow_le_rpow (measure_mono inter_subset_left) hθ
    have t1 : ENNReal.ofReal r⁻¹ * nw ≤ T := by
      rw [← hT', add_assoc]
      exact le_self_add
    have t2 : nF ≤ T := by
      rw [← hT']
      exact le_add_self.trans le_self_add
    have t3 : S * V ^ θ * nf ≤ T := by
      rw [← hT']
      exact le_add_self
    have b4 : volume ((Ω : Set (𝔼 d)) ∩ {x | 0 < w' x}) ^ (1 / 2 - 1 / (2 : ℝ≥0∞).toReal) = 1 := by
      simp
    rw [b2, b4, one_mul, mul_add (ENNReal.ofReal (lam / 4)⁻¹), ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← add_assoc, hM,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), add_mul (_ + _) _ (T ^ 2),
      add_mul _ _ (T ^ 2)]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [mul_assoc]
      gcongr
      calc ENNReal.ofReal r⁻¹ ^ 2 * _ ≤ ENNReal.ofReal r⁻¹ ^ 2 * nw ^ 2 := by gcongr
        _ = (ENNReal.ofReal r⁻¹ * nw) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ T ^ 2 := by gcongr
    · gcongr
      exact t2
    · gcongr
      exact (mul_le_mul' (mul_le_mul' le_rfl b3) le_rfl).trans t3
  have mw := hw.1.memLp
  have hpos := key w f F hw.isWeakSubsolution hf hF rfl
  have hneg := key (-w) (-f) (-F) hw.neg.isWeakSubsolution hf.neg hF.neg (by
    rw [eLpNorm_neg, eLpNorm_neg, eLpNorm_neg])
  -- the two parts together
  have hDn : ∀ᵐ y ∂volume.restrict (ball z r), weakFDeriv volume Ω (-w) y =
      -weakFDeriv volume Ω w y := (hw.1.hasWeakFDeriv_weakFDeriv le_rfl).neg.weakFDeriv_ae_eq
  have hD0 : ∀ᵐ y ∂volume.restrict (ball z r), w y = 0 → weakFDeriv volume Ω w y = 0 :=
    (hw.1.hasWeakFDeriv_weakFDeriv le_rfl).ae_eq_zero_of_eq 0
  have mDw : MemLp (weakFDeriv volume Ω w) 2 (volume.restrict (ball z (r / 2))) :=
    (hw.1.memLp_weakFDeriv le_rfl).mono_measure (Measure.restrict_mono hsub le_rfl)
  have mw2 : AEMeasurable w (volume.restrict (ball z (r / 2))) :=
    (mw.mono_measure (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable.aemeasurable
  have hsum : eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict (ball z (r / 2))) ^ 2 ≤
      ENNReal.ofReal (2 * M) * T ^ 2 := by
    rw [eLpNorm_two_sq mDw.aestronglyMeasurable]
    set g := fun y ↦ ENNReal.ofReal (‖weakFDeriv volume Ω w y‖ ^ (2 : ℝ)) with hg
    have hs1 : NullMeasurableSet {y | 0 < w y} (volume.restrict (ball z (r / 2))) :=
      nullMeasurableSet_lt aemeasurable_const mw2
    have hs2 : NullMeasurableSet {y | 0 < (-w) y} (volume.restrict (ball z (r / 2))) :=
      nullMeasurableSet_lt aemeasurable_const mw2.neg
    have mg : AEMeasurable g (volume.restrict (ball z (r / 2))) :=
      (mDw.aestronglyMeasurable.norm.aemeasurable.pow_const _).ennreal_ofReal
    calc ∫⁻ y in ball z (r / 2), g y ≤ ∫⁻ y in ball z (r / 2),
          ({y | 0 < w y}.indicator g y + {y | 0 < (-w) y}.indicator g y) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hD0] with y hy
          rcases lt_trichotomy (w y) 0 with h | h | h
          · have h1 : y ∈ {y | 0 < (-w) y} := neg_pos.2 h
            rw [indicator_of_mem h1]
            exact le_add_self
          · have h1 : g y = 0 := by
              simp only [hg]
              rw [hy h, norm_zero, Real.zero_rpow two_ne_zero, ENNReal.ofReal_zero]
            rw [h1]
            exact zero_le
          · have h1 : y ∈ {y | 0 < w y} := h
            rw [indicator_of_mem h1]
            exact le_self_add
      _ = (∫⁻ y in ball z (r / 2) ∩ {y | 0 < w y}, g y) +
          ∫⁻ y in ball z (r / 2) ∩ {y | 0 < (-w) y}, g y := by
          rw [lintegral_add_left' (mg.indicator₀ hs1), lintegral_indicator₀ hs1,
            lintegral_indicator₀ hs2, Measure.restrict_restrict₀ hs1,
            Measure.restrict_restrict₀ hs2, inter_comm, inter_comm {y | 0 < (-w) y}]
      _ ≤ ENNReal.ofReal M * T ^ 2 + ENNReal.ofReal M * T ^ 2 := by
          refine add_le_add hpos (le_trans (le_of_eq ?_) hneg)
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (inter_subset_left.trans hsub) hDn] with y hy
          simp only [hg, hy, norm_neg]
      _ = _ := by
          rw [two_mul, ENNReal.ofReal_add hM0 hM0, add_mul]
  have hroot : eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict (ball z (r / 2))) ≤
      ENNReal.ofReal √(2 * M) * T := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hsum.trans_eq ?_)
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity)]
  -- averages
  have hvhalf := volume_ball_half_rpow z hr
  simp only [eLpNorm_two_avgMeasure]
  set k := V ^ (-(1 / 2 : ℝ)) with hk
  have hvol : k * V ^ θ = ENNReal.ofReal v₁ * ENNReal.ofReal (r ^ (1 - (d : ℝ) / q)) :=
    volume_ball_rpow_mul z hr
  rw [hvhalf]
  set nw := eLpNorm w 2 (volume.restrict (ball z r))
  set nF := eLpNorm F 2 (volume.restrict (ball z r))
  set nf := eLpNorm f q (volume.restrict (ball z r))
  set ρ := ENNReal.ofReal (r ^ (1 - (d : ℝ) / q))
  have hSv : 0 ≤ S * v₁ := by positivity
  calc ENNReal.ofReal √(2 ^ (d : ℕ)) * k *
        eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict (ball z (r / 2))) ≤
        ENNReal.ofReal √(2 ^ (d : ℕ)) * k * (ENNReal.ofReal √(2 * M) * T) := by gcongr
    _ = ENNReal.ofReal √(2 ^ (d : ℕ)) * ENNReal.ofReal √(2 * M) *
        (1 * (ENNReal.ofReal r⁻¹ * (k * nw)) + 1 * (k * nF) + S * (k * V ^ θ) * nf) := by
        rw [hT]
        ring
    _ = ENNReal.ofReal √(2 ^ (d : ℕ)) * ENNReal.ofReal √(2 * M) *
        (1 * (ENNReal.ofReal r⁻¹ * (k * nw)) + 1 * (k * nF) +
          ENNReal.ofReal (S * v₁) * (ρ * nf)) := by
        rw [hvol, ENNReal.ofReal_mul S.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        ring
    _ ≤ ENNReal.ofReal √(2 ^ (d : ℕ)) * ENNReal.ofReal √(2 * M) *
        (ENNReal.ofReal (1 + S * v₁) * (ENNReal.ofReal r⁻¹ * (k * nw)) +
          ENNReal.ofReal (1 + S * v₁) * (k * nF) + ENNReal.ofReal (1 + S * v₁) * (ρ * nf)) := by
        have h1 : 1 ≤ ENNReal.ofReal (1 + S * v₁) := by
          rw [ENNReal.one_le_ofReal]
          linarith
        gcongr
        linarith
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring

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
  set v₁ := volume.real (ball (0 : 𝔼 d) 1) ^ (1 / (d : ℝ) - 1 / (q : ℝ)) with hv₁
  have hv₁0 : 0 ≤ v₁ := by positivity
  refine ⟨2 / lam * (1 + S * v₁ + 2), by positivity,
    fun z r A A₀ b F f w B ω hr hw hA hA₀ hω hω0 hb hB hB0 hf hF ↦ ?_⟩
  have : Nontrivial (𝔼 d) := by
    have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
    infer_instance
  set Ω : Opens (𝔼 d) := ⟨ball z r, isOpen_ball⟩ with hΩ
  have hΩt : volume (Ω : Set (𝔼 d)) ≠ ⊤ := measure_ball_lt_top.ne
  set V := volume (ball z r) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ hr).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set θ : ℝ := 1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ) with hθd
  have hS1 : ∀ v : (𝔼 d) → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v p (volume.restrict Ω) ≤
      (S * (V ^ θ).toNNReal : ℝ≥0) * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω) :=
    fun v hv ↦ by
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hθ hVt)]
      refine hS Ω hΩt v hv (ball z r) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx hx'
      exact absurd hx hx'
  have hP : ∀ v : (𝔼 d) → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v 2 (volume.restrict Ω) ≤
      (Real.toNNReal (2 * r) : ℝ≥0) * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω) :=
    fun v hv ↦ by
      rw [eLpNorm_weakFDeriv]
      exact hv.eLpNorm_le_of_subset_closedBall one_le_two ball_subset_closedBall
  obtain ⟨h, hh, hz⟩ := exists_isWeakSolution_sub_memWkpZero (r := 2) (q := 2) (S := 1) (B := 0)
    (fun v _ ↦ by simp) isBounded_ball hA₀ (b := 0) aestronglyMeasurable_zero
    (ae_of_all _ fun _ ↦ by simp) (f := 0) MemLp.zero (F := 0) MemLp.zero hw.1
  have hz' : MemWkpZero volume Ω 2 1 fun x ↦ w x - h x := by
    refine hz.neg.congr_ae (ae_of_all _ fun x ↦ ?_)
    simp
  refine ⟨h, hh, ?_⟩
  have hmain := hw.toReal_eLpNorm_weakFDeriv_sub_le hS1 hP hh hA hA₀ hω hω0 hb hB hB0 hf hF hz'
  set Dg := weakFDeriv volume Ω fun x ↦ w x - h x with hDg
  have mDg : MemLp Dg 2 (volume.restrict (Ω : Set (𝔼 d))) := hz'.memWkp.memLp_weakFDeriv le_rfl
  have mDw : MemLp (weakFDeriv volume Ω w) 2 (volume.restrict (ball z r)) :=
    hw.1.memLp_weakFDeriv le_rfl
  -- the comparison estimate with values in `[0, ∞]`
  have h1 : eLpNorm Dg 2 (volume.restrict Ω) ≤ ENNReal.ofReal lam⁻¹ *
      (eLpNorm F 2 (volume.restrict (ball z r)) +
        S * V ^ θ * eLpNorm f q (volume.restrict (ball z r)) +
        ENNReal.ofReal (ω + B * (2 * r)) *
          eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict (ball z r))) := by
    have h2 : (eLpNorm Dg 2 (volume.restrict Ω)).toReal ≤ lam⁻¹ *
        ((eLpNorm F 2 (volume.restrict (ball z r))).toReal +
          (S * (V ^ θ).toNNReal : ℝ≥0) * (eLpNorm f q (volume.restrict (ball z r))).toReal +
          (ω + B * (2 * r)) *
            (eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict (ball z r))).toReal) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlam, mul_comm]
      rwa [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * r)] at hmain
    have h3 := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_toReal mDg.eLpNorm_ne_top, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_toReal hF.eLpNorm_ne_top, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal mDw.eLpNorm_ne_top, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul,
      ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hθ hVt)] at h3
    exact h3
  have hP' : eLpNorm (fun x ↦ w x - h x) 2 (volume.restrict (ball z r)) ≤
      ENNReal.ofReal (2 * r) * eLpNorm Dg 2 (volume.restrict Ω) := hP _ hz'
  simp only [eLpNorm_two_avgMeasure _ z r]
  set k := V ^ (-(1 / 2 : ℝ)) with hk
  have hvol : k * V ^ θ = ENNReal.ofReal v₁ * ENNReal.ofReal (r ^ (1 - (d : ℝ) / q)) :=
    volume_ball_rpow_mul z hr
  set nF := eLpNorm F 2 (volume.restrict (ball z r))
  set nf := eLpNorm f q (volume.restrict (ball z r))
  set nD := eLpNorm (weakFDeriv volume Ω w) 2 (volume.restrict (ball z r))
  set ρ := ENNReal.ofReal (r ^ (1 - (d : ℝ) / q))
  calc k * eLpNorm (fun x ↦ w x - h x) 2 (volume.restrict (ball z r)) ≤
        k * (ENNReal.ofReal (2 * r) * (ENNReal.ofReal lam⁻¹ *
          (nF + S * V ^ θ * nf + ENNReal.ofReal (ω + B * (2 * r)) * nD))) := by
        gcongr
        exact hP'.trans (by gcongr)
    _ = ENNReal.ofReal (2 * r) * ENNReal.ofReal lam⁻¹ *
          (k * nF + S * (k * V ^ θ) * nf + ENNReal.ofReal (ω + B * (2 * r)) * (k * nD)) := by ring
    _ = ENNReal.ofReal (2 * r * lam⁻¹) * (1 * (k * nF) + ENNReal.ofReal (S * v₁) * (ρ * nf) +
          ENNReal.ofReal (ω + B * (2 * r)) * (k * nD)) := by
        rw [hvol, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul S.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
        ring
    _ ≤ ENNReal.ofReal (2 * r * lam⁻¹) * (ENNReal.ofReal (1 + S * v₁ + 2) * (k * nF) +
          ENNReal.ofReal (1 + S * v₁ + 2) * (ρ * nf) +
          ENNReal.ofReal (1 + S * v₁ + 2) * (ENNReal.ofReal (ω + B * r) * (k * nD))) := by
        have hSv : 0 ≤ S * v₁ := by positivity
        rw [← mul_assoc (ENNReal.ofReal (1 + S * v₁ + 2)) (ENNReal.ofReal (ω + B * r)),
          ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        · rw [ENNReal.one_le_ofReal]
          linarith
        · linarith
        · nlinarith [mul_nonneg hB0 hr.le, mul_nonneg hSv (add_nonneg hω0 (mul_nonneg hB0 hr.le))]
    _ = _ := by
        rw [← mul_add, ← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-! ### One step -/

/-- The two error terms of one decay step, combined. -/
private theorem decay_combination_le (d : ℕ) {C₃ C₄ X P θ : ℝ} (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hX : 0 ≤ X) (hP : 0 ≤ P) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 / θ) ^ d * (C₃ * P) + 4 * C₄ * (2 ^ d * X + C₃ * P) * θ ^ 2 ≤
      (4 * C₄ * 2 ^ d + (1 + 4 * C₄) * C₃) * (θ ^ 2 * X + (1 / θ) ^ d * P) := by
  set D := (1 / θ) ^ d
  have h7 : θ ^ 2 ≤ D := (pow_le_one₀ hθ.le hθ1).trans (one_le_pow₀ ((one_le_div hθ).2 hθ1))
  have h8 : 0 ≤ D * P := by positivity
  have h9 : 0 ≤ θ ^ 2 * X := by positivity
  calc D * (C₃ * P) + 4 * C₄ * (2 ^ d * X + C₃ * P) * θ ^ 2 =
        4 * C₄ * 2 ^ d * (θ ^ 2 * X) + C₃ * (D * P) + 4 * C₄ * C₃ * (θ ^ 2 * P) := by ring
    _ ≤ 4 * C₄ * 2 ^ d * (θ ^ 2 * X + D * P) + C₃ * (θ ^ 2 * X + D * P) +
        4 * C₄ * C₃ * (θ ^ 2 * X + D * P) := by
        gcongr
        · linarith
        · linarith
        · calc θ ^ 2 * P ≤ D * P := by gcongr
            _ ≤ _ := by linarith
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
  set e : ℝ := 1 - (d : ℝ) / q with he
  set E₁ : ℝ := 2 ^ (d : ℕ) + (1 / 2) ^ e with hE₁
  have hE₁0 : 0 < E₁ := by positivity
  set C₃ := C₂ * (E₁ + 2 ^ (d : ℕ) * C₁ + C₁ * |κ|) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨4 * C₄ * 2 ^ (d : ℕ) + (1 + 4 * C₄) * C₃, θ₀ / 2, by positivity, by positivity,
    by linarith, fun z r A A₀ b F f w B ω X δ hr hw hA hlow hup hω hω0 hb hB hB0 hκ hf hF hX hδ
      hwX hdata ↦ ?_⟩
  set τ := ω + B * r with hτ
  have hBr : 0 ≤ B * r := by positivity
  have hτ0 : 0 ≤ τ := by positivity
  have hκ0 : 0 ≤ κ := hτ0.trans hκ
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsub : ball z ρ ⊆ ball z r := ball_subset_ball (by rw [hρ]; linarith)
  have hΩ : (⟨ball z ρ, isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball z r, isOpen_ball⟩ := hsub
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure (𝔼 d)))
  have hhalf : ∀ {G : Type} [NormedAddCommGroup G] (g : (𝔼 d) → G),
      eLpNorm g 2 ((euclidean d).avgMeasure z ρ) ≤
        ENNReal.ofReal (2 ^ (d : ℕ)) * eLpNorm g 2 ((euclidean d).avgMeasure z r) := fun g ↦ by
    have h1 := CylinderGeometry.eLpNorm_avgMeasure_le (G := euclidean d) one_le_two z hρ0
      (by rw [hρ]; linarith : ρ ≤ r) g
    have h2 : r / ρ = 2 := by rw [hρ]; field_simp
    rw [h2] at h1
    change _ ≤ ENNReal.ofReal (2 ^ ((d : ℕ) : ℝ)) * _ at h1
    rwa [Real.rpow_natCast] at h1
  -- the gradient
  have hgrad : eLpNorm (weakFDeriv volume ⟨ball z ρ, isOpen_ball⟩ w) 2
      ((euclidean d).avgMeasure z ρ) ≤ ENNReal.ofReal (C₁ * (r⁻¹ * X + δ)) := by
    have h1 := hcacc z r A b F f w B hr hw hA hb hB hB0 (by linarith) hf hF
    have h2 : eLpNorm (weakFDeriv volume ⟨ball z ρ, isOpen_ball⟩ w) 2
        ((euclidean d).avgMeasure z ρ) = eLpNorm (weakFDeriv volume ⟨ball z r, isOpen_ball⟩ w) 2
          ((euclidean d).avgMeasure z ρ) := eLpNorm_congr_ae
      ((CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) z hρ0).2
        (weakFDeriv_ae_eq_of_le hw.1 hΩ))
    rw [h2]
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_add (by positivity) hδ,
      ENNReal.ofReal_mul (by positivity), add_assoc]
    gcongr
  -- the comparison on the half ball
  have hdata' : eLpNorm F 2 ((euclidean d).avgMeasure z ρ) + ENNReal.ofReal (ρ ^ e) *
      eLpNorm f q (volume.restrict (ball z ρ)) ≤ ENNReal.ofReal (E₁ * δ) := by
    have h1 : ρ ^ e = (1 / 2) ^ e * r ^ e := by
      rw [← Real.mul_rpow (by norm_num) hr.le, hρ]
      congr 1
      ring
    rw [ENNReal.ofReal_mul hE₁0.le]
    refine le_trans ?_ (mul_le_mul_right hdata _)
    rw [mul_add]
    refine add_le_add ((hhalf F).trans ?_) ?_
    · gcongr
      rw [hE₁]
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) e]
    · rw [h1, ENNReal.ofReal_mul (by positivity), mul_assoc]
      gcongr
      · rw [hE₁]
        linarith [pow_pos (two_pos : (0 : ℝ) < 2) (d : ℕ)]
  have hA₀ : IsEllipticCoeff ⟨ball z ρ, isOpen_ball⟩ lam Lam fun _ : 𝔼 d ↦ A₀ :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup⟩
  obtain ⟨h, hh, hwh⟩ := hcomp z ρ A A₀ b F f w B ω hρ0 (hw.mono hΩ) (hA.mono hΩ) hA₀
    (ae_restrict_of_ae_restrict_of_subset hsub hω) hω0 (hb.mono_measure hm)
    (ae_restrict_of_ae_restrict_of_subset hsub hB) hB0 (hf.mono_measure hm) (hF.mono_measure hm)
  set Y := C₃ * (τ * X + r * δ) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hg : eLpNorm (fun x ↦ w x - h x) 2 ((euclidean d).avgMeasure z ρ) ≤ ENNReal.ofReal Y := by
    refine hwh.trans ((mul_le_mul_right (add_le_add hdata' (mul_le_mul' le_rfl hgrad)) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ω + B * ρ ≤ τ := by
      rw [hτ, hρ]
      linarith
    calc C₂ * ρ * (E₁ * δ + (ω + B * ρ) * (C₁ * (r⁻¹ * X + δ))) ≤
          C₂ * r * (E₁ * δ + τ * (C₁ * (r⁻¹ * X + δ))) := by
          gcongr
          rw [hρ]
          linarith
      _ = C₂ * (E₁ * (r * δ) + C₁ * (τ * X) + C₁ * τ * (r * δ)) := by
          field_simp
          ring
      _ ≤ C₂ * (E₁ * (r * δ + τ * X) + 2 ^ (d : ℕ) * C₁ * (τ * X + r * δ) +
          C₁ * |κ| * (r * δ + τ * X)) := by
          have h2 : 0 ≤ τ * X := by positivity
          have h3 : 0 ≤ r * δ := by positivity
          have h4 : (1 : ℝ) ≤ 2 ^ (d : ℕ) := one_le_pow₀ one_le_two
          have h5 : C₁ * (τ * X) ≤ 2 ^ (d : ℕ) * C₁ * (τ * X + r * δ) := by
            calc C₁ * (τ * X) ≤ 1 * C₁ * (τ * X + r * δ) := by
                  rw [one_mul]
                  gcongr
                  linarith
              _ ≤ _ := by gcongr
          have h6 : C₁ * τ * (r * δ) ≤ C₁ * |κ| * (r * δ + τ * X) := by
            gcongr
            · exact hκ.trans (le_abs_self κ)
            · linarith
          have h7 : E₁ * (r * δ) ≤ E₁ * (r * δ + τ * X) := by
            gcongr
            linarith
          gcongr
      _ = _ := by rw [hY, hC₃]; ring
  -- the size of the solution with constant coefficients
  set N := 2 ^ (d : ℕ) * X + Y with hN
  have hN0 : 0 ≤ N := by positivity
  have hhN : eLpNorm h 2 ((euclidean d).avgMeasure z ρ) ≤ ENNReal.ofReal N := by
    have h1 : h = w - fun x ↦ w x - h x := by
      ext x
      simp
    rw [h1, hN, ENNReal.ofReal_add (by positivity) hY0, ENNReal.ofReal_mul (by positivity)]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ((hhalf w).trans ?_) hg)
    gcongr
  obtain ⟨c, l, hcl⟩ := happ A₀ hlow hup z ρ N h hρ0 hN0 hh hhN
  refine ⟨c, l, fun θ hθ hθ1 ↦ ?_⟩
  have hθr : 0 < θ * r := by positivity
  have hθρ : θ * r ≤ θ₀ * ρ := by
    calc θ * r ≤ θ₀ / 2 * r := by gcongr
      _ = _ := by rw [hρ]; ring
  have hθ1' : θ ≤ 1 := by linarith
  have h1 : (fun y ↦ w y - (c + l (y - z))) =
      (fun x ↦ w x - h x) + fun y ↦ h y - (c + l (y - z)) := by
    ext y
    simp
  have h2 : eLpNorm (fun x ↦ w x - h x) 2 ((euclidean d).avgMeasure z (θ * r)) ≤
      ENNReal.ofReal ((1 / θ) ^ (d : ℕ) * Y) := by
    have h3 := CylinderGeometry.eLpNorm_avgMeasure_le (G := euclidean d) one_le_two z hθr
      (hθρ.trans (mul_le_of_le_one_left hρ0.le hθ₀1.le)) fun x ↦ w x - h x
    refine h3.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hg
    change (ρ / (θ * r)) ^ ((d : ℕ) : ℝ) ≤ _
    rw [Real.rpow_natCast]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [hρ, div_le_div_iff₀ hθr hθ]
    nlinarith
  have h4 : eLpNorm (fun y ↦ h y - (c + l (y - z))) 2 ((euclidean d).avgMeasure z (θ * r)) ≤
      ENNReal.ofReal (4 * C₄ * N * θ ^ 2) := by
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hθr
    have h5 : ∀ᵐ y ∂(euclidean d).avgMeasure z (θ * r),
        ‖h y - (c + l (y - z))‖ ≤ 4 * C₄ * N * θ ^ 2 := by
      rw [CylinderGeometry.ae_avgMeasure_iff _ hθr]
      change ∀ᵐ y ∂volume.restrict (ball z (θ * r)), _
      filter_upwards [ae_restrict_of_ae hcl, ae_restrict_mem measurableSet_ball] with y hy hyz
      refine (hy (ball_subset_ball hθρ hyz)).trans ?_
      have h6 : ‖y - z‖ / ρ ≤ 2 * θ := by
        rw [div_le_iff₀ hρ0, hρ]
        linarith [mem_ball_iff_norm.1 hyz]
      calc C₄ * N * (‖y - z‖ / ρ) ^ 2 ≤ C₄ * N * (2 * θ) ^ 2 := by gcongr
        _ = _ := by ring
    have hhm : AEStronglyMeasurable (fun y ↦ h y - (c + l (y - z)))
        ((euclidean d).avgMeasure z (θ * r)) := by
      have h6 : AEStronglyMeasurable h (volume.restrict (ball z (θ * r))) :=
        hh.1.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono
          (ball_subset_ball (hθρ.trans (mul_le_of_le_one_left hρ0.le hθ₀1.le))) le_rfl)
      exact (h6.smul_measure _).sub (Continuous.aestronglyMeasurable (by fun_prop))
    simpa using eLpNorm_le_of_ae_bound (p := 2) hhm h5
  rw [h1]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add h2 h4).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact decay_combination_le (d : ℕ) hC₃0.le hC₄.le hX (by positivity) hθ hθ1'

end EllipticRegularity
