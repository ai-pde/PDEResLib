import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Data.Splitting
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Regularity

/-!
# The regularity of weak solutions of parabolic equations with data

The theorems of De Giorgi, Nash and Moser for `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` with bounded
measurable coefficients, `f ∈ L^q` with `q > (d + 2)/2`, `q ≥ 2`, and `F ∈ L^s` with `s > d + 2`.

## Main results

* `exists_ae_le_of_isWeakSubsolution_of_data`: **local boundedness** from above of weak
  subsolutions.
* `exists_ae_abs_le_of_isWeakSolution_of_data`: local boundedness of weak solutions.
* `exists_oscillation_decay_of_isWeakSolution_of_data`: the oscillation on cylinders of radius `r`
  decays like `r^α`.
* `exists_holder_representative_of_isWeakSolution_of_data`: the **De Giorgi–Nash theorem** with
  data.
* `exists_harnack_of_isWeakSolution_of_data`: the **parabolic Harnack inequality** with data.

## Implementation notes

On each cylinder a particular solution that is bounded by the data is subtracted, and the theorems
for the equation without data are applied to the difference. The constants depend only on the
dimension, the exponents, the ellipticity constants and a bound `κ` of `B R`. The condition
`q ≥ 2` follows from `q > (d + 2)/2` for `d ≥ 2`.

## References

* J. Nash, *Continuity of solutions of parabolic and elliptic equations*, American Journal of
  Mathematics 80 (1958), 931–954.
* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- The square mean of a function that is bounded by another one up to a constant. -/
private theorem squareMean_le_add {z : ℝ × EuclideanSpace ℝ (Fin d)} {R c : ℝ} (hc : 0 ≤ c)
    {g h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hh : MemLp h 2 (volume.restrict (cylinder z R)))
    (hgh : ∀ᵐ y ∂volume.restrict (cylinder z R), |g y| ≤ |h y| + c) :
    ((⨍⁻ y in cylinder z R, ENNReal.ofReal (g y ^ 2)) ^ (1 / 2 : ℝ)).toReal ≤
      ((⨍⁻ y in cylinder z R, ENNReal.ofReal (h y ^ 2)) ^ (1 / 2 : ℝ)).toReal + c := by
  have hsq (a : ℝ) : ENNReal.ofReal (a ^ 2) = ENNReal.ofReal |a| ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]
  have hfin : (⨍⁻ y in cylinder z R, ENNReal.ofReal (h y ^ 2)) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (setLAverage_lt_top hh.integrable_sq.lintegral_lt_top.ne).ne
  have hone : (⨍⁻ _ in cylinder z R, ENNReal.ofReal c ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal c := by
    rw [laverage_eq, lintegral_const, mul_div_assoc]
    refine (ENNReal.rpow_le_rpow (mul_le_of_le_one_right' ENNReal.div_self_le_one)
      (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  rw [← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_add hfin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩)
    (.trans ?_ (add_le_add_right hone _))
  simp only [hsq]
  refine (ENNReal.rpow_le_rpow (laverage_mono_ae (hgh.mono fun y hy ↦ ENNReal.rpow_le_rpow
    ((ENNReal.ofReal_le_ofReal hy).trans ENNReal.ofReal_add_le) zero_le_two)) (by norm_num)).trans
    (ENNReal.lintegral_Lp_add_le ?_ aemeasurable_const one_le_two)
  exact hh.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal.smul_measure _

/-- **Local boundedness of weak subsolutions with data**: if
`∂ₜu − ∇·(A ∇u) + b·∇u ≤ f − ∇·F` on `(T₀, T₁) × Ω`, then on every cylinder `Q_R(z)` in it
`u ≤ k + C ((⨍_{Q_R(z)} (u − k)₊²)^{1/2} + R^{1 − (d+2)/s} ‖F‖_{L^s} + R^{2 − (d+2)/q} ‖f‖_{L^q})`
a.e. on `Q_{R/2}(z)`, for every `k`. -/
theorem exists_ae_le_of_isWeakSubsolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 2 ≤ q)
    (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSubsolution T₀ T₁ Ω A b f F u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → MemLp f q (volume.restrict (cylinder z R)) →
      MemLp F s (volume.restrict (cylinder z R)) → ∀ k : ℝ,
      ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)), u y ≤ k + C * (((⨍⁻ y' in cylinder z R,
        ENNReal.ofReal (max (u y' - k) 0 ^ 2)) ^ (1 / 2 : ℝ)).toReal +
          parabolicDataNorm f F q s z R) := by
  obtain ⟨C₀, hC₀, hpart⟩ := exists_isWeakSolution_abs_le_dataNorm d hq hdq hds hlam κ
  obtain ⟨C₁, hC₁, hbd⟩ := exists_ae_le_of_isWeakSubsolution d hlam Lam κ
  refine ⟨C₁ + C₁ * C₀ + C₀, by positivity,
    fun T₀ T₁ Ω A b F f u Du B hu hA z R hR h0 h1 hΩ hκ hf hF k ↦ ?_⟩
  have hle : openBall z.2 R ≤ Ω := hΩ
  have hA' := hA.mono (timeCylinder_mono h0 h1 hle)
  have hu' := hu.mono h0 h1 hle
  obtain ⟨v, Dv, hv, hvN⟩ := hpart z R A b F f Lam B hR hA' hκ hf hF
  set N := parabolicDataNorm f F q s z R
  have hN : 0 ≤ N := parabolicDataNorm_nonneg hR.le
  have h2 := hbd _ _ _ A b _ _ B (hu'.sub hv hA') hA' z R hR le_rfl le_rfl Subset.rfl hκ k
  have hum : MemLp u 2 (volume.restrict (cylinder z R)) := by
    rw [restrict_cylinder]
    exact hu'.1.memLp
  have hfin : IsFiniteMeasure (volume.restrict (cylinder z R)) := ⟨by
    rw [restrict_cylinder, Measure.restrict_apply_univ]
    exact (volume_cylinder_ne_top _ _ _ _).lt_top⟩
  have h4 := squareMean_le_add (g := fun y ↦ max ((u - v) y - k) 0)
    (h := fun y ↦ max (u y - k) 0) (mul_nonneg hC₀.le hN) (hum.sub (memLp_const k)).pos_part
    (hvN.mono fun y hy ↦ by
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _), Pi.sub_apply]
      have := (abs_le.1 hy).1
      refine max_le ?_ (by positivity)
      linarith [le_max_left (u y - k) 0])
  filter_upwards [h2, ae_restrict_of_ae_restrict_of_subset
    (cylinder_subset_cylinder z (half_pos hR).le (half_le_self hR.le)) hvN] with y h5 h6
  have h7 := h5.trans (add_le_add_right (mul_le_mul_of_nonneg_left h4 hC₁.le) k)
  rw [Pi.sub_apply] at h7
  have h8 := (abs_le.1 h6).2
  set a := ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (max (u y' - k) 0 ^ 2)) ^ (1 / 2 : ℝ)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have h9 : 0 ≤ (C₁ * C₀ + C₀) * a + C₁ * N := by positivity
  linarith

/-- **The approximation by a solution without data**: on `Q_R(z)` a weak solution of the equation
with data differs from a weak solution of the equation without data by at most a multiple of the
size of the data. -/
theorem exists_isWeakSolution_abs_sub_le_dataNorm (d : ℕ+) {q s : ℝ≥0} (hq : 2 ≤ q)
    (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) {lam : ℝ} (hlam : 0 < lam) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (Lam B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b f F u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → MemLp f q (volume.restrict (cylinder z R)) →
      MemLp F s (volume.restrict (cylinder z R)) →
      ∃ (w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
        (Dw : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 w Dw ∧
        ∀ᵐ y ∂volume.restrict (cylinder z R), |u y - w y| ≤ C * parabolicDataNorm f F q s z R := by
  obtain ⟨C, hC, hpart⟩ := exists_isWeakSolution_abs_le_dataNorm d hq hdq hds hlam κ
  refine ⟨C, hC, fun T₀ T₁ Ω A b F f u Du Lam B hu hA z R hR h0 h1 hΩ hκ hf hF ↦ ?_⟩
  have hle : openBall z.2 R ≤ Ω := hΩ
  have hA' := hA.mono (timeCylinder_mono h0 h1 hle)
  obtain ⟨v, Dv, hv, hvN⟩ := hpart z R A b F f Lam B hR hA' hκ hf hF
  refine ⟨u - v, Du - Dv, (hu.mono h0 h1 hle).sub hv hA', hvN.mono fun y hy ↦ ?_⟩
  rwa [Pi.sub_apply, sub_sub_cancel]

/-- **Local boundedness of weak solutions with data**: if `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` on
`(T₀, T₁) × Ω`, then on every cylinder `Q_R(z)` in it
`|u| ≤ C ((⨍_{Q_R(z)} u²)^{1/2} + R^{1 − (d+2)/s} ‖F‖_{L^s} + R^{2 − (d+2)/q} ‖f‖_{L^q})` a.e. on
`Q_{R/2}(z)`. -/
theorem exists_ae_abs_le_of_isWeakSolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 2 ≤ q)
    (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b f F u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → MemLp f q (volume.restrict (cylinder z R)) →
      MemLp F s (volume.restrict (cylinder z R)) →
      ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)), |u y| ≤ C * (((⨍⁻ y' in cylinder z R,
        ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal + parabolicDataNorm f F q s z R) := by
  obtain ⟨C, hC, h⟩ := exists_ae_le_of_isWeakSubsolution_of_data d hq hdq hds hlam Lam κ
  refine ⟨C, hC, fun T₀ T₁ Ω A b F f u Du B hu hA z R hR h0 h1 hΩ hκ hf hF ↦ ?_⟩
  have hmean (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hv : ∀ y, |v y| = |u y|) :
      ((⨍⁻ y in cylinder z R, ENNReal.ofReal (max (v y - 0) 0 ^ 2)) ^ (1 / 2 : ℝ)).toReal ≤
        ((⨍⁻ y in cylinder z R, ENNReal.ofReal (u y ^ 2)) ^ (1 / 2 : ℝ)).toReal + 0 :=
    squareMean_le_add le_rfl (hu.1.memLp.mono_measure (restrict_cylinder_le h0 h1 hΩ))
      (.of_forall fun y ↦ by
        rw [← hv y, sub_zero, add_zero, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hN : parabolicDataNorm (-f) (-F) q s z R = parabolicDataNorm f F q s z R := by
    simp only [parabolicDataNorm, eLpNorm_neg]
  have hpos := h T₀ T₁ Ω A b F f u Du B hu.isWeakSubsolution hA z R hR h0 h1 hΩ hκ hf hF 0
  have hneg := h T₀ T₁ Ω A b (-F) (-f) (-u) (-Du) B hu.neg.isWeakSubsolution hA z R hR h0 h1 hΩ hκ
    hf.neg hF.neg 0
  filter_upwards [hpos, hneg] with y h2 h3
  have h4 := mul_le_mul_of_nonneg_left (hmean u fun _ ↦ rfl) hC.le
  have h5 := mul_le_mul_of_nonneg_left (hmean (-u) fun _ ↦ abs_neg _) hC.le
  rw [hN] at h3
  exact abs_le'.2 ⟨by linarith, by simp only [Pi.neg_apply] at h3 h5 ⊢; linarith⟩

/-- The ratio of the radii in the iteration. -/
private theorem exists_ratio {α₀ β : ℝ} (C : ℝ) (hα₀ : 0 < α₀) (hβ : 0 < β) :
    ∃ θ γ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < γ ∧ γ ≤ β ∧ C * θ ^ α₀ ≤ θ ^ γ / 2 := by
  obtain ⟨θ, hθ, hθ1, h⟩ := exists_mul_rpow_le_of_pos (half_pos hα₀) C (ε := 1 / 2) (r := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨θ, min (α₀ / 2) β, hθ, hθ1.le, lt_min (half_pos hα₀) hβ, min_le_right _ _, ?_⟩
  have h2 : θ ^ (α₀ / 2) ≤ θ ^ min (α₀ / 2) β :=
    Real.rpow_le_rpow_of_exponent_ge hθ (by linarith) (min_le_left _ _)
  calc C * θ ^ α₀ = C * θ ^ (α₀ / 2) * θ ^ (α₀ / 2) := by
        rw [mul_assoc, ← Real.rpow_add hθ, add_halves]
    _ ≤ 1 / 2 * θ ^ min (α₀ / 2) β := by gcongr
    _ = _ := by ring

/-- Cylinders with a center in `Q_{R/2}(z)` and radius at most `R/2` are contained in `Q_R(z)`. -/
private theorem cylinder_subset_of_mem {z w : ℝ × EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r ≤ R / 2) (hw : w ∈ cylinder z (R / 2)) :
    z.1 - R ^ 2 ≤ w.1 - r ^ 2 ∧ w.1 ≤ z.1 ∧ ball w.2 r ⊆ ball z.2 R := by
  have h1 : r ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ hr hrR 2
  refine ⟨by nlinarith [hw.1.1, sq_nonneg R], hw.1.2, ball_subset_ball' ?_⟩
  linarith [mem_ball.1 hw.2]

/-- **Iteration of an oscillation decay with a power error.** Let `P ρ m` be a property of radii and
bounds, for example that a function is within `m` of a constant on the cylinder of radius `ρ`. If
`P ρ m` for `ρ ≤ R/2` implies `P (θρ) (θ^γ m / 2 + C (ρ/R)^γ N)`, then `P (R/2) M` implies
`P r (C' (r/R)^γ (M + N))` for all `r ≤ R/2`. -/
private theorem of_forall_decay_step {P : ℝ → ℝ → Prop} {θ γ R M N C : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1 / 2) (hγ : 0 < γ) (hR : 0 < R) (hM : 0 ≤ M) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hmono : ∀ ρ ρ' m m', 0 < ρ → ρ ≤ ρ' → m ≤ m' → P ρ' m → P ρ m') (h0 : P (R / 2) M)
    (hstep : ∀ ρ m, 0 < ρ → ρ ≤ R / 2 → P ρ m →
      P (θ * ρ) (θ ^ γ / 2 * m + C * ((ρ / R) ^ γ * N))) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2) :
    P r ((1 + 2 * C / θ ^ γ) / θ ^ γ * 2 ^ γ * (r / R) ^ γ * (M + N)) := by
  set K := 1 + 2 * C / θ ^ γ with hK
  have hθγ : 0 < θ ^ γ := by positivity
  have hR2 : 0 < R / 2 := half_pos hR
  have hK2 : K * θ ^ γ = θ ^ γ + 2 * C := by rw [hK, add_mul, div_mul_cancel₀ _ hθγ.ne', one_mul]
  have hiter (n : ℕ) : P (θ ^ n * (R / 2)) (K * (θ ^ γ) ^ n * (M + N)) := by
    induction n with
    | zero =>
      have h1 : M + N ≤ K * (M + N) := le_mul_of_one_le_left (add_nonneg hM hN)
        (le_add_of_nonneg_right (by positivity))
      simpa using hmono _ _ M (K * (M + N)) hR2 le_rfl (by linarith) h0
    | succ n ih =>
      rw [pow_succ' θ n, mul_assoc θ]
      refine hmono _ _ _ _ (by positivity) le_rfl ?_ (hstep _ _ (by positivity)
        (mul_le_of_le_one_left hR2.le (pow_le_one₀ hθ.le (by linarith))) ih)
      have h2 : (θ ^ n * (R / 2) / R) ^ γ ≤ (θ ^ γ) ^ n := by
        rw [Real.rpow_pow_comm hθ.le, show θ ^ n * (R / 2) / R = θ ^ n / 2 by field_simp]
        exact Real.rpow_le_rpow (by positivity) (half_le_self (by positivity)) hγ.le
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul h2 (le_add_of_nonneg_left hM) hN
        (by positivity)) hC
      calc _ ≤ θ ^ γ / 2 * (K * (θ ^ γ) ^ n * (M + N)) + C * ((θ ^ γ) ^ n * (M + N)) :=
            add_le_add le_rfl h3
        _ ≤ (K * θ ^ γ) * ((θ ^ γ) ^ n * (M + N)) := by
            have : 0 ≤ θ ^ γ * ((θ ^ γ) ^ n * (M + N)) := by positivity
            linear_combination this / 2 - (θ ^ γ) ^ n * (M + N) / 2 * hK2
        _ = _ := by ring
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := r / (R / 2)) (by positivity)
    ((div_le_one (by positivity)).2 hrR) hθ (by linarith)
  refine hmono _ _ _ _ hr ((div_le_iff₀ (by positivity)).1 hn2)
    (mul_le_mul_of_nonneg_right ?_ (add_nonneg hM hN)) (hiter n)
  calc K * (θ ^ γ) ^ n = K / θ ^ γ * (θ ^ (n + 1)) ^ γ := by
        rw [← Real.rpow_pow_comm hθ.le, pow_succ]
        field_simp
    _ ≤ K / θ ^ γ * (2 * (r / R)) ^ γ := by
        rw [show 2 * (r / R) = r / (R / 2) by field_simp]
        gcongr
    _ = _ := by rw [Real.mul_rpow zero_le_two (by positivity), mul_assoc]

/-- **Oscillation decay for weak solutions with data**: if `|u| ≤ M` on `Q_R(z)`, then on `Q_r(w)`,
for every `w ∈ Q_{R/2}(z)` and `r ≤ R/2`, the solution differs from a constant by at most
`C (r/R)^α (M + R^{1 − (d+2)/s} ‖F‖_{L^s} + R^{2 − (d+2)/q} ‖f‖_{L^q})`. -/
theorem exists_oscillation_decay_of_isWeakSolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 2 ≤ q)
    (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b f F u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → MemLp f q (volume.restrict (cylinder z R)) →
      MemLp F s (volume.restrict (cylinder z R)) → ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ y ∂volume.restrict (cylinder z R), |u y| ≤ M) →
      ∀ w ∈ cylinder z (R / 2), ∀ r, 0 < r → r ≤ R / 2 → ∃ c : ℝ,
        ∀ᵐ y ∂volume.restrict (cylinder w r),
          |u y - c| ≤ C * (r / R) ^ α * (M + parabolicDataNorm f F q s z R) := by
  obtain ⟨C₀, hC₀, happ⟩ := exists_isWeakSolution_abs_sub_le_dataNorm d hq hdq hds hlam κ
  obtain ⟨θ₀, hθ₀, hθ₀1, hlow⟩ := exists_solutionsBoundedBelow d hlam Lam κ (μ₀ := 1 / 2)
    (by norm_num)
  obtain ⟨α₀, C₂, hα₀, hC₂, hosc⟩ := hlow.exists_oscillationDecay hθ₀ hθ₀1
  obtain ⟨θ, γ, hθ, hθ1, hγ, hγβ, hratio⟩ :=
    exists_ratio C₂ hα₀ (parabolicDataExponent_pos hdq hds)
  refine ⟨γ, (1 + 2 * ((C₂ + 1) * C₀) / θ ^ γ) / θ ^ γ * 2 ^ γ, hγ, by positivity,
    fun T₀ T₁ Ω A b F f u Du B hu hA z R hR h0 h1 hΩ hκ hf hF M hM0 hM w hw r hr hrR ↦ ?_⟩
  set N := parabolicDataNorm f F q s z R
  have hN0 : 0 ≤ N := parabolicDataNorm_nonneg hR.le
  have hres {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρρ' : ρ ≤ ρ') {p : ℝ × EuclideanSpace ℝ (Fin d) → Prop}
      (hp : ∀ᵐ y ∂volume.restrict (cylinder w ρ'), p y) :
      ∀ᵐ y ∂volume.restrict (cylinder w ρ), p y :=
    ae_restrict_of_ae_restrict_of_subset (cylinder_subset_cylinder w hρ hρρ') hp
  refine of_forall_decay_step (P := fun ρ m ↦ ∃ c : ℝ,
    ∀ᵐ y ∂volume.restrict (cylinder w ρ), |u y - c| ≤ m) hθ hθ1 hγ hR hM0 hN0 (by positivity)
    (fun ρ ρ' m m' hρ hρρ' hm ⟨c, hc⟩ ↦
      ⟨c, hres hρ.le hρρ' (hc.mono fun y hy ↦ hy.trans hm)⟩) ?_ ?_ hr hrR
  · obtain ⟨g0, g1, g2⟩ := cylinder_subset_of_mem (half_pos hR).le le_rfl hw
    have hsub : cylinder w (R / 2) ⊆ cylinder z R := prod_mono (Ioc_subset_Ioc g0 g1) g2
    exact ⟨0, by simpa only [sub_zero] using ae_restrict_of_ae_restrict_of_subset hsub hM⟩
  -- one step: on the smaller cylinder the solution is close to a solution without data
  rintro ρ m hρ hρR ⟨c, hm⟩
  obtain ⟨g0, g1, g2⟩ := cylinder_subset_of_mem hρ.le hρR hw
  have hsub : cylinder w ρ ⊆ cylinder z R := prod_mono (Ioc_subset_Ioc g0 g1) g2
  have hBρ : B * ρ ≤ κ := (mul_le_mul_of_nonneg_left (by linarith) hA.bound_nonneg).trans hκ
  have hle : openBall w.2 ρ ≤ Ω := g2.trans hΩ
  obtain ⟨v, Dv, hv, hvN⟩ := happ T₀ T₁ Ω A b F f u Du Lam B hu hA w ρ hρ (h0.trans g0)
    (g1.trans h1) hle hBρ (hf.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hF.mono_measure (Measure.restrict_mono hsub le_rfl))
  set N' := parabolicDataNorm f F q s w ρ
  have hN' : 0 ≤ N' := parabolicDataNorm_nonneg hρ.le
  have hN'N : N' ≤ (ρ / R) ^ γ * N :=
    (parabolicDataNorm_le hρ (by linarith) hsub hf hF).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hR).2 (by linarith)) hγβ) hN0)
  have hθρ : θ * ρ ≤ ρ / 2 := by nlinarith
  obtain ⟨c', hc'⟩ := hosc _ _ _ A b _ _ B
    (hv.const_mul_add (volume_cylinder_ne_top _ _ _ _) 1 (-c))
    (hA.mono (timeCylinder_mono (h0.trans g0) (g1.trans h1) hle)) w ρ hρ le_rfl le_rfl
    Subset.rfl hBρ (m + C₀ * N') (by
      filter_upwards [hm, hvN] with y h3 h4
      rw [abs_le] at h3 h4 ⊢
      constructor <;> linarith)
    w ⟨⟨by linarith [pow_pos (half_pos hρ) 2], le_rfl⟩, mem_ball_self (half_pos hρ)⟩ (θ * ρ)
    (by positivity) hθρ
  refine ⟨c + c', ?_⟩
  filter_upwards [hc', hres (by positivity) (hθρ.trans (by linarith)) (hm.and hvN)]
    with y h3 ⟨h7, h4⟩
  rw [mul_div_cancel_right₀ _ hρ.ne'] at h3
  have h9 := mul_le_mul_of_nonneg_right hratio ((abs_nonneg _).trans h7)
  have h10 : C₂ * θ ^ α₀ * (C₀ * N') ≤ C₂ * (C₀ * N') := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC₂.le (Real.rpow_le_one hθ.le (by linarith) hα₀.le)) (by positivity)
  have h11 := mul_le_mul_of_nonneg_left hN'N (by positivity : 0 ≤ (C₂ + 1) * C₀)
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith

/-- **The De Giorgi–Nash theorem for parabolic equations with data**: if
`∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` on `(T₀, T₁) × Ω` and `Q_R(z)` is contained in it, then `u` is
a.e. equal on `Q_{R/4}(z)` to a function `v` with `|v(x) − v(y)| ≤ C (δ(x, y)/R)^α N`, where `δ` is
the parabolic distance and
`N = (⨍_{Q_R(z)} u²)^{1/2} + R^{1 − (d+2)/s} ‖F‖_{L^s} + R^{2 − (d+2)/q} ‖f‖_{L^q}`. -/
theorem exists_holder_representative_of_isWeakSolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 2 ≤ q)
    (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b f F u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → MemLp f q (volume.restrict (cylinder z R)) →
      MemLp F s (volume.restrict (cylinder z R)) →
      ∃ v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, u =ᵐ[volume.restrict (cylinder z (R / 4))] v ∧
        ∀ x y, |v x - v y| ≤ C * (parabolicDist x y / R) ^ α *
          (((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal +
            parabolicDataNorm f F q s z R) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_ae_abs_le_of_isWeakSolution_of_data d hq hdq hds hlam Lam κ
  obtain ⟨α₀, C₂, hα₀, hC₂, hosc⟩ :=
    exists_oscillation_decay_of_isWeakSolution_of_data d hq hdq hds hlam Lam κ
  refine ⟨min α₀ 1, 2 * (C₂ * 2 ^ min α₀ 1 * (C₁ + 1) + C₁ * 4 ^ min α₀ 1) * 3 ^ min α₀ 1,
    lt_min hα₀ one_pos, min_le_right _ _, by positivity,
    fun T₀ T₁ Ω A b F f u Du B hu hA z R hR h0 h1 hΩ hκ hf hF ↦ ?_⟩
  set a := ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hN : 0 ≤ parabolicDataNorm f F q s z R := parabolicDataNorm_nonneg hR.le
  have hM := hbd T₀ T₁ Ω A b F f u Du B hu hA z R hR h0 h1 hΩ hκ hf hF
  have hRhalf : (R / 2) ^ 2 ≤ R ^ 2 := by gcongr; linarith
  have hsub := cylinder_subset_cylinder z (half_pos hR).le (half_le_self hR.le)
  have hN' : parabolicDataNorm f F q s z (R / 2) ≤ parabolicDataNorm f F q s z R :=
    (parabolicDataNorm_le (half_pos hR) (half_le_self hR.le) hsub hf hF).trans
      (mul_le_of_le_one_left hN (Real.rpow_le_one (by positivity)
        ((div_le_one hR).2 (half_le_self hR.le)) (parabolicDataExponent_pos hdq hds).le))
  obtain ⟨v, hv, hvh⟩ := exists_holder_of_abs_le_of_decay (M := C₁ * (a +
      parabolicDataNorm f F q s z R)) (M' := (C₁ + 1) * (a + parabolicDataNorm f F q s z R))
    hR hC₂.le hα₀ (by positivity) (by positivity) hM fun w hw r hr hrR ↦ by
      obtain ⟨c, hc⟩ := hosc T₀ T₁ Ω A b F f u Du B hu hA z (R / 2) (half_pos hR) (by linarith) h1
        ((ball_subset_ball (by linarith)).trans hΩ)
        ((mul_le_mul_of_nonneg_left (by linarith) hA.bound_nonneg).trans hκ)
        (hf.mono_measure (Measure.restrict_mono hsub le_rfl))
        (hF.mono_measure (Measure.restrict_mono hsub le_rfl)) _ (by positivity) hM w hw r hr hrR
      refine ⟨c, hc.mono fun y hy ↦ hy.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
      linarith
  refine ⟨v, hv, fun x y ↦ (hvh x y).trans_eq ?_⟩
  ring

/-- **The parabolic Harnack inequality with data**: let `u ≥ 0` be a weak solution of
`∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` on `(T₀, T₁) × Ω`. If `(t₀ − 84 r², t₀ + 60 r²) × B_{12r}(x₀)` is
contained in the domain, then `u(y) ≤ C (u(w) + N)` for almost all
`y ∈ (t₀ − r²/4, t₀] × B_{r/2}(x₀)` and `w ∈ (t₀ + 40 r², t₀ + 60 r²] × B_r(x₀)`, where `N` is the
size of the data on this cylinder. -/
theorem exists_harnack_of_isWeakSolution_of_data (d : ℕ+) {q s : ℝ≥0} (hq : 2 ≤ q)
    (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b f F u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      (∀ᵐ y ∂volume.restrict (timeCylinder T₀ T₁ Ω), 0 ≤ u y) →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → T₀ ≤ z.1 - 84 * r ^ 2 →
      z.1 + 60 * r ^ 2 ≤ T₁ → ball z.2 (12 * r) ⊆ Ω → B * r ≤ κ →
      MemLp f q (volume.restrict (cylinder (z.1 + 60 * r ^ 2, z.2) (12 * r))) →
      MemLp F s (volume.restrict (cylinder (z.1 + 60 * r ^ 2, z.2) (12 * r))) →
        ∀ᵐ y ∂volume.restrict (cylinder z (r / 2)),
          ∀ᵐ w ∂volume.restrict (Ioc (z.1 + 40 * r ^ 2) (z.1 + 60 * r ^ 2) ×ˢ ball z.2 r),
            u y ≤ C * (u w + parabolicDataNorm f F q s (z.1 + 60 * r ^ 2, z.2) (12 * r)) := by
  obtain ⟨C₀, hC₀, happ⟩ := exists_isWeakSolution_abs_sub_le_dataNorm d hq hdq hds hlam (12 * κ)
  obtain ⟨C₁, hC₁, hharnack⟩ := exists_harnack_of_isWeakSolution d hlam Lam κ
  refine ⟨C₁ + 2 * C₁ * C₀, by positivity,
    fun T₀ T₁ Ω A b F f u Du B hu hA hu0 z r hr h0 h1 hΩ hκ hf hF ↦ ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have h12 : 0 < 12 * r := by positivity
  set z' : ℝ × EuclideanSpace ℝ (Fin d) := (z.1 + 60 * r ^ 2, z.2) with hz'
  have ht : T₀ ≤ z'.1 - (12 * r) ^ 2 := by
    simp only [hz']
    linarith
  obtain ⟨v, Dv, hv, hvN⟩ := happ T₀ T₁ Ω A b F f u Du Lam B hu hA z' (12 * r) h12 ht h1 hΩ
    (by linarith) hf hF
  set N := parabolicDataNorm f F q s z' (12 * r)
  have hN : 0 ≤ N := parabolicDataNorm_nonneg h12.le
  have hu0' := ae_mono (restrict_cylinder_le ht h1 hΩ) hu0
  have hv' := hv.const_mul_add (volume_cylinder_ne_top _ _ _ _) 1 (C₀ * N)
  have hpos : ∀ᵐ y ∂volume.restrict (cylinder z' (12 * r)), 0 ≤ 1 * v y + C₀ * N := by
    filter_upwards [hvN, hu0'] with y h2 h3
    linarith [(abs_le.1 h2).2]
  rw [restrict_cylinder] at hpos
  have key := hharnack _ _ _ A b _ _ B hv'
    (hA.mono (timeCylinder_mono ht h1 (show openBall z'.2 (12 * r) ≤ Ω from hΩ))) hpos z r hr
    (by simp only [hz']; linarith) le_rfl (ball_subset_ball (by linarith)) hκ
  have hsub1 : cylinder z (r / 2) ⊆ cylinder z' (12 * r) := by
    refine prod_mono (Ioc_subset_Ioc ?_ ?_) (ball_subset_ball (by linarith))
    · simp only [hz']
      linarith
    · simp only [hz']
      linarith
  have hsub2 : Ioc (z.1 + 40 * r ^ 2) (z.1 + 60 * r ^ 2) ×ˢ ball z.2 r ⊆ cylinder z' (12 * r) := by
    refine prod_mono (Ioc_subset_Ioc_left ?_) (ball_subset_ball (by linarith))
    simp only [hz']
    linarith
  filter_upwards [key, ae_restrict_of_ae_restrict_of_subset hsub1 hvN] with y h2 h3
  filter_upwards [h2, ae_restrict_of_ae_restrict_of_subset hsub2 hvN,
    ae_restrict_of_ae_restrict_of_subset hsub2 hu0'] with w h4 h5 h6
  have h7 := (abs_le.1 h3).2
  have h8 := (abs_le.1 h5).1
  have h9 : C₁ * (1 * v w + C₀ * N) ≤ C₁ * (u w + 2 * (C₀ * N)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₁.le
  have h10 : 0 ≤ 2 * C₁ * C₀ * u w + C₁ * N := by positivity
  linarith

end EllipticRegularity.Parabolic
