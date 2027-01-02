import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Regularity
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.Composition

/-!
# The reverse Hölder inequality for subsolutions of parabolic equations

For a weak subsolution `v` of `∂ₜv − ∇·(A ∇v) + b·∇v = 0`, the energy estimate and the parabolic
Sobolev inequality bound the integral of `v₊^{2χ}`, `χ = 1 + 2/d`, over a cylinder by the
integral of `v₊²` over a larger cylinder. Powers `u^p`, `p ≥ 1`, of positive subsolutions are
subsolutions, so the estimate holds for all powers with the same constant.

## Main results

* `Moser.exists_lintegral_rpow_le`: the reverse Hölder inequality for a subsolution, for integrals.
* `Moser.exists_reverse_holder`: the reverse Hölder inequality for averages.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- The measure of a backward cylinder. -/
theorem volume_cylinder (z : ℝ × EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    volume (cylinder z R) = ENNReal.ofReal (R ^ ((d : ℕ) + 2)) *
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  change (volume.prod volume) (Ioc _ _ ×ˢ ball z.2 R) = _
  rw [Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel, Measure.addHaar_ball volume z.2 hR.le,
    finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The measure of a backward cylinder is positive and finite. -/
theorem volume_cylinder_ne_zero_and_ne_top (z : ℝ × EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) : volume (cylinder z R) ≠ 0 ∧ volume (cylinder z R) ≠ ⊤ := by
  rw [volume_cylinder z hR]
  exact ⟨mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (measure_ball_pos _ _ one_pos).ne', by finiteness⟩

namespace Moser

/-- The bound of the energy in terms of `F = ∫∫ v₊²` gives a bound with the power `1 + 2/d`. -/
private theorem combine_bounds {S K M G F D δ : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q)
    (hM : M ≤ K * δ * F) (hG : D * G ≤ K * δ * F) (hD0 : D ≠ 0) (hDt : D ≠ ⊤) :
    S * M ^ q * (G + δ * F) ≤ S * (K ^ q * (D⁻¹ * K + 1)) * (δ * F) ^ (1 + q) := by
  have h1 : G ≤ D⁻¹ * K * (δ * F) := by
    rw [mul_assoc, ← mul_assoc K]
    rw [← ENNReal.div_eq_inv_mul]
    exact ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hDt) |>.2 (by rwa [mul_comm])
  calc S * M ^ q * (G + δ * F)
      ≤ S * (K * (δ * F)) ^ q * (D⁻¹ * K * (δ * F) + δ * F) := by
        gcongr
        rwa [← mul_assoc]
    _ = S * (K ^ q * (D⁻¹ * K + 1)) * ((δ * F) ^ (1 : ℝ) * (δ * F) ^ q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.rpow_one]
        ring
    _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq]

/-- The integrand of the energy in terms of powers in `[0, ∞]`. -/
private theorem ofReal_max_sq (x : ℝ) :
    ENNReal.ofReal (max (x - 0) 0 ^ 2) = ENNReal.ofReal x ^ (2 : ℝ) := by
  rw [sub_zero, ENNReal.rpow_two, ENNReal.ofReal_pow (le_max_right _ _), ENNReal.ofReal_max,
    ENNReal.ofReal_zero, max_eq_left zero_le]

/-- The coefficient of the energy estimate on concentric cylinders. -/
private theorem energy_coeff_le {γ r R : ℝ} (hγ : 0 ≤ γ) (hr : 0 < r) (hrR : r < R) :
    ENNReal.ofReal ((1 * (R ^ 2 - r ^ 2))⁻¹) + ENNReal.ofReal (γ * (R - r) ^ (-2 : ℝ)) ≤
      ENNReal.ofReal (1 + γ) * ENNReal.ofReal ((R - r) ^ (-2 : ℝ)) := by
  have h : 0 < R - r := sub_pos.2 hrR
  rw [← ENNReal.ofReal_mul (by positivity), one_mul, add_mul, one_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  rw [Real.rpow_neg h.le, Real.rpow_two]
  refine inv_anti₀ (by positivity) ?_
  nlinarith

/-- **The energy estimate for `v₊`** on concentric cylinders, in terms of powers in `[0, ∞]`: the
supremum in time of `∫ v₊²` and the integral of `|∇v₊|²` over `Q_r(z)` are at most
`C (R − r)⁻² ∫∫_{Q_R(z)} v₊²`. -/
private theorem exists_energy_cylinder_le (d : ℕ+) :
    ∃ C₀ : ℝ, ∀ {lam : ℝ}, 0 < lam → ∀ {Lam B κ r R : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)}
      {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}, Measurable v →
      IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 v Dv →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → 0 < r → r < R →
      essSup (fun s ↦ ∫⁻ x in ball z.2 r, ENNReal.ofReal (v (s, x)) ^ (2 : ℝ))
          (volume.restrict (Ioc (z.1 - r ^ 2) z.1)) ≤
        ENNReal.ofReal (1 + pdgConst C₀ lam Lam κ) * ENNReal.ofReal ((R - r) ^ (-2 : ℝ)) *
          ∫⁻ y in cylinder z R, ENNReal.ofReal (v y) ^ (2 : ℝ) ∧
      ENNReal.ofReal (gradScale lam ^ 2) *
          ∫⁻ y in cylinder z r ∩ {y | 0 < v y}, ENNReal.ofReal (‖Dv y‖ ^ 2) ≤
        ENNReal.ofReal (1 + pdgConst C₀ lam Lam κ) * ENNReal.ofReal ((R - r) ^ (-2 : ℝ)) *
          ∫⁻ y in cylinder z R, ENNReal.ofReal (v y) ^ (2 : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := exists_memPDGPlus_of_isWeakSubsolution d
  refine ⟨C₀, fun {lam} hlam Lam B κ r R z A b v Dv hv hvs hA hκ hr hrR ↦ ?_⟩
  have hE := energy_thetaCyl (equationSetting d hlam) one_pos hv
    ((hC₀ hlam Lam B κ z R A b v Dv (hr.trans hrR) hv hvs hA hκ).energyPlusOn (θ := 1) (z' := z)
      (R' := R) Subset.rfl (by rw [one_mul]) le_rfl) hr hrR le_rfl 0
  have hcoef := energy_coeff_le (pdgConst_nonneg (C₀ := C₀) (Lam := Lam) (κ := κ) hlam) hr hrR
  have hset (s : ℝ) : Ioc (z.1 - 1 * s ^ 2) z.1 ×ˢ ball z.2 s = cylinder z s := by
    rw [one_mul]; rfl
  change essSup (fun s ↦ ∫⁻ x in ball z.2 r, ENNReal.ofReal (max (v (s, x) - 0) 0 ^ 2))
      (volume.restrict (Ioc (z.1 - 1 * r ^ 2) z.1)) ≤ _ *
        ∫⁻ y in Ioc (z.1 - 1 * R ^ 2) z.1 ×ˢ ball z.2 R, ENNReal.ofReal (max (v y - 0) 0 ^ 2) ∧
      ∫⁻ y in Ioc (z.1 - 1 * r ^ 2) z.1 ×ˢ ball z.2 r ∩ {y | 0 < v y},
        ENNReal.ofReal ((gradScale lam * ‖Dv y‖) ^ 2) ≤ _ *
        ∫⁻ y in Ioc (z.1 - 1 * R ^ 2) z.1 ×ˢ ball z.2 R, ENNReal.ofReal (max (v y - 0) 0 ^ 2) at hE
  rw [hset, hset, one_mul] at hE
  simp only [ofReal_max_sq, mul_pow, ENNReal.ofReal_mul (sq_nonneg (gradScale lam))] at hE
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hE
  exact ⟨hE.1.trans (mul_le_mul_left hcoef _), hE.2.trans (mul_le_mul_left hcoef _)⟩

/-- **The parabolic Sobolev inequality for functions in `L²(H¹)`** on concentric cylinders, in terms
of powers in `[0, ∞]`. -/
private theorem exists_sobolev_cylinder (d : ℕ+) :
    ∃ S : ℝ, 0 < S ∧ ∀ {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {ρ r R : ℝ}
      {z : ℝ × EuclideanSpace ℝ (Fin d)}, Measurable v → Measurable Dv →
      MemL2H1 (z.1 - R ^ 2) z.1 (openBall z.2 R) v Dv → 0 < ρ → ρ < r → r ≤ R →
      ∫⁻ y in cylinder z ρ, ENNReal.ofReal (v y) ^ (2 * ((d : ℝ) + 2) / d) ≤
        ENNReal.ofReal S * essSup (fun s ↦ ∫⁻ x in ball z.2 r, ENNReal.ofReal (v (s, x)) ^ (2 : ℝ))
            (volume.restrict (Ioc (z.1 - r ^ 2) z.1)) ^ (2 / (d : ℝ)) *
          ((∫⁻ y in cylinder z r ∩ {y | 0 < v y}, ENNReal.ofReal (‖Dv y‖ ^ 2)) +
            ENNReal.ofReal ((r - ρ) ^ (-2 : ℝ)) *
              ∫⁻ y in cylinder z r, ENNReal.ofReal (v y) ^ (2 : ℝ)) := by
  obtain ⟨S, hS, hSob⟩ := exists_parabolic_lintegral_rpow_le_of_memWkp d
  refine ⟨S, hS, fun {v Dv ρ r R z} hv hDv h hρ hρr hrR ↦ ?_⟩
  have hr : 0 < r := hρ.trans hρr
  have hslice : ∀ᵐ s ∂volume.restrict (Ioc (z.1 - r ^ 2) z.1),
      MemWkp volume ⟨ball z.2 r, isOpen_ball⟩ 2 1 (fun x ↦ v (s, x)) ∧
        (fun x ↦ ‖weakFDeriv volume ⟨ball z.2 r, isOpen_ball⟩ (fun x ↦ v (s, x)) x‖)
          =ᵐ[volume.restrict (ball z.2 r)] fun x ↦ ‖Dv (s, x)‖ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [(h.mono (Ω' := openBall z.2 r) (S₀ := z.1 - r ^ 2) (S₁ := z.1)
      (by linarith [pow_le_pow_left₀ hr.le hrR 2]) le_rfl (ball_subset_ball hrR)).ae_memWkp]
      with s hs
    exact ⟨hs.1, hs.2.mono fun x hx ↦ congrArg norm hx⟩
  have hN := hSob z.1 z.2 r hr v (fun y ↦ ‖Dv y‖) hv hDv.norm hslice ρ hρ hρr 0
  simp only [ofReal_max_sq] at hN
  simp only [sub_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] at hN
  exact hN

/-- **The reverse Hölder inequality for subsolutions**: if `u` is a subsolution on `Q_R(z)` and
`0 < ρ < R`, then `∫∫_{Q_ρ} u₊^{2χ} ≤ C ((R − ρ)⁻² ∫∫_{Q_R} u₊²)^χ` with `χ = 1 + 2/d`. -/
theorem exists_lintegral_rpow_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {B ρ R : ℝ}
      {z : ℝ × EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → 0 < ρ → ρ < R →
      ∫⁻ y in cylinder z ρ, ENNReal.ofReal (u y) ^ (2 * ((d : ℝ) + 2) / d) ≤
        ENNReal.ofReal C * (ENNReal.ofReal ((R - ρ) ^ (-2 : ℝ)) *
          ∫⁻ y in cylinder z R, ENNReal.ofReal (u y) ^ (2 : ℝ)) ^ (1 + 2 / (d : ℝ)) := by
  obtain ⟨C₀, hen⟩ := exists_energy_cylinder_le d
  obtain ⟨S, -, hSob⟩ := exists_sobolev_cylinder d
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hq : 0 ≤ 2 / (d : ℝ) := by positivity
  set D : ℝ≥0∞ := ENNReal.ofReal (gradScale lam ^ 2)
  have hD0 : D ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos (gradScale_pos hlam) 2)).ne'
  set K : ℝ≥0∞ := ENNReal.ofReal (1 + pdgConst C₀ lam Lam κ)
  set c : ℝ≥0∞ := ENNReal.ofReal S * (K ^ (2 / (d : ℝ)) * (D⁻¹ * K + 1)) *
    4 ^ (1 + 2 / (d : ℝ)) with hc
  have hct : c ≠ ⊤ := by
    have h1 : D⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hD0
    finiteness
  refine ⟨c.toReal + 1, by positivity, fun {A b u Du B ρ R z} hu hA hκ hρ hρR ↦ ?_⟩
  have hR : 0 < R := hρ.trans hρR
  obtain ⟨v, Dv, hv, hDv, huv, -, hvs⟩ := hu.exists_measurable
  rw [← restrict_cylinder] at huv
  -- the intermediate radius
  set r := (ρ + R) / 2 with hr
  have hρr : ρ < r := by linarith
  have hrR : r < R := by linarith
  have hr0 : 0 < r := hρ.trans hρr
  have e1 : r - ρ = (R - ρ) / 2 := by rw [hr]; ring
  have e2 : R - r = (R - ρ) / 2 := by rw [hr]; ring
  set δ : ℝ≥0∞ := ENNReal.ofReal (((R - ρ) / 2) ^ (-2 : ℝ)) with hδ
  have hδ4 : δ = 4 * ENNReal.ofReal ((R - ρ) ^ (-2 : ℝ)) := by
    have h : 0 < R - ρ := sub_pos.2 hρR
    rw [hδ, Real.div_rpow h.le zero_le_two, div_eq_mul_inv, mul_comm, Real.rpow_neg zero_le_two,
      inv_inv, ENNReal.ofReal_mul (by positivity)]
    norm_num
  set F := ∫⁻ y in cylinder z R, ENNReal.ofReal (v y) ^ (2 : ℝ)
  have hE := hen hlam hv hvs hA hκ hr0 hrR
  rw [e2] at hE
  have hN := hSob hv hDv hvs.1 hρ hρr hrR.le
  rw [e1] at hN
  have hFr : ∫⁻ y in cylinder z r, ENNReal.ofReal (v y) ^ (2 : ℝ) ≤ F :=
    lintegral_mono_set (cylinder_subset_cylinder z hr0.le hrR.le)
  have hcomb := combine_bounds (S := ENNReal.ofReal S) hq hE.1 hE.2 hD0 ENNReal.ofReal_ne_top
  have huvρ := ae_restrict_of_ae_restrict_of_subset (cylinder_subset_cylinder z hρ.le hρR.le) huv
  rw [lintegral_congr_ae (huvρ.mono fun y hy ↦ congrArg (ENNReal.ofReal · ^ _) hy),
    lintegral_congr_ae (huv.mono fun y hy ↦ congrArg (ENNReal.ofReal · ^ _) hy)]
  calc ∫⁻ y in cylinder z ρ, ENNReal.ofReal (v y) ^ (2 * ((d : ℝ) + 2) / d)
      ≤ ENNReal.ofReal S * (K ^ (2 / (d : ℝ)) * (D⁻¹ * K + 1)) * (δ * F) ^ (1 + 2 / (d : ℝ)) :=
        (hN.trans (by gcongr)).trans hcomb
    _ = c * (ENNReal.ofReal ((R - ρ) ^ (-2 : ℝ)) * F) ^ (1 + 2 / (d : ℝ)) := by
        rw [hδ4, mul_assoc 4, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 + 2 / (d : ℝ)),
          hc]
        ring
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_toReal hct]
        exact ENNReal.ofReal_le_ofReal (by simp)

/-- The volumes in the reverse Hölder inequality for averages. -/
private theorem volume_factor_le (z : ℝ × EuclideanSpace ℝ (Fin d)) {ρ R : ℝ} (hR : 0 < R)
    (hρ : R / 2 ≤ ρ) (hρR : ρ < R) (I : ℝ≥0∞) :
    (volume (cylinder z ρ))⁻¹ * (ENNReal.ofReal ((R - ρ) ^ (-2 : ℝ)) *
        (volume (cylinder z R) * I)) ^ (1 + 2 / (d : ℝ)) ≤
      2 ^ ((d : ℕ) + 2) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (2 / (d : ℝ)) *
        (ENNReal.ofReal ((R / (R - ρ)) ^ 2) * I) ^ (1 + 2 / (d : ℝ)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hq : 0 ≤ 2 / (d : ℝ) := by positivity
  have hχ : 0 ≤ 1 + 2 / (d : ℝ) := by positivity
  have hρ0 : 0 < ρ := by linarith
  have hδ : 0 < R - ρ := sub_pos.2 hρR
  have h1 : volume (cylinder z R) ^ (1 + 2 / (d : ℝ)) =
      volume (cylinder z R) * (ENNReal.ofReal (R ^ 2) ^ (1 + 2 / (d : ℝ)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (2 / (d : ℝ))) := by
    have h : (R ^ ((d : ℕ) + 2)) ^ (2 / (d : ℝ)) = (R ^ 2) ^ (1 + 2 / (d : ℝ)) := by
      rw [← Real.rpow_natCast_mul hR.le, ← Real.rpow_natCast_mul hR.le]
      congr 1
      push_cast
      field_simp
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq, ENNReal.rpow_one, volume_cylinder z hR,
      ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq, h,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hχ]
  have h3 : volume (cylinder z R) / volume (cylinder z ρ) ≤ 2 ^ ((d : ℕ) + 2) := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [volume_cylinder z hρ0, volume_cylinder z hR, ← mul_assoc,
      show (2 : ℝ≥0∞) ^ ((d : ℕ) + 2) = ENNReal.ofReal (2 ^ ((d : ℕ) + 2)) by simp,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    gcongr
    linarith
  have h4 : ENNReal.ofReal ((R / (R - ρ)) ^ 2) =
      ENNReal.ofReal ((R - ρ) ^ (-2 : ℝ)) * ENNReal.ofReal (R ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hδ.le, Real.rpow_two, div_pow,
      div_eq_inv_mul]
  simp only [h4, ENNReal.mul_rpow_of_nonneg _ _ hχ, h1]
  rw [div_eq_mul_inv] at h3
  exact (le_of_eq (by ring)).trans (mul_le_mul_left (mul_le_mul_left h3 _) _)

/-- **The reverse Hölder inequality for averages**: if `u` is a subsolution on `Q_R(z)`, then
`⨍_{Q_ρ} u₊^{2χ} ≤ (C (R/(R − ρ))² ⨍_{Q_R} u₊²)^χ` for `R/2 ≤ ρ < R`, with `χ = 1 + 2/d`. -/
theorem exists_reverse_holder (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {B ρ R : ℝ}
      {z : ℝ × EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → 0 < R → R / 2 ≤ ρ → ρ < R →
      ⨍⁻ y in cylinder z ρ, ENNReal.ofReal (u y) ^ (2 * (1 + 2 / (d : ℝ))) ≤
        (ENNReal.ofReal (C * (R / (R - ρ)) ^ 2) *
          ⨍⁻ y in cylinder z R, ENNReal.ofReal (u y) ^ (2 : ℝ)) ^ (1 + 2 / (d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_rpow_le d hlam Lam κ
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  set χ : ℝ := 1 + 2 / (d : ℝ) with hχ
  have hχ0 : 0 < χ := by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal C * (2 ^ ((d : ℕ) + 2) *
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (2 / (d : ℝ))) with hc
  have hct : c ^ χ⁻¹ ≠ ⊤ := by finiteness
  refine ⟨(c ^ χ⁻¹).toReal + 1, by positivity, fun {A b u Du B ρ R z} hu hA hκ hR hρ hρR ↦ ?_⟩
  have hvol := volume_cylinder_ne_zero_and_ne_top z hR
  have h1 := h hu hA hκ (by linarith) hρR
  rw [show 2 * ((d : ℝ) + 2) / d = 2 * χ by rw [hχ]; field_simp] at h1
  set I := ⨍⁻ y in cylinder z R, ENNReal.ofReal (u y) ^ (2 : ℝ) with hI
  have h2 : ∫⁻ y in cylinder z R, ENNReal.ofReal (u y) ^ (2 : ℝ) = volume (cylinder z R) * I := by
    rw [hI, setLAverage_eq, ENNReal.mul_div_cancel hvol.1 hvol.2]
  rw [h2] at h1
  rw [setLAverage_eq, div_eq_mul_inv, mul_comm]
  calc _ ≤ ENNReal.ofReal C * ((volume (cylinder z ρ))⁻¹ * (ENNReal.ofReal ((R - ρ) ^ (-2 : ℝ)) *
        (volume (cylinder z R) * I)) ^ χ) := by
        rw [mul_left_comm]
        gcongr
    _ ≤ ENNReal.ofReal C * (2 ^ ((d : ℕ) + 2) *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (2 / (d : ℝ)) *
        (ENNReal.ofReal ((R / (R - ρ)) ^ 2) * I) ^ χ) :=
        mul_le_mul' le_rfl (volume_factor_le z hR hρ hρR I)
    _ = (c ^ χ⁻¹ * (ENNReal.ofReal ((R / (R - ρ)) ^ 2) * I)) ^ χ := by
        rw [ENNReal.mul_rpow_of_nonneg (c ^ χ⁻¹) _ hχ0.le, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hχ0.ne', ENNReal.rpow_one, hc]
        ring
    _ ≤ _ := by
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
        gcongr
        rw [← ENNReal.ofReal_toReal hct]
        exact ENNReal.ofReal_le_ofReal (by simp)

end Moser

end EllipticRegularity.Parabolic
