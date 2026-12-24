import PDEResLib.KineticTheory.Boltzmann.Cutoff.Linearized.BoundedCollisionModel
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacementAnnularCoercivity

/-! # Weighted Boltzmann form coercivity up to a compact error -/

open MeasureTheory Set Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure (Vel d))`. -/
local notation "H" => Lp ℝ 2 (volume : Measure (Vel d))

/-- Assume `0 < m`, `m ≠ ⊤`, `m • μ ≤ K.collisionMeasure`, and `linearizedDirichletForm K g ≠ ⊤`.
Then `(∫⁻ x, ENNReal.ofReal (linearizedDifference g x ^ 2) ∂μ)` is finite and `(∫⁻ x,
ENNReal.ofReal (linearizedDifference g x ^ 2) ∂μ).toReal` is bounded above by `(4 / m.toReal) *
(linearizedDirichletForm K g).toReal`. -/
private theorem model_energy_toReal_le_of_smul_measure_le {K : CollisionKernel d}
    {μ : Measure Z} {m : ℝ≥0∞} (hm : 0 < m) (hmt : m ≠ ⊤) (hμ : m • μ ≤ K.collisionMeasure)
    (g : Vel d → ℝ) (hfin : linearizedDirichletForm K g ≠ ⊤) :
    (∫⁻ x, ENNReal.ofReal (linearizedDifference g x ^ 2) ∂μ) ≠ ⊤ ∧
    (∫⁻ x, ENNReal.ofReal (linearizedDifference g x ^ 2) ∂μ).toReal ≤
      (4 / m.toReal) * (linearizedDirichletForm K g).toReal := by
  let D (x : Z) := ENNReal.ofReal (linearizedDifference g x ^ 2)
  let Q := linearizedDirichletForm K g
  let A := ∫⁻ x, D x ∂μ
  have hle : m * A ≤ 4 * Q := by
    change m • (∫⁻ x, D x ∂μ) ≤ _
    rw [← lintegral_smul_measure]
    have h := lintegral_mono' hμ (f := D) le_rfl
    unfold Q linearizedDirichletForm
    rw [← mul_assoc, show (4 : ℝ≥0∞) * (1 / 4) = 1 by
      rw [one_div]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    exact h
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hfin) hle
  have ha : A ≠ ⊤ := by
    intro h
    exact hf (by rw [h, ENNReal.mul_top hm.ne'])
  refine ⟨ha, ?_⟩
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
  have hmr : 0 < m.toReal := ENNReal.toReal_pos hm.ne' hmt
  rw [div_mul_eq_mul_div, le_div_iff₀ hmr, mul_comm A.toReal]
  exact hr

/-- `(∫⁻ v, ENNReal.ofReal (u v ^ 2))` is finite and `(∫⁻ v, ENNReal.ofReal (u v ^ 2)).toReal`
equals the squared norm of `u`. -/
private theorem lintegral_Lp_sq_toReal (u : H) :
    (∫⁻ v, ENNReal.ofReal (u v ^ 2)) ≠ ⊤ ∧ (∫⁻ v, ENNReal.ofReal (u v ^ 2)).toReal = ‖u‖ ^ 2 := by
  have he (v : Vel d) : ENNReal.ofReal (u v ^ 2) = ‖u v‖ₑ ^ (2 : ℕ) := by
    rw [← enorm_pow, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  constructor
  · simp_rw [he]
    rw [← eLpNorm_two_sq, eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable u)]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)
  · rw [L2NormSq.norm_sq_eq_integral]
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun v => sq_nonneg (u v))
      ((Lp.stronglyMeasurable u).measurable.pow_const 2).aestronglyMeasurable).symm

/-- The joint near-grazing lower bound of Mouhot–Strain, Proposition 4.1, gives
weighted coercivity up to a compact error. The two auxiliary model energies are
dominated by the physical form under this lower bound. -/
theorem exists_compact_error_linearizedDirichletForm (hd : 2 ≤ d) {K : CollisionKernel d}
    {γ α θ₀ c : ℝ} (hγ : -(d : ℝ) < γ) (hα : 0 ≤ α) (hθ₀ : 0 < θ₀) (hc : 0 < c)
    (hK : ∀ z σ : Vel d, 0 < ‖z‖ → ‖σ‖ = 1 → deviationAngle z σ ∈ Ioc 0 θ₀ →
      c * ‖z‖ ^ γ * Real.sin (deviationAngle z σ / 2) ^ (-((d : ℝ) - 1 + α)) ≤ K.B z σ) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∃ T : H →L[ℝ] H, IsCompactOperator T ∧ ∀ u : H,
      linearizedDirichletForm K (removeVelocityWeight (γ + α) u) ≠ ⊤ →
      δ * ‖u‖ ^ 2 ≤ B * (linearizedDirichletForm K (removeVelocityWeight (γ + α) u)).toReal +
        ‖T u‖ * ‖u‖ := by
  let p := γ + α
  let a := (d : ℝ) - 1 + α
  let q := p + ((d - 1 : ℕ) : ℝ)
  have hq : q = γ + a := by
    dsimp [q, p, a]
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    ring
  have hp : -(d : ℝ) < p := by dsimp [p]; linarith
  have ha : 0 ≤ a := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]
    linarith
  obtain ⟨R, hR, r, κ, C, hκ, hκt, hCt, htail⟩ :=
    exists_annular_collisionDifference_tail_control hd hp hθ₀
  let r' := max r 0
  have hr' : 0 ≤ r' := le_max_right _ _
  let β := min θ₀ (Real.pi / 2) / 2
  let ε := β / 2
  have hβ : 0 < β := half_pos (lt_min hθ₀ (half_pos Real.pi_pos))
  have hβπ : β < Real.pi := by
    dsimp [β]
    linarith [min_le_right θ₀ (Real.pi / 2), Real.pi_pos]
  have hβcap : β ≤ θ₀ := by dsimp [β]; linarith [min_le_left θ₀ (Real.pi / 2)]
  have hε : 0 < ε := half_pos hβ
  have hεβ : ε < β := half_lt_self hβ
  obtain ⟨k, hk, T, hT, hinterior⟩ :=
    exists_boundedCollision_local_control hd q p hε hεβ hβπ hr'
  let μA := displacementWindowMeasure (d := d) q θ₀ R (4 * R)
  let μB := boundedCollisionMeasure (d := d) q (Real.cos β) (Real.cos ε) (r' ^ 2 + (r' + 2) ^ 2)
  let mA := ENNReal.ofReal (c * (4 * R) ^ (-a))
  let mB := ENNReal.ofReal (c * 2 ^ (-a))
  have hR' : 0 < 4 * R := by linarith
  have hmA : 0 < mA := ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hR' _))
  have hmB : 0 < mB := ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _))
  have hmAt : mA ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmBt : mB ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμA : mA • μA ≤ K.collisionMeasure := by
    dsimp [μA, mA, a]
    rw [hq]
    exact smul_displacementWindowMeasure_le hc.le hR' ha hK R
  have hμB : mB • μB ≤ K.collisionMeasure := by
    dsimp [μB, mB]
    rw [hq]
    exact smul_boundedCollisionMeasure_le ha hc.le hε hεβ.le hβπ.le hβcap hK
  let L := (C.toReal + κ.toReal) / k
  have hL : 0 ≤ L := div_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hk.le
  have hKA : 0 < (8 : ℝ) / mA.toReal :=
    div_pos (by norm_num) (ENNReal.toReal_pos hmA.ne' hmAt)
  let B := 8 / mA.toReal + L / mB.toReal
  refine ⟨κ.toReal, B, ENNReal.toReal_pos hκ.ne' hκt,
    add_pos_of_pos_of_nonneg hKA (div_nonneg hL ENNReal.toReal_nonneg), L • T,
    hT.smul L, fun u hfin => ?_⟩
  let g := removeVelocityWeight p u
  let Q := (linearizedDirichletForm K g).toReal
  let F (v : Vel d) := ENNReal.ofReal (u v ^ 2)
  let S : Set (Vel d) := {v | ‖v‖ ≤ r}
  let S' : Set (Vel d) := {v | ‖v‖ ≤ r'}
  let I := ∫⁻ v in S, F v
  let I' := ∫⁻ v in S', F v
  let J := ∫⁻ v in Sᶜ, F v
  let A := ∫⁻ x, ENNReal.ofReal (linearizedDifference g x ^ 2) ∂μA
  let D := ∫⁻ x, ENNReal.ofReal (linearizedDifference g x ^ 2) ∂μB
  obtain ⟨hAt, hA⟩ := model_energy_toReal_le_of_smul_measure_le hmA hmAt hμA g hfin
  obtain ⟨hDt, hD⟩ := model_energy_toReal_le_of_smul_measure_le hmB hmBt hμB g hfin
  have hS : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  have hSS' : S ⊆ S' := fun _ hx => (show _ ≤ r from hx).trans (le_max_left r 0)
  have hI := lintegral_mono_set (f := F) (μ := (volume : Measure (Vel d))) hSS'
  have hfull := lintegral_Lp_sq_toReal u
  have hIt : I ≠ ⊤ := ne_top_of_le_ne_top hfull.1 (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hI't : I' ≠ ⊤ :=
    ne_top_of_le_ne_top hfull.1 (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hJt : J ≠ ⊤ := ne_top_of_le_ne_top hfull.1 (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hIJ : I.toReal + J.toReal = ‖u‖ ^ 2 := by
    rw [← ENNReal.toReal_add hIt hJt, show I + J = ∫⁻ v, F v from lintegral_add_compl F hS]
    exact hfull.2
  have hSc : Sᶜ = {v : Vel d | r < ‖v‖} := by ext v; simp [S, not_le]
  have hJ : κ * J ≤ 2 * A + C * I := by
    unfold J
    rw [hSc]
    exact htail (Lp.stronglyMeasurable u).measurable hfull.1
  have hJ' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hAt, ENNReal.mul_ne_top hCt hIt⟩)
    hJ
  rw [ENNReal.toReal_mul, ENNReal.toReal_add
    (ENNReal.mul_ne_top (by norm_num) hAt) (ENNReal.mul_ne_top hCt hIt),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hJ'
  have hLocal := hinterior u
  change k * I'.toReal ≤ ((1 / 4 : ℝ≥0∞) * D).toReal + ‖T u‖ * ‖u‖ at hLocal
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hLocal
  have hI₀ : k * I.toReal ≤ (1 / 4 : ℝ) * D.toReal + ‖T u‖ * ‖u‖ :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hI't hI) hk.le).trans hLocal
  have hD₀ : (1 / 4 : ℝ) * D.toReal ≤ (1 / mB.toReal) * Q := by
    calc
      _ ≤ (1 / 4 : ℝ) * ((4 / mB.toReal) * Q) :=
        mul_le_mul_of_nonneg_left hD (by norm_num)
      _ = _ := by ring
  have hA₀ : 2 * A.toReal ≤ (8 / mA.toReal) * Q := by
    calc
      _ ≤ 2 * ((4 / mA.toReal) * Q) := mul_le_mul_of_nonneg_left hA (by norm_num)
      _ = _ := by ring
  have hA₁ : κ.toReal * ‖u‖ ^ 2 ≤ (8 / mA.toReal) * Q + (C.toReal + κ.toReal) * I.toReal := by
    rw [← hIJ, mul_add, add_mul]
    linarith
  have hLk : L * k = C.toReal + κ.toReal := div_mul_cancel₀ _ hk.ne'
  have hI₁ : (C.toReal + κ.toReal) * I.toReal ≤
      L * ((1 / mB.toReal) * Q + ‖T u‖ * ‖u‖) := by
    rw [← hLk, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hI₀.trans (add_le_add_left hD₀ _)) hL
  refine hA₁.trans (add_le_add_right hI₁ _ |>.trans_eq ?_)
  change _ = B * Q + ‖(L • T) u‖ * ‖u‖
  rw [smul_apply, norm_smul, Real.norm_of_nonneg hL]
  unfold B
  ring

end KineticTheory.Boltzmann
