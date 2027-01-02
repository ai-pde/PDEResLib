import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Class
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.EnergySource
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.Setting

/-!
# Weak solutions with data belong to the De Giorgi classes with a source term

Weak subsolutions of `−∇·(A ∇u) + b·∇u ≤ f − ∇·F` with `f ∈ L^q`, `q > d/2`, and `F ∈ L^s`,
`s > d`, satisfy the Caccioppoli inequalities with a source term.

## Main definitions

* `dataNorm f F q s x R = R^{1 − d/s} ‖F‖_{L^s(B_R(x))} + R^{2 − d/q} ‖f‖_{L^q(B_R(x))}`: the size
  of the data, which scales like the solution.
* `dataTau d q s`, `dataBeta d q s`: the exponents `τ` and `β` of the source term.

## Main results

* `exists_sobolev_dual`: `H¹₀` embeds in the dual space of `L^q` for `q > 1`, `q > d/2`.
* `exists_memDGPlusSource_of_isWeakSubsolution`: weak subsolutions satisfy the Caccioppoli
  inequalities with a source term.
* `exists_mem_dgPlusClassSource_of_isWeakSubsolution`: weak subsolutions are in the one-sided De
  Giorgi class with a source term.
* `exists_mem_dgClassSource_of_isWeakSolution`: weak solutions are in the De Giorgi class with a
  source term.

## Implementation notes

On a ball `B_r` the two source terms have the sizes `r^{1 − d/s}` and `r^{2 − d/q}`. They are
combined into one term with the smaller power `β` of the radius and the larger loss `τ` in the
exponent of the measure.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968.
-/

open MeasureTheory TopologicalSpace Set Metric Module
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+} {q s : ℝ≥0}

/-! ### The exponents and the size of the data -/

/-- The loss `τ = max (2/s) (2/q − 2/d)` in the exponent of the measure of the level set. -/
def dataTau (d : ℕ+) (q s : ℝ≥0) : ℝ :=
  max (2 / (s : ℝ)) (2 / (q : ℝ) - 2 / (d : ℝ))

/-- The power `β = min (1 − d/s) (2 − d/q)` of the radius in the source term. -/
def dataBeta (d : ℕ+) (q s : ℝ≥0) : ℝ :=
  min (1 - (d : ℝ) / s) (2 - (d : ℝ) / q)

/-- The size `R^{1 − d/s} ‖F‖_{L^s(B_R(x))} + R^{2 − d/q} ‖f‖_{L^q(B_R(x))}` of the data. -/
def dataNorm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (q s : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) : ℝ :=
  R ^ (1 - (d : ℝ) / s) * (eLpNorm F s (volume.restrict (ball x R))).toReal +
    R ^ (2 - (d : ℝ) / q) * (eLpNorm f q (volume.restrict (ball x R))).toReal

/-- The loss `τ` is nonnegative. -/
theorem dataTau_nonneg : 0 ≤ dataTau d q s :=
  le_max_of_le_left (by positivity)

/-- The loss `τ` is less than `2/d` for `s > d` and `q > d/2`. -/
theorem dataTau_lt (hdq : (d : ℝ) < 2 * q) (hds : (d : ℝ) < s) : dataTau d q s < 2 / (d : ℝ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hq : (0 : ℝ) < q := by linarith
  refine max_lt (div_lt_div_of_pos_left two_pos hd hds) ?_
  have h1 : 2 / (q : ℝ) < 4 / d := by
    rw [div_lt_div_iff₀ hq hd]
    linarith
  have h2 : 4 / (d : ℝ) = 2 / d + 2 / d := by ring
  linarith

/-- The inequality `1/q < 1/2 + 1/d` between the exponents for `q > 1` and `q > d/2`. -/
private theorem one_div_lt_half_add_one_div (hq : 1 < q) (hdq : (d : ℝ) < 2 * q) :
    1 / (q : ℝ) < 1 / 2 + 1 / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith)).2 hq'
  have h2 : 1 / (q : ℝ) < 2 / d := (div_lt_div_iff₀ (by linarith) hd).2 (by linarith)
  linear_combination h1 / 2 + h2 / 2

/-- The loss `τ` is at most one for `s ≥ 2`, `q > 1` and `q > d/2`. -/
theorem dataTau_le_one (hq : 1 < q) (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) :
    dataTau d q s ≤ 1 := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  refine max_le ((div_le_one (by linarith)).2 hs') ?_
  linear_combination 2 * (one_div_lt_half_add_one_div hq hdq).le

/-- The power `β` is positive for `s > d` and `q > d/2`. -/
theorem dataBeta_pos (hdq : (d : ℝ) < 2 * q) (hds : (d : ℝ) < s) : 0 < dataBeta d q s := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  refine lt_min (sub_pos.2 ((div_lt_one (by linarith)).2 hds)) (sub_pos.2 ?_)
  exact (div_lt_iff₀ (by linarith)).2 hdq

variable {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} {R : ℝ}

/-- The size of the data is nonnegative. -/
theorem dataNorm_nonneg (hR : 0 ≤ R) : 0 ≤ dataNorm f F q s x R := by
  unfold dataNorm
  positivity

/-- The size of zero data is zero. -/
@[simp] theorem dataNorm_zero : dataNorm (d := d) 0 0 q s x R = 0 := by
  simp [dataNorm]

/-- The size of the data does not change if the signs of `f` and `F` change. -/
@[simp] theorem dataNorm_neg : dataNorm (-f) (-F) q s x R = dataNorm f F q s x R := by
  simp [dataNorm]

/-- The size of the data is monotone in the ball. -/
theorem dataNorm_mono (hdq : (d : ℝ) < 2 * q) (hds : (d : ℝ) < s) {x' : EuclideanSpace ℝ (Fin d)}
    {R' : ℝ} (hR' : 0 ≤ R') (hRR : R' ≤ R) (h : ball x' R' ⊆ ball x R)
    (hf : MemLp f q (volume.restrict (ball x R))) (hF : MemLp F s (volume.restrict (ball x R))) :
    dataNorm f F q s x' R' ≤ dataNorm f F q s x R := by
  have hβ := lt_min_iff.1 (dataBeta_pos hdq hds)
  have h1 := ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono h le_rfl))
  have h2 := ENNReal.toReal_mono hF.eLpNorm_ne_top
    (eLpNorm_mono_measure F (Measure.restrict_mono h le_rfl))
  have h3 := Real.rpow_le_rpow hR' hRR hβ.1.le
  have h4 := Real.rpow_le_rpow hR' hRR hβ.2.le
  have hR := hR'.trans hRR
  unfold dataNorm
  gcongr

/-! ### The powers of the measure of the level set -/

/-- The volume of the unit ball. -/
private def unitVol (d : ℕ+) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- The volume of the unit ball is positive. -/
private theorem unitVol_pos : 0 < unitVol d :=
  volume_real_ball_pos d

/-- A power of the measure `α` of a subset of `B_r`, compared with the source term of the class: if
`σ ≤ τ ≤ 1` then `α^{1−σ} ≤ |B_1|^{−σ} r^{−dσ} |B_r| (α/|B_r|)^{1−τ}`. -/
private theorem rpow_measure_le {σ τ r : ℝ} (hστ : σ ≤ τ) (hτ : τ ≤ 1) (hr : 0 < r)
    {α : ℝ≥0∞} (hα : α ≤ volume (ball x r)) :
    α ^ (1 - σ) ≤ ENNReal.ofReal (unitVol d ^ (-σ) * r ^ (-((d : ℝ) * σ))) *
      (volume (ball x r) * (α / volume (ball x r)) ^ (1 - τ)) := by
  have hv := unitVol_pos (d := d)
  set V := volume (ball x r) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hVe : V = ENNReal.ofReal (r ^ (d : ℝ) * unitVol d) := by
    exact_mod_cast volume_ball_eq x hr
  have h1 : V ^ (-σ) = ENNReal.ofReal (unitVol d ^ (-σ) * r ^ (-((d : ℝ) * σ))) := by
    rw [hVe, ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) hv.le,
      ← Real.rpow_mul hr.le, mul_comm, mul_neg]
  have h2 : α = V * (α / V) := (ENNReal.mul_div_cancel hV0 hVt).symm
  calc α ^ (1 - σ) = V ^ (1 - σ) * (α / V) ^ (1 - σ) := by
        conv_lhs => rw [h2]
        exact ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
    _ ≤ V ^ (1 - σ) * (α / V) ^ (1 - τ) := by
        refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_ge
          (ENNReal.div_le_of_le_mul (by rwa [one_mul])) (by linarith))
    _ = _ := by
        rw [← h1, sub_eq_add_neg, ENNReal.rpow_add _ _ hV0 hVt, ENNReal.rpow_one]
        ring

/-- A power of the radius `r ≤ R`, compared with the smaller power `β`. -/
private theorem rpow_radius_le {β β' r R : ℝ} (hβ : β ≤ β') (hr : 0 < r) (hrR : r ≤ R) :
    r ^ β' ≤ r ^ β / R ^ β * R ^ β' := by
  have hR := hr.trans_le hrR
  have h1 : (r / R) ^ β' ≤ (r / R) ^ β :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hR).2 hrR) hβ
  rw [Real.div_rpow hr.le hR.le, Real.div_rpow hr.le hR.le, div_le_iff₀ (by positivity)] at h1
  exact h1

/-- One source term on `B_r ⊆ B_R` with an exponent `e = (1 − σ)/2` of the measure `α` of the level
set and the scaling exponent `m = 1 − dσ/2`, where `σ ≤ τ ≤ 1` and `β ≤ m`. -/
private theorem source_summand_le {σ τ β m e c n r : ℝ} (hστ : σ ≤ τ) (hτ : τ ≤ 1)
    (he : e = (1 - σ) / 2) (hm : m = 1 - d * σ / 2) (hβ : β ≤ m) (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hr : 0 < r) (hrR : r ≤ R) {α : ℝ≥0∞} (hα : α ≤ volume (ball x r)) :
    ENNReal.ofReal c * (α ^ e * ENNReal.ofReal n) ^ 2 ≤
      ENNReal.ofReal (c * unitVol d ^ (-σ) * (R ^ m * n / R ^ β * r ^ β / r) ^ 2) *
        (volume (ball x r) * (α / volume (ball x r)) ^ (1 - τ)) := by
  have hv := unitVol_pos (d := d)
  have hR := hr.trans_le hrR
  have h1 : (α ^ e) ^ 2 = α ^ (1 - σ) := by
    rw [← ENNReal.rpow_mul_natCast, he, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  have h2 : r ^ (-((d : ℝ) * σ)) = (r ^ m / r) ^ 2 := by
    rw [← Real.rpow_sub_one hr.ne', ← Real.rpow_mul_natCast hr.le, hm]
    congr 1
    push_cast
    ring
  have h3 := rpow_measure_le (d := d) hστ hτ hr hα
  rw [h2] at h3
  calc _ = ENNReal.ofReal c * (α ^ (1 - σ) * ENNReal.ofReal (n ^ 2)) := by
        rw [mul_pow, h1, ENNReal.ofReal_pow hn]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (unitVol d ^ (-σ) * (r ^ m / r) ^ 2) *
          (volume (ball x r) * (α / volume (ball x r)) ^ (1 - τ)) * ENNReal.ofReal (n ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (c * unitVol d ^ (-σ) * (r ^ m * n / r) ^ 2) *
          (volume (ball x r) * (α / volume (ball x r)) ^ (1 - τ)) := by
        rw [show c * unitVol d ^ (-σ) * (r ^ m * n / r) ^ 2 =
          c * (unitVol d ^ (-σ) * (r ^ m / r) ^ 2) * n ^ 2 by ring,
          ENNReal.ofReal_mul (p := c * _) (by positivity), ENNReal.ofReal_mul hc]
        ring
    _ ≤ _ := by
        have h4 : r ^ m * n ≤ R ^ m * n / R ^ β * r ^ β :=
          (mul_le_mul_of_nonneg_right (rpow_radius_le hβ hr hrR) hn).trans_eq (by ring)
        gcongr

/-- The two source terms on `B_r ⊆ B_R`, combined into the source term of the class. -/
private theorem source_term_le (hq : 1 < q) (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (S : ℝ≥0) {r nF nf : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hnF : 0 ≤ nF) (hnf : 0 ≤ nf) {α : ℝ≥0∞} (hα : α ≤ volume (ball x r)) :
    ENNReal.ofReal c₁ * (α ^ (1 / 2 - 1 / (s : ℝ)) * ENNReal.ofReal nF) ^ 2 +
        ENNReal.ofReal c₂ *
          (S * α ^ (1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ)) * ENNReal.ofReal nf) ^ 2 ≤
      ENNReal.ofReal ((√(c₁ * unitVol d ^ (-(2 / (s : ℝ))) +
          c₂ * S ^ 2 * unitVol d ^ (-(2 / (q : ℝ) - 2 / (d : ℝ)))) *
          (R ^ (1 - (d : ℝ) / s) * nF + R ^ (2 - (d : ℝ) / q) * nf) / R ^ dataBeta d q s *
          r ^ dataBeta d q s / r) ^ (2 : ℝ)) *
        (volume (ball x r) * (α / volume (ball x r)) ^ (1 - dataTau d q s)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hR := hr.trans_le hrR
  have hv := unitVol_pos (d := d)
  have hτ := dataTau_le_one hq hdq hs
  have h1 := source_summand_le (e := 1 / 2 - 1 / (s : ℝ)) (m := 1 - (d : ℝ) / s)
    (β := dataBeta d q s) (le_max_left _ _ : _ ≤ dataTau d q s) hτ (by ring) (by ring)
    (min_le_left _ _) hc₁ hnF hr hrR hα
  have h2 := source_summand_le (e := 1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ)) (m := 2 - (d : ℝ) / q)
    (β := dataBeta d q s) (le_max_right _ _ : _ ≤ dataTau d q s) hτ (by ring)
    (by field_simp; ring) (min_le_right _ _) (by positivity : 0 ≤ c₂ * S ^ 2) hnf hr hrR hα
  have e : ENNReal.ofReal c₂ * (S * α ^ (1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ)) *
      ENNReal.ofReal nf) ^ 2 = ENNReal.ofReal (c₂ * S ^ 2) *
        (α ^ (1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ)) * ENNReal.ofReal nf) ^ 2 := by
    rw [ENNReal.ofReal_mul hc₂, ENNReal.ofReal_pow S.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    ring
  rw [e]
  refine (add_le_add h1 h2).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hP : 0 ≤ R ^ (1 - (d : ℝ) / s) * nF := by positivity
  have hQ : 0 ≤ R ^ (2 - (d : ℝ) / q) * nf := by positivity
  have h3 (K X : ℝ) (hK : 0 ≤ K) : (√K * X / R ^ dataBeta d q s * r ^ dataBeta d q s / r) ^
      (2 : ℝ) = K * (X / R ^ dataBeta d q s * r ^ dataBeta d q s / r) ^ 2 := by
    rw [Real.rpow_two, show √K * X / R ^ dataBeta d q s * r ^ dataBeta d q s / r =
      √K * (X / R ^ dataBeta d q s * r ^ dataBeta d q s / r) by ring, mul_pow, Real.sq_sqrt hK]
  rw [h3 _ _ (by positivity), add_mul]
  gcongr <;> linarith

/-! ### Membership in the classes -/

/-- **The Sobolev inequality in the dual exponent of `q`**, for functions vanishing off a set. -/
theorem exists_sobolev_dual (d : ℕ+) (hq : 1 < q) (hdq : (d : ℝ) < 2 * q) :
    ∃ (p : ℝ≥0) (S : ℝ≥0), ENNReal.HolderTriple (p : ℝ≥0∞) q 1 ∧
      0 ≤ 1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ) ∧
      ∀ U : Opens (EuclideanSpace ℝ (Fin d)), volume (U : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ →
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, MemWkpZero volume U 2 1 v →
      ∀ V : Set (EuclideanSpace ℝ (Fin d)),
        (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))), x ∉ V → v x = 0) →
        eLpNorm v p (volume.restrict U) ≤ S * volume V ^ (1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ)) *
          eLpNorm (weakFDeriv volume U v) 2 (volume.restrict U) := by
  have hc : q.HolderConjugate q.conjExponent := .conjExponent hq
  have hinv : 1 / (q.conjExponent : ℝ) = 1 - 1 / q := by
    have := hc.coe.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have hqd := one_div_lt_half_add_one_div hq hdq
  obtain ⟨S, hS⟩ := exists_eLpNorm_le_measure_rpow_mul_of_exponents
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (p := 2) (r := q.conjExponent) one_le_two
    hc.symm.lt.le (by simp) (by
      rw [finrank_euclideanSpace_fin, hinv]
      push_cast
      linarith)
  refine ⟨q.conjExponent, S, hc.symm.coe_ennreal, by linarith, fun U hU v hv V hV ↦ ?_⟩
  refine (hS U hU v (by exact_mod_cast hv) V hV).trans_eq ?_
  rw [finrank_euclideanSpace_fin, hinv, eLpNorm_weakFDeriv]
  congr 3
  push_cast
  ring

/-- **Weak subsolutions with data satisfy the Caccioppoli inequalities with a source term**: if
`−∇·(A ∇u) + b·∇u ≤ f − ∇·F` in `Ω` and `B_R(x) ⊆ Ω`, then on `B_R(x)` the source term of the class
has the size `K R^β = C (R^{1 − d/s} ‖F‖_{L^s} + R^{2 − d/q} ‖f‖_{L^q})`. -/
theorem exists_memDGPlusSource_of_isWeakSubsolution (d : ℕ+) (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ γ C : ℝ, 0 ≤ γ ∧ 0 ≤ C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSubsolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x R)) → MemLp F s (volume.restrict (ball x R)) →
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        (fun y ↦ ‖weakFDeriv volume Ω u y‖) =ᵐ[volume.restrict (ball x R)] g →
        MemDGPlusSource (euclideanEnergy d 2 one_lt_two) γ
          (C * dataNorm f F q s x R / R ^ dataBeta d q s) (dataBeta d q s) (dataTau d q s)
          x R u g := by
  obtain ⟨C₀, -, hC⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  obtain ⟨p, S, hpq, hθ, hS⟩ := exists_sobolev_dual d hq hdq
  refine ⟨(lam / 4)⁻¹ * ((4 * Lam ^ 2 / lam + lam / 8 + 1) * C₀ ^ 2 + κ ^ 2 / lam),
    √((lam / 4)⁻¹ * (2 / lam + 1) * unitVol d ^ (-(2 / (s : ℝ))) +
      (lam / 4)⁻¹ * (4 / lam) * S ^ 2 * unitVol d ^ (-(2 / (q : ℝ) - 2 / (d : ℝ)))),
    by positivity, by positivity, ?_⟩
  intro Ω A b F f u B h hA hb hB hB0 x R hR hΩ hκ hf hF g hg y r hsub ρ hρ hρr k
  change ball y r ⊆ ball x R at hsub
  have hr := hρ.trans hρr
  have hrR := radius_le_of_ball_subset hR hsub
  set U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball y r, isOpen_ball⟩
  have hU : U ≤ Ω := hsub.trans hΩ
  obtain ⟨η, hη, hηc, hηR, hη1, hηI, hDη⟩ := hC y hρ.le hρr
  have hfm := Measure.restrict_mono hsub (le_refl (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hE := (h.mono hU).lintegral_energy_estimate_source (r := p) (q := q) (s := s)
    (by exact_mod_cast hs) hθ (hS U measure_ball_lt_top.ne) measure_ball_lt_top.ne (hA.mono hU)
    (hb.mono_measure (Measure.restrict_mono hU le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hU hB) (hf.mono_measure hfm) (hF.mono_measure hfm)
    hη hηc hηR hηI k
  have hκ' := sq_mul_sq_div_le hlam hB0 hr.le ((mul_le_mul_of_nonneg_left hrR hB0).trans hκ)
  have hball := lintegral_ball_le_of_energy h.1 (by positivity) (by positivity) (by positivity)
    hκ' (hsub.trans hΩ) hρ hρr hη1 hηI hDη k hE
  have hleft : ∫⁻ z in ball y ρ ∩ {z | k < u z}, ENNReal.ofReal (g z ^ (2 : ℝ)) =
      ∫⁻ z in ball y ρ ∩ {z | k < u z}, ENNReal.ofReal (‖weakFDeriv volume Ω u z‖ ^ (2 : ℝ)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left.trans ((ball_subset_ball hρr.le).trans hsub)) hg] with z hz
    rw [← hz]
  change ∫⁻ z in ball y ρ ∩ {z | k < u z}, ENNReal.ofReal (g z ^ (2 : ℝ)) ≤ _
  rw [hleft]
  refine hball.trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (source_term_le (x := y) (R := R) hq hdq hs
    (by positivity : 0 ≤ (lam / 4)⁻¹ * (2 / lam + 1)) (by positivity : 0 ≤ (lam / 4)⁻¹ * (4 / lam))
    S hr hrR ENNReal.toReal_nonneg ENNReal.toReal_nonneg (measure_mono inter_subset_left))
  rw [ENNReal.ofReal_toReal hF.eLpNorm_ne_top, ENNReal.ofReal_toReal hf.eLpNorm_ne_top, mul_add,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have hmul {a X Y : ℝ≥0∞} (h : X ≤ Y) : a * X ^ 2 ≤ a * Y ^ 2 := by gcongr
  exact add_le_add (hmul (mul_le_mul' le_rfl (eLpNorm_mono_measure _ hfm)))
    (hmul (mul_le_mul' le_rfl (eLpNorm_mono_measure _ hfm)))

/-- **Weak subsolutions with data are in the one-sided De Giorgi class with a source term** of every
ball `B_R(x) ⊆ Ω`. -/
theorem exists_mem_dgPlusClassSource_of_isWeakSubsolution (d : ℕ+) (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ γ C : ℝ, 0 ≤ γ ∧ 0 ≤ C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSubsolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x R)) → MemLp F s (volume.restrict (ball x R)) →
        u ∈ dgPlusClassSource (euclideanEnergy d 2 one_lt_two) γ
          (C * dataNorm f F q s x R / R ^ dataBeta d q s) (dataBeta d q s) (dataTau d q s) x R := by
  obtain ⟨γ, C, hγ, hC, hDG⟩ := exists_memDGPlusSource_of_isWeakSubsolution d hq hdq hs hlam Lam κ
  refine ⟨γ, C, hγ, hC, fun Ω A b F f u B h hA hb hB hB0 x R hR hΩ hκ hf hF ↦ ?_⟩
  have hU : (⟨ball x R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤ Ω := hΩ
  refine ⟨_, mem_euclideanAdm (by simpa using h.1.mono_set hU),
    hDG Ω A b F f u B h hA hb hB hB0 x R hR hΩ hκ hf hF _ ?_⟩
  filter_upwards [weakFDeriv_ae_eq_of_le h.1 hU] with y hy
  rw [hy]

/-- **Weak solutions with data are in the De Giorgi class with a source term** of every ball
`B_R(x) ⊆ Ω`. -/
theorem exists_mem_dgClassSource_of_isWeakSolution (d : ℕ+) (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ γ C : ℝ, 0 ≤ γ ∧ 0 ≤ C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsWeakSolution Ω A b f F u →
      IsEllipticCoeff Ω lam Lam A → AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x R ⊆ Ω → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x R)) → MemLp F s (volume.restrict (ball x R)) →
        u ∈ dgClassSource (euclideanEnergy d 2 one_lt_two) γ
          (C * dataNorm f F q s x R / R ^ dataBeta d q s) (dataBeta d q s) (dataTau d q s) x R := by
  obtain ⟨γ, C, hγ, hC, hDG⟩ := exists_memDGPlusSource_of_isWeakSubsolution d hq hdq hs hlam Lam κ
  refine ⟨γ, C, hγ, hC, fun Ω A b F f u B h hA hb hB hB0 x R hR hΩ hκ hf hF ↦ ?_⟩
  have hU : (⟨ball x R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤ Ω := hΩ
  have hD : (fun y ↦ ‖weakFDeriv volume Ω u y‖) =ᵐ[volume.restrict (ball x R)]
      fun y ↦ ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ u y‖ := by
    filter_upwards [weakFDeriv_ae_eq_of_le h.1 hU] with y hy
    rw [hy]
  refine ⟨_, mem_euclideanAdm (by simpa using h.1.mono_set hU),
    hDG Ω A b F f u B h.isWeakSubsolution hA hb hB hB0 x R hR hΩ hκ hf hF _ hD, ?_⟩
  have := hDG Ω A b (-F) (-f) (-u) B h.isWeakSupersolution.neg hA hb hB hB0 x R hR hΩ hκ hf.neg
    hF.neg _ (.trans (ae_restrict_of_ae_restrict_of_subset hΩ ?_) hD)
  · rwa [dataNorm_neg] at this
  · filter_upwards [(h.1.hasWeakFDeriv_weakFDeriv le_rfl).neg.weakFDeriv_ae_eq] with y hy
    have hy' : weakFDeriv volume Ω (-u) y = -weakFDeriv volume Ω u y := hy
    rw [hy', norm_neg]

end EllipticRegularity
