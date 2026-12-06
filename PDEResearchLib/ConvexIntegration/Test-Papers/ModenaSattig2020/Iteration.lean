import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Step
import PDEResearchLib.ConvexIntegration.Library.Scheme.ExactPreservation
import PDEResearchLib.ConvexIntegration.Library.Scheme.Iteration

/-!
# Full dimensional concentration, II: the iteration

The proof of Theorem 1.2 of Modena–Sattig (2020) assuming Proposition 2.1 (Section 2 of the
paper): starting from a classical solution `s₀ = (ρ₀, u₀, R₀)` of the continuity-defect equation
(2.1), Proposition 2.1 is applied recursively with

* Sobolev exponents `p̃_q ↑ q*`, where `1/p + 1/q* = 1 + 1/d` (the exponent `q` of (1.15) in the
  paper); concretely `1/p̃_q = c + (1 − c)/(q + 2)` with `c = 1 + 1/d − 1/p ∈ (0, 1)`
  (`ptq`; this needs `1 < p < d`). Every `p̃_q` is admissible for (2.2), and every admissible
  `p̃` is `≤ p̃_q` for `q` large (`exists_le_ptq`);
* defect sizes `δ_q = a_{q+1}² = 4^{-(q+1)}` (so that `∑ δ_q^{1/2} < ∞`), and `a_0 = K + 1` with
  `K ≥ max_t ‖R₀(t)‖_{L¹}` (the paper's `δ_0`);
* `η_q = σ a_q / (a_q²)^{1/p}`, i.e. the paper's relation `δ^{1/p} η = σ δ^{1/2}`, so that also
  `δ^{1/p'} / η = δ^{1/2} / σ`,

packaged in `ModenaSattig.IterationData`. This file defines the sequence `sq q = (ρ_q, u_q, R_q)`
and proves the estimates (2.4a)–(2.4e):

* `defect_le`: `‖R_q(t)‖_{L¹} ≤ a_q²` on `[0,1]` (2.4d);
* `eLpNorm_ρ_succ_sub_le`: `‖ρ_{q+1}(t) − ρ_q(t)‖_{L^p} ≤ M σ a_q` (2.4a);
* `eLpNorm_u_succ_sub_le`: `‖u_{q+1}(t) − u_q(t)‖_{L^{p'}} ≤ M a_q / σ` (2.4b);
* `w1pNorm_u_succ_sub_le`: `‖u_{q+1}(t) − u_q(t)‖_{W^{1,p̃}} ≤ a_{q+1}` for `p̃ ≤ p̃_q` (2.4c);
* `eq_of_R₀_eq_zero`: the sequence is constant at the times where `R₀(t) = 0` (2.4e);
* `sum_a_le`, `summable_a`: `∑_q a_q ≤ K + 2`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

/-! ### The Sobolev exponents `p̃_q ↑ q*` -/

/-- `c = 1 + 1/d − 1/p = 1/q*`, `d = n + 1`. -/
noncomputable def cexp (n : ℕ) (p : ℝ) : ℝ := 1 + 1 / ((n + 1 : ℕ) : ℝ) - 1 / p

/-- `1/p̃_q = c + (1 − c)/(q + 2)`. -/
noncomputable def rq (n : ℕ) (p : ℝ) (q : ℕ) : ℝ := cexp n p + (1 - cexp n p) / ((q : ℝ) + 2)

/-- The Sobolev exponent `p̃_q` of the `q`-th step. -/
noncomputable def ptq (n : ℕ) (p : ℝ) (q : ℕ) : ℝ := 1 / rq n p q

section exponents

variable {n : ℕ} {p : ℝ} (hp : 1 < p) (hpd : p < ((n + 1 : ℕ) : ℝ))
include hp

theorem cexp_pos : 0 < cexp n p := by
  unfold cexp
  have h1 : 1 / p < 1 := (div_lt_one (by linarith)).2 hp
  have h2 : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  linarith

include hpd

theorem cexp_lt_one : cexp n p < 1 := by
  unfold cexp
  have : 1 / ((n + 1 : ℕ) : ℝ) < 1 / p := one_div_lt_one_div_of_lt (by linarith) hpd
  linarith

theorem cexp_lt_rq (q : ℕ) : cexp n p < rq n p q := by
  unfold rq
  have := cexp_lt_one hp hpd
  have : 0 < (1 - cexp n p) / ((q : ℝ) + 2) := div_pos (by linarith) (by positivity)
  linarith

theorem rq_pos (q : ℕ) : 0 < rq n p q := (cexp_pos hp).trans (cexp_lt_rq hp hpd q)

theorem rq_le_one (q : ℕ) : rq n p q ≤ 1 := by
  unfold rq
  have h1 := cexp_lt_one hp hpd
  have h2 : (1 - cexp n p) / ((q : ℝ) + 2) ≤ 1 - cexp n p :=
    div_le_self (by linarith) (by linarith [(q.cast_nonneg : (0 : ℝ) ≤ q)])
  linarith

theorem one_le_ptq (q : ℕ) : 1 ≤ ptq n p q := by
  unfold ptq
  rw [le_div_iff₀ (rq_pos hp hpd q), one_mul]
  exact rq_le_one hp hpd q

/-- Every `p̃_q` satisfies condition (2.2). -/
theorem admissible_ptq (q : ℕ) : 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / ptq n p q := by
  unfold ptq
  rw [one_div_one_div]
  have := cexp_lt_rq hp hpd q
  unfold cexp at this
  linarith

/-- Every admissible `p̃` is eventually below `p̃_q`. -/
theorem exists_le_ptq {pt : ℝ} (hpt : 1 ≤ pt) (h : 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → pt ≤ ptq n p q := by
  have hc1 := cexp_lt_one hp hpd
  have hgap : 0 < 1 / pt - cexp n p := by unfold cexp; linarith
  obtain ⟨q₀, hq₀⟩ := exists_nat_one_div_lt (div_pos hgap (by linarith : 0 < 1 - cexp n p))
  refine ⟨q₀, fun q hq => ?_⟩
  have hpt0 : 0 < pt := by linarith
  have hq' : ((q₀ : ℝ) + 1) ≤ (q : ℝ) + 2 := by
    have : (q₀ : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h1 : (1 - cexp n p) / ((q : ℝ) + 2) ≤ (1 - cexp n p) * (1 / ((q₀ : ℝ) + 1)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hq'
  have h2 : (1 - cexp n p) * (1 / ((q₀ : ℝ) + 1))
      < (1 - cexp n p) * ((1 / pt - cexp n p) / (1 - cexp n p)) :=
    mul_lt_mul_of_pos_left hq₀ (by linarith)
  rw [mul_div_cancel₀ _ (by linarith : (1 - cexp n p) ≠ 0)] at h2
  have hr : rq n p q < 1 / pt := by unfold rq; linarith
  unfold ptq
  rw [le_div_iff₀ (rq_pos hp hpd q)]
  calc pt * rq n p q ≤ pt * (1 / pt) := by gcongr
    _ = 1 := by field_simp

end exponents

/-- The data of one run of the iteration on `𝕋^{n+1}`: the exponents `1 < p < d`, `p'`,
Proposition 2.1 (constant `M`) for all admissible `p̃`, the free parameter `σ > 0`, a bound `K` on
the initial defect and the initial state. -/
structure IterationData (n : ℕ) (p p' : ℝ) where
  hp : 1 < p
  hpp' : 1 / p + 1 / p' = 1
  hpd : p < ((n + 1 : ℕ) : ℝ)
  /-- the constant of Proposition 2.1 -/
  M : ℝ
  M_pos : 0 < M
  /-- Proposition 2.1 for every admissible `p̃` -/
  step : ∀ pt : ℝ, 1 ≤ pt → 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt →
    HasStep (Fin (n + 1)) (ENNReal.ofReal p) (ENNReal.ofReal p') (ENNReal.ofReal pt) M
  /-- the parameter `σ` of the paper -/
  σ : ℝ
  σ_pos : 0 < σ
  /-- a bound on `‖R₀(t)‖_{L¹}` over `[0, 1]` -/
  K : ℝ
  K_nonneg : 0 ≤ K
  /-- the initial state -/
  s₀ : ClassicalDefect (Fin (n + 1))
  R₀_le : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (s₀.R t) 1 (vol (Fin (n + 1)))).toReal ≤ K

namespace IterationData

variable {n : ℕ} {p p' : ℝ} (D : IterationData n p p')

include D in
theorem p_pos : 0 < p := by linarith [D.hp]

include D in
theorem p'_gt_one : 1 < p' := by
  have hp0 := D.p_pos
  have h2 : 1 / p < 1 := (div_lt_one hp0).2 D.hp
  have h3 : 0 < 1 / p' := by linarith [D.hpp', one_div_pos.2 hp0]
  have h4 : 1 / p' < 1 := by linarith [D.hpp', one_div_pos.2 hp0]
  have hp'0 : 0 < p' := one_div_pos.1 h3
  rwa [div_lt_one hp'0] at h4

include D in
theorem p'_pos : 0 < p' := by linarith [D.p'_gt_one]

include D in
theorem toReal_p : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal D.p_pos.le

include D in
theorem toReal_p' : (ENNReal.ofReal p').toReal = p' := ENNReal.toReal_ofReal D.p'_pos.le

include D in
theorem inv_add_inv : p⁻¹ + p'⁻¹ = 1 := by simpa only [one_div] using D.hpp'

/-! ### The parameters -/

/-- `a 0 = K + 1`, `a (q + 1) = 2^{-(q+1)}`; the defect bound at stage `q` is `a q ^ 2`. -/
noncomputable def a : ℕ → ℝ
  | 0 => D.K + 1
  | q + 1 => dyad (q + 1)

@[simp] theorem a_zero : D.a 0 = D.K + 1 := rfl
@[simp] theorem a_succ (q : ℕ) : D.a (q + 1) = dyad (q + 1) := rfl

theorem a_pos (q : ℕ) : 0 < D.a q := by
  cases q with
  | zero => simp only [a_zero]; linarith [D.K_nonneg]
  | succ q => exact dyad_pos _

theorem a_succ_le_one (q : ℕ) : D.a (q + 1) ≤ 1 := dyad_le_one _

/-- The defect bound `a_q²` at stage `q` (the paper's `δ_q`). -/
noncomputable def Dq (q : ℕ) : ℝ := D.a q ^ 2

theorem Dq_pos (q : ℕ) : 0 < D.Dq q := pow_pos (D.a_pos q) 2

theorem K_le_Dq_zero : D.K ≤ D.Dq 0 := by
  unfold Dq; simp only [a_zero]; nlinarith [D.K_nonneg]

theorem Dq_succ_le_a (q : ℕ) : D.Dq (q + 1) ≤ D.a (q + 1) := by
  unfold Dq
  have h0 := D.a_pos (q + 1)
  have h1 := D.a_succ_le_one q
  nlinarith

/-- `η_q = σ a_q / (a_q²)^{1/p}`, i.e. `δ_q^{1/p} η_q = σ δ_q^{1/2}`. -/
noncomputable def η (q : ℕ) : ℝ := D.σ * D.a q / D.Dq q ^ p⁻¹

theorem rpow_Dq_pos (q : ℕ) (r : ℝ) : 0 < D.Dq q ^ r := Real.rpow_pos_of_pos (D.Dq_pos q) r

theorem η_pos (q : ℕ) : 0 < D.η q :=
  div_pos (mul_pos D.σ_pos (D.a_pos q)) (D.rpow_Dq_pos q _)

/-! ### The sequence -/

/-- One step of the iteration: Proposition 2.1 with `p̃ = p̃_q`, `η = η_q`, `δ = a_{q+1}²`. -/
noncomputable def next (q : ℕ) (s : ClassicalDefect (Fin (n + 1))) :
    ClassicalDefect (Fin (n + 1)) :=
  Classical.choose (D.step (ptq n p q) (one_le_ptq D.hp D.hpd q) (admissible_ptq D.hp D.hpd q)
    (D.η_pos q) (D.Dq_pos (q + 1)) s)

theorem next_spec (q : ℕ) (s : ClassicalDefect (Fin (n + 1))) :
    StepEstimates (ENNReal.ofReal p) (ENNReal.ofReal p') (ENNReal.ofReal (ptq n p q)) D.M (D.η q)
      (D.Dq (q + 1)) s (D.next q s) :=
  Classical.choose_spec (D.step (ptq n p q) (one_le_ptq D.hp D.hpd q)
    (admissible_ptq D.hp D.hpd q) (D.η_pos q) (D.Dq_pos (q + 1)) s)

/-- The iteration `s_0 = s₀`, `s_{q+1} = next q s_q`. -/
noncomputable def sq : ℕ → ClassicalDefect (Fin (n + 1))
  | 0 => D.s₀
  | q + 1 => D.next q (sq q)

@[simp] theorem sq_zero : D.sq 0 = D.s₀ := rfl

theorem sq_succ_spec (q : ℕ) :
    StepEstimates (ENNReal.ofReal p) (ENNReal.ofReal p') (ENNReal.ofReal (ptq n p q)) D.M (D.η q)
      (D.Dq (q + 1)) (D.sq q) (D.sq (q + 1)) :=
  D.next_spec q _

/-! ### The estimates (2.4a)–(2.4e) -/

/-- (2.4d): `‖R_q(t)‖_{L¹} ≤ a_q²` on `[0, 1]`. -/
theorem defect_le (q : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (eLpNorm ((D.sq q).R t) 1 (vol (Fin (n + 1)))).toReal ≤ D.Dq q := by
  cases q with
  | zero => exact (D.R₀_le t ht).trans D.K_le_Dq_zero
  | succ q => exact (D.sq_succ_spec q).defect_le t ht

theorem rpow_defect_le (q : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    (eLpNorm ((D.sq q).R t) 1 (vol (Fin (n + 1)))).toReal ^ r ≤ D.Dq q ^ r :=
  Real.rpow_le_rpow ENNReal.toReal_nonneg (D.defect_le q ht) hr

/-- (2.4a): `‖ρ_{q+1}(t) − ρ_q(t)‖_{L^p} ≤ M σ a_q`. -/
theorem eLpNorm_ρ_succ_sub_le (q : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (eLpNorm (fun x => (D.sq (q + 1)).ρ t x - (D.sq q).ρ t x) (ENNReal.ofReal p)
      (vol (Fin (n + 1)))).toReal ≤ D.M * D.σ * D.a q := by
  have h := (D.sq_succ_spec q).ρ_le t ht
  rw [D.toReal_p] at h
  have hr := D.rpow_defect_le q ht (inv_nonneg.2 D.p_pos.le)
  have hpos := D.rpow_Dq_pos q p⁻¹
  have e : D.M * D.η q * D.Dq q ^ p⁻¹ = D.M * D.σ * D.a q := by
    unfold η; rw [mul_assoc, div_mul_cancel₀ _ hpos.ne', ← mul_assoc]
  calc _ ≤ _ := h
    _ ≤ D.M * D.η q * D.Dq q ^ p⁻¹ := by
        gcongr; exact (mul_pos D.M_pos (D.η_pos q)).le
    _ = _ := e

/-- (2.4b): `‖u_{q+1}(t) − u_q(t)‖_{L^{p'}} ≤ M a_q / σ`. -/
theorem eLpNorm_u_succ_sub_le (q : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (eLpNorm (fun x => (D.sq (q + 1)).u t x - (D.sq q).u t x) (ENNReal.ofReal p')
      (vol (Fin (n + 1)))).toReal ≤ D.M * D.a q / D.σ := by
  have h := (D.sq_succ_spec q).u_le t ht
  rw [D.toReal_p'] at h
  have hr := D.rpow_defect_le q ht (inv_nonneg.2 D.p'_pos.le)
  have hpos := D.rpow_Dq_pos q p⁻¹
  have hpos' := D.rpow_Dq_pos q p'⁻¹
  have ha := D.a_pos q
  have hσ := D.σ_pos
  have hsum : D.Dq q ^ p⁻¹ * D.Dq q ^ p'⁻¹ = D.a q * D.a q := by
    rw [← Real.rpow_add (D.Dq_pos q), D.inv_add_inv, Real.rpow_one, Dq, pow_two]
  have e : D.M * (D.η q)⁻¹ * D.Dq q ^ p'⁻¹ = D.M * D.a q / D.σ := by
    unfold η
    rw [inv_div, mul_assoc, div_mul_eq_mul_div, hsum]
    field_simp
  calc _ ≤ _ := h
    _ ≤ D.M * (D.η q)⁻¹ * D.Dq q ^ p'⁻¹ := by
        gcongr; exact (mul_pos D.M_pos (inv_pos.2 (D.η_pos q))).le
    _ = _ := e

/-- (2.4c): `‖u_{q+1}(t) − u_q(t)‖_{W^{1,p̃}} ≤ a_{q+1}` for every `p̃ ≤ p̃_q`. -/
theorem w1pNorm_u_succ_sub_le (q : ℕ) {pt : ℝ≥0∞} (hpt : pt ≤ ENNReal.ofReal (ptq n p q)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    w1pNorm pt (fun x => (D.sq (q + 1)).u t x - (D.sq q).u t x) ≤ D.a (q + 1) := by
  have h := (D.sq_succ_spec q).w_le t ht
  have hv : ContDiff ℝ ∞ fun x => (D.sq (q + 1)).u t x - (D.sq q).u t x :=
    ((D.sq (q + 1)).u_smooth.contDiff_slice t).sub ((D.sq q).u_smooth.contDiff_slice t)
  have hper : IsPeriodic fun x => (D.sq (q + 1)).u t x - (D.sq q).u t x :=
    ((D.sq (q + 1)).u_smooth.periodic t).sub ((D.sq q).u_smooth.periodic t)
  exact ((w1pNorm_mono_exponent hpt hv hper).trans h).trans (D.Dq_succ_le_a q)

/-- (2.4e): at the times where `R₀(t) = 0` the whole sequence is `(ρ₀(t), u₀(t), 0)`. -/
theorem eq_of_R₀_eq_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hR : D.s₀.R t = 0) (q : ℕ) :
    (D.sq q).ρ t = D.s₀.ρ t ∧ (D.sq q).u t = D.s₀.u t ∧ (D.sq q).R t = 0 := by
  induction q with
  | zero => exact ⟨rfl, rfl, hR⟩
  | succ q ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have sp := D.sq_succ_spec q
    exact ⟨(sp.ρ_eq t ht h3).trans h1, (sp.u_eq t ht h3).trans h2, sp.R_eq t ht h3⟩

/-! ### Summability of `a` -/

theorem sum_a_succ_le (N : ℕ) : ∑ q ∈ Finset.range N, D.a (q + 1) ≤ 1 := by
  have : ∀ q, D.a (q + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q := fun q => by
    rw [a_succ, dyad, pow_succ]; ring
  simp_rw [this]
  rw [← Finset.mul_sum]
  linarith [sum_geometric_two_le N]

/-- `∑_{q < N} a_q ≤ K + 2`. -/
theorem sum_a_le (N : ℕ) : ∑ q ∈ Finset.range N, D.a q ≤ D.K + 2 := by
  cases N with
  | zero => simp; linarith [D.K_nonneg]
  | succ N =>
    rw [Finset.sum_range_succ', a_zero]
    linarith [D.sum_a_succ_le N]

theorem summable_a : Summable D.a := by
  rw [← summable_nat_add_iff 1]
  have : (fun q => D.a (q + 1)) = fun q => (1 / 2 : ℝ) ^ (q + 1) := funext fun q => rfl
  rw [this]
  exact (summable_nat_add_iff 1).2 summable_geometric_two

theorem tendsto_a : Tendsto D.a atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_dyad.comp (tendsto_add_atTop_nat 1)

theorem tendsto_Dq : Tendsto D.Dq atTop (𝓝 0) := by
  have := D.tendsto_a.pow 2
  rw [zero_pow two_ne_zero] at this
  exact this

end IterationData

end ConvexIntegration.ModenaSattig
