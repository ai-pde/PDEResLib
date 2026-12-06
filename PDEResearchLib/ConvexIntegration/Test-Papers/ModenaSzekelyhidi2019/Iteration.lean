import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Step
import PDEResearchLib.ConvexIntegration.Library.Scheme.Iteration

/-!
# Non-renormalized solutions, II: the iteration

The proof of Theorem 1.2 of Modena–Székelyhidi (2019) assuming Proposition 4.1 (Section 4):
starting from a classical solution `s₀ = (ρ₀, u₀, R₀)` of the continuity-defect equation,
Proposition 4.1 is applied recursively with

* Sobolev exponents `p_q = (d − 1) − 1/(q + 1) ↑ d − 1`,
* defect sizes `δ_q = a_{q+1}² = 4^{-(q+1)}`, so that `∑ δ_q^{1/2} = ∑ 2^{-(q+1)} = 1 < ∞`,
* `η_q = σ / a_q` with `a_0 = K + 1`, `K ≥ max_t ‖R₀(t)‖_{L¹}` (the paper's
  `η_q = σ δ_{q−1}^{−1/2}`, `δ_{−1} = max_t ‖R₀(t)‖_{L¹}`; we use `a_0 = K + 1` instead of `√K` so
  that `a_0² ≥ K` without square roots),

packaged in `NonRenormalized.IterationData`. This file defines the sequence `sq q = (ρ_q, u_q, R_q)`
and proves the estimates (40)–(42) in the form used for the limits:

* `defect_le`: `‖R_q(t)‖_{L¹} ≤ a_q²` on `[0,1]`;
* `eLpNorm_ρ_succ_sub_le`: `‖ρ_{q+1}(t) − ρ_q(t)‖_{L¹} ≤ M σ a_q` (41);
* `norm_u_succ_sub_le`: `‖u_{q+1}(t) − u_q(t)‖_{C⁰} ≤ M a_q / σ`;
* `w1pNorm_u_succ_sub_le`: `‖u_{q+1}(t) − u_q(t)‖_{W^{1,p}} ≤ a_{q+1}` for `p ≤ p_q`;
* `eq_of_R₀_eq_zero`: the sequence is constant at the times where `R₀(t) = 0` (42);
* `sum_a_le`, `summable_a`: `∑_q a_q ≤ K + 2` (the sums (43), (44)).

The dyadic scale `dyad q = 2^{-q}` is the one of `Scheme/Iteration.lean`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

/-! ### The Sobolev exponents `p_q = (d − 1) − 1/(q+1) ↑ d − 1` -/

/-- `p_q = n − 1/(q+1)` (here `d − 1 = n`). -/
noncomputable def pq (n q : ℕ) : ℝ := n - 1 / ((q : ℝ) + 1)

theorem one_le_pq {n : ℕ} (hn : 2 ≤ n) (q : ℕ) : 1 ≤ pq n q := by
  unfold pq
  have h1 : (1 : ℝ) / ((q : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(q.cast_nonneg : (0 : ℝ) ≤ q)]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem pq_lt (n q : ℕ) : pq n q < n := by
  unfold pq
  have : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
  linarith

/-- Every `p < d − 1` is eventually below `p_q`. -/
theorem exists_le_pq {n : ℕ} {p : ℝ} (hp : p < n) : ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → p ≤ pq n q := by
  obtain ⟨q₀, hq₀⟩ := exists_nat_one_div_lt (sub_pos.2 hp)
  refine ⟨q₀, fun q hq => ?_⟩
  unfold pq
  have h : (1 : ℝ) / ((q : ℝ) + 1) ≤ 1 / ((q₀ : ℝ) + 1) := by
    gcongr
  linarith

/-- The data of one run of the iteration on `𝕋^{n+1}`: Proposition 4.1 (constant `M`), the free
parameter `σ > 0`, a bound `K` on the initial defect and the initial state. -/
structure IterationData (n : ℕ) where
  hn : 2 ≤ n
  /-- the constant of Proposition 4.1 -/
  M : ℝ
  M_pos : 0 < M
  /-- Proposition 4.1 for every `p ∈ [1, d − 1)` -/
  step : ∀ p : ℝ, 1 ≤ p → p < n → HasStep (Fin (n + 1)) (ENNReal.ofReal p) M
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

variable {n : ℕ} (D : IterationData n)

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

/-- The defect bound `δ_{q-1} = a_q²` at stage `q`. -/
noncomputable def Dq (q : ℕ) : ℝ := D.a q ^ 2

theorem Dq_pos (q : ℕ) : 0 < D.Dq q := pow_pos (D.a_pos q) 2

theorem K_le_Dq_zero : D.K ≤ D.Dq 0 := by
  unfold Dq; simp only [a_zero]; nlinarith [D.K_nonneg]

theorem Dq_succ_le_a (q : ℕ) : D.Dq (q + 1) ≤ D.a (q + 1) := by
  unfold Dq
  have h0 := D.a_pos (q + 1)
  have h1 := D.a_succ_le_one q
  nlinarith

/-- `η_q = σ / a_q`. -/
noncomputable def η (q : ℕ) : ℝ := D.σ / D.a q

theorem η_pos (q : ℕ) : 0 < D.η q := div_pos D.σ_pos (D.a_pos q)

/-! ### The sequence -/

/-- One step of the iteration: Proposition 4.1 with `p = p_q`, `η = η_q`, `δ = a_{q+1}²`. -/
noncomputable def next (q : ℕ) (s : ClassicalDefect (Fin (n + 1))) : ClassicalDefect (Fin (n + 1)) :=
  Classical.choose (D.step (pq n q) (one_le_pq D.hn q) (pq_lt n q) (D.η_pos q) (D.Dq_pos (q + 1)) s)

theorem next_spec (q : ℕ) (s : ClassicalDefect (Fin (n + 1))) :
    StepEstimates (ENNReal.ofReal (pq n q)) D.M (D.η q) (D.Dq (q + 1)) s (D.next q s) :=
  Classical.choose_spec (D.step (pq n q) (one_le_pq D.hn q) (pq_lt n q) (D.η_pos q) (D.Dq_pos (q + 1)) s)

/-- The iteration `s_0 = s₀`, `s_{q+1} = next q s_q`. -/
noncomputable def sq : ℕ → ClassicalDefect (Fin (n + 1))
  | 0 => D.s₀
  | q + 1 => D.next q (sq q)

@[simp] theorem sq_zero : D.sq 0 = D.s₀ := rfl

theorem sq_succ_spec (q : ℕ) :
    StepEstimates (ENNReal.ofReal (pq n q)) D.M (D.η q) (D.Dq (q + 1)) (D.sq q) (D.sq (q + 1)) :=
  D.next_spec q _

/-! ### The estimates (40)–(42) -/

/-- `‖R_q(t)‖_{L¹} ≤ a_q²` on `[0, 1]`. -/
theorem defect_le (q : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (eLpNorm ((D.sq q).R t) 1 (vol (Fin (n + 1)))).toReal ≤ D.Dq q := by
  cases q with
  | zero => exact (D.R₀_le t ht).trans D.K_le_Dq_zero
  | succ q => exact (D.sq_succ_spec q).defect_le t ht

/-- (41): `‖ρ_{q+1}(t) − ρ_q(t)‖_{L¹} ≤ M σ a_q`. -/
theorem eLpNorm_ρ_succ_sub_le (q : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (eLpNorm (fun x => (D.sq (q + 1)).ρ t x - (D.sq q).ρ t x) 1 (vol (Fin (n + 1)))).toReal
      ≤ D.M * D.σ * D.a q := by
  have h := (D.sq_succ_spec q).ρ_le t ht
  have hd := D.defect_le q ht
  have ha := D.a_pos q
  have hη : D.M * D.η q * D.Dq q = D.M * D.σ * D.a q := by
    unfold η Dq
    have : D.σ / D.a q * D.a q ^ 2 = D.σ * D.a q := by
      rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    rw [mul_assoc, this, mul_assoc]
  calc _ ≤ D.M * D.η q * (eLpNorm ((D.sq q).R t) 1 (vol (Fin (n + 1)))).toReal := h
    _ ≤ D.M * D.η q * D.Dq q := by
        gcongr; exact (mul_pos D.M_pos (D.η_pos q)).le
    _ = _ := hη

/-- `‖u_{q+1}(t) − u_q(t)‖_{C⁰} ≤ M a_q / σ`. -/
theorem norm_u_succ_sub_le (q : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) :
    ‖(D.sq (q + 1)).u t x - (D.sq q).u t x‖ ≤ D.M * D.a q / D.σ := by
  have h := (D.sq_succ_spec q).u_le t ht x
  have ha := D.a_pos q
  have hσ := D.σ_pos
  have e : D.M * (D.η q)⁻¹ = D.M * D.a q / D.σ := by unfold η; field_simp
  rwa [e] at h

/-- `‖u_{q+1}(t) − u_q(t)‖_{W^{1,p}} ≤ a_{q+1}` for every `p ≤ p_q`. -/
theorem w1pNorm_u_succ_sub_le (q : ℕ) {p : ℝ≥0∞} (hp : p ≤ ENNReal.ofReal (pq n q)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    w1pNorm p (fun x => (D.sq (q + 1)).u t x - (D.sq q).u t x) ≤ D.a (q + 1) := by
  have h := (D.sq_succ_spec q).w_le t ht
  have hv : ContDiff ℝ ∞ fun x => (D.sq (q + 1)).u t x - (D.sq q).u t x :=
    ((D.sq (q + 1)).u_smooth.contDiff_slice t).sub ((D.sq q).u_smooth.contDiff_slice t)
  have hper : IsPeriodic fun x => (D.sq (q + 1)).u t x - (D.sq q).u t x :=
    ((D.sq (q + 1)).u_smooth.periodic t).sub ((D.sq q).u_smooth.periodic t)
  exact ((w1pNorm_mono_exponent hp hv hper).trans h).trans (D.Dq_succ_le_a q)

/-- (42): at the times where `R₀(t) = 0` the whole sequence is `(ρ₀(t), u₀(t), 0)`. -/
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

end ConvexIntegration.NonRenormalized
