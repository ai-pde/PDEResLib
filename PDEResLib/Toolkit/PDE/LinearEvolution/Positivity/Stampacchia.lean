import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.EnergyEstimate
import PDEResLib.Toolkit.PDE.LinearEvolution.Positivity.ChainRule

/-!
# Positivity of regularized solutions: Stampacchia's method

Two layers.

**Abstract Stampacchia estimate** (any pivot space `H`). Let `u ∈ L²(0, T; V)` be a weak solution
of the regularized problem `∂ₜ u + S u + B(t) u + κ R u = F`, `u(0) = u₀`
(`LinearEvolutionData.IsViscousWeakSolution`, Gårding form bounded in time), `Φ : H → ℝ`
continuous and nonnegative, `N : V → V` continuous, `‖N v‖ ≤ C ‖v‖`, with
`Φ(ι v) + 2 ⟪ι (N v), y − ι v⟫ ≤ Φ(y)`. If

  `⟨u'(t), N u(t)⟩ ≤ β(t) Φ(ι u(t))`   for a.e. `t`

(`u' = LinearEvolutionData.viscousDeriv`), with `0 ≤ β ∈ L¹(0, T)`, then
`Φ(ũ(t)) ≤ Φ(u₀) e^{2 ∫₀ᵀ β}` on `[0, T]`
(`LinearEvolutionData.le_mul_exp_of_isViscousWeakSolution`): the chain rule inequality
`Positivity/ChainRule.lean` and Grönwall's inequality.

**Positivity** (`H = L²(ν)`, an arbitrary measure `ν`, weights absorbed in `ν`). Take
`Φ(y) = ‖min(y, 0)‖²` and `N` a **negative part on `V`** (`PDEResLib.NegPart`:
`ι (N v) = min(ι v, 0)`, `N` continuous with `‖N v‖ ≤ C ‖v‖`). The pointwise inequality follows
from

* the chain-rule identity of the skew form `σ(v₋, v) = σ(v₋, v₋)`, with quasi-skewness;
* off-diagonal positivity (first Beurling–Deny criterion) `b(t; v₊, v₋) ≥ 0`, `r(v₊, v₋) ≥ 0`,
  `v₊ = v − v₋`, with the Gårding and coercivity inequalities applied to `v₋`;
* a source nonnegative on negative parts, `⟨F(t), v₋⟩ ≤ 0`,

and `u₀ ≥ 0` gives `Φ(u₀) = 0`, so `ũ(t) ≥ 0` in `L²(ν)` for all `t ∈ [0, T]`
(`NegPart.nonneg_continuousRep_of_isViscousWeakSolution`).

## Main definitions

* `PDEResLib.NegPart ι`: a negative part on `V` compatible with `ι : V → L²(ν)`.

## Main results

* `PDEResLib.L2.norm_inf_zero_sq_add_two_mul_inner_le`: `Φ(y) = ‖min(y, 0)‖²` is convex with
  gradient `2 min(x, 0)`.
* `LinearEvolutionData.le_mul_exp_of_isViscousWeakSolution`: the abstract Stampacchia estimate.
* `NegPart.nonneg_continuousRep_of_isViscousWeakSolution`,
  `NegPart.ae_nonneg_of_isViscousWeakSolution`: positivity.
* `LinearEvolutionData.IsViscousWeakSolution.sub` (linearity) and
  `NegPart.ae_le_of_isViscousWeakSolution`: the comparison principle `u ≤ u'` for ordered data.

## Maximum principle

For the level-`k` truncation one takes `Φ(y) = ‖(y − k)₊‖²` and `N v = (v − k)₊` in the abstract
estimate; only the convexity inequality of `Φ` (pointwise as in
`L2.norm_inf_zero_sq_add_two_mul_inner_le`) and the pointwise inequality
`⟨u', (u − k)₊⟩ ≤ β ‖(u − k)₊‖²` have to be checked (the latter from the same three structural
hypotheses plus the action of the operators on the constant `k`), and `Φ(u₀) = 0` for `u₀ ≤ k`.
The limit step is `LinearEvolutionData.exists_weak_solution_ae_mem` with `K = {y ≤ k}`
(`Positivity/Limit.lean`).
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

open TimeDependent

/-! ### The negative part in `L²(ν)` -/

namespace L2

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- In `L²(ν)`, `⟪f, g⟫ ≤ 0` if `f ≤ 0 ≤ g`. -/
theorem inner_nonpos_of_nonpos_of_nonneg {f g : Lp ℝ 2 ν} (hf : f ≤ 0) (hg : 0 ≤ g) :
    ⟪f, g⟫ ≤ 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_nonpos_of_ae ?_
  have hf' : f ≤ᵐ[ν] (0 : Lp ℝ 2 ν) := (Lp.coeFn_le f 0).2 hf
  filter_upwards [hf', (Lp.coeFn_nonneg g).2 hg, Lp.coeFn_zero ℝ 2 ν] with a h1 h2 h3
  rw [h3] at h1
  simp only [Pi.zero_apply] at h1 h2 ⊢
  rw [real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
  exact mul_nonpos_of_nonneg_of_nonpos h2 h1

/-- In `L²(ν)`, the positive and negative parts are orthogonal: `⟪f ⊓ 0, f ⊔ 0⟫ = 0`. -/
theorem inner_inf_zero_sup_zero (f : Lp ℝ 2 ν) : ⟪f ⊓ 0, f ⊔ 0⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_inf f 0, Lp.coeFn_sup f 0, Lp.coeFn_zero ℝ 2 ν] with a h1 h2 h3
  rw [h1, h2]
  simp only [Pi.inf_apply, Pi.sup_apply, h3, Pi.zero_apply]
  rw [real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
  rcases le_total (f a) 0 with h | h
  · simp [h]
  · simp [h]

/-- `f − f ⊓ 0 = f ⊔ 0`. -/
theorem sub_inf_zero (f : Lp ℝ 2 ν) : f - f ⊓ 0 = f ⊔ 0 := by
  rw [sub_eq_iff_eq_add, add_comm, inf_add_sup, add_zero]

/-- The positive and negative parts are orthogonal, in the form
`⟪v − min(v, 0), min(v, 0)⟫ = 0` (off-diagonal positivity of the inner product of `L²(ν)`). -/
theorem inner_sub_inf_zero_inf_zero (v : Lp ℝ 2 ν) : ⟪v - v ⊓ 0, v ⊓ 0⟫ = 0 := by
  rw [sub_inf_zero, real_inner_comm, inner_inf_zero_sup_zero]

/-- **Convexity of `‖min(·, 0)‖²` in `L²(ν)`**, with gradient `2 min(x, 0)`:
`‖x ⊓ 0‖² + 2 ⟪x ⊓ 0, y − x⟫ ≤ ‖y ⊓ 0‖²`. -/
theorem norm_inf_zero_sq_add_two_mul_inner_le (x y : Lp ℝ 2 ν) :
    ‖x ⊓ 0‖ ^ 2 + 2 * ⟪x ⊓ 0, y - x⟫ ≤ ‖y ⊓ 0‖ ^ 2 := by
  -- `y − x = (y ⊓ 0 − x ⊓ 0) + (y ⊔ 0 − x ⊔ 0)`
  have hy : y = y ⊔ 0 + y ⊓ 0 := by rw [add_comm, inf_add_sup, add_zero]
  have hx : x = x ⊔ 0 + x ⊓ 0 := by rw [add_comm, inf_add_sup, add_zero]
  have e : y - x = (y ⊓ 0 - x ⊓ 0) + (y ⊔ 0 - x ⊔ 0) := by
    conv_lhs => rw [hy, hx]
    abel
  have h1 := inner_inf_zero_sup_zero x
  have h2 : ⟪x ⊓ 0, y ⊔ 0⟫ ≤ 0 := inner_nonpos_of_nonpos_of_nonneg inf_le_right le_sup_right
  have h3 : ‖y ⊓ 0‖ ^ 2 = ‖(y ⊓ 0 - x ⊓ 0) + x ⊓ 0‖ ^ 2 := by rw [sub_add_cancel]
  rw [h3, norm_add_sq_real, e, inner_add_right, inner_sub_right (x := x ⊓ 0) (y := y ⊔ 0),
    h1, real_inner_comm (y ⊓ 0 - x ⊓ 0)]
  nlinarith [sq_nonneg ‖y ⊓ 0 - x ⊓ 0‖]

/-- `‖f ⊓ 0‖ = 0` iff `f ≥ 0`. -/
theorem norm_inf_zero_eq_zero_iff (f : Lp ℝ 2 ν) : ‖f ⊓ 0‖ = 0 ↔ 0 ≤ f := by
  rw [norm_eq_zero, inf_eq_right]

end L2

namespace LinearEvolutionData

/-! ### The abstract Stampacchia estimate -/

section Abstract

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)
  {κ : ℝ} {r : V →L[ℝ] V →L[ℝ] ℝ} {u₀ : H} {F : ℝ → StrongDual ℝ W} {u : ℝ → V}

/-- **The abstract Stampacchia estimate** for the regularized problem. Let `b` be bounded in time,
`u ∈ L²(0, T; V)` a weak solution of `∂ₜ u + S u + B(t) u + κ R u = F`, `u(0) = u₀`,
`ũ = continuousRep` its continuous representative in `H`. Let `Φ : H → ℝ` be continuous and
nonnegative, and `N : V → V` continuous with `‖N v‖ ≤ C ‖v‖` and
`Φ(ι v) + 2 ⟪ι (N v), y − ι v⟫ ≤ Φ(y)`. If `⟨u'(t), N u(t)⟩ ≤ β(t) Φ(ι u(t))` for a.e. `t`,
`0 ≤ β ∈ L¹(0, T)`, then `Φ(ũ(t)) ≤ Φ(u₀) e^{2 ∫₀ᵀ β}` for `t ∈ [0, T]`. -/
theorem le_mul_exp_of_isViscousWeakSolution (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ) {M₀ : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀) (hsol : P.IsViscousWeakSolution κ r u₀ F u)
    {Φ : H → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ y, 0 ≤ Φ y) {N : V → V} (hN : Continuous N)
    {C : ℝ} (hNC : ∀ v, ‖N v‖ ≤ C * ‖v‖)
    (hsub : ∀ v y, Φ (P.ι v) + 2 * ⟪P.ι (N v), y - P.ι v⟫ ≤ Φ y) {β : ℝ → ℝ}
    (hβ : IntegrableOn β (Ioo 0 P.T)) (hβ0 : ∀ᵐ t ∂P.μ, 0 ≤ β t)
    (hineq : ∀ᵐ t ∂P.μ, P.viscousDeriv κ r F u t (N (u t)) ≤ β t * Φ (P.ι (u t)))
    {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    Φ (P.gelfand.continuousRep 0 P.T u t) ≤ Φ u₀ * Real.exp (2 * ∫ s in Ioo 0 P.T, β s) := by
  have hT := P.T_pos
  have hW := P.memW_of_isViscousWeakSolution hF hu hM hsol
  have hc := hW.continuousOn_continuousRep hT
  have hae := hW.continuousRep_ae_eq hT
  have h0 := P.continuousRep_zero_of_isViscousWeakSolution hF hu hM hsol
  set ũ := P.gelfand.continuousRep 0 P.T u
  set f : ℝ → ℝ := fun s ↦ Φ (ũ s) with hfdef
  have hf : ContinuousOn f (Icc 0 P.T) := hΦ.comp_continuousOn hc
  have hsub' : ∀ v y, Φ (P.gelfand.ι v) + 2 * ⟪P.gelfand.ι (N v), y - P.gelfand.ι v⟫ ≤ Φ y :=
    fun v y ↦ by simpa only [gelfand_ι] using hsub v y
  have hchain := fun τ (hτ : τ ∈ Icc 0 P.T) ↦
    hW.le_add_two_mul_integral_of_subgradient hT hΦ hN hNC hsub' hτ
  -- integrability
  have hz : MemLp (fun s ↦ N (u s)) 2 P.μ := MemLp.of_le_mul hu
    (hN.comp_aestronglyMeasurable hu.aestronglyMeasurable) (Eventually.of_forall fun s ↦ hNC (u s))
  have hwz : IntegrableOn (fun s ↦ P.viscousDeriv κ r F u s (N (u s))) (Ioo 0 P.T) :=
    ((P.memLp_viscousDeriv hF hu hM).norm.integrable_mul hz.norm).mono'
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
        (P.memLp_viscousDeriv hF hu hM).aestronglyMeasurable hz.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ContinuousLinearMap.le_opNorm _ _)
  have hβf : IntegrableOn (fun s ↦ β s * f s) (Ioo 0 P.T) :=
    hβ.mul_continuousOn_of_subset hf measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hii : ∀ {φ : ℝ → ℝ}, IntegrableOn φ (Ioo 0 P.T) → ∀ τ ∈ Icc 0 P.T,
      IntervalIntegrable φ volume 0 τ := fun hφ τ hτ ↦ by
    refine (IntegrableOn.mono_set ?_ (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hτ)).intervalIntegrable
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hφ
  -- the integral inequality
  have hG : ∀ τ ∈ Icc 0 P.T, f τ ≤ Φ u₀ + ∫ s in (0 : ℝ)..τ, 2 * β s * f s := by
    intro τ hτ
    have h1 : f τ ≤ Φ (ũ 0) + 2 * ∫ s in (0 : ℝ)..τ, P.viscousDeriv κ r F u s (N (u s)) :=
      hchain τ hτ
    rw [h0] at h1
    have h2 : ∫ s in (0 : ℝ)..τ, P.viscousDeriv κ r F u s (N (u s)) ≤
        ∫ s in (0 : ℝ)..τ, β s * f s := by
      refine intervalIntegral.integral_mono_ae_restrict hτ.1 (hii hwz τ hτ) (hii hβf τ hτ) ?_
      rw [← restrict_Ioo_eq_restrict_Icc]
      have hsubset : Ioo 0 τ ⊆ Ioo 0 P.T := Ioo_subset_Ioo le_rfl hτ.2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hineq,
        ae_restrict_of_ae_restrict_of_subset hsubset hae] with s hs1 hs2
      simp only [hfdef, hs2, gelfand_ι]
      exact hs1
    have e : ∫ s in (0 : ℝ)..τ, 2 * β s * f s = 2 * ∫ s in (0 : ℝ)..τ, β s * f s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [e]
    simp only [hfdef]
    linarith
  -- Grönwall
  have hβI : IntervalIntegrable β volume 0 P.T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hβ
  have hβ0' : ∀ᵐ s ∂volume.restrict (Icc 0 P.T), 0 ≤ 2 * β s := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hβ0.mono fun s hs ↦ by linarith
  have hgr := le_mul_exp_of_le_add_integral_mul_const (hβI.const_mul 2) hβ0'
    (((hii hβf P.T ⟨hT.le, le_rfl⟩).const_mul 2).congr fun s _ ↦ by ring) hG ht
  have hexp : ∫ s in (0 : ℝ)..t, 2 * β s ≤ 2 * ∫ s in Ioo 0 P.T, β s := by
    rw [intervalIntegral.integral_const_mul, ← intervalIntegral_eq_setIntegral_Ioo hT.le]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      ?_ hβI) zero_le_two
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact hβ0
  exact hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (hΦ0 u₀))

/-- The integrand of the weak form of the regularized problem is integrable for
`u ∈ L²(0, T; V)`: it is the pairing of `u(t)` with the adjoint image of the test. -/
theorem integrableOn_viscous_integrand (hu : MemLp u 2 P.μ) {h : ℝ → V}
    (hh : h ∈ TimeDependent.backwardTests V P.T) :
    IntegrableOn (fun t ↦ -⟪P.ι (u t), P.ι (deriv h t)⟫ - P.skewForm (h t) (P.ι (u t)) +
      P.gardingForm t (P.incVW (u t)) (h t) + κ * r (u t) (h t)) (Ioo 0 P.T) := by
  have hA := P.memLp_viscousAdjointDual κ r hh
  refine ((hA.norm.integrable_mul hu.norm).mono'
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂ hA.aestronglyMeasurable
    hu.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ContinuousLinearMap.le_opNorm _ _)).congr ?_
  exact Eventually.of_forall fun t ↦ by simp only [ContinuousLinearMap.id_apply,
    viscousAdjointDual_apply]

/-- **Linearity**: the difference of two weak solutions of the regularized problem is the weak
solution with the differences of the data. -/
theorem IsViscousWeakSolution.sub {u₀' : H} {F' : ℝ → StrongDual ℝ W} {u' : ℝ → V}
    (hF : MemLp F 2 P.μ) (hF' : MemLp F' 2 P.μ) (hu : MemLp u 2 P.μ) (hu' : MemLp u' 2 P.μ)
    (hsol : P.IsViscousWeakSolution κ r u₀ F u) (hsol' : P.IsViscousWeakSolution κ r u₀' F' u') :
    P.IsViscousWeakSolution κ r (u₀' - u₀) (F' - F) (u' - u) := by
  intro h hh
  have hc : Continuous h := (differentiable_of_mem_backwardTests hh).continuous
  have e : (∫ t in Ioo 0 P.T, (-⟪P.ι (u' t), P.ι (deriv h t)⟫ - P.skewForm (h t) (P.ι (u' t)) +
      P.gardingForm t (P.incVW (u' t)) (h t) + κ * r (u' t) (h t))) -
      ∫ t in Ioo 0 P.T, (-⟪P.ι (u t), P.ι (deriv h t)⟫ - P.skewForm (h t) (P.ι (u t)) +
        P.gardingForm t (P.incVW (u t)) (h t) + κ * r (u t) (h t)) =
      P.dataFunctional u₀' F' h - P.dataFunctional u₀ F h := by
    rw [hsol' h hh, hsol h hh]
  rw [← integral_sub (P.integrableOn_viscous_integrand hu' hh)
    (P.integrableOn_viscous_integrand hu hh)] at e
  have hd : P.dataFunctional (u₀' - u₀) (F' - F) h =
      P.dataFunctional u₀' F' h - P.dataFunctional u₀ F h := by
    simp only [dataFunctional, Pi.sub_apply, sub_apply, inner_sub_left]
    rw [integral_sub (P.integrable_source hF' hc) (P.integrable_source hF hc)]
    ring
  rw [hd, ← e]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply, map_sub, inner_sub_left, sub_apply]
  ring

end Abstract

end LinearEvolutionData

/-! ### Positivity in `L²(ν)` -/

section Positivity

variable {V W α : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [MeasurableSpace α] {ν : Measure α}

/-- **A negative part on `V` compatible with `ι : V → L²(ν)`**: a continuous map `v ↦ v₋` with
`ι (v₋) = min(ι v, 0)` and `‖v₋‖_V ≤ C ‖v‖_V` (the lattice property of `V`; e.g. `V = H¹`, where
`‖v₋‖ ≤ ‖v‖`). In the linear evolution setting `ι` is the inclusion of the regularized space into
the pivot space; truncated or projected problems share it. -/
structure NegPart (ι : V →L[ℝ] Lp ℝ 2 ν) where
  /-- The negative part `v ↦ v₋` on `V`. -/
  negPart : V → V
  /-- The negative part is continuous on `V`. -/
  continuous_negPart : Continuous negPart
  /-- The constant in `‖v₋‖_V ≤ C ‖v‖_V`. -/
  negPartConst : ℝ
  /-- The bound `‖v₋‖_V ≤ C ‖v‖_V`. -/
  norm_negPart_le : ∀ v, ‖negPart v‖ ≤ negPartConst * ‖v‖
  /-- In `L²`, the negative part is `min(ι v, 0)`. -/
  ι_negPart : ∀ v, ι (negPart v) = ι v ⊓ 0

namespace NegPart

open LinearEvolutionData

omit [CompleteSpace V] in
/-- `ι (v − v₋) = max(ι v, 0)`. -/
theorem ι_sub_negPart {ι : V →L[ℝ] Lp ℝ 2 ν} (n : NegPart ι) (v : V) :
    ι (v - n.negPart v) = ι v ⊔ 0 := by
  rw [map_sub, n.ι_negPart, L2.sub_inf_zero]

variable {P : LinearEvolutionData V W (Lp ℝ 2 ν)} (n : NegPart P.ι)
  {κ : ℝ} {r : V →L[ℝ] V →L[ℝ] ℝ} {u₀ : Lp ℝ 2 ν} {F : ℝ → StrongDual ℝ W} {u : ℝ → V}

/-- **The key pointwise inequality** `⟨u'(t), u₋(t)⟩ ≤ (a(t) + C_σ + κ C_r) ‖ι u₋(t)‖²` for the
time derivative `u' = viscousDeriv κ r F u` of a solution of the regularized problem, from the
chain-rule identity of `σ`, off-diagonal positivity of `b(t)` and `r`, the Gårding and coercivity
inequalities and the sign of `F`. -/
theorem viscousDeriv_negPart_le {Cr : ℝ} (hκ : 0 ≤ κ)
    (hrc : ∀ v, ‖v‖ ^ 2 - Cr * ‖P.ι v‖ ^ 2 ≤ r v v)
    (hskew : ∀ v, P.skewForm (n.negPart v) (P.ι v) =
      P.skewForm (n.negPart v) (P.ι (n.negPart v)))
    (hb : ∀ᵐ t ∂P.μ, ∀ v, 0 ≤ P.gardingForm t (P.incVW (v - n.negPart v)) (n.negPart v))
    (hr : ∀ v, 0 ≤ r (v - n.negPart v) (n.negPart v))
    (hF0 : ∀ᵐ t ∂P.μ, ∀ v, F t (P.incVW (n.negPart v)) ≤ 0) :
    ∀ᵐ t ∂P.μ, P.viscousDeriv κ r F u t (n.negPart (u t)) ≤
      (P.gardingCoeff t + P.skewConst + κ * Cr) * ‖P.ι (u t) ⊓ 0‖ ^ 2 := by
  filter_upwards [P.garding, hb, hF0] with t hg hbt hFt
  set v := u t
  set m := n.negPart v
  have hι : P.ι m = P.ι v ⊓ 0 := n.ι_negPart v
  rw [viscousDeriv_apply, ← hι]
  have hσ : P.skewForm m (P.ι v) ≤ P.skewConst * ‖P.ι m‖ ^ 2 := by
    rw [hskew v]
    exact (abs_le.1 (P.abs_skewForm_ι_self_le m)).2
  have hbsplit : P.gardingForm t (P.incVW v) m =
      P.gardingForm t (P.incVW (v - m)) m + P.gardingForm t (P.incVW m) m := by
    rw [← add_apply, ← map_add, ← map_add, sub_add_cancel]
  have hrsplit : r v m = r (v - m) m + r m m := by
    rw [← add_apply, ← map_add, sub_add_cancel]
  have hgm := hg m
  rw [← ι_apply] at hgm
  have h1 := hbt v
  have h2 := hr v
  have h3 := mul_le_mul_of_nonneg_left (hrc m) hκ
  have h4 := hFt v
  have h5 : 0 ≤ P.gardingConst * ‖P.incVW m‖ ^ 2 :=
    mul_nonneg P.gardingConst_pos.le (sq_nonneg _)
  have h6 : 0 ≤ κ * ‖m‖ ^ 2 := mul_nonneg hκ (sq_nonneg _)
  rw [hbsplit, hrsplit]
  nlinarith

/-- **Positivity of the regularized solutions** (weak maximum principle, Stampacchia's method),
`H = L²(ν)`. Let `b` be bounded in time, `κ ≥ 0`, `r(v, v) ≥ ‖v‖²_V − C_r ‖v‖²_H`, and assume

* `σ(v₋, v) = σ(v₋, v₋)` (chain rule for the skew form),
* `b(t; v₊, v₋) ≥ 0` for a.e. `t` and `r(v₊, v₋) ≥ 0`, `v₊ = v − v₋` (off-diagonal positivity),
* `⟨F(t), v₋⟩ ≤ 0` for a.e. `t` (nonnegative source), and `u₀ ≥ 0`.

Then a weak solution `u ∈ L²(0, T; V)` of the regularized problem has a nonnegative continuous
representative: `ũ(t) ≥ 0` in `L²(ν)` for every `t ∈ [0, T]`. -/
theorem nonneg_continuousRep_of_isViscousWeakSolution {Cr : ℝ} (hκ : 0 ≤ κ) (hCr : 0 ≤ Cr)
    (hrc : ∀ v, ‖v‖ ^ 2 - Cr * ‖P.ι v‖ ^ 2 ≤ r v v) (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ)
    {M₀ : ℝ} (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀)
    (hsol : P.IsViscousWeakSolution κ r u₀ F u)
    (hskew : ∀ v, P.skewForm (n.negPart v) (P.ι v) =
      P.skewForm (n.negPart v) (P.ι (n.negPart v)))
    (hb : ∀ᵐ t ∂P.μ, ∀ v, 0 ≤ P.gardingForm t (P.incVW (v - n.negPart v)) (n.negPart v))
    (hr : ∀ v, 0 ≤ r (v - n.negPart v) (n.negPart v))
    (hF0 : ∀ᵐ t ∂P.μ, ∀ v, F t (P.incVW (n.negPart v)) ≤ 0) (hu₀ : 0 ≤ u₀) {t : ℝ}
    (ht : t ∈ Icc 0 P.T) : 0 ≤ P.gelfand.continuousRep 0 P.T u t := by
  set β : ℝ → ℝ := fun s ↦ P.gardingCoeff s + P.skewConst + κ * Cr
  have hβ : IntegrableOn β (Ioo 0 P.T) :=
    (P.integrableOn_gardingCoeff.add (integrableOn_const (by simp))).add
      (integrableOn_const (by simp))
  have hβ0 : ∀ᵐ s ∂P.μ, 0 ≤ β s := P.gardingCoeff_nonneg.mono fun s hs ↦
    add_nonneg (add_nonneg hs P.skewConst_nonneg) (mul_nonneg hκ hCr)
  have hsub : ∀ v y, ‖P.ι v ⊓ 0‖ ^ 2 + 2 * ⟪P.ι (n.negPart v), y - P.ι v⟫ ≤ ‖y ⊓ 0‖ ^ 2 :=
    fun v y ↦ by
      rw [n.ι_negPart]
      exact L2.norm_inf_zero_sq_add_two_mul_inner_le _ _
  have hineq := n.viscousDeriv_negPart_le (u := u) hκ hrc hskew hb hr hF0
  have key := P.le_mul_exp_of_isViscousWeakSolution hF hu hM hsol
    (Φ := fun y ↦ ‖y ⊓ 0‖ ^ 2) ((continuous_id.inf continuous_const).norm.pow 2)
    (fun y ↦ sq_nonneg _) n.continuous_negPart n.norm_negPart_le hsub hβ hβ0 hineq ht
  have hu₀' : u₀ ⊓ 0 = 0 := inf_eq_right.2 hu₀
  simp only [hu₀', norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul] at key
  have hz : ‖P.gelfand.continuousRep 0 P.T u t ⊓ 0‖ = 0 :=
    pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm key (sq_nonneg _))
  exact (L2.norm_inf_zero_eq_zero_iff _).1 hz

/-- **Positivity of the regularized solutions, a.e. form**: under the hypotheses of
`nonneg_continuousRep_of_isViscousWeakSolution`, `ι u(t) ≥ 0` in `L²(ν)` for a.e. `t ∈ (0, T)`. -/
theorem ae_nonneg_of_isViscousWeakSolution {Cr : ℝ} (hκ : 0 ≤ κ) (hCr : 0 ≤ Cr)
    (hrc : ∀ v, ‖v‖ ^ 2 - Cr * ‖P.ι v‖ ^ 2 ≤ r v v) (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ)
    {M₀ : ℝ} (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀)
    (hsol : P.IsViscousWeakSolution κ r u₀ F u)
    (hskew : ∀ v, P.skewForm (n.negPart v) (P.ι v) =
      P.skewForm (n.negPart v) (P.ι (n.negPart v)))
    (hb : ∀ᵐ t ∂P.μ, ∀ v, 0 ≤ P.gardingForm t (P.incVW (v - n.negPart v)) (n.negPart v))
    (hr : ∀ v, 0 ≤ r (v - n.negPart v) (n.negPart v))
    (hF0 : ∀ᵐ t ∂P.μ, ∀ v, F t (P.incVW (n.negPart v)) ≤ 0) (hu₀ : 0 ≤ u₀) :
    ∀ᵐ t ∂P.μ, 0 ≤ P.ι (u t) := by
  have hW := P.memW_of_isViscousWeakSolution hF hu hM hsol
  filter_upwards [hW.continuousRep_ae_eq P.T_pos, ae_restrict_mem measurableSet_Ioo]
    with t ht htI
  have h := n.nonneg_continuousRep_of_isViscousWeakSolution hκ hCr hrc hF hu hM hsol hskew hb
    hr hF0 hu₀ (Ioo_subset_Icc_self htI)
  rwa [ht, gelfand_ι] at h

/-- **Comparison principle for the regularized problem**, `H = L²(ν)`: under the structural
hypotheses of `nonneg_continuousRep_of_isViscousWeakSolution`, if `u₀ ≤ u₀'` and `F ≤ F'` on
negative parts (`⟨F'(t), v₋⟩ ≤ ⟨F(t), v₋⟩`), the weak solutions satisfy `ι u(t) ≤ ι u'(t)` for
a.e. `t` (apply positivity to `u' − u`, by linearity). -/
theorem ae_le_of_isViscousWeakSolution {Cr : ℝ} (hκ : 0 ≤ κ) (hCr : 0 ≤ Cr)
    (hrc : ∀ v, ‖v‖ ^ 2 - Cr * ‖P.ι v‖ ^ 2 ≤ r v v) {u₀' : Lp ℝ 2 ν}
    {F' : ℝ → StrongDual ℝ W} {u' : ℝ → V} (hF : MemLp F 2 P.μ) (hF' : MemLp F' 2 P.μ)
    (hu : MemLp u 2 P.μ) (hu' : MemLp u' 2 P.μ) {M₀ : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀) (hsol : P.IsViscousWeakSolution κ r u₀ F u)
    (hsol' : P.IsViscousWeakSolution κ r u₀' F' u')
    (hskew : ∀ v, P.skewForm (n.negPart v) (P.ι v) =
      P.skewForm (n.negPart v) (P.ι (n.negPart v)))
    (hb : ∀ᵐ t ∂P.μ, ∀ v, 0 ≤ P.gardingForm t (P.incVW (v - n.negPart v)) (n.negPart v))
    (hr : ∀ v, 0 ≤ r (v - n.negPart v) (n.negPart v))
    (hFF : ∀ᵐ t ∂P.μ, ∀ v, F' t (P.incVW (n.negPart v)) ≤ F t (P.incVW (n.negPart v)))
    (hu₀ : u₀ ≤ u₀') : ∀ᵐ t ∂P.μ, P.ι (u t) ≤ P.ι (u' t) := by
  have h := n.ae_nonneg_of_isViscousWeakSolution hκ hCr hrc
    (MemLp.sub (E := StrongDual ℝ W) hF' hF) (hu'.sub hu) hM
    (IsViscousWeakSolution.sub P hF hF' hu hu' hsol hsol') hskew hb hr
    (hFF.mono fun t ht v ↦ by
      simp only [Pi.sub_apply, sub_apply]
      linarith [ht v]) (sub_nonneg.2 hu₀)
  filter_upwards [h] with t ht
  rw [Pi.sub_apply, map_sub] at ht
  exact sub_nonneg.1 ht

end NegPart

end Positivity

end PDEResLib
