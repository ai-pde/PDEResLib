import PDEResLib.Toolkit.MeasureTheory.Lp.WeightedLpApproximation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# Intersection of two polynomially weighted Lebesgue spaces
-/

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Multiplication of a real Schwartz function by the polynomial weight. -/
def weightedSchwartzCLM (w : ℝ) : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x ↦ bracket x ^ w)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `weightedSchwartzCLM w f x` equals `bracket x ^ w * f x`. -/
theorem weightedSchwartzCLM_apply (w : ℝ) (f : 𝓢(E, ℝ)) (x : E) :
    weightedSchwartzCLM w f x = bracket x ^ w * f x := by
  have hw : (fun x : E ↦ bracket x ^ w).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    exact Function.hasTemperateGrowth_one_add_norm_sq_rpow E _
  exact SchwartzMap.smulLeftCLM_apply_apply hw f x

/-- Real Schwartz functions in weighted Lᵖ, represented by multiplying by the weight
and using the ordinary Lᵖ space. -/
def weightedSchwartzToLp (w : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    𝓢(E, ℝ) →ₗ[ℝ] Lp ℝ p (volume : Measure E) :=
  ((SchwartzMap.toLpCLM ℝ ℝ p volume).comp (weightedSchwartzCLM w)).toLinearMap

/-- The underlying function of `weightedSchwartzToLp w p f` agrees with the map `fun x ↦ bracket
x ^ w * f x` almost everywhere with respect to `volume`. -/
theorem coeFn_weightedSchwartzToLp (w : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : 𝓢(E, ℝ)) :
    ⇑(weightedSchwartzToLp w p f) =ᵐ[volume] fun x ↦ bracket x ^ w * f x := by
  filter_upwards [(weightedSchwartzCLM w f).coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    volume] with x hx
  exact hx.trans (weightedSchwartzCLM_apply w f x)

/-- The norm of `weightedSchwartzToLp w p f` equals `(eLpNorm (fun x ↦ bracket x ^ w * f x) p
volume).toReal`. -/
theorem norm_weightedSchwartzToLp (w : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : 𝓢(E, ℝ)) :
    ‖weightedSchwartzToLp w p f‖ = (eLpNorm (fun x ↦ bracket x ^ w * f x) p volume).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_weightedSchwartzToLp w p f)]

/-- If `p ≠ ⊤`, then `weightedSchwartzToLp (E := E) w p` has dense range. -/
theorem denseRange_weightedSchwartzToLp (w : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (weightedSchwartzToLp (E := E) w p) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (μ := volume) hp).mono ?_
  rintro _ ⟨f, rfl⟩
  have he : weightedSchwartzCLM w (weightedSchwartzCLM (-w) f) = f := by
    ext x
    rw [weightedSchwartzCLM_apply, weightedSchwartzCLM_apply, ← mul_assoc,
      ← Real.rpow_add (bracket_pos x), add_neg_cancel, Real.rpow_zero, one_mul]
  refine ⟨weightedSchwartzCLM (-w) f, ?_⟩
  change (SchwartzMap.toLpCLM ℝ ℝ p volume) (weightedSchwartzCLM w
    (weightedSchwartzCLM (-w) f)) = _
  rw [he]

/-- The pair of weighted representatives in L¹ and L² of a single real function.
The space carries the sum of the two norms. -/
def weightedLpIntersection (E : Type*) [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (w₁ w₂ : ℝ) :
    Submodule ℝ (WithLp 1 (Lp ℝ 1 μ × Lp ℝ 2 μ)) where
  carrier := {g | ∀ᵐ x ∂μ, g.fst x = bracket x ^ w₁ * (g.snd x / bracket x ^ w₂)}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ),
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with x h₁ h₂
    change (0 : Lp ℝ 1 μ) x =
      bracket x ^ w₁ * ((0 : Lp ℝ 2 μ) x / bracket x ^ w₂)
    rw [h₁, h₂]
    simp
  add_mem' {g h} hg hh := by
    filter_upwards [hg, hh, Lp.coeFn_add g.fst h.fst, Lp.coeFn_add g.snd h.snd]
      with x hg hh h₁ h₂
    change (g.fst + h.fst) x = bracket x ^ w₁ * ((g.snd + h.snd) x / bracket x ^ w₂)
    rw [h₁, h₂]
    simp only [Pi.add_apply, add_div, mul_add, hg, hh]
  smul_mem' r g hg := by
    filter_upwards [hg, Lp.coeFn_smul r g.fst, Lp.coeFn_smul r g.snd] with x hg h₁ h₂
    change (r • g.fst) x = bracket x ^ w₁ * ((r • g.snd) x / bracket x ^ w₂)
    rw [h₁, h₂]
    simp only [Pi.smul_apply, smul_eq_mul, hg, mul_div_assoc]
    ring

/-- A function with both weighted norms defines an element of their intersection. -/
def weightedLpIntersectionOfMemLp (w₁ w₂ : ℝ) (f : E → ℝ)
    (h₁ : MemLp (fun x ↦ bracket x ^ w₁ * f x) 1 volume)
    (h₂ : MemLp (fun x ↦ bracket x ^ w₂ * f x) 2 volume) :
    weightedLpIntersection E volume w₁ w₂ :=
  ⟨WithLp.toLp 1 (h₁.toLp _, h₂.toLp _), by
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with x hx hy
    change h₁.toLp _ x = bracket x ^ w₁ * (h₂.toLp _ x / bracket x ^ w₂)
    rw [hx, hy, mul_comm (bracket x ^ w₂), mul_div_cancel_right₀ _ (bracket_rpow_pos x _).ne']⟩

/-- The norm in the weighted intersection space is the sum of the weighted $L^1$ norm at `w₁` and
weighted $L^2$ norm at `w₂`. -/
theorem norm_weightedLpIntersectionOfMemLp (w₁ w₂ : ℝ) (f : E → ℝ)
    (h₁ : MemLp (fun x ↦ bracket x ^ w₁ * f x) 1 volume)
    (h₂ : MemLp (fun x ↦ bracket x ^ w₂ * f x) 2 volume) :
    ‖weightedLpIntersectionOfMemLp w₁ w₂ f h₁ h₂‖ =
      (eLpNorm (fun x ↦ bracket x ^ w₁ * f x) 1 volume).toReal +
        (eLpNorm (fun x ↦ bracket x ^ w₂ * f x) 2 volume).toReal := by
  change ‖WithLp.toLp 1 (h₁.toLp _, h₂.toLp _)‖ = _
  rw [WithLp.prod_norm_eq_of_L1]
  change ‖h₁.toLp _‖ + ‖h₂.toLp _‖ = _
  rw [Lp.norm_toLp, Lp.norm_toLp]

/-- The canonical map of real Schwartz functions into the intersection. -/
def weightedSchwartzToIntersection (w₁ w₂ : ℝ) :
    𝓢(E, ℝ) →ₗ[ℝ] weightedLpIntersection E volume w₁ w₂ := by
  let L := (WithLp.linearEquiv 1 ℝ _).symm.toLinearMap.comp
    ((weightedSchwartzToLp (E := E) w₁ 1).prod (weightedSchwartzToLp (E := E) w₂ 2))
  refine L.codRestrict _ fun f ↦ ?_
  filter_upwards [coeFn_weightedSchwartzToLp w₁ 1 f,
    coeFn_weightedSchwartzToLp w₂ 2 f] with x hx hy
  change weightedSchwartzToLp w₁ 1 f x =
    bracket x ^ w₁ * (weightedSchwartzToLp w₂ 2 f x / bracket x ^ w₂)
  rw [hx, hy, mul_comm (bracket x ^ w₂), mul_div_cancel_right₀ _ (bracket_rpow_pos x _).ne']

/-- The norm of `weightedSchwartzToIntersection w₁ w₂ f` equals `(eLpNorm (fun x ↦ bracket x ^ w₁
* f x) 1 volume).toReal + (eLpNorm (fun x ↦ bracket x ^ w₂ * f x) 2 volume).toReal`. -/
theorem norm_weightedSchwartzToIntersection (w₁ w₂ : ℝ) (f : 𝓢(E, ℝ)) :
    ‖weightedSchwartzToIntersection w₁ w₂ f‖ =
      (eLpNorm (fun x ↦ bracket x ^ w₁ * f x) 1 volume).toReal +
        (eLpNorm (fun x ↦ bracket x ^ w₂ * f x) 2 volume).toReal := by
  change ‖WithLp.toLp 1 (weightedSchwartzToLp w₁ 1 f, weightedSchwartzToLp w₂ 2 f)‖ = _
  rw [WithLp.prod_norm_eq_of_L1]
  change ‖weightedSchwartzToLp w₁ 1 f‖ + ‖weightedSchwartzToLp w₂ 2 f‖ = _
  rw [norm_weightedSchwartzToLp, norm_weightedSchwartzToLp]

/-- Density in the intersection equipped with the sum norm. -/
theorem denseRange_weightedSchwartzToIntersection (w₁ w₂ : ℝ) :
    DenseRange (weightedSchwartzToIntersection (E := E) w₁ w₂) := by
  intro u
  let f (x : E) : ℝ := u.val.snd x / bracket x ^ w₂
  have hf : AEStronglyMeasurable f (volume : Measure E) := by
    let W : E → ℝ := fun x ↦ (bracket x ^ w₂)⁻¹
    have hW : Continuous W :=
      (continuous_bracket_rpow w₂).inv₀ fun x ↦ (bracket_rpow_pos x w₂).ne'
    have hmul : AEStronglyMeasurable ((u.val.snd : E → ℝ) * W) (volume : Measure E) :=
      (Lp.aestronglyMeasurable u.val.snd).mul hW.aestronglyMeasurable
    have he : f = (u.val.snd : E → ℝ) * W := funext fun x ↦ div_eq_mul_inv _ _
    exact he.symm ▸ hmul
  have he₁ : (fun x ↦ bracket x ^ w₁ * f x) =ᵐ[volume] u.val.fst := by
    have hu : (u.val.fst : E → ℝ) =ᵐ[volume] fun x ↦ bracket x ^ w₁ * f x := u.property
    exact hu.symm
  have he₂ : (fun x ↦ bracket x ^ w₂ * f x) =ᵐ[volume] u.val.snd := ae_of_all _ fun x ↦ by
    dsimp only [f]
    rw [mul_div_left_comm, div_self (bracket_rpow_pos x _).ne', mul_one]
  have h₁ := MemLp.ae_eq he₁.symm (Lp.memLp u.val.fst)
  have h₂ := MemLp.ae_eq he₂.symm (Lp.memLp u.val.snd)
  refine (Metric.mem_closure_iff).2 fun ε hε ↦ ?_
  obtain ⟨g, -, hg₁, hg₂⟩ := exists_schwartz_weighted_one_two_sub_lt
    (fun x ↦ bracket x ^ w₁) (fun x ↦ bracket x ^ w₂) (continuous_bracket_rpow _)
    (continuous_bracket_rpow _) (fun x ↦ bracket_rpow_pos x _) f hf h₁ h₂
    (show 0 < ε / 2 by positivity)
  refine ⟨weightedSchwartzToIntersection w₁ w₂ g, ⟨g, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, norm_sub_rev]
  change ‖u.val - WithLp.toLp 1 (weightedSchwartzToLp w₁ 1 g,
    weightedSchwartzToLp w₂ 2 g)‖ < ε
  rw [WithLp.prod_norm_eq_of_L1]
  change ‖u.val.fst - weightedSchwartzToLp w₁ 1 g‖ +
    ‖u.val.snd - weightedSchwartzToLp w₂ 2 g‖ < ε
  have hb (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℝ) (v : Lp ℝ p (volume : Measure E))
      (he : (fun x ↦ bracket x ^ w * f x) =ᵐ[volume] v)
      (h : eLpNorm (fun x ↦ bracket x ^ w * (f x - g x)) p volume < ENNReal.ofReal (ε / 2)) :
      ‖v - weightedSchwartzToLp w p g‖ < ε / 2 := by
    rw [Lp.norm_def]
    apply ENNReal.toReal_lt_of_lt_ofReal
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans_lt h
    filter_upwards [he, coeFn_weightedSchwartzToLp w p g,
      Lp.coeFn_sub v (weightedSchwartzToLp w p g)] with x hx hy hz
    simp only [hz, Pi.sub_apply, ← hx, hy, mul_sub]
  linarith [hb 1 w₁ u.val.fst he₁ hg₁, hb 2 w₂ u.val.snd he₂ hg₂]

end PDEResLib
