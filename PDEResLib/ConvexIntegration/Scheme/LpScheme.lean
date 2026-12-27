import PDEResLib.ConvexIntegration.Scheme.StepEstimatesLp
import PDEResLib.ConvexIntegration.Transport.LpContinuity

/-!
# The concrete step estimates as an abstract scheme

The abstract convex-integration scheme `ConvexIntegration.Scheme` (file `Scheme/Iteration.lean`)
observes its states through maps into normed spaces. Here we instantiate it with

* states `ClassicalDefect ι`: classical solutions `(ρ, u, R)` of the continuity-defect equation;
* `X = L^p(𝕋^ι)`, `Y = L^{p'}(𝕋^ι; ℝ^ι)` and `Z = L^{p̃}(𝕋^ι; ℝ^ι) × (L^{p̃}(𝕋^ι; ℝ^ι))^ι`
  (the field together with its partial derivatives, i.e. `W^{1,p̃}`), via `IsSmoothPeriodic.toLp`;
* the defect size `‖R(t)‖_{L¹}`,

and show that the concrete Proposition 3.1 (`HasStepLp`, as proved in
`ModenaSzekelyhidi/MainProposition.lean`) yields the abstract hypothesis `Scheme.HasStep`
(`hasStep_of_hasStepLp`). The iteration and its limits are then provided by `Scheme/Iteration.lean`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A classical solution of the continuity-defect equation, as a state of the scheme. -/
structure ClassicalDefect (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- the density -/
  ρ : ℝ → (ι → ℝ) → ℝ
  /-- the field -/
  u : ℝ → (ι → ℝ) → ι → ℝ
  /-- the defect field -/
  R : ℝ → (ι → ℝ) → ι → ℝ
  /-- the equation -/
  sol : IsClassicalDefectSolution ρ u R

namespace ClassicalDefect

variable (s : ClassicalDefect ι)

/-- `s.ρ` is smooth and periodic. -/
theorem ρ_smooth : IsSmoothPeriodic s.ρ := s.sol.ρ_smooth
/-- `s.u` is smooth and periodic. -/
theorem u_smooth : IsSmoothPeriodic s.u := s.sol.u_smooth
/-- `s.R` is smooth and periodic. -/
theorem R_smooth : IsSmoothPeriodic s.R := s.sol.R_smooth
/-- `fun t x => pd i (s.u t) x` is smooth and periodic. -/
theorem pd_u_smooth (i : ι) : IsSmoothPeriodic fun t x => pd i (s.u t) x := s.u_smooth.pd i

end ClassicalDefect

/-- The target space of the `W^{1,p̃}` observable: `L^{p̃} × (L^{p̃})^ι`. -/
abbrev W1pSpace (ι : Type*) [Fintype ι] (pt : ℝ≥0∞) : Type _ :=
  Lp (ι → ℝ) pt (vol ι) × (ι → Lp (ι → ℝ) pt (vol ι))

section scheme

variable (p p' pt : ℝ≥0∞)

/-- The `W^{1,p̃}` observable of a state: `(u(t), (∂ᵢ u(t))ᵢ)` in `L^{p̃}`. -/
noncomputable def ClassicalDefect.w (s : ClassicalDefect ι) (t : ℝ) : W1pSpace ι pt :=
  (s.u_smooth.toLp pt t, fun i => (s.pd_u_smooth i).toLp pt t)

variable [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ pt)]

/-- `q` is nonzero. -/
theorem ENNReal.ne_zero_of_fact_one_le {q : ℝ≥0∞} [Fact (1 ≤ q)] : q ≠ 0 :=
  (one_pos.trans_le (Fact.out : 1 ≤ q)).ne'

/-- The abstract scheme attached to the exponents `p, p', p̃` and the constant `M`:
densities in `L^p`, fields in `L^{p'}` and in `W^{1,p̃}`, defect size `‖R(t)‖_{L¹}`,
exponents `a = 1/p`, `b = 1/p'`. -/
noncomputable def lpScheme {M : ℝ} (hM : 0 < M) (hp : p ≠ ∞) (hp' : p' ≠ ∞) :
    Scheme (ClassicalDefect ι) (Lp ℝ p (vol ι)) (Lp (ι → ℝ) p' (vol ι)) (W1pSpace ι pt) where
  ρ s t := s.ρ_smooth.toLp p t
  u s t := s.u_smooth.toLp p' t
  w s t := s.w pt t
  defect s t := (eLpNorm (s.R t) 1 (vol ι)).toReal
  defect_nonneg _ _ := ENNReal.toReal_nonneg
  M := M
  M_pos := hM
  a := p.toReal⁻¹
  a_pos := inv_pos.2 (ENNReal.toReal_pos ENNReal.ne_zero_of_fact_one_le hp)
  b := p'.toReal⁻¹
  b_pos := inv_pos.2 (ENNReal.toReal_pos ENNReal.ne_zero_of_fact_one_le hp')

variable {p p' pt}

/-- Assume `0 < M`, `p ≠ ∞`, and `p' ≠ ∞`. Then `(lpScheme p p' pt hM hp hp').ρ s t` equals
`s.ρ_smooth.toLp p t`. -/
@[simp] theorem lpScheme_ρ {M : ℝ} (hM : 0 < M) (hp : p ≠ ∞) (hp' : p' ≠ ∞)
    (s : ClassicalDefect ι) (t : ℝ) :
    (lpScheme p p' pt hM hp hp').ρ s t = s.ρ_smooth.toLp p t := rfl

/-- Assume `0 < M`, `p ≠ ∞`, and `p' ≠ ∞`. Then `(lpScheme p p' pt hM hp hp').u s t` equals
`s.u_smooth.toLp p' t`. -/
@[simp] theorem lpScheme_u {M : ℝ} (hM : 0 < M) (hp : p ≠ ∞) (hp' : p' ≠ ∞)
    (s : ClassicalDefect ι) (t : ℝ) :
    (lpScheme p p' pt hM hp hp').u s t = s.u_smooth.toLp p' t := rfl

/-- Assume `0 < M`, `p ≠ ∞`, and `p' ≠ ∞`. Then `(lpScheme p p' pt hM hp hp').w s t` equals `s.w
pt t`. -/
@[simp] theorem lpScheme_w {M : ℝ} (hM : 0 < M) (hp : p ≠ ∞) (hp' : p' ≠ ∞)
    (s : ClassicalDefect ι) (t : ℝ) :
    (lpScheme p p' pt hM hp hp').w s t = s.w pt t := rfl

/-- Assume `0 < M`, `p ≠ ∞`, and `p' ≠ ∞`. Then `(lpScheme p p' pt hM hp hp').defect s t` equals
`(eLpNorm (s.R t) 1 (vol ι)).toReal`. -/
@[simp] theorem lpScheme_defect {M : ℝ} (hM : 0 < M) (hp : p ≠ ∞) (hp' : p' ≠ ∞)
    (s : ClassicalDefect ι) (t : ℝ) :
    (lpScheme p p' pt hM hp hp').defect s t = (eLpNorm (s.R t) 1 (vol ι)).toReal := rfl

/-- Assume `0 < M`, `p ≠ ∞`, and `p' ≠ ∞`. Then `(lpScheme (ι := ι) p p' pt hM hp hp').M` equals
`M`. -/
@[simp] theorem lpScheme_M {M : ℝ} (hM : 0 < M) (hp : p ≠ ∞) (hp' : p' ≠ ∞) :
    (lpScheme (ι := ι) p p' pt hM hp hp').M = M := rfl

/-- Assume `0 < M`, `p ≠ ∞`, and `p' ≠ ∞`. Then `(lpScheme (ι := ι) p p' pt hM hp hp').a` equals
`p.toReal⁻¹`. -/
@[simp] theorem lpScheme_a {M : ℝ} (hM : 0 < M) (hp : p ≠ ∞) (hp' : p' ≠ ∞) :
    (lpScheme (ι := ι) p p' pt hM hp hp').a = p.toReal⁻¹ := rfl

/-- Assume `0 < M`, `p ≠ ∞`, and `p' ≠ ∞`. Then `(lpScheme (ι := ι) p p' pt hM hp hp').b` equals
`p'.toReal⁻¹`. -/
@[simp] theorem lpScheme_b {M : ℝ} (hM : 0 < M) (hp : p ≠ ∞) (hp' : p' ≠ ∞) :
    (lpScheme (ι := ι) p p' pt hM hp hp').b = p'.toReal⁻¹ := rfl

omit [Fact (1 ≤ pt)] in
/-- The `W^{1,p̃}` observable is determined by the values of `u(t)`. -/
theorem ClassicalDefect.w_congr {s₀ s₁ : ClassicalDefect ι} {t : ℝ} (h : s₁.u t = s₀.u t) :
    s₁.w pt t = s₀.w pt t := by
  unfold ClassicalDefect.w
  refine Prod.ext (s₁.u_smooth.toLp_congr pt s₀.u_smooth h) (funext fun i => ?_)
  exact (s₁.pd_u_smooth i).toLp_congr pt (s₀.pd_u_smooth i) (by simp only [h])

/-- `‖w(s₁)(t) − w(s₀)(t)‖ ≤ ‖u₁(t) − u₀(t)‖_{W^{1,p̃}}`. -/
theorem ClassicalDefect.norm_w_sub_le (s₀ s₁ : ClassicalDefect ι) (t : ℝ) :
    ‖s₁.w pt t - s₀.w pt t‖ ≤ w1pNorm pt fun x => s₁.u t x - s₀.u t x := by
  have hw := w1pNorm_nonneg pt fun x => s₁.u t x - s₀.u t x
  have hc : ContDiff ℝ 1 (fun x => s₁.u t x - s₀.u t x) :=
    ((s₁.u_smooth.contDiff_slice t).sub (s₀.u_smooth.contDiff_slice t)).of_le (by simp)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Prod.fst_sub, ClassicalDefect.w, ClassicalDefect.w, s₁.u_smooth.norm_toLp_sub pt s₀.u_smooth]
    rw [← PDEResLib.eLpNormWithoutMeasurability_eq hc.continuous.aestronglyMeasurable]
    exact toReal_eLpNorm_le_w1pNorm pt _
  · rw [Prod.snd_sub, pi_norm_le_iff_of_nonneg hw]
    intro i
    rw [ClassicalDefect.w, ClassicalDefect.w, Pi.sub_apply,
      (s₁.pd_u_smooth i).norm_toLp_sub pt (s₀.pd_u_smooth i)]
    have hd : (fun x => pd i (s₁.u t) x - pd i (s₀.u t) x)
        = pd i fun x => s₁.u t x - s₀.u t x := by
      have h := pd_sub ((s₁.u_smooth.contDiff_slice t).differentiable (by simp))
        ((s₀.u_smooth.contDiff_slice t).differentiable (by simp)) i
      funext x
      have := congrFun h x
      simp only [Pi.sub_apply] at this
      exact this.symm
    rw [hd, ← PDEResLib.eLpNormWithoutMeasurability_eq
      (continuous_pd hc le_rfl i).aestronglyMeasurable]
    exact toReal_eLpNorm_pd_le_w1pNorm pt _ i

/-- **Proposition 3.1 ⇒ abstract step**: the concrete step estimates `HasStepLp` give the
hypothesis `Scheme.HasStep` of the abstract iteration. -/
theorem hasStep_of_hasStepLp {M : ℝ} (hM : 0 < M) (hp : p ≠ ∞) (hp' : p' ≠ ∞)
    (h : HasStepLp ι p p' pt M) : (lpScheme (ι := ι) p p' pt hM hp hp').HasStep := by
  intro η δ σ hη hδ hσ s₀
  obtain ⟨ρ₁, u₁, R₁, sol, est⟩ := h hη hδ hσ s₀.ρ s₀.u s₀.R s₀.sol
  set s₁ : ClassicalDefect ι := ⟨ρ₁, u₁, R₁, sol⟩ with hs₁
  have hR (s : ClassicalDefect ι) (t : ℝ) :
      PDEResLib.eLpNormWithoutMeasurability (s.R t) 1 (vol ι) =
        eLpNorm (s.R t) 1 (vol ι) :=
    PDEResLib.eLpNormWithoutMeasurability_eq (s.R_smooth.continuous_slice t).aestronglyMeasurable
  refine ⟨s₁, ?_⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [lpScheme_ρ, lpScheme_ρ, s₁.ρ_smooth.norm_toLp_sub p s₀.ρ_smooth]
    have he := est.ρ_le t ht
    change _ ≤ M * _ * (PDEResLib.eLpNormWithoutMeasurability (s₀.R t) 1 (vol ι)).toReal ^ _ at he
    have hm : AEStronglyMeasurable (fun x => s₁.ρ t x - s₀.ρ t x) (vol ι) :=
      ((s₁.ρ_smooth.continuous_slice t).sub (s₀.ρ_smooth.continuous_slice t)).aestronglyMeasurable
    rw [PDEResLib.eLpNormWithoutMeasurability_eq hm, hR s₀ t] at he
    exact he
  · exact s₁.ρ_smooth.toLp_congr p s₀.ρ_smooth (est.ρ_eq t ht)
  · rw [lpScheme_u, lpScheme_u, s₁.u_smooth.norm_toLp_sub p' s₀.u_smooth]
    have he := est.u_le t ht
    change _ ≤ M * _ * (PDEResLib.eLpNormWithoutMeasurability (s₀.R t) 1 (vol ι)).toReal ^ _ at he
    have hm : AEStronglyMeasurable (fun x => s₁.u t x - s₀.u t x) (vol ι) :=
      ((s₁.u_smooth.continuous_slice t).sub (s₀.u_smooth.continuous_slice t)).aestronglyMeasurable
    rw [PDEResLib.eLpNormWithoutMeasurability_eq hm, hR s₀ t] at he
    exact he
  · exact s₁.u_smooth.toLp_congr p' s₀.u_smooth (est.u_eq t ht)
  · exact (s₀.norm_w_sub_le s₁ t).trans (est.w_le t)
  · exact ClassicalDefect.w_congr (est.u_eq t ht)
  · simpa only [lpScheme_defect, ← hR s₀ t, ← hR s₁ t] using est.defect_le t ht
  · simpa only [lpScheme_defect, ← hR s₀ t, ← hR s₁ t] using est.defect_le_add t ht
  · simpa only [lpScheme_defect, ← hR s₀ t, ← hR s₁ t] using est.defect_le_self t ht

end scheme

end ConvexIntegration
