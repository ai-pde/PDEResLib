import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBPotentialKernel
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Appendix B: slice estimates for the Duhamel integral (helpers for `AppBPotential`)

For a time `s` and a point `p = (t, x)` with `s < t`, the *slice*
`I_p(s) = ∫ ⟪∇ₓP_{t−s}(x − x₁), G(s, x₁) − G(s, x)⟫ dx₁` is the inner integral of `duhamelTerm`.

* `abs_sliceI_le` (near bound, no cancellation in time): `|I_p(s)| ≤ M (2ρ^α c_α τ^{α−1} + c_{2α} τ^{2α−1})`
  where `τ = t − s` and `ρ ≥ dist((s, x), y₀)`;
* `sliceI_eq_of_lt`: by `∫ ∇ₓP_τ = 0`, `I_p(s) = ∫ ⟪∇ₓP_{t−s}(x − x₁), G(s, x₁)⟫ dx₁`;
* `abs_sliceI_sub_le` / `abs_sliceI_add_sub_le` (far bounds): first and second differences in `p`;
* time integrals of `(T − s)^γ`.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The standing hypotheses on `G`: continuous, bounded by `M`, vanishing to order `2α` at `y₀`,
and `α`-Hölder with constant growing like `dist(·, y₀)^α`, all on `[t₁, ∞) × ℝᴺ`. -/
structure PotHyp (G : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (t₁ M α : ℝ)
    (y₀ : ℝ × EuclideanSpace ℝ (Fin N)) : Prop where
  cont : Continuous G
  bdd : ∀ y ∈ Ici t₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))), ‖G y‖ ≤ M
  van : ∀ y ∈ Ici t₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))), ‖G y‖ ≤ M * dist y y₀ ^ (2 * α)
  hol : ∀ y ∈ Ici t₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
    ∀ y' ∈ Ici t₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
      ‖G y - G y'‖ ≤ M * dist y y' ^ α * (dist y y₀ ^ α + dist y' y₀ ^ α)

/-- The slice `I_p(s) = ∫ ⟪∇ₓP_{p.1−s}(p.2 − x₁), G(s, x₁) − G(s, p.2)⟫ dx₁`. -/
def sliceI (G : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ × EuclideanSpace ℝ (Fin N)) (s : ℝ) : ℝ :=
  ∫ x₁, ⟪gradP (p.1 - s) (p.2 - x₁), G (s, x₁) - G (s, p.2)⟫

/-- The slice extended by `0` outside `(t₁, p.1)`. -/
def sliceJ (G : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (t₁ : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin N)) (s : ℝ) : ℝ :=
  (Ioo t₁ p.1).indicator (sliceI G p) s

theorem duhamelTerm_eq (G : ℝ × E → E) (t₁ : ℝ) (p : ℝ × E) :
    duhamelTerm G t₁ 0 p = ∫ s, sliceJ G t₁ p s := by
  simp only [sliceJ, integral_indicator measurableSet_Ioo, duhamelTerm, sliceI, smul_zero,
    sub_zero]

variable {G : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {t₁ M α : ℝ}
  {y₀ : ℝ × EuclideanSpace ℝ (Fin N)}

theorem PotHyp.M_nonneg (hG : PotHyp G t₁ M α y₀) : 0 ≤ M :=
  (norm_nonneg _).trans (hG.bdd (t₁, 0) ⟨le_refl t₁, mem_univ _⟩)

theorem mem_dom {s : ℝ} (hs : t₁ ≤ s) (x : E) : (s, x) ∈ Ici t₁ ×ˢ (univ : Set E) :=
  ⟨hs, mem_univ _⟩

theorem dist_slice (s : ℝ) (x x₁ : E) : dist ((s, x₁) : ℝ × E) (s, x) = ‖x - x₁‖ := by
  rw [Prod.dist_eq, dist_self, dist_eq_norm, norm_sub_rev]
  exact max_eq_right (norm_nonneg _)

/-- The slice is strongly measurable in `s`. -/
theorem stronglyMeasurable_sliceI (hG : Continuous G) (p : ℝ × E) :
    StronglyMeasurable (sliceI G p) := by
  have h1 : Measurable fun q : ℝ × E => gradP (p.1 - q.1) (p.2 - q.2) :=
    measurable_gradP.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))
  have h2 : Measurable fun q : ℝ × E => G (q.1, q.2) - G (q.1, p.2) :=
    (hG.comp (by fun_prop)).measurable.sub (hG.comp (by fun_prop)).measurable
  exact (Measurable.inner h1 h2).stronglyMeasurable.integral_prod_right'

/-- Hölder bound on a time slice: `|G(s,x₁) − G(s,x)| ≤ M (2ρ^α |x−x₁|^α + |x−x₁|^{2α})`. -/
theorem norm_sub_le_slice (hG : PotHyp G t₁ M α y₀) (hα : 0 < α) (hα1 : α ≤ 1) {s : ℝ}
    (hs : t₁ ≤ s) {x : E} {ρ : ℝ} (hρ : dist ((s, x) : ℝ × E) y₀ ≤ ρ) (x₁ : E) :
    ‖G (s, x₁) - G (s, x)‖ ≤ M * (2 * ρ ^ α * ‖x - x₁‖ ^ α + ‖x - x₁‖ ^ (2 * α)) := by
  have hM := hG.M_nonneg
  have h := hG.hol _ (mem_dom hs x₁) _ (mem_dom hs x)
  rw [dist_slice] at h
  have hd : dist ((s, x₁) : ℝ × E) y₀ ≤ ‖x - x₁‖ + ρ := by
    calc _ ≤ dist ((s, x₁) : ℝ × E) (s, x) + dist ((s, x) : ℝ × E) y₀ := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_slice]; linarith
  have h1 : dist ((s, x₁) : ℝ × E) y₀ ^ α ≤ ‖x - x₁‖ ^ α + ρ ^ α :=
    (Real.rpow_le_rpow dist_nonneg hd hα.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (dist_nonneg.trans hρ) hα.le hα1)
  have h2 : dist ((s, x) : ℝ × E) y₀ ^ α ≤ ρ ^ α := Real.rpow_le_rpow dist_nonneg hρ hα.le
  have h3 : ‖x - x₁‖ ^ (2 * α) = ‖x - x₁‖ ^ α * ‖x - x₁‖ ^ α := by
    rw [← Real.rpow_add' (norm_nonneg _) (by linarith)]; ring_nf
  calc _ ≤ M * ‖x - x₁‖ ^ α * (dist ((s, x₁) : ℝ × E) y₀ ^ α + dist ((s, x) : ℝ × E) y₀ ^ α) := h
    _ ≤ M * ‖x - x₁‖ ^ α * (‖x - x₁‖ ^ α + ρ ^ α + ρ ^ α) := by gcongr
    _ = _ := by rw [h3]; ring

/-- **Near slice bound**: `|I_p(s)| ≤ M (2ρ^α c_α τ^{α−1} + c_{2α} τ^{2α−1})`, `τ = p.1 − s > 0`. -/
theorem abs_sliceI_le (hG : PotHyp G t₁ M α y₀) (hα : 0 < α) (hα1 : α < 1) {p : ℝ × E} {s : ℝ}
    (hs : t₁ ≤ s) (hτ : 0 < p.1 - s) {ρ : ℝ} (hρ : dist ((s, p.2) : ℝ × E) y₀ ≤ ρ) :
    |sliceI G p s| ≤ M * (2 * ρ ^ α * momConst N α * (p.1 - s) ^ (α - 1)
      + momConst N (2 * α) * (p.1 - s) ^ (2 * α - 1)) := by
  have hM := hG.M_nonneg
  set τ := p.1 - s
  have i1 := (integrable_mom (N := N) hτ hα.le (by linarith)).comp_sub_left p.2
  have i2 := (integrable_mom (N := N) hτ (by linarith : 0 ≤ 2 * α) (by linarith)).comp_sub_left p.2
  have hg := (i1.const_mul (M * (2 * ρ ^ α))).add (i2.const_mul M)
  have hint : ∫ x₁, (M * (2 * ρ ^ α) * (‖gradP τ (p.2 - x₁)‖ * ‖p.2 - x₁‖ ^ α)
      + M * (‖gradP τ (p.2 - x₁)‖ * ‖p.2 - x₁‖ ^ (2 * α)))
      = M * (2 * ρ ^ α * momConst N α * τ ^ (α - 1) + momConst N (2 * α) * τ ^ (2 * α - 1)) := by
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub_left_eq_self (fun z : E => ‖gradP τ z‖ * ‖z‖ ^ α) volume p.2,
      integral_sub_left_eq_self (fun z : E => ‖gradP τ z‖ * ‖z‖ ^ (2 * α)) volume p.2,
      integral_mom hτ, integral_mom hτ]
    ring
  rw [← Real.norm_eq_abs, ← hint]
  refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun x₁ => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := norm_sub_le_slice hG hα hα1.le hs hρ x₁
  calc ‖gradP τ (p.2 - x₁)‖ * ‖G (s, x₁) - G (s, p.2)‖
      ≤ ‖gradP τ (p.2 - x₁)‖ * (M * (2 * ρ ^ α * ‖p.2 - x₁‖ ^ α + ‖p.2 - x₁‖ ^ (2 * α))) := by
        gcongr
    _ = _ := by ring

/-- `x₁ ↦ ⟪∇ₓP_τ(x − x₁), G(s, x₁)⟫` is integrable (`τ > 0`, `s ≥ t₁`). -/
theorem integrable_inner_gradP_G (hG : PotHyp G t₁ M α y₀) {s τ : ℝ} (hs : t₁ ≤ s) (hτ : 0 < τ)
    (x : E) : Integrable fun x₁ : E => ⟪gradP τ (x - x₁), G (s, x₁)⟫ := by
  have hK := (integrable_gradP (N := N) hτ).comp_sub_left x
  refine (hK.norm.const_mul M).mono' ?_ (Filter.Eventually.of_forall fun x₁ => ?_)
  · exact (((continuous_gradP hτ.ne').comp (continuous_const.sub continuous_id)).inner
      (hG.cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hG.bdd _ (mem_dom hs x₁)) (norm_nonneg _)

/-- By `∫ ∇ₓP_τ = 0`, the centre term drops out of the slice. -/
theorem sliceI_eq_of_lt (hG : PotHyp G t₁ M α y₀) {p : ℝ × E} {s : ℝ} (hs : t₁ ≤ s)
    (hτ : 0 < p.1 - s) :
    sliceI G p s = ∫ x₁, ⟪gradP (p.1 - s) (p.2 - x₁), G (s, x₁)⟫ := by
  have hK := (integrable_gradP (N := N) hτ).comp_sub_left p.2
  unfold sliceI
  simp_rw [inner_sub_right]
  rw [integral_sub (integrable_inner_gradP_G hG hs hτ p.2) (hK.inner_const _)]
  have : ∫ x₁, ⟪gradP (p.1 - s) (p.2 - x₁), G (s, p.2)⟫ = 0 := by
    simp_rw [real_inner_comm (G (s, p.2))]
    rw [integral_inner hK, integral_sub_left_eq_self (gradP (p.1 - s)) volume p.2,
      integral_gradP, inner_zero_right]
  rw [this, sub_zero]

/-- `y₀ − (s, x₁) = (y₀.1 − s, y₀.2 − x₁)` has norm `dist (s, x₁) y₀`. -/
theorem dist_eq_norm_pair (s : ℝ) (x₁ : E) :
    dist ((s, x₁) : ℝ × E) y₀ = ‖((y₀.1 - s, y₀.2 - x₁) : ℝ × E)‖ := by
  rw [dist_comm, dist_eq_norm]; rfl

theorem le_norm_pair {σ : ℝ} (hσ : 0 ≤ σ) (z : E) : σ ≤ ‖((σ, z) : ℝ × E)‖ := by
  rw [Prod.norm_def, Real.norm_of_nonneg hσ]; exact le_max_left _ _

/-- **Far slice bound, first order**: for `10 |p − y₀| ≤ y₀.1 − s`,
`|I_p(s) − I_{y₀}(s)| ≤ C₁ c M |p − y₀| (y₀.1 − s)^{2α−2}`. -/
theorem abs_sliceI_sub_le (hG : PotHyp G t₁ M α y₀) (hα1 : α < 1) {C₁ : ℝ}
    (hC₁ : ∀ Y u : ℝ × E, 10 * ‖u‖ ≤ ‖Y‖ →
      ‖gradPK (Y + u) - gradPK Y‖ ≤ C₁ * ‖u‖ * ‖Y‖ ^ (-((N : ℝ) + 2)))
    (hC₁0 : 0 ≤ C₁) {p : ℝ × E} {s : ℝ} (hs : t₁ ≤ s) (hsL : 10 * dist p y₀ ≤ y₀.1 - s)
    (hσ : 0 < y₀.1 - s) (hτ : 0 < p.1 - s) :
    |sliceI G p s - sliceI G y₀ s|
      ≤ C₁ * farConst N ((N : ℝ) + 2 - 2 * α) * M * dist p y₀ * (y₀.1 - s) ^ (2 * α - 2) := by
  have hM := hG.M_nonneg
  set σ := y₀.1 - s
  set h := dist p y₀
  have hγ : (N : ℝ) < (N : ℝ) + 2 - 2 * α := by linarith
  rw [sliceI_eq_of_lt hG hs hτ, sliceI_eq_of_lt hG hs hσ,
    ← integral_sub (integrable_inner_gradP_G hG hs hτ p.2) (integrable_inner_gradP_G hG hs hσ y₀.2),
    ← Real.norm_eq_abs]
  have hg := (integrable_far hσ hγ y₀.2).const_mul (C₁ * h * M)
  have hint : ∫ x₁ : E, C₁ * h * M * ‖((σ, y₀.2 - x₁) : ℝ × E)‖ ^ (-((N : ℝ) + 2 - 2 * α))
      = C₁ * farConst N ((N : ℝ) + 2 - 2 * α) * M * h * σ ^ (2 * α - 2) := by
    rw [integral_const_mul, integral_far hσ]
    have : (N : ℝ) - ((N : ℝ) + 2 - 2 * α) = 2 * α - 2 := by ring
    rw [this]; ring
  rw [← hint]
  refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun x₁ => ?_)
  set Y : ℝ × E := (σ, y₀.2 - x₁)
  have hY : σ ≤ ‖Y‖ := le_norm_pair hσ.le _
  have hYp : 0 < ‖Y‖ := hσ.trans_le hY
  have hKp : gradP (p.1 - s) (p.2 - x₁) = gradPK (Y + (p - y₀)) := by
    simp only [gradPK, Y, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, σ]
    congr 1
    · ring
    · abel
  have hKy : gradP (y₀.1 - s) (y₀.2 - x₁) = gradPK Y := rfl
  have hdiff := hC₁ Y (p - y₀) (by rw [← dist_eq_norm]; linarith)
  rw [← dist_eq_norm p y₀] at hdiff
  have hGb : ‖G (s, x₁)‖ ≤ M * ‖Y‖ ^ (2 * α) := by
    have := hG.van _ (mem_dom hs x₁)
    rwa [dist_eq_norm_pair] at this
  have hexp : ‖Y‖ ^ (-((N : ℝ) + 2 - 2 * α)) = ‖Y‖ ^ (-((N : ℝ) + 2)) * ‖Y‖ ^ (2 * α) := by
    rw [← Real.rpow_add hYp]; ring_nf
  rw [Real.norm_eq_abs, ← inner_sub_left, hKp, hKy, hexp]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc _ ≤ (C₁ * h * ‖Y‖ ^ (-((N : ℝ) + 2))) * (M * ‖Y‖ ^ (2 * α)) := by
        gcongr
    _ = _ := by ring

/-- **Far slice bound, second order**: for `10 |v| ≤ y₀.1 − s`,
`|I_{y₀+v}(s) + I_{y₀−v}(s) − 2 I_{y₀}(s)| ≤ C₂ c M |v|² (y₀.1 − s)^{2α−3}`. -/
theorem abs_sliceI_add_sub_le (hG : PotHyp G t₁ M α y₀) (hα1 : α < 1) {C₂ : ℝ}
    (hC₂ : ∀ Y u : ℝ × E, 10 * ‖u‖ ≤ ‖Y‖ →
      ‖gradPK (Y + u) + gradPK (Y - u) - (2 : ℝ) • gradPK Y‖
        ≤ C₂ * ‖u‖ ^ 2 * ‖Y‖ ^ (-((N : ℝ) + 3)))
    (hC₂0 : 0 ≤ C₂) {v : ℝ × E} {s : ℝ} (hs : t₁ ≤ s) (hsL : 10 * ‖v‖ ≤ y₀.1 - s)
    (hσ : 0 < y₀.1 - s) (hp : 0 < (y₀ + v).1 - s) (hm : 0 < (y₀ - v).1 - s) :
    |sliceI G (y₀ + v) s + sliceI G (y₀ - v) s - 2 * sliceI G y₀ s|
      ≤ C₂ * farConst N ((N : ℝ) + 3 - 2 * α) * M * ‖v‖ ^ 2 * (y₀.1 - s) ^ (2 * α - 3) := by
  have hM := hG.M_nonneg
  set σ := y₀.1 - s
  have hγ : (N : ℝ) < (N : ℝ) + 3 - 2 * α := by linarith
  have ip := integrable_inner_gradP_G hG hs hp (y₀ + v).2
  have im := integrable_inner_gradP_G hG hs hm (y₀ - v).2
  have i0 := integrable_inner_gradP_G hG hs hσ y₀.2
  have ipm : Integrable fun x₁ : E => ⟪gradP ((y₀ + v).1 - s) ((y₀ + v).2 - x₁), G (s, x₁)⟫
      + ⟪gradP ((y₀ - v).1 - s) ((y₀ - v).2 - x₁), G (s, x₁)⟫ := ip.add im
  have i02 : Integrable fun x₁ : E => 2 * ⟪gradP (y₀.1 - s) (y₀.2 - x₁), G (s, x₁)⟫ :=
    i0.const_mul 2
  rw [sliceI_eq_of_lt hG hs hp, sliceI_eq_of_lt hG hs hm, sliceI_eq_of_lt hG hs hσ,
    ← integral_add ip im, ← integral_const_mul, ← integral_sub ipm i02,
    ← Real.norm_eq_abs]
  have hg := (integrable_far hσ hγ y₀.2).const_mul (C₂ * ‖v‖ ^ 2 * M)
  have hint : ∫ x₁ : E, C₂ * ‖v‖ ^ 2 * M * ‖((σ, y₀.2 - x₁) : ℝ × E)‖ ^ (-((N : ℝ) + 3 - 2 * α))
      = C₂ * farConst N ((N : ℝ) + 3 - 2 * α) * M * ‖v‖ ^ 2 * σ ^ (2 * α - 3) := by
    rw [integral_const_mul, integral_far hσ]
    have : (N : ℝ) - ((N : ℝ) + 3 - 2 * α) = 2 * α - 3 := by ring
    rw [this]; ring
  rw [← hint]
  refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun x₁ => ?_)
  set Y : ℝ × E := (σ, y₀.2 - x₁)
  have hY : σ ≤ ‖Y‖ := le_norm_pair hσ.le _
  have hYp : 0 < ‖Y‖ := hσ.trans_le hY
  have hKp : gradP ((y₀ + v).1 - s) ((y₀ + v).2 - x₁) = gradPK (Y + v) := by
    simp only [gradPK, Y, Prod.fst_add, Prod.snd_add, σ]
    congr 1
    · ring
    · abel
  have hKm : gradP ((y₀ - v).1 - s) ((y₀ - v).2 - x₁) = gradPK (Y - v) := by
    simp only [gradPK, Y, Prod.fst_sub, Prod.snd_sub, σ]
    congr 1
    · ring
    · abel
  have hKy : gradP (y₀.1 - s) (y₀.2 - x₁) = gradPK Y := rfl
  have hdiff := hC₂ Y v (by linarith)
  have hGb : ‖G (s, x₁)‖ ≤ M * ‖Y‖ ^ (2 * α) := by
    have := hG.van _ (mem_dom hs x₁)
    rwa [dist_eq_norm_pair] at this
  have hexp : ‖Y‖ ^ (-((N : ℝ) + 3 - 2 * α)) = ‖Y‖ ^ (-((N : ℝ) + 3)) * ‖Y‖ ^ (2 * α) := by
    rw [← Real.rpow_add hYp]; ring_nf
  have hinner : ⟪gradP ((y₀ + v).1 - s) ((y₀ + v).2 - x₁), G (s, x₁)⟫
      + ⟪gradP ((y₀ - v).1 - s) ((y₀ - v).2 - x₁), G (s, x₁)⟫
      - 2 * ⟪gradP (y₀.1 - s) (y₀.2 - x₁), G (s, x₁)⟫
      = ⟪gradPK (Y + v) + gradPK (Y - v) - (2 : ℝ) • gradPK Y, G (s, x₁)⟫ := by
    rw [hKp, hKm, hKy, inner_sub_left, inner_add_left, real_inner_smul_left]
  rw [Real.norm_eq_abs, hinner, hexp]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc _ ≤ (C₂ * ‖v‖ ^ 2 * ‖Y‖ ^ (-((N : ℝ) + 3))) * (M * ‖Y‖ ^ (2 * α)) := by
        gcongr
    _ = _ := by ring

/-! ### Time integrals -/

/-- `s ↦ (T − s)^γ` is integrable on `(L, T)` for `γ > −1`. -/
theorem integrableOn_sub_rpow {γ : ℝ} (hγ : -1 < γ) (L T : ℝ) :
    IntegrableOn (fun s : ℝ => (T - s) ^ γ) (Ioo L T) := by
  rcases le_or_gt L T with h | h
  · have := (intervalIntegral.intervalIntegrable_rpow' hγ (a := T - L) (b := 0)).comp_sub_left T
    simp only [sub_sub_cancel, sub_zero] at this
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 this).mono_set Ioo_subset_Ioc_self
  · rw [Ioo_eq_empty (not_lt.2 h.le)]; exact integrableOn_empty

/-- `∫_L^T (T − s)^γ ds = (T − L)^{γ+1}/(γ+1)` for `γ > −1`. -/
theorem integral_sub_rpow {γ : ℝ} (hγ : -1 < γ) {L T : ℝ} (h : L ≤ T) :
    ∫ s in Ioo L T, (T - s) ^ γ = (T - L) ^ (γ + 1) / (γ + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ γ) T, sub_self, integral_rpow (Or.inl hγ),
    Real.zero_rpow (by linarith : γ + 1 ≠ 0), sub_zero]

/-- `s ↦ (t₀ − s)^γ` is integrable on `(a, L]` for `L < t₀`. -/
theorem integrableOn_far_rpow (γ : ℝ) {a L t₀ : ℝ} (hL : L < t₀) :
    IntegrableOn (fun s : ℝ => (t₀ - s) ^ γ) (Ioc a L) := by
  refine (ContinuousOn.integrableOn_Icc fun s hs => ?_).mono_set Ioc_subset_Icc_self
  exact ((continuous_const.sub continuous_id).continuousAt.rpow_const
    (Or.inl fun h0 => by simp only [Pi.sub_apply, id] at h0; linarith [hs.2])).continuousWithinAt

/-- `∫_a^L (t₀ − s)^γ ds ≤ (t₀ − L)^{γ+1}/(−(γ+1))` for `γ < −1`, `L < t₀`. -/
theorem integral_far_rpow_le {γ : ℝ} (hγ : γ < -1) {a L t₀ : ℝ} (hL : L < t₀) :
    ∫ s in Ioc a L, (t₀ - s) ^ γ ≤ (t₀ - L) ^ (γ + 1) / (-(γ + 1)) := by
  have hc : 0 < -(γ + 1) := by linarith
  rcases le_or_gt a L with h | h
  · rw [← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ γ) t₀,
      integral_rpow (Or.inr ⟨by linarith, fun h0 => ?_⟩)]
    · have hA : 0 ≤ (t₀ - a) ^ (γ + 1) := Real.rpow_nonneg (by linarith) _
      have : ((t₀ - a) ^ (γ + 1) - (t₀ - L) ^ (γ + 1)) / (γ + 1)
          = ((t₀ - L) ^ (γ + 1) - (t₀ - a) ^ (γ + 1)) / (-(γ + 1)) := by
        rw [div_neg, ← neg_div, neg_sub]
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    · rw [Set.mem_uIcc] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · rw [Ioc_eq_empty (not_lt.2 h.le), Measure.restrict_empty, integral_zero_measure]
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) hc.le

/-! ### The near bound as a function of time -/

/-- The near slice bound `M (2ρ^α c_α (T−s)^{α−1} + c_{2α} (T−s)^{2α−1})`. -/
def nearB (N : ℕ) (M α ρ T s : ℝ) : ℝ :=
  M * (2 * ρ ^ α * momConst N α * (T - s) ^ (α - 1) + momConst N (2 * α) * (T - s) ^ (2 * α - 1))

/-- The constant of the integrated near bound. -/
def nearConst (N : ℕ) (α : ℝ) : ℝ :=
  11 ^ (2 * α) * (2 * momConst N α / α + momConst N (2 * α) / (2 * α))

theorem nearConst_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ nearConst N α := by
  have := momConst_nonneg (N := N) α
  have := momConst_nonneg (N := N) (2 * α)
  unfold nearConst; positivity

theorem nearB_eq (M α ρ T : ℝ) : nearB N M α ρ T = fun s =>
    M * (2 * ρ ^ α * momConst N α) * (T - s) ^ (α - 1)
      + M * momConst N (2 * α) * (T - s) ^ (2 * α - 1) := by
  funext s; unfold nearB; ring

theorem nearB_nonneg {M α ρ T s : ℝ} (hM : 0 ≤ M) (hρ0 : 0 ≤ ρ) (hs : s < T) :
    0 ≤ nearB N M α ρ T s := by
  have h : 0 ≤ T - s := by linarith
  exact mul_nonneg hM (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (Real.rpow_nonneg hρ0 _)) (momConst_nonneg _)) (Real.rpow_nonneg h _))
    (mul_nonneg (momConst_nonneg _) (Real.rpow_nonneg h _)))

theorem integrableOn_nearB {α : ℝ} (hα : 0 < α) (M ρ L T : ℝ) :
    IntegrableOn (nearB N M α ρ T) (Ioo L T) := by
  rw [nearB_eq]
  exact ((integrableOn_sub_rpow (by linarith) L T).const_mul _).add
    ((integrableOn_sub_rpow (by linarith) L T).const_mul _)

/-- `∫_L^T nearB = M (2ρ^α c_α (T−L)^α/α + c_{2α} (T−L)^{2α}/(2α))`. -/
theorem integral_nearB {α : ℝ} (hα : 0 < α) (M ρ : ℝ) {L T : ℝ} (h : L ≤ T) :
    ∫ s in Ioo L T, nearB N M α ρ T s = M * (2 * ρ ^ α * momConst N α * ((T - L) ^ α / α)
      + momConst N (2 * α) * ((T - L) ^ (2 * α) / (2 * α))) := by
  rw [nearB_eq, integral_add ((integrableOn_sub_rpow (by linarith) L T).const_mul _)
    ((integrableOn_sub_rpow (by linarith) L T).const_mul _), integral_const_mul,
    integral_const_mul, integral_sub_rpow (by linarith) h, integral_sub_rpow (by linarith) h,
    sub_add_cancel, sub_add_cancel]
  ring

/-- The integrated near bound is `≤ c M h^{2α}` when `T − L ≤ 11h` and `ρ ≤ 11h`. -/
theorem integral_nearB_le {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α) {h : ℝ} (hh : 0 < h) {L T ρ : ℝ}
    (hLT : L ≤ T) (hT : T - L ≤ 11 * h) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 11 * h) :
    ∫ s in Ioo L T, nearB N M α ρ T s ≤ nearConst N α * M * h ^ (2 * α) := by
  have c1 := momConst_nonneg (N := N) α
  have c2 := momConst_nonneg (N := N) (2 * α)
  rw [integral_nearB hα M ρ hLT]
  have h1 : ρ ^ α ≤ (11 * h) ^ α := Real.rpow_le_rpow hρ0 hρ hα.le
  have h2 : (T - L) ^ α ≤ (11 * h) ^ α := Real.rpow_le_rpow (sub_nonneg.2 hLT) hT hα.le
  have h3 : (T - L) ^ (2 * α) ≤ (11 * h) ^ (2 * α) :=
    Real.rpow_le_rpow (sub_nonneg.2 hLT) hT (by linarith)
  have e1 : (11 * h) ^ α * (11 * h) ^ α = 11 ^ (2 * α) * h ^ (2 * α) := by
    rw [← Real.rpow_add (by positivity), Real.mul_rpow (by norm_num) hh.le]; ring_nf
  have e2 : (11 * h) ^ (2 * α) = 11 ^ (2 * α) * h ^ (2 * α) := Real.mul_rpow (by norm_num) hh.le
  calc _ ≤ M * (2 * (11 * h) ^ α * momConst N α * ((11 * h) ^ α / α)
        + momConst N (2 * α) * ((11 * h) ^ (2 * α) / (2 * α))) := by gcongr
    _ = M * (2 * momConst N α / α * ((11 * h) ^ α * (11 * h) ^ α)
        + momConst N (2 * α) / (2 * α) * (11 * h) ^ (2 * α)) := by ring
    _ = _ := by rw [e1, e2]; unfold nearConst; ring

/-- Pointwise near bound for the extended slice: `|J_p(s)| ≤ 1_{(L,p.1)} nearB` for `s > L`. -/
theorem abs_sliceJ_le_near (hG : PotHyp G t₁ M α y₀) (hα : 0 < α) (hα1 : α < 1) {p : ℝ × E}
    {L ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ s, L < s → s < p.1 → dist ((s, p.2) : ℝ × E) y₀ ≤ ρ)
    {s : ℝ} (hs : L < s) :
    |sliceJ G t₁ p s| ≤ (Ioo L p.1).indicator (nearB N M α ρ p.1) s := by
  unfold sliceJ
  by_cases h : s ∈ Ioo t₁ p.1
  · rw [indicator_of_mem h, indicator_of_mem (show s ∈ Ioo L p.1 from ⟨hs, h.2⟩)]
    exact abs_sliceI_le hG hα hα1 h.1.le (by linarith [h.2]) (hρ s hs h.2)
  · rw [indicator_of_notMem h, abs_zero]
    exact indicator_nonneg (fun s hs' => nearB_nonneg hG.M_nonneg hρ0 hs'.2) s

/-- The slice is integrable on `(t₁, p.1)`. -/
theorem integrableOn_sliceI (hG : PotHyp G t₁ M α y₀) (hα : 0 < α) (hα1 : α < 1) (p : ℝ × E) :
    IntegrableOn (sliceI G p) (Ioo t₁ p.1) := by
  refine (integrableOn_nearB (N := N) hα M (dist p y₀ + (p.1 - t₁)) t₁ p.1).mono'
    (stronglyMeasurable_sliceI hG.cont p).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => ?_))
  rw [Real.norm_eq_abs]
  refine abs_sliceI_le hG hα hα1 hs.1.le (by linarith [hs.2]) ?_
  calc dist ((s, p.2) : ℝ × E) y₀ ≤ dist ((s, p.2) : ℝ × E) p + dist p y₀ := dist_triangle _ _ _
    _ ≤ _ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _), abs_sub_comm,
        abs_of_pos (by linarith [hs.2])]
      linarith [hs.1]

theorem integrable_sliceJ (hG : PotHyp G t₁ M α y₀) (hα : 0 < α) (hα1 : α < 1) (p : ℝ × E) :
    Integrable (sliceJ G t₁ p) :=
  (integrableOn_sliceI hG hα hα1 p).integrable_indicator measurableSet_Ioo

end CaffarelliVasseur2010
