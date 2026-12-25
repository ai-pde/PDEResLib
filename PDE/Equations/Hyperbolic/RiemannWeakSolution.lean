import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import PDE.Equations.Hyperbolic.RankineHugoniot
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Integral (weak) solutions of scalar conservation laws and self-similar Riemann solutions

For a scalar conservation law `u_t + F(u)_x = 0` on `ℝ × (0, ∞)` with initial data `g`, a bounded
measurable `u` is an **integral solution** (Evans §3.4.1) if

`∬_{t>0} (u φ_t + F(u) φ_x) dx dt + ∫ g(x) φ(x,0) dx = 0` for every `φ ∈ C_c^∞(ℝ²)`.

Coordinates `p = (x, t)`; `φ_x = fderiv ℝ φ p (1,0)`, `φ_t = fderiv ℝ φ p (0,1)`.

## Self-similar (Riemann) solutions

The main theorem `isIntegralSolution_selfSimilar` verifies the integral identity for a
**self-similar** function `u(x,t) = U(x/t)` whose profile `U` is piecewise `C¹` with finitely many
breakpoints `c 0 < c 1 < … < c n`: `U = uL` left of `c 0`, `U = uR` right of `c n`, `U = P (k+1)` on
`(c k, c (k+1))`, where each piece satisfies the self-similar form `(η − F'(U)) U' = 0` of the
equation (constant states and centred rarefaction fans `U = (F')⁻¹(η)`), and at each breakpoint the
**Rankine–Hugoniot** relation `c_k [U] = [F(U)]` holds (automatically at continuous junctions). The
initial data is the Riemann data `riemannData uL uR`.

The core of the argument is stated for an arbitrary bounded measurable **self-similar pair**
`(A(x/t), B(x/t))` with constant far-field states (`weak_identity_selfSimilar`): the weak identity
`∬_{t>0} (A(x/t) φ_t + B(x/t) φ_x) + ∫ riemannData aL aR (x) φ(x,0) dx = 0` follows from the
similarity identity `∫_a^b (A ψ + (η A − B) ψ') dη = (b aR − bR) ψ(b) − (a aL − bL) ψ(a)` for all
`C¹` functions `ψ`; `isIntegralSolution_of_similarity` is the case `B = F ∘ U`, and
`isIntegralSolution_selfSimilar` the case of a Riemann profile. (With `A = Ψ ∘ U`, `B = q ∘ U` for
an entropy pair `(Ψ, q)` the same theorem gives the entropy identity; see `ConvexFluxRarefaction`.)

The proof reduces to one dimension: for a `C¹` function `ψ` the *similarity identity*
`∫_{c 0}^{c n} (U ψ + (η U − F(U)) ψ') dη = [(η U − F(U)) ψ]` (boundary terms only) follows from
integrating by parts on each piece (`integral_piece`) and telescoping with Rankine–Hugoniot
(`integral_similarity`). For a test function `φ` one then differentiates
`J(t) = ∫ U(x/t) φ(x,t) dx` (written with the fan region in the similarity variable) by the Leibniz
rule and the identity above gives `J'(t) = ∫ (u φ_t + F(u) φ_x) dx`; Fubini and the fundamental
theorem of calculus in `t` (with `J(0) = ∫ g φ(x,0) dx`) conclude.

## Entropy conditions

`OleinikCondition F uL uR σ` is Oleinik's condition E (Evans §3.4.3): for every `v` strictly between
`uL` and `uR`, `(F(v) − F(uL))/(v − uL) ≥ σ ≥ (F(v) − F(uR))/(v − uR)`; for a convex flux it is
equivalent to the Lax condition `Hyperbolic.LaxEntropy`. `oleinik_of_le_chord`/`oleinik_of_chord_le`
derive it from "the graph of `F` lies below (resp. above) the chord".
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

namespace Hyperbolic

/-- The Riemann initial data: `uL` for `x < 0`, `uR` for `x ≥ 0`. -/
noncomputable def riemannData (uL uR : ℝ) (x : ℝ) : ℝ := if x < 0 then uL else uR

theorem riemannData_of_neg {uL uR x : ℝ} (hx : x < 0) : riemannData uL uR x = uL := by
  simp [riemannData, hx]

theorem riemannData_of_pos {uL uR x : ℝ} (hx : 0 < x) : riemannData uL uR x = uR := by
  simp [riemannData, not_lt.mpr hx.le]

/-- **Integral (weak) solution** of `u_t + F(u)_x = 0` on `ℝ × (0,∞)` with initial data `g`:
`u` is bounded and measurable on `t > 0`, and for every test function `φ ∈ C_c^∞(ℝ²)`
`∬_{t>0} (u φ_t + F(u) φ_x) + ∫ g(x) φ(x,0) dx = 0`. -/
structure IsIntegralSolution (F g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  measurable : AEStronglyMeasurable (Function.uncurry u) (volume.restrict {p : ℝ × ℝ | 0 < p.2})
  bounded : ∃ C, ∀ x t, 0 < t → |u x t| ≤ C
  weak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ p in {p : ℝ × ℝ | 0 < p.2},
        (u p.1 p.2 * fderiv ℝ φ p (0, 1) + F (u p.1 p.2) * fderiv ℝ φ p (1, 0))) +
      ∫ x, g x * φ (x, 0) = 0

/-- **Oleinik's entropy condition E** for a jump from `uL` to `uR` moving with speed `σ`:
`(F(v) − F(uL))/(v − uL) ≥ σ ≥ (F(v) − F(uR))/(v − uR)` for every `v` strictly between `uL`, `uR`. -/
def OleinikCondition (F : ℝ → ℝ) (uL uR σ : ℝ) : Prop :=
  ∀ v, min uL uR < v → v < max uL uR →
    σ ≤ (F v - F uL) / (v - uL) ∧ (F v - F uR) / (v - uR) ≤ σ

/-- For a downward jump `uR < uL`, if the graph of `F` lies **below** the chord through
`(uL, F uL)` with slope `σ` and the chord passes through `(uR, F uR)`, then condition E holds. -/
theorem oleinik_of_le_chord {F : ℝ → ℝ} {uL uR σ : ℝ} (h : uR < uL)
    (hσ : F uR = F uL + σ * (uR - uL)) (hch : ∀ v ∈ Ioo uR uL, F v ≤ F uL + σ * (v - uL)) :
    OleinikCondition F uL uR σ := by
  intro v hv1 hv2
  rw [min_eq_right h.le] at hv1
  rw [max_eq_left h.le] at hv2
  have hc := hch v ⟨hv1, hv2⟩
  constructor
  · rw [le_div_iff_of_neg (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- For an upward jump `uL < uR`, if the graph of `F` lies **above** the chord through
`(uL, F uL)` with slope `σ` and the chord passes through `(uR, F uR)`, then condition E holds. -/
theorem oleinik_of_chord_le {F : ℝ → ℝ} {uL uR σ : ℝ} (h : uL < uR)
    (hσ : F uR = F uL + σ * (uR - uL)) (hch : ∀ v ∈ Ioo uL uR, F uL + σ * (v - uL) ≤ F v) :
    OleinikCondition F uL uR σ := by
  intro v hv1 hv2
  rw [min_eq_left h.le] at hv1
  rw [max_eq_right h.le] at hv2
  have hc := hch v ⟨hv1, hv2⟩
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff_of_neg (by linarith)]; linarith

/-! ### One-dimensional tools -/

/-- Interval integrability of a bounded measurable function. -/
theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded
    ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
    hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- A `C¹` piece `P` of the profile on `[a, b]` with `(η − F'(P)) P' = 0` (constant state or
centred fan): `∫_a^b (U ψ + (η U − F(U)) ψ') dη = [(η P − F(P)) ψ]_a^b`, where `U = P` on `(a,b)`. -/
theorem integral_piece {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {a b : ℝ} (hab : a ≤ b)
    {U P P' : ℝ → ℝ} (hmid : ∀ η ∈ Ioo a b, U η = P η) (hcont : ContinuousOn P (Icc a b))
    (hderiv : ∀ η ∈ Ioo a b, HasDerivAt P (P' η) η)
    (hode : ∀ η ∈ Ioo a b, (η - deriv F (P η)) * P' η = 0) {ψ ψ' : ℝ → ℝ}
    (hψ : ∀ η, HasDerivAt ψ (ψ' η) η) (hψ' : Continuous ψ') :
    ∫ η in a..b, (U η * ψ η + (η * U η - F (U η)) * ψ' η) =
      (b * P b - F (P b)) * ψ b - (a * P a - F (P a)) * ψ a := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun η => (hψ η).continuousAt
  -- replace `U` by `P` on the open interval
  have hcongr : EqOn (fun η => U η * ψ η + (η * U η - F (U η)) * ψ' η)
      (fun η => P η * ψ η + (η * P η - F (P η)) * ψ' η) (uIoo a b) := by
    intro η hη
    rw [uIoo_of_le hab] at hη
    simp only [hmid η hη]
  rw [intervalIntegral.integral_congr_uIoo hcongr]
  -- fundamental theorem of calculus for `Φ ψ`, `Φ = η P − F(P)`
  have hFc : Continuous F := hF.continuous
  have hΦcont : ContinuousOn (fun η => (η * P η - F (P η)) * ψ η) (Icc a b) :=
    ((continuousOn_id.mul hcont).sub (hFc.comp_continuousOn hcont)).mul hψc.continuousOn
  have hd : ∀ η ∈ Ioo a b, HasDerivWithinAt (fun η => (η * P η - F (P η)) * ψ η)
      (P η * ψ η + (η * P η - F (P η)) * ψ' η) (Ioi η) η := by
    intro η hη
    have hP := hderiv η hη
    have hF' : HasDerivAt F (deriv F (P η)) (P η) :=
      ((hF.differentiable one_ne_zero) (P η)).hasDerivAt
    have h1 : HasDerivAt (fun η => η * P η) (1 * P η + η * P' η) η := (hasDerivAt_id' η).mul hP
    have h2 : HasDerivAt (fun η => F (P η)) (deriv F (P η) * P' η) η := hF'.comp η hP
    have h3 : HasDerivAt (fun η => η * P η - F (P η)) (1 * P η + η * P' η - deriv F (P η) * P' η) η :=
      h1.sub h2
    have h4 : HasDerivAt (fun η => (η * P η - F (P η)) * ψ η)
        ((1 * P η + η * P' η - deriv F (P η) * P' η) * ψ η + (η * P η - F (P η)) * ψ' η) η :=
      h3.mul (hψ η)
    have h5 : (1 * P η + η * P' η - deriv F (P η) * P' η) * ψ η + (η * P η - F (P η)) * ψ' η =
        P η * ψ η + (η * P η - F (P η)) * ψ' η := by
      have := hode η hη
      linear_combination ψ η * this
    rw [h5] at h4
    exact h4.hasDerivWithinAt
  have hint : IntervalIntegrable (fun η => P η * ψ η + (η * P η - F (P η)) * ψ' η) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hcont.mul hψc.continuousOn).add
      (((continuousOn_id.mul hcont).sub (hFc.comp_continuousOn hcont)).mul hψ'.continuousOn)
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hΦcont hd hint

/-- **Similarity identity.** For a piecewise-`C¹` profile `U` with breakpoints `c 0 < … < c n`,
pieces `P (k+1)` on `(c k, c (k+1))` solving `(η − F'(P)) P' = 0`, and Rankine–Hugoniot at every
breakpoint (`P 0`, `P (n+1)` are the outer pieces),
`∫_{c 0}^{c n} (U ψ + (η U − F(U)) ψ') dη
  = (c n · P (n+1) (c n) − F(P (n+1) (c n))) ψ(c n) − (c 0 · P 0 (c 0) − F(P 0 (c 0))) ψ(c 0)`. -/
theorem integral_similarity {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {U : ℝ → ℝ} (hU : Measurable U)
    {C : ℝ} (hUb : ∀ η, |U η| ≤ C) {n : ℕ} {c : ℕ → ℝ} {P P' : ℕ → ℝ → ℝ}
    (hc : ∀ k < n, c k < c (k + 1))
    (hmid : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), U η = P (k + 1) η)
    (hcont : ∀ k < n, ContinuousOn (P (k + 1)) (Icc (c k) (c (k + 1))))
    (hderiv : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), HasDerivAt (P (k + 1)) (P' (k + 1) η) η)
    (hode : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), (η - deriv F (P (k + 1) η)) * P' (k + 1) η = 0)
    (hrh : ∀ k ≤ n, c k * (P k (c k) - P (k + 1) (c k)) = F (P k (c k)) - F (P (k + 1) (c k)))
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ η, HasDerivAt ψ (ψ' η) η) (hψ' : Continuous ψ') :
    ∫ η in c 0..c n, (U η * ψ η + (η * U η - F (U η)) * ψ' η) =
      (c n * P (n + 1) (c n) - F (P (n + 1) (c n))) * ψ (c n) -
        (c 0 * P 0 (c 0) - F (P 0 (c 0))) * ψ (c 0) := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun η => (hψ η).continuousAt
  -- integrability of the integrand on every interval
  have hFU : Measurable (fun η => F (U η)) := hF.continuous.measurable.comp hU
  obtain ⟨C', hC'⟩ : ∃ C', ∀ η, |F (U η)| ≤ C' := by
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-C) C) hF.continuous.continuousOn
    exact ⟨C', fun η => by
      have := hC' (U η) (abs_le.mp (hUb η))
      rwa [Real.norm_eq_abs] at this⟩
  have hint : ∀ a b, IntervalIntegrable (fun η => U η * ψ η + (η * U η - F (U η)) * ψ' η)
      volume a b := fun a b => by
    have h1 := (intervalIntegrable_of_bounded hU hUb a b).mul_continuousOn hψc.continuousOn
    have h2 := ((intervalIntegrable_of_bounded hU hUb a b).continuousOn_mul continuousOn_id).sub
      (intervalIntegrable_of_bounded hFU hC' a b)
    exact h1.add (h2.mul_continuousOn hψ'.continuousOn)
  -- split into the pieces
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hint (c k) (c (k + 1)))]
  -- each piece
  have hpiece : ∀ k ∈ Finset.range n,
      ∫ η in c k..c (k + 1), (U η * ψ η + (η * U η - F (U η)) * ψ' η) =
        (c (k + 1) * P (k + 1) (c (k + 1)) - F (P (k + 1) (c (k + 1)))) * ψ (c (k + 1)) -
          (c k * P k (c k) - F (P k (c k))) * ψ (c k) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    rw [integral_piece hF (hc k hk').le (hmid k hk') (hcont k hk') (hderiv k hk')
      (hode k hk') hψ hψ']
    have := hrh k hk'.le
    congr 2
    linarith
  rw [Finset.sum_congr rfl hpiece, Finset.sum_range_sub (fun k => (c k * P k (c k) - F (P k (c k))) * ψ (c k))]
  have := hrh n le_rfl
  congr 2
  linarith


/-! ### Self-similar Riemann profiles -/

/-- A piecewise-`C¹` **Riemann profile**: `U` is measurable and bounded, equals `uL` left of `c 0`,
`uR` right of `c n`, and the piece `P (k+1)` on `(c k, c (k+1))`; each piece is continuous on the
closed interval, differentiable inside with derivative `P' (k+1)`, and satisfies the self-similar
equation `(η − F'(P)) P' = 0`; `P 0 ≡ uL`, `P (n+1) ≡ uR`; and Rankine–Hugoniot holds at every
breakpoint `c k` (`k ≤ n`) between the adjacent pieces. -/
structure RiemannProfile (F U : ℝ → ℝ) (n : ℕ) (c : ℕ → ℝ) (P P' : ℕ → ℝ → ℝ) (uL uR : ℝ) :
    Prop where
  measurable : Measurable U
  bounded : ∃ C, ∀ η, |U η| ≤ C
  mono : ∀ k < n, c k < c (k + 1)
  left : ∀ η, η < c 0 → U η = uL
  right : ∀ η, c n < η → U η = uR
  mid : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), U η = P (k + 1) η
  cont : ∀ k < n, ContinuousOn (P (k + 1)) (Icc (c k) (c (k + 1)))
  hasDerivAt : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), HasDerivAt (P (k + 1)) (P' (k + 1) η) η
  ode : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), (η - deriv F (P (k + 1) η)) * P' (k + 1) η = 0
  P_zero : ∀ η, P 0 η = uL
  P_last : ∀ η, P (n + 1) η = uR
  rh : ∀ k ≤ n, c k * (P k (c k) - P (k + 1) (c k)) = F (P k (c k)) - F (P (k + 1) (c k))

namespace RiemannProfile

variable {F U : ℝ → ℝ} {n : ℕ} {c : ℕ → ℝ} {P P' : ℕ → ℝ → ℝ} {uL uR : ℝ}

theorem c_zero_le (h : RiemannProfile F U n c P P' uL uR) : ∀ k ≤ n, c 0 ≤ c k := by
  intro k hk
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega)).trans (h.mono k (by omega)).le

theorem c_zero_le_c_n (h : RiemannProfile F U n c P P' uL uR) : c 0 ≤ c n := h.c_zero_le n le_rfl

/-- The similarity identity for a Riemann profile. -/
theorem integral_similarity (hF : ContDiff ℝ 1 F) (h : RiemannProfile F U n c P P' uL uR)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ η, HasDerivAt ψ (ψ' η) η) (hψ' : Continuous ψ') :
    ∫ η in c 0..c n, (U η * ψ η + (η * U η - F (U η)) * ψ' η) =
      (c n * uR - F uR) * ψ (c n) - (c 0 * uL - F uL) * ψ (c 0) := by
  obtain ⟨C, hC⟩ := h.bounded
  have := Hyperbolic.integral_similarity hF h.measurable hC h.mono h.mid h.cont h.hasDerivAt h.ode
    h.rh hψ hψ'
  rwa [h.P_last, h.P_zero] at this

end RiemannProfile

/-! ### Auxiliary facts about test functions -/

/-- Outside a closed ball containing the support, `φ` and `fderiv φ` vanish. -/
theorem eq_zero_of_norm_gt {φ : ℝ × ℝ → ℝ} {r : ℝ} (hr : tsupport φ ⊆ Metric.closedBall 0 r)
    {p : ℝ × ℝ} (hp : r < ‖p‖) : φ p = 0 ∧ fderiv ℝ φ p = 0 := by
  have hp' : p ∉ tsupport φ := fun hmem => by
    have := hr hmem
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  exact ⟨image_eq_zero_of_notMem_tsupport hp',
    image_eq_zero_of_notMem_tsupport fun hmem => hp' (tsupport_fderiv_subset ℝ hmem)⟩

/-- Continuity of `η ↦ fderiv φ (γ η) v`. -/
theorem continuous_fderiv_comp_apply {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {γ : ℝ → ℝ × ℝ}
    (hγ : Continuous γ) {w : ℝ → ℝ × ℝ} (hw : Continuous w) :
    Continuous fun η => fderiv ℝ φ (γ η) (w η) := by
  have h1 : Continuous fun η => fderiv ℝ φ (γ η) := (hφ.continuous_fderiv one_ne_zero).comp hγ
  exact h1.clm_apply hw

theorem continuous_curve (t : ℝ) : Continuous fun η : ℝ => ((t * η, t) : ℝ × ℝ) :=
  (continuous_const.mul continuous_id).prodMk continuous_const

theorem continuous_slice (t : ℝ) : Continuous fun x : ℝ => ((x, t) : ℝ × ℝ) :=
  continuous_id.prodMk continuous_const

theorem abs_fst_le_norm (x t : ℝ) : |x| ≤ ‖((x, t) : ℝ × ℝ)‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _

theorem abs_snd_le_norm (x t : ℝ) : |t| ≤ ‖((x, t) : ℝ × ℝ)‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _

/-- `fderiv φ p (η, 1) = η φ_x + φ_t`. -/
theorem fderiv_apply_eta_one {φ : ℝ × ℝ → ℝ} (p : ℝ × ℝ) (η : ℝ) :
    fderiv ℝ φ p (η, 1) = η * fderiv ℝ φ p (1, 0) + fderiv ℝ φ p (0, 1) := by
  have : ((η, 1) : ℝ × ℝ) = η • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [this, map_add, map_smul, smul_eq_mul]

/-- `fderiv φ p (t, 0) = t φ_x`. -/
theorem fderiv_apply_t_zero {φ : ℝ × ℝ → ℝ} (p : ℝ × ℝ) (t : ℝ) :
    fderiv ℝ φ p (t, 0) = t * fderiv ℝ φ p (1, 0) := by
  have : ((t, 0) : ℝ × ℝ) = t • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [this, map_smul, smul_eq_mul]

/-- Derivative in `t` of the fan integral `∫_a^b U(η) φ(tη, t) dη` (differentiation under the
integral sign, dominated by a constant). -/
theorem hasDerivAt_fan_integral {U : ℝ → ℝ} (hU : Measurable U) {C : ℝ} (hC : ∀ η, |U η| ≤ C)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (a b t : ℝ) :
    HasDerivAt (fun t => ∫ η in a..b, U η * φ (t * η, t))
      (∫ η in a..b, U η * fderiv ℝ φ (t * η, t) (η, 1)) t := by
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨Cφ', hCφ'⟩ := (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hcont1 : ∀ t, Continuous (fun η => φ (t * η, t)) := fun t =>
    hφ.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hcont2 : ∀ t, Continuous (fun η => fderiv ℝ φ (t * η, t) (η, 1)) := fun t =>
    continuous_fderiv_comp_apply hφ (continuous_curve t) (continuous_id.prodMk continuous_const)
  have hm1 : ∀ t, Measurable fun η => U η * φ (t * η, t) := fun t => hU.mul (hcont1 t).measurable
  have hm2 : ∀ t, Measurable fun η => U η * fderiv ℝ φ (t * η, t) (η, 1) := fun t =>
    hU.mul (hcont2 t).measurable
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) (F := fun t η => U η * φ (t * η, t))
    (F' := fun t η => U η * fderiv ℝ φ (t * η, t) (η, 1)) (x₀ := t) (s := univ)
    (bound := fun _ => C * (Cφ' * (|a| + |b| + 1))) univ_mem
    (Eventually.of_forall fun t' => (hm1 t').aestronglyMeasurable)
    (intervalIntegrable_of_bounded (hm1 t) (C := C * Cφ) (fun η => by
      rw [abs_mul]
      have := hCφ (t * η, t)
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul (hC η) this (abs_nonneg _) hC0) a b)
    (hm2 t).aestronglyMeasurable
    (ae_of_all _ fun η hη t' _ => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |fderiv ℝ φ (t' * η, t') (η, 1)| ≤ Cφ' * (|a| + |b| + 1) := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ φ (t' * η, t') (η, 1)‖
            ≤ ‖fderiv ℝ φ (t' * η, t')‖ * ‖((η, 1) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Cφ' * (|a| + |b| + 1) := by
            apply mul_le_mul (hCφ' _) _ (norm_nonneg _) (le_trans (norm_nonneg _) (hCφ' 0))
            rw [Prod.norm_def, Real.norm_eq_abs, norm_one]
            have hη' : |η| ≤ |a| + |b| := by
              rw [mem_uIoc] at hη
              rcases hη with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
                linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b]
            exact max_le (by linarith) (by linarith [abs_nonneg a, abs_nonneg b])
      exact mul_le_mul (hC η) h1 (abs_nonneg _) hC0)
    intervalIntegrable_const
    (ae_of_all _ fun η _ t' _ => by
      have hγ : HasDerivAt (fun t' => (t' * η, t')) ((η, 1) : ℝ × ℝ) t' :=
        (hasDerivAt_mul_const η).prodMk (hasDerivAt_id t')
      have h2 : HasDerivAt (fun t' => φ (t' * η, t')) (fderiv ℝ φ (t' * η, t') (η, 1)) t' :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s * η, s) : ℝ × ℝ)) t'
          (hφ.differentiable one_ne_zero (t' * η, t')).hasFDerivAt hγ
      exact h2.const_mul (U η))
  exact key.2

/-- The `x`-slice of the weak-form integrand `A(x/t) φ_t + B(x/t) φ_x` of a self-similar pair
`(A, B)` at a fixed time `t > 0`, split into the two constant regions (`A = aL`, `B = bL` for
`η < a`; `A = aR`, `B = bR` for `η > b`) and the fan region `a ≤ x/t ≤ b` (in the similarity
variable). -/
theorem slice_integral_eq_pair {A B : ℝ → ℝ} (hA : Measurable A) (hB : Measurable B) {C C' : ℝ}
    (hC : ∀ η, |A η| ≤ C) (hC' : ∀ η, |B η| ≤ C') {a b aL aR bL bR : ℝ} (hab : a ≤ b)
    (hAl : ∀ η, η < a → A η = aL) (hAr : ∀ η, b < η → A η = aR)
    (hBl : ∀ η, η < a → B η = bL) (hBr : ∀ η, b < η → B η = bR)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {r : ℝ}
    (hr : tsupport φ ⊆ Metric.closedBall 0 r) {R t : ℝ} (hR : r < R) (ht : 0 < t)
    (hR0 : -R ≤ t * a) (hRn : t * b ≤ R) :
    ∫ x, (A (x / t) * fderiv ℝ φ (x, t) (0, 1) + B (x / t) * fderiv ℝ φ (x, t) (1, 0)) =
      aL * (∫ x in (-R)..(t * a), fderiv ℝ φ (x, t) (0, 1)) + bL * φ (t * a, t) +
      (aR * (∫ x in (t * b)..R, fderiv ℝ φ (x, t) (0, 1)) - bR * φ (t * b, t)) +
      t * ∫ η in a..b,
        (A η * fderiv ℝ φ (t * η, t) (0, 1) + B η * fderiv ℝ φ (t * η, t) (1, 0)) := by
  obtain ⟨Cφ', hCφ'⟩ := (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hcn : t * a ≤ t * b := mul_le_mul_of_nonneg_left hab ht.le
  set G : ℝ → ℝ := fun x =>
    A (x / t) * fderiv ℝ φ (x, t) (0, 1) + B (x / t) * fderiv ℝ φ (x, t) (1, 0) with hG
  -- continuity of the slices of `φ` and its derivatives
  have hφt : Continuous fun x => fderiv ℝ φ (x, t) (0, 1) :=
    continuous_fderiv_comp_apply hφ (continuous_slice t) continuous_const
  have hφx : Continuous fun x => fderiv ℝ φ (x, t) (1, 0) :=
    continuous_fderiv_comp_apply hφ (continuous_slice t) continuous_const
  have hbd : ∀ (v : ℝ × ℝ) (p : ℝ × ℝ), |fderiv ℝ φ p v| ≤ Cφ' * ‖v‖ := fun v p => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hCφ' p) (norm_nonneg _))
  -- `G` vanishes for `|x| ≥ R` and is bounded measurable
  have hvan : ∀ x, R ≤ |x| → G x = 0 := fun x hx => by
    have hn : r < ‖((x, t) : ℝ × ℝ)‖ := lt_of_lt_of_le (hR.trans_le hx) (abs_fst_le_norm x t)
    simp [G, (eq_zero_of_norm_gt hr hn).2]
  have hGm : Measurable G := by
    have h1 : Measurable fun x => A (x / t) := hA.comp (measurable_id.div_const t)
    exact (h1.mul hφt.measurable).add ((hB.comp (measurable_id.div_const t)).mul hφx.measurable)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hC'0 : 0 ≤ C' := le_trans (abs_nonneg _) (hC' 0)
  have hGb : ∀ x, |G x| ≤ C * (Cφ' * 1) + C' * (Cφ' * 1) := fun x => by
    have e1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have e2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have h1 := hbd (0, 1) (x, t)
    have h2 := hbd (1, 0) (x, t)
    rw [e1] at h1; rw [e2] at h2
    calc |G x| ≤ |A (x / t) * fderiv ℝ φ (x, t) (0, 1)| +
          |B (x / t) * fderiv ℝ φ (x, t) (1, 0)| := abs_add_le _ _
      _ ≤ C * (Cφ' * 1) + C' * (Cφ' * 1) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (hC _) h1 (abs_nonneg _) hC0)
            (mul_le_mul (hC' _) h2 (abs_nonneg _) hC'0)
  have hGint : ∀ a b, IntervalIntegrable G volume a b := intervalIntegrable_of_bounded hGm hGb
  -- reduce to `[-R, R]` and split
  have hstep1 : ∫ x, G x = ∫ x in (-R)..R, G x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply hvan
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hx.le
  have hstep2 : ∫ x in (-R)..R, G x = (∫ x in (-R)..(t * a), G x) +
      (∫ x in (t * a)..(t * b), G x) + ∫ x in (t * b)..R, G x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hGint _ _) (hGint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hGint _ _) (hGint _ _)]
  -- FTC for `φ_x` slices
  have hftc : ∀ a b, ∫ x in a..b, fderiv ℝ φ (x, t) (1, 0) = φ (b, t) - φ (a, t) := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_slice_x hφ x t)
      (hφx.intervalIntegrable _ _)
  -- constant pieces
  have hleft : ∫ x in (-R)..(t * a), G x =
      aL * (∫ x in (-R)..(t * a), fderiv ℝ φ (x, t) (0, 1)) + bL * φ (t * a, t) := by
    have hcongr : EqOn G (fun x => aL * fderiv ℝ φ (x, t) (0, 1) + bL * fderiv ℝ φ (x, t) (1, 0))
        (uIoo (-R) (t * a)) := by
      intro x hx
      rw [uIoo_of_le hR0] at hx
      have : x / t < a := by rw [div_lt_iff₀ ht]; linarith [hx.2]
      simp only [G, hAl _ this, hBl _ this]
    rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_add ((hφt.intervalIntegrable _ _).const_mul _)
      ((hφx.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc]
    have hφR : φ (-R, t) = 0 := by
      apply (eq_zero_of_norm_gt hr _).1
      refine lt_of_lt_of_le ?_ (abs_fst_le_norm (-R) t)
      rw [abs_neg, abs_of_nonneg (by linarith)]; exact hR
    rw [hφR, sub_zero]
  have hright : ∫ x in (t * b)..R, G x =
      aR * (∫ x in (t * b)..R, fderiv ℝ φ (x, t) (0, 1)) - bR * φ (t * b, t) := by
    have hcongr : EqOn G (fun x => aR * fderiv ℝ φ (x, t) (0, 1) + bR * fderiv ℝ φ (x, t) (1, 0))
        (uIoo (t * b) R) := by
      intro x hx
      rw [uIoo_of_le hRn] at hx
      have : b < x / t := by rw [lt_div_iff₀ ht]; linarith [hx.1]
      simp only [G, hAr _ this, hBr _ this]
    rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_add ((hφt.intervalIntegrable _ _).const_mul _)
      ((hφx.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc]
    have hφR : φ (R, t) = 0 := by
      apply (eq_zero_of_norm_gt hr _).1
      refine lt_of_lt_of_le ?_ (abs_fst_le_norm R t)
      rw [abs_of_nonneg (by linarith)]; exact hR
    rw [hφR, zero_sub]
    ring
  -- fan piece: change of variables `x = t η`
  have hmid : ∫ x in (t * a)..(t * b), G x = t * ∫ η in a..b,
      (A η * fderiv ℝ φ (t * η, t) (0, 1) + B η * fderiv ℝ φ (t * η, t) (1, 0)) := by
    rw [← intervalIntegral.smul_integral_comp_mul_left (f := G) t, smul_eq_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro η _
    simp only [G, mul_div_cancel_left₀ η ht.ne']
  rw [hstep1, hstep2, hleft, hright, hmid]
  ring

/-- **Weak identity for self-similar pairs.** Let `A, B : ℝ → ℝ` be bounded measurable profiles with
`A = aL`, `B = bL` for `η < a` and `A = aR`, `B = bR` for `η > b` (`a ≤ b`), satisfying the
*similarity identity* `∫_a^b (A ψ + (η A − B) ψ') dη = (b aR − bR) ψ(b) − (a aL − bL) ψ(a)` for every
`C¹` function `ψ`. Then `u = A(x/t)`, `w = B(x/t)` satisfy, for every `C¹` compactly supported `φ`,
`∬_{t>0} (u φ_t + w φ_x) + ∫ riemannData aL aR (x) φ(x,0) dx = 0`.

With `B = F ∘ A` this is the integral-solution identity for `u_t + F(u)_x = 0`
(`isIntegralSolution_of_similarity`); with `A = Ψ ∘ U`, `B = q ∘ U` it is the entropy identity
for an entropy pair `(Ψ, q)`. -/
theorem weak_identity_selfSimilar {A B : ℝ → ℝ} (hA : Measurable A) (hB : Measurable B) {C C' : ℝ}
    (hC : ∀ η, |A η| ≤ C) (hC' : ∀ η, |B η| ≤ C') {a b aL aR bL bR : ℝ} (hab : a ≤ b)
    (hAl : ∀ η, η < a → A η = aL) (hAr : ∀ η, b < η → A η = aR)
    (hBl : ∀ η, η < a → B η = bL) (hBr : ∀ η, b < η → B η = bR)
    (hsim : ∀ ψ ψ' : ℝ → ℝ, (∀ η, HasDerivAt ψ (ψ' η) η) → Continuous ψ' →
      ∫ η in a..b, (A η * ψ η + (η * A η - B η) * ψ' η) =
        (b * aR - bR) * ψ b - (a * aL - bL) * ψ a)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∫ p in {p : ℝ × ℝ | 0 < p.2},
        (A (p.1 / p.2) * fderiv ℝ φ p (0, 1) + B (p.1 / p.2) * fderiv ℝ φ p (1, 0))) +
      ∫ x, riemannData aL aR x * φ (x, 0) = 0 := by
  have hUm : Measurable fun p : ℝ × ℝ => A (p.1 / p.2) :=
    hA.comp (measurable_fst.div measurable_snd)
  have hBm : Measurable fun p : ℝ × ℝ => B (p.1 / p.2) :=
    hB.comp (measurable_fst.div measurable_snd)
  obtain ⟨r, hr⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  -- time horizon `T` and spatial radius `R`
  set T : ℝ := max r 0 + 1 with hT
  set R : ℝ := T * (1 + |a| + |b|) with hRdef
  have hT1 : 1 ≤ T := by have := le_max_right r 0; linarith
  have hrT : r < T := by have := le_max_left r 0; linarith
  have hTR : T ≤ R := by
    have : 1 ≤ 1 + |a| + |b| := by linarith [abs_nonneg (a), abs_nonneg (b)]
    nlinarith
  have hrR : r < R := hrT.trans_le hTR
  have hRc0 : ∀ t ∈ Icc (0 : ℝ) T, -R ≤ t * a := fun t ht => by
    have h1 : |t * a| ≤ T * |a| := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    have h2 : T * |a| ≤ R := by
      rw [hRdef]; nlinarith [abs_nonneg (a), abs_nonneg (b)]
    linarith [neg_abs_le (t * a)]
  have hRcn : ∀ t ∈ Icc (0 : ℝ) T, t * b ≤ R := fun t ht => by
    have h1 : |t * b| ≤ T * |b| := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    have h2 : T * |b| ≤ R := by
      rw [hRdef]; nlinarith [abs_nonneg (a), abs_nonneg (b)]
    linarith [le_abs_self (t * b)]
  -- the weak-form integrand `G` and its time slices `K`
  set G : ℝ × ℝ → ℝ := fun p =>
    A (p.1 / p.2) * fderiv ℝ φ p (0, 1) + B (p.1 / p.2) * fderiv ℝ φ p (1, 0) with hG
  set K : ℝ → ℝ := fun t => ∫ x, G (x, t) with hK
  have hGi : Integrable G := by
    have h1 : Integrable fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1) :=
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _)
    have h2 : Integrable fun p : ℝ × ℝ => fderiv ℝ φ p (1, 0) :=
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _)
    exact (h1.bdd_mul hUm.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]; exact hC _)).add
      (h2.bdd_mul hBm.aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC' _))
  -- Fubini
  have hS : {p : ℝ × ℝ | 0 < p.2} = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by ext p; simp
  have hfub : ∫ p in {p : ℝ × ℝ | 0 < p.2}, G p = ∫ t in Ioi (0 : ℝ), K t := by
    rw [hS]
    have hi : Integrable G ((volume.restrict (univ : Set ℝ)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict]; exact hGi.integrableOn
    have := integral_prod_symm G hi
    rw [Measure.prod_restrict, Measure.restrict_univ] at this
    exact this
  -- `K` vanishes for `t > T`
  have hKvan : ∀ t, T < t → K t = 0 := fun t ht => by
    have : ∀ x, G (x, t) = 0 := fun x => by
      have hn : r < ‖((x, t) : ℝ × ℝ)‖ := by
        refine lt_of_lt_of_le ?_ (abs_snd_le_norm x t)
        rw [abs_of_pos (by linarith)]; linarith
      simp [G, (eq_zero_of_norm_gt hr hn).2]
    simp [K, this]
  have hKint : IntervalIntegrable K volume 0 T := hGi.integral_prod_right.intervalIntegrable
  have hstep : ∫ t in Ioi (0 : ℝ), K t = ∫ t in (0 : ℝ)..T, K t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht => hKvan t (by
        simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
        exact ht.2 ht.1)
  -- the primitive `J`
  set Bf : ℝ → ℝ := fun t => ∫ η in a..b, A η * φ (t * η, t) with hBf
  set J : ℝ → ℝ := fun t => aL * (∫ x in (-R)..(t * a), φ (x, t)) +
    aR * (∫ x in (t * b)..R, φ (x, t)) + t * Bf t with hJ
  have hJd : ∀ t, HasDerivAt J
      (aL * (φ (t * a, t) * a - φ (-R, t) * 0 + ∫ x in (-R)..(t * a), fderiv ℝ φ (x, t) (0, 1)) +
        aR * (φ (R, t) * 0 - φ (t * b, t) * b + ∫ x in (t * b)..R, fderiv ℝ φ (x, t) (0, 1)) +
        (1 * Bf t + t * ∫ η in a..b, A η * fderiv ℝ φ (t * η, t) (η, 1))) t := fun t => by
    have h1 := LeibnizIntegralRule.hasDerivAt_intervalIntegral_moving hφ (hasDerivAt_const t (-R))
      (hasDerivAt_mul_const (a))
    have h2 := LeibnizIntegralRule.hasDerivAt_intervalIntegral_moving hφ (hasDerivAt_mul_const (b))
      (hasDerivAt_const t R)
    have h3 := hasDerivAt_fan_integral hA hC hφ hφc a b t
    exact ((h1.const_mul aL).add (h2.const_mul aR)).add ((hasDerivAt_id' t).mul h3)
  have hJcont : ContinuousOn J (Icc 0 T) := fun t _ => (hJd t).continuousAt.continuousWithinAt
  -- `J' = K` on `(0, T)`
  have hJK : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt J (K t) t := fun t ht => by
    refine (hJd t).congr_deriv ?_
    have hslice := slice_integral_eq_pair hA hB hC hC' hab hAl hAr hBl hBr hφ hφc hr hrR ht.1 (hRc0 t ⟨ht.1.le, ht.2.le⟩)
      (hRcn t ⟨ht.1.le, ht.2.le⟩)
    -- the similarity identity with `ψ(η) = φ(tη, t)`
    have hcurve : Continuous (fun η : ℝ => ((t * η, t) : ℝ × ℝ)) := continuous_curve t
    have hc1 : Continuous fun η => φ (t * η, t) := hφ.continuous.comp hcurve
    have hc2 : Continuous fun η => fderiv ℝ φ (t * η, t) (1, 0) :=
      continuous_fderiv_comp_apply hφ hcurve continuous_const
    have hc3 : Continuous fun η => fderiv ℝ φ (t * η, t) (0, 1) :=
      continuous_fderiv_comp_apply hφ hcurve continuous_const
    have hψ : ∀ η, HasDerivAt (fun η => φ (t * η, t)) (t * fderiv ℝ φ (t * η, t) (1, 0)) η :=
      fun η => by
      have hγ : HasDerivAt (fun η => (t * η, t)) ((t, 0) : ℝ × ℝ) η := by
        have := ((hasDerivAt_id' η).const_mul t).prodMk (hasDerivAt_const η t)
        rw [mul_one] at this
        exact this
      have h1 := HasFDerivAt.comp_hasDerivAt (f := fun η : ℝ => ((t * η, t) : ℝ × ℝ)) η
        (hφ.differentiable one_ne_zero (t * η, t)).hasFDerivAt hγ
      rw [fderiv_apply_t_zero] at h1
      exact h1
    have hψ' : Continuous fun η => t * fderiv ℝ φ (t * η, t) (1, 0) := continuous_const.mul hc2
    have hsim := hsim _ _ hψ hψ'
    -- integrability facts on `[a, b]`
    have hUint := intervalIntegrable_of_bounded hA hC a b
    have hFUint := intervalIntegrable_of_bounded hB hC'
      a b
    -- rewrite `Bf t + t Bf' t − t M` as the similarity integral
    have hcomb : Bf t + t * (∫ η in a..b, A η * fderiv ℝ φ (t * η, t) (η, 1)) -
        t * (∫ η in a..b,
          (A η * fderiv ℝ φ (t * η, t) (0, 1) + B η * fderiv ℝ φ (t * η, t) (1, 0))) =
        ∫ η in a..b, (A η * φ (t * η, t) +
          (η * A η - B η) * (t * fderiv ℝ φ (t * η, t) (1, 0))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add, ← intervalIntegral.integral_sub]
      · apply intervalIntegral.integral_congr
        intro η _
        beta_reduce
        rw [fderiv_apply_eta_one (t * η, t) η]
        ring
      · exact (hUint.mul_continuousOn hc1.continuousOn).add
          ((hUint.mul_continuousOn (by fun_prop)).const_mul t)
      · exact ((hUint.mul_continuousOn hc3.continuousOn).add
          (hFUint.mul_continuousOn hc2.continuousOn)).const_mul t
      · exact hUint.mul_continuousOn hc1.continuousOn
      · exact (hUint.mul_continuousOn (by fun_prop)).const_mul t
    simp only [K]
    rw [hslice]
    have : Bf t + t * (∫ η in a..b, A η * fderiv ℝ φ (t * η, t) (η, 1)) =
        t * (∫ η in a..b,
          (A η * fderiv ℝ φ (t * η, t) (0, 1) + B η * fderiv ℝ φ (t * η, t) (1, 0))) +
        ((b * aR - bR) * φ (t * b, t) - (a * aL - bL) * φ (t * a, t)) := by
      rw [← hsim, ← hcomb]; ring
    linear_combination this
  -- boundary values of `J`
  have hJT : J T = 0 := by
    have hz : ∀ x, φ (x, T) = 0 := fun x => by
      apply (eq_zero_of_norm_gt hr _).1
      refine lt_of_lt_of_le ?_ (abs_snd_le_norm x T)
      rw [abs_of_pos (by linarith)]; exact hrT
    have hB0 : Bf T = 0 := by simp [Bf, hz]
    simp [J, hz, hB0]
  have hJ0 : J 0 = ∫ x, riemannData aL aR x * φ (x, 0) := by
    have hgm : Measurable (riemannData aL aR) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    have hgb : ∀ x, |riemannData aL aR x| ≤ max |aL| |aR| := fun x => by
      unfold riemannData; split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hφ0c : Continuous fun x => φ (x, 0) := hφ.continuous.comp (by fun_prop)
    have hint : ∀ a b, IntervalIntegrable (fun x => riemannData aL aR x * φ (x, 0)) volume a b :=
      fun a b => (intervalIntegrable_of_bounded hgm hgb a b).mul_continuousOn hφ0c.continuousOn
    have hvan : ∀ x, x ∉ Ioc (-R) R → riemannData aL aR x * φ (x, 0) = 0 := fun x hx => by
      have hn : r < ‖((x, 0) : ℝ × ℝ)‖ := by
        refine lt_of_lt_of_le ?_ (abs_fst_le_norm x 0)
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hx | hx
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [(eq_zero_of_norm_gt hr hn).1, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-R) 0) (hint 0 R)]
    have hl : ∫ x in (-R)..0, riemannData aL aR x * φ (x, 0) = aL * ∫ x in (-R)..0, φ (x, 0) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_uIoo
      intro x hx
      rw [uIoo_of_le (by linarith)] at hx
      simp only [riemannData_of_neg hx.2]
    have hr' : ∫ x in (0 : ℝ)..R, riemannData aL aR x * φ (x, 0) = aR * ∫ x in (0 : ℝ)..R, φ (x, 0) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_uIoo
      intro x hx
      rw [uIoo_of_le (by linarith)] at hx
      simp only [riemannData_of_pos hx.1]
    rw [hl, hr']
    simp [J, Bf]
  -- assemble
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : (0 : ℝ) ≤ T) hJcont hJK hKint
  show (∫ p in {p : ℝ × ℝ | 0 < p.2}, G p) + ∫ x, riemannData aL aR x * φ (x, 0) = 0
  rw [hfub, hstep, hftc, hJT, ← hJ0]
  ring


/-- **Integral solutions from the similarity identity.** If the bounded measurable profile `U`
equals `uL` left of `a` and `uR` right of `b` (`a ≤ b`) and satisfies the similarity identity
`∫_a^b (U ψ + (η U − F(U)) ψ') dη = (b uR − F(uR)) ψ(b) − (a uL − F(uL)) ψ(a)` for every `C¹`
function `ψ`, then `u(x,t) = U(x/t)` is an integral solution of `u_t + F(u)_x = 0` with the
Riemann data `uL` (`x < 0`), `uR` (`x ≥ 0`). -/
theorem isIntegralSolution_of_similarity {F U : ℝ → ℝ} (hF : Continuous F) (hU : Measurable U)
    {C : ℝ} (hC : ∀ η, |U η| ≤ C) {a b uL uR : ℝ} (hab : a ≤ b)
    (hl : ∀ η, η < a → U η = uL) (hr : ∀ η, b < η → U η = uR)
    (hsim : ∀ ψ ψ' : ℝ → ℝ, (∀ η, HasDerivAt ψ (ψ' η) η) → Continuous ψ' →
      ∫ η in a..b, (U η * ψ η + (η * U η - F (U η)) * ψ' η) =
        (b * uR - F uR) * ψ b - (a * uL - F uL) * ψ a) :
    IsIntegralSolution F (riemannData uL uR) (fun x t => U (x / t)) := by
  have hUm : Measurable fun p : ℝ × ℝ => U (p.1 / p.2) :=
    hU.comp (measurable_fst.div measurable_snd)
  obtain ⟨C', hC'⟩ : ∃ C', ∀ η, |F (U η)| ≤ C' := by
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-C) C) hF.continuousOn
    exact ⟨C', fun η => by
      have := hC' (U η) (abs_le.mp (hC η))
      rwa [Real.norm_eq_abs] at this⟩
  refine ⟨hUm.aestronglyMeasurable, ⟨C, fun x t _ => hC _⟩, fun φ hφs hφc => ?_⟩
  have hφ : ContDiff ℝ 1 φ := hφs.of_le (WithTop.coe_le_coe.mpr le_top)
  exact weak_identity_selfSimilar hU (hF.measurable.comp hU) hC hC' hab hl hr
    (fun η hη => by simp only [Function.comp_apply, hl η hη])
    (fun η hη => by simp only [Function.comp_apply, hr η hη]) hsim hφ hφc

/-- The `x`-slice of the weak-form integrand for a self-similar function with a Riemann profile
(special case `B = F ∘ U` of `slice_integral_eq_pair`). -/
theorem slice_integral_eq {F U : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {n : ℕ} {c : ℕ → ℝ}
    {P P' : ℕ → ℝ → ℝ} {uL uR : ℝ} (h : RiemannProfile F U n c P P' uL uR) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {r : ℝ}
    (hr : tsupport φ ⊆ Metric.closedBall 0 r) {R t : ℝ} (hR : r < R) (ht : 0 < t)
    (hR0 : -R ≤ t * c 0) (hRn : t * c n ≤ R) :
    ∫ x, (U (x / t) * fderiv ℝ φ (x, t) (0, 1) + F (U (x / t)) * fderiv ℝ φ (x, t) (1, 0)) =
      uL * (∫ x in (-R)..(t * c 0), fderiv ℝ φ (x, t) (0, 1)) + F uL * φ (t * c 0, t) +
      (uR * (∫ x in (t * c n)..R, fderiv ℝ φ (x, t) (0, 1)) - F uR * φ (t * c n, t)) +
      t * ∫ η in c 0..c n,
        (U η * fderiv ℝ φ (t * η, t) (0, 1) + F (U η) * fderiv ℝ φ (t * η, t) (1, 0)) := by
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨C', hC'⟩ : ∃ C', ∀ η, |F (U η)| ≤ C' := by
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-C) C) hF.continuous.continuousOn
    exact ⟨C', fun η => by
      have := hC' (U η) (abs_le.mp (hC η))
      rwa [Real.norm_eq_abs] at this⟩
  exact slice_integral_eq_pair h.measurable (hF.continuous.measurable.comp h.measurable) hC hC'
    h.c_zero_le_c_n h.left h.right (fun η hη => by simp only [Function.comp_apply, h.left η hη])
    (fun η hη => by simp only [Function.comp_apply, h.right η hη]) hφ hφc hr hR ht hR0 hRn

/-- **Self-similar Riemann solutions are integral solutions.** If `U` is a Riemann profile for the
flux `F ∈ C¹` (piecewise `C¹`, constant states / centred fans, Rankine–Hugoniot at every jump), then
`u(x,t) = U(x/t)` is an integral solution of `u_t + F(u)_x = 0` with the Riemann initial data
`uL` (`x < 0`), `uR` (`x ≥ 0`). -/
theorem isIntegralSolution_selfSimilar {F U : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {n : ℕ} {c : ℕ → ℝ}
    {P P' : ℕ → ℝ → ℝ} {uL uR : ℝ} (h : RiemannProfile F U n c P P' uL uR) :
    IsIntegralSolution F (riemannData uL uR) (fun x t => U (x / t)) := by
  obtain ⟨C, hC⟩ := h.bounded
  exact isIntegralSolution_of_similarity hF.continuous h.measurable hC h.c_zero_le_c_n h.left
    h.right fun ψ ψ' hψ hψ' => h.integral_similarity hF hψ hψ'

/-! ### The Burgers flux -/

/-- The Burgers flux `F(u) = u²/2`. -/
noncomputable def burgersFlux (u : ℝ) : ℝ := u ^ 2 / 2

theorem contDiff_burgersFlux : ContDiff ℝ 1 burgersFlux := by
  unfold burgersFlux; fun_prop

theorem hasDerivAt_burgersFlux (u : ℝ) : HasDerivAt burgersFlux u u := by
  have h := ((hasDerivAt_pow 2 u).div_const 2)
  have h' : HasDerivAt burgersFlux (↑(2 : ℕ) * u ^ (2 - 1) / 2) u := h
  convert h' using 1
  push_cast; ring

/-- `F'(u) = u` for the Burgers flux. -/
theorem deriv_burgersFlux (u : ℝ) : deriv burgersFlux u = u := (hasDerivAt_burgersFlux u).deriv

/-- **Rankine–Hugoniot for Burgers**: the shock speed between `a` and `b` is `(a + b)/2`. -/
theorem burgersFlux_rankineHugoniot (a b : ℝ) :
    (a + b) / 2 * (a - b) = burgersFlux a - burgersFlux b := by
  unfold burgersFlux; ring

end Hyperbolic
