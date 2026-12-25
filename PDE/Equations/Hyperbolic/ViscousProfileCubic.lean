import PDE.Basics.Wave.WaveEnergyConservation1D
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Viscous shock profiles and the Oleinik chord condition for the cubic flux

For the scalar conservation law `v_t + p(v)_x = 0` with a shock from the state `b` (behind, `x < st`)
to the state `a` (ahead, `x > st`) moving with the Rankine–Hugoniot speed `s = (p(a) − p(b))/(a − b)`,
a **viscous profile** is a travelling wave `v(x,t) = y((x − st)/ε)` of the viscous equation
`v_t + p(v)_x = ε v_xx` with `y(−∞) = b`, `y(+∞) = a`.

* `travelingWave_pde` — the travelling-wave reduction: `v = y((x − st)/ε)` satisfies
  `v_t + p'(v) v_x − ε v_xx = (y'(p'(y) − s) − y'')/ε`, so the viscous equation is
  `y'' = (p'(y) − s) y'`.
* `firstIntegral` — integrating once with `y(−∞) = b`, `y'(−∞) = 0` gives the profile ODE
  `y' = F(y)`, `F(y) = p(y) − p(b) − s (y − b)`.
* For the cubic flux `p(v) = v³ − v` (`cubicFlux`) and `s = a² + ab + b² − 1`
  (`cubicShockSpeed`, which is the Rankine–Hugoniot speed, `cubicShockSpeed_spec`):
  `F(y) = (y − a)(y − b)(y + a + b)` (`cubicF_factor`), `p'(a) − s = (a − b)(2a + b)`,
  `p'(b) − s = −(a − b)(a + 2b)` (`lambda_a`, `lambda_b`), and the **zero-viscosity (chord) condition**
  `(a − b) F(y) > 0` strictly between `a` and `b` — the sign of `y' = F(y)` needed to travel from `b`
  to `a` — is equivalent to the **linear-stability condition** `p'(a) ≤ s ≤ p'(b)`
  (`chordCondition_iff_linearStability`).
* For the quartic flux `q(v) = (v² − 1)²` with `a = −3/2`, `b = 1`: `s = −5/8`, the linear
  condition `q'(a) ≤ s ≤ q'(b)` holds (`quartic_linearStability`) but the chord condition fails
  since `F(0) = 3/8 > 0` (`quartic_not_chordCondition`): the two criteria differ.
-/

open Set Filter Topology Wave

namespace Hyperbolic.ViscousProfile

/-! ### Travelling waves and the profile ODE -/

/-- The travelling wave `v(x,t) = y((x − st)/ε)`. -/
noncomputable def travelingWave (y : ℝ → ℝ) (s ε : ℝ) (x t : ℝ) : ℝ := y ((x - s * t) / ε)

theorem hasDerivAt_travelingWave_x {y : ℝ → ℝ} (hy : Differentiable ℝ y) {s ε : ℝ} (x t : ℝ) :
    HasDerivAt (fun x => travelingWave y s ε x t) (deriv y ((x - s * t) / ε) * (1 / ε)) x := by
  have h1 : HasDerivAt (fun x => (x - s * t) / ε) (1 / ε) x := by
    have := ((hasDerivAt_id x).sub_const (s * t)).div_const ε
    simpa using this
  exact (hy _).hasDerivAt.comp x h1

theorem hasDerivAt_travelingWave_t {y : ℝ → ℝ} (hy : Differentiable ℝ y) {s ε : ℝ} (x t : ℝ) :
    HasDerivAt (fun t => travelingWave y s ε x t) (deriv y ((x - s * t) / ε) * (-s / ε)) t := by
  have h1 : HasDerivAt (fun t => (x - s * t) / ε) (-s / ε) t := by
    have h0 : HasDerivAt (fun t : ℝ => x - s * t) (0 - s * 1) t :=
      (hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul s)
    have h0' : HasDerivAt (fun t : ℝ => (x - s * t) / ε) ((0 - s * 1) / ε) t := h0.div_const ε
    convert h0' using 1
    ring
  exact (hy _).hasDerivAt.comp t h1

/-- **Travelling-wave reduction.** For `y ∈ C²` and `ε ≠ 0`, the travelling wave satisfies
`v_t + p'(v) v_x − ε v_xx = (y'(z)(p'(y z) − s) − y''(z))/ε` at `z = (x − st)/ε`; hence it solves
the viscous equation `v_t + p(v)_x = ε v_xx` at `(x,t)` iff `y'' = (p'(y) − s) y'` at `z`. -/
theorem travelingWave_pde {p y : ℝ → ℝ} (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y))
    {s ε : ℝ} (hε : ε ≠ 0) (x t : ℝ) :
    dt (travelingWave y s ε) x t + deriv p (travelingWave y s ε x t) * dx (travelingWave y s ε) x t -
        ε * dxx (travelingWave y s ε) x t =
      (deriv y ((x - s * t) / ε) * (deriv p (y ((x - s * t) / ε)) - s) -
        deriv (deriv y) ((x - s * t) / ε)) / ε := by
  have hx := hasDerivAt_travelingWave_x hy (s := s) (ε := ε) x t
  have ht := hasDerivAt_travelingWave_t hy (s := s) (ε := ε) x t
  have hdx : (fun x => deriv (fun ξ => travelingWave y s ε ξ t) x) =
      fun x => deriv y ((x - s * t) / ε) * (1 / ε) :=
    funext fun x => (hasDerivAt_travelingWave_x hy x t).deriv
  have hxx : HasDerivAt (fun x => deriv y ((x - s * t) / ε) * (1 / ε))
      (deriv (deriv y) ((x - s * t) / ε) * (1 / ε) * (1 / ε)) x := by
    have h1 : HasDerivAt (fun x => (x - s * t) / ε) (1 / ε) x := by
      have := ((hasDerivAt_id x).sub_const (s * t)).div_const ε
      simpa using this
    exact ((hy' _).hasDerivAt.comp x h1).mul_const (1 / ε)
  simp only [dt, dx, dxx]
  rw [ht.deriv, hx.deriv, hdx, hxx.deriv]
  simp only [travelingWave]
  field_simp
  ring

/-- **First integral of the profile equation.** If `y'' = (p'(y) − s) y'` on `ℝ`, `y → b` and
`y' → 0` at `−∞`, then `y' = F(y)` with `F(y) = p(y) − p(b) − s (y − b)`. -/
theorem firstIntegral {p y : ℝ → ℝ} (hp : Differentiable ℝ p) (hy : Differentiable ℝ y)
    (hy' : Differentiable ℝ (deriv y)) {s b : ℝ}
    (hode : ∀ z, deriv (deriv y) z = (deriv p (y z) - s) * deriv y z)
    (hb : Tendsto y atBot (𝓝 b)) (hb' : Tendsto (deriv y) atBot (𝓝 0)) (z : ℝ) :
    deriv y z = p (y z) - p b - s * (y z - b) := by
  set h : ℝ → ℝ := fun z => deriv y z - (p (y z) - p b - s * (y z - b)) with hh
  have hd : ∀ z, HasDerivAt h 0 z := fun z => by
    have h1 : HasDerivAt (deriv y) (deriv (deriv y) z) z := (hy' z).hasDerivAt
    have h2 : HasDerivAt (fun z => p (y z)) (deriv p (y z) * deriv y z) z :=
      (hp (y z)).hasDerivAt.comp z (hy z).hasDerivAt
    have h3 : HasDerivAt (fun z => p (y z) - p b - s * (y z - b))
        (deriv p (y z) * deriv y z - s * deriv y z) z :=
      (h2.sub_const (p b)).sub (((hy z).hasDerivAt.sub_const b).const_mul s)
    have h4 : HasDerivAt h (deriv (deriv y) z - (deriv p (y z) * deriv y z - s * deriv y z)) z :=
      h1.sub h3
    convert h4 using 1
    rw [hode z]; ring
  have hconst : ∀ z, h z = h 0 := fun z =>
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z 0
  have hlim : Tendsto h atBot (𝓝 (0 - (p b - p b - s * (b - b)))) :=
    hb'.sub ((((hp.continuous.tendsto b).comp hb).sub_const (p b)).sub ((hb.sub_const b).const_mul s))
  have hlim' : Tendsto h atBot (𝓝 (h 0)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun z => (hconst z).symm)
  have h0 : h 0 = 0 - (p b - p b - s * (b - b)) := tendsto_nhds_unique hlim' hlim
  have hz := hconst z
  rw [h0] at hz
  simp only [hh] at hz
  linarith

/-! ### The cubic flux -/

/-- The cubic flux `p(v) = v(v² − 1) = v³ − v`. -/
noncomputable def cubicFlux (v : ℝ) : ℝ := v ^ 3 - v

theorem hasDerivAt_cubicFlux (v : ℝ) : HasDerivAt cubicFlux (3 * v ^ 2 - 1) v := by
  have h := (hasDerivAt_pow 3 v).sub (hasDerivAt_id v)
  have h' : HasDerivAt cubicFlux (↑(3 : ℕ) * v ^ (3 - 1) - 1) v := h
  convert h' using 1
  push_cast; ring

theorem deriv_cubicFlux (v : ℝ) : deriv cubicFlux v = 3 * v ^ 2 - 1 := (hasDerivAt_cubicFlux v).deriv

theorem differentiable_cubicFlux : Differentiable ℝ cubicFlux := fun v => (hasDerivAt_cubicFlux v).differentiableAt

/-- The shock speed `s = a² + ab + b² − 1`. -/
def cubicShockSpeed (a b : ℝ) : ℝ := a ^ 2 + a * b + b ^ 2 - 1

/-- Rankine–Hugoniot: `s (a − b) = p(a) − p(b)`. -/
theorem cubicShockSpeed_spec (a b : ℝ) :
    cubicShockSpeed a b * (a - b) = cubicFlux a - cubicFlux b := by
  unfold cubicShockSpeed cubicFlux; ring

/-- The profile right-hand side `F(y) = p(y) − p(b) − s (y − b)`. -/
noncomputable def profileF (p : ℝ → ℝ) (s b y : ℝ) : ℝ := p y - p b - s * (y - b)

/-- `F(y) = (y − a)(y − b)(y + a + b)` for the cubic flux. -/
theorem cubicF_factor (a b y : ℝ) :
    profileF cubicFlux (cubicShockSpeed a b) b y = (y - a) * (y - b) * (y + a + b) := by
  unfold profileF cubicFlux cubicShockSpeed; ring

/-- `λ_a = p'(a) − s = (a − b)(2a + b)`. -/
theorem lambda_a (a b : ℝ) : deriv cubicFlux a - cubicShockSpeed a b = (a - b) * (2 * a + b) := by
  rw [deriv_cubicFlux]; unfold cubicShockSpeed; ring

/-- `λ_b = p'(b) − s = −(a − b)(a + 2b)`. -/
theorem lambda_b (a b : ℝ) : deriv cubicFlux b - cubicShockSpeed a b = -((a - b) * (a + 2 * b)) := by
  rw [deriv_cubicFlux]; unfold cubicShockSpeed; ring

/-- **Zero-viscosity (chord) condition**: `(a − b) F(y) > 0` for every `y` strictly between `a` and
`b` — the sign of `y' = F(y)` required for a profile from `b` at `−∞` to `a` at `+∞`. -/
def ChordCondition (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ y, min a b < y → y < max a b → 0 < (a - b) * F y

/-- **Linear-stability condition** `p'(a) ≤ s ≤ p'(b)`. -/
def LinearStability (p : ℝ → ℝ) (a b s : ℝ) : Prop := deriv p a ≤ s ∧ s ≤ deriv p b

/-- **For the cubic flux the two criteria agree**: the chord condition for
`F(y) = (y − a)(y − b)(y + a + b)` holds iff `p'(a) ≤ s ≤ p'(b)`, i.e. iff
`(a − b)(2a + b) ≤ 0` and `(a − b)(a + 2b) ≤ 0`. -/
theorem chordCondition_iff_linearStability {a b : ℝ} (hab : a ≠ b) :
    ChordCondition (profileF cubicFlux (cubicShockSpeed a b) b) a b ↔
      LinearStability cubicFlux a b (cubicShockSpeed a b) := by
  unfold ChordCondition LinearStability
  simp only [cubicF_factor]
  have hla := lambda_a a b
  have hlb := lambda_b a b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · -- `a < b`: need `F < 0` on `(a, b)`, i.e. `2a + b ≥ 0`
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    constructor
    · intro h
      have h2 : 0 ≤ 2 * a + b := by
        by_contra hneg
        push_neg at hneg
        -- take `y = a + δ` with `δ = min (b − a) (−(2a + b)) / 2`
        set δ := min (b - a) (-(2 * a + b)) / 2 with hδ
        have hδpos : 0 < δ := by
          have : 0 < min (b - a) (-(2 * a + b)) := lt_min (by linarith) (by linarith)
          linarith
        have hδ1 : δ < b - a := by
          have := min_le_left (b - a) (-(2 * a + b)); linarith
        have hδ2 : δ < -(2 * a + b) := by
          have := min_le_right (b - a) (-(2 * a + b)); linarith
        have hy := h (a + δ) (by linarith) (by linarith)
        have h3 : 0 < (a + δ - a) * (a + δ - b) * (a + δ + a + b) := by
          have e1 : 0 < a + δ - a := by linarith
          have e2 : a + δ - b < 0 := by linarith
          have e3 : a + δ + a + b < 0 := by linarith
          exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg e1 e2) e3
        nlinarith
      constructor
      · nlinarith
      · nlinarith
    · rintro ⟨h1, h2⟩ y hy1 hy2
      have h2a : 0 ≤ 2 * a + b := by nlinarith
      have e1 : 0 < y - a := by linarith
      have e2 : y - b < 0 := by linarith
      have e3 : 0 < y + a + b := by linarith
      have : (y - a) * (y - b) * (y + a + b) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg e1 e2) e3
      nlinarith
  · -- `b < a`: need `F > 0` on `(b, a)`, i.e. `2a + b ≤ 0`
    rw [min_eq_right hgt.le, max_eq_left hgt.le]
    constructor
    · intro h
      have h2 : 2 * a + b ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        set δ := min (a - b) (2 * a + b) / 2 with hδ
        have hδpos : 0 < δ := by
          have : 0 < min (a - b) (2 * a + b) := lt_min (by linarith) hpos
          linarith
        have hδ1 : δ < a - b := by
          have := min_le_left (a - b) (2 * a + b); linarith
        have hδ2 : δ < 2 * a + b := by
          have := min_le_right (a - b) (2 * a + b); linarith
        have hy := h (a - δ) (by linarith) (by linarith)
        have h3 : (a - δ - a) * (a - δ - b) * (a - δ + a + b) < 0 := by
          have e1 : a - δ - a < 0 := by linarith
          have e2 : 0 < a - δ - b := by linarith
          have e3 : 0 < a - δ + a + b := by linarith
          exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos e1 e2) e3
        nlinarith
      constructor
      · nlinarith
      · nlinarith
    · rintro ⟨h1, h2⟩ y hy1 hy2
      have h2a : 2 * a + b ≤ 0 := by nlinarith
      have e1 : y - a < 0 := by linarith
      have e2 : 0 < y - b := by linarith
      have e3 : y + a + b < 0 := by linarith
      have : 0 < (y - a) * (y - b) * (y + a + b) :=
        mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos e1 e2) e3
      nlinarith

/-! ### The quartic flux: the criteria differ -/

/-- The quartic flux `q(v) = (v² − 1)²`. -/
noncomputable def quarticFlux (v : ℝ) : ℝ := (v ^ 2 - 1) ^ 2

theorem hasDerivAt_quarticFlux (v : ℝ) : HasDerivAt quarticFlux (4 * v * (v ^ 2 - 1)) v := by
  have h1 : HasDerivAt (fun v : ℝ => v ^ 2 - 1) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).sub_const (1 : ℝ)
  have h2 := (hasDerivAt_pow 2 (v ^ 2 - 1)).comp v h1
  have h3 : HasDerivAt quarticFlux (↑(2 : ℕ) * (v ^ 2 - 1) ^ (2 - 1) * (2 * v)) v := h2
  convert h3 using 1
  push_cast; ring

theorem deriv_quarticFlux (v : ℝ) : deriv quarticFlux v = 4 * v * (v ^ 2 - 1) :=
  (hasDerivAt_quarticFlux v).deriv

/-- For `a = −3/2`, `b = 1` the Rankine–Hugoniot speed is `s = −5/8`. -/
theorem quartic_shockSpeed : (-5 / 8 : ℝ) * (-3 / 2 - 1) = quarticFlux (-3 / 2) - quarticFlux 1 := by
  unfold quarticFlux; norm_num

/-- The **linear-stability condition holds** for the quartic shock `a = −3/2`, `b = 1`, `s = −5/8`:
`q'(a) = −15/2 ≤ −5/8 ≤ 0 = q'(b)`. -/
theorem quartic_linearStability : LinearStability quarticFlux (-3 / 2) 1 (-5 / 8) := by
  unfold LinearStability
  rw [deriv_quarticFlux, deriv_quarticFlux]
  norm_num

/-- `F_{a,b}(y) = q(y) − q(a) − s(y − a) = y⁴ − 2y² + 5y/8 + 3/8` for `a = −3/2`, `s = −5/8`. -/
theorem quartic_profileF (y : ℝ) :
    quarticFlux y - quarticFlux (-3 / 2) - (-5 / 8) * (y - (-3 / 2)) =
      y ^ 4 - 2 * y ^ 2 + 5 / 8 * y + 3 / 8 := by
  unfold quarticFlux; ring

/-- The **chord condition fails** for the quartic shock: a profile from `b = 1` down to `a = −3/2`
would need `F < 0` on `(−3/2, 1)`, but `F(0) = 3/8 > 0`. -/
theorem quartic_not_chordCondition :
    ¬ ChordCondition (fun y => quarticFlux y - quarticFlux (-3 / 2) - (-5 / 8) * (y - (-3 / 2)))
      (-3 / 2) 1 := by
  intro h
  have h0 := h 0 (by norm_num) (by norm_num)
  simp only [quartic_profileF] at h0
  norm_num at h0

end Hyperbolic.ViscousProfile
