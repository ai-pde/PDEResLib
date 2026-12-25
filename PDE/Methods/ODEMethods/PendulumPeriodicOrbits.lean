import PDE.Methods.ODEMethods.LipschitzGlobalExistenceTwoSided
import PDE.Methods.ODEMethods.LocallyLipschitzUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Ring.Periodic

/-!
# Periodic orbits of the mathematical pendulum `x'' = -sin x`

Companion to `pde_latex/PDE/Methods/ODEMethods/PendulumPeriodicOrbits.tex`.

We study the pendulum `x'' = -sin x` as the planar system `x' = v`, `v' = -sin x`
(`Pendulum.IsSolution x v`), whose field `(x, v) ↦ (v, -sin x)` is globally Lipschitz and `C¹`:

* `Pendulum.exists_solution` — global (two-sided) existence through every initial datum;
* `Pendulum.IsSolution.eq_of_eq` — uniqueness;
* `Pendulum.IsSolution.energy_eq` — conservation of `E = v²/2 + 1 - cos x`;
* `Pendulum.IsSolution.reflect`, `Pendulum.IsSolution.oddReflect` — the reversibility
  symmetries `t ↦ 2t₁ - t` and `(x, v)(t) ↦ (-x, v)(-t)`;
* `Pendulum.IsSolution.exists_zero_vel` — the librational solution with `x(0) = 0`,
  `0 < v(0) < 2` (energy below the separatrix level `2`) has a turning time `t₁ > 0` with
  `v(t₁) = 0`;
* `Pendulum.IsSolution.periodic_of_zero_vel` — such a solution is `4t₁`-periodic;
* `Pendulum.exists_periodic_solution` — **for every `v₀ ∈ (0, 2)` there is a nonconstant periodic
  solution with `x(0) = 0`, `x'(0) = v₀`**, and `Pendulum.orbit_disjoint` — solutions with
  different `v₀` have disjoint phase-plane orbits (different energies), so these are pairwise
  distinct periodic orbits (uncountably many, one for each energy level in `(0, 2)`).
-/

open Set Filter Topology Real

namespace Pendulum

/-- The phase-plane field `(x, v) ↦ (v, -sin x)` of the pendulum. -/
noncomputable def field (z : ℝ × ℝ) : ℝ × ℝ := (z.2, -sin z.1)

theorem contDiff_field : ContDiff ℝ 1 field :=
  contDiff_snd.prodMk (contDiff_sin.comp contDiff_fst).neg

theorem lipschitzWith_field : LipschitzWith 1 field := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  simp only [field, Prod.dist_eq, NNReal.coe_one, one_mul]
  apply max_le
  · exact le_max_right _ _
  · calc dist (-sin z.1) (-sin w.1) = dist (sin z.1) (sin w.1) := dist_neg_neg _ _
      _ ≤ dist z.1 w.1 := by
          have := lipschitzWith_sin.dist_le_mul z.1 w.1
          simpa using this
      _ ≤ max (dist z.1 w.1) (dist z.2 w.2) := le_max_left _ _

/-- `(x, v)` solves the pendulum system `x' = v`, `v' = -sin x` on `ℝ`. -/
structure IsSolution (x v : ℝ → ℝ) : Prop where
  hx : ∀ t, HasDerivAt x (v t) t
  hv : ∀ t, HasDerivAt v (-sin (x t)) t

namespace IsSolution

variable {x v : ℝ → ℝ}

theorem hasDerivAt_pair (h : IsSolution x v) (t : ℝ) :
    HasDerivAt (fun s => (x s, v s)) (field (x t, v t)) t :=
  (h.hx t).prodMk (h.hv t)

theorem continuous_x (h : IsSolution x v) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t => (h.hx t).continuousAt

theorem continuous_v (h : IsSolution x v) : Continuous v :=
  continuous_iff_continuousAt.mpr fun t => (h.hv t).continuousAt

/-- **Uniqueness**: two solutions with the same position and velocity at some time coincide. -/
theorem eq_of_eq {x₁ v₁ x₂ v₂ : ℝ → ℝ} (h₁ : IsSolution x₁ v₁) (h₂ : IsSolution x₂ v₂) {t₀ : ℝ}
    (hx : x₁ t₀ = x₂ t₀) (hv : v₁ t₀ = v₂ t₀) : x₁ = x₂ ∧ v₁ = v₂ := by
  have h := LocallyLipschitzODE.eq_of_contDiff_global contDiff_field h₁.hasDerivAt_pair
    h₂.hasDerivAt_pair (t₀ := t₀) (by rw [hx, hv])
  constructor
  · funext t; exact congrArg Prod.fst (congrFun h t)
  · funext t; exact congrArg Prod.snd (congrFun h t)

/-- The mechanical energy `v²/2 + 1 - cos x`. -/
noncomputable def energy (x v : ℝ) : ℝ := v ^ 2 / 2 + 1 - cos x

/-- **Conservation of energy.** -/
theorem energy_eq (h : IsSolution x v) (t : ℝ) : energy (x t) (v t) = energy (x 0) (v 0) := by
  have hd : ∀ s, HasDerivAt (fun s => energy (x s) (v s)) 0 s := by
    intro s
    have h1' := ((h.hv s).pow 2).div_const 2
    have h1 : HasDerivAt (fun s => v s ^ 2 / 2) (v s * (-sin (x s))) s :=
      h1'.congr_deriv (by norm_num; ring)
    have h2 : HasDerivAt (fun s => cos (x s)) (-sin (x s) * v s) s :=
      (hasDerivAt_cos (x s)).comp s (h.hx s)
    have h3 : HasDerivAt (fun s => v s ^ 2 / 2 + 1 - cos (x s))
        (v s * (-sin (x s)) - (-sin (x s) * v s)) s :=
      (h1.add_const 1).sub h2
    have h4 : v s * (-sin (x s)) - (-sin (x s) * v s) = 0 := by ring
    rw [h4] at h3
    exact h3
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Time-reversal symmetry about `t₁`**: `(x(2t₁ - t), -v(2t₁ - t))` is again a solution. -/
theorem reflect (h : IsSolution x v) (t₁ : ℝ) :
    IsSolution (fun t => x (2 * t₁ - t)) (fun t => -v (2 * t₁ - t)) := by
  have hlin : ∀ t, HasDerivAt (fun t : ℝ => 2 * t₁ - t) (-1) t := fun t => by
    have := (hasDerivAt_id t).const_sub (2 * t₁)
    simpa using this
  constructor
  · intro t
    have := (h.hx (2 * t₁ - t)).comp t (hlin t)
    exact this.congr_deriv (by ring)
  · intro t
    have := ((h.hv (2 * t₁ - t)).comp t (hlin t)).neg
    exact this.congr_deriv (by ring)

/-- **Odd reflection**: `(-x(-t), v(-t))` is again a solution. -/
theorem oddReflect (h : IsSolution x v) : IsSolution (fun t => -x (-t)) (fun t => v (-t)) := by
  constructor
  · intro t
    have := ((h.hx (-t)).comp t (hasDerivAt_neg t)).neg
    exact this.congr_deriv (by ring)
  · intro t
    have := (h.hv (-t)).comp t (hasDerivAt_neg t)
    exact this.congr_deriv (by simp)

/-- At a turning time `t₁` (`v(t₁) = 0`) the solution is symmetric: `x(2t₁ - t) = x(t)`. -/
theorem symm_of_zero_vel (h : IsSolution x v) {t₁ : ℝ} (ht₁ : v t₁ = 0) (t : ℝ) :
    x (2 * t₁ - t) = x t := by
  have hr := h.reflect t₁
  have heq := eq_of_eq hr h (t₀ := t₁)
    (by show x (2 * t₁ - t₁) = x t₁; congr 1; ring)
    (by show -v (2 * t₁ - t₁) = v t₁; rw [show 2 * t₁ - t₁ = t₁ by ring, ht₁]; ring)
  exact congrFun heq.1 t

/-- A solution through `x(0) = 0` is odd: `x(-t) = -x(t)`. -/
theorem odd_of_zero (h : IsSolution x v) (hx0 : x 0 = 0) (t : ℝ) : x (-t) = -x t := by
  have hr := h.oddReflect
  have heq := eq_of_eq hr h (t₀ := 0) (by show -x (-0) = x 0; rw [neg_zero, hx0]; ring)
    (by show v (-0) = v 0; rw [neg_zero])
  have := congrFun heq.1 t
  linarith

/-- **Periodicity from the two symmetries**: if `x(0) = 0` and `v(t₁) = 0`, then `x` is
`4t₁`-periodic. -/
theorem periodic_of_zero_vel (h : IsSolution x v) (hx0 : x 0 = 0) {t₁ : ℝ} (ht₁ : v t₁ = 0) :
    Function.Periodic x (4 * t₁) := by
  intro t
  have hR := h.symm_of_zero_vel ht₁
  have hO := h.odd_of_zero hx0
  calc x (t + 4 * t₁) = x (2 * t₁ - (t + 4 * t₁)) := (hR _).symm
    _ = x (-(t + 2 * t₁)) := by ring_nf
    _ = -x (t + 2 * t₁) := hO _
    _ = -x (2 * t₁ - (t + 2 * t₁)) := by rw [hR]
    _ = -x (-t) := by ring_nf
    _ = x t := by rw [hO]; ring

/-- The velocity of a periodic solution is periodic. -/
theorem periodic_v (h : IsSolution x v) {T : ℝ} (hper : Function.Periodic x T) :
    Function.Periodic v T := by
  intro t
  have h1 : HasDerivAt (fun s => x (s + T)) (v (t + T)) t := by
    have := (h.hx (t + T)).comp t ((hasDerivAt_id t).add_const T)
    exact this.congr_deriv (mul_one _)
  have h2 : (fun s => x (s + T)) = x := funext hper
  rw [h2] at h1
  exact h1.unique (h.hx t)

/-- **Existence of a turning time.** For the solution with `x(0) = 0` and `0 < v(0) < 2`
(energy `v(0)²/2 < 2`, below the separatrix), there is `t₁ > 0` with `v(t₁) = 0`. -/
theorem exists_zero_vel (h : IsSolution x v) (hx0 : x 0 = 0) (hv0 : 0 < v 0) (hv2 : v 0 < 2) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ v t₁ = 0 := by
  by_contra hcon
  push Not at hcon
  -- energy: `cos (x t) ≥ κ := 1 - v(0)²/2 > -1`
  set κ : ℝ := 1 - v 0 ^ 2 / 2 with hκ
  have hκ1 : -1 < κ := by rw [hκ]; nlinarith
  have hκle : κ ≤ 1 := by rw [hκ]; nlinarith
  have hcos : ∀ t, κ ≤ cos (x t) := by
    intro t
    have hE := h.energy_eq t
    simp only [energy, hx0, cos_zero] at hE
    nlinarith [sq_nonneg (v t)]
  -- Step 1: `v > 0` on `[0, ∞)`
  have hvpos : ∀ t, 0 ≤ t → 0 < v t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hne : v t ≠ 0 := by
      intro h0
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact hv0.ne' h0
      · exact hcon t hlt h0
    have hlt : v t < 0 := lt_of_le_of_ne hle hne
    have hIVT := intermediate_value_Icc' ht h.continuous_v.continuousOn
    have h0mem : (0 : ℝ) ∈ Icc (v t) (v 0) := ⟨hlt.le, hv0.le⟩
    obtain ⟨s, hs, hs0⟩ := hIVT h0mem
    have hs_ne : s ≠ 0 := by
      intro hs_eq; rw [hs_eq] at hs0; exact hv0.ne' hs0
    exact hcon s (lt_of_le_of_ne hs.1 (Ne.symm hs_ne)) hs0
  -- `x` is strictly increasing on `[0, ∞)`, hence `x ≥ 0` there
  have hxmono : StrictMonoOn x (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuous_x.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(h.hx t).deriv]
    exact hvpos t (le_of_lt ht)
  have hxnn : ∀ t, 0 ≤ t → 0 ≤ x t := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [hx0]
    · have := hxmono (a := 0) (b := t) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) hlt
      rw [hx0] at this; exact this.le
  -- Step 2: `x < π` on `[0, ∞)`
  have hxpi : ∀ t, 0 ≤ t → x t < π := by
    intro t ht
    by_contra hge
    push Not at hge
    have hIVT := intermediate_value_Icc ht h.continuous_x.continuousOn
    have hmem : π ∈ Icc (x 0) (x t) := ⟨by rw [hx0]; exact pi_pos.le, hge⟩
    obtain ⟨s, -, hs⟩ := hIVT hmem
    have := hcos s
    rw [hs, cos_pi] at this
    linarith
  -- consequently `x t ≤ arccos κ < π`
  have harc_lt : arccos κ < π := arccos_lt_pi.mpr hκ1
  have hxarc : ∀ t, 0 ≤ t → x t ≤ arccos κ := by
    intro t ht
    by_contra hgt
    push Not at hgt
    have := cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg κ) (hxpi t ht).le hgt
    rw [cos_arccos hκ1.le hκle] at this
    linarith [hcos t]
  -- Step 3: on `[1, ∞)`, `x ∈ [x 1, arccos κ] ⊆ (0, π)`
  have hx1pos : 0 < x 1 := by
    have := hxmono (a := 0) (b := 1) (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
    rwa [hx0] at this
  have hx1le : x 1 ≤ arccos κ := hxarc 1 zero_le_one
  -- Step 4: `sin ≥ m > 0` on `[x 1, arccos κ]`
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx1le)
    continuous_sin.continuousOn (s := Icc (x 1) (arccos κ))
  set m : ℝ := sin s₀ with hm
  have hmpos : 0 < m := sin_pos_of_pos_of_lt_pi (by linarith [hs₀.1]) (by linarith [hs₀.2])
  have hsin_ge : ∀ t, 1 ≤ t → m ≤ sin (x t) := by
    intro t ht
    apply hmin
    exact ⟨hxmono.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith)) ht,
      hxarc t (by linarith)⟩
  -- Step 5: `v t + m t` is antitone on `[1, ∞)`, so `v → -∞`
  have hanti : AntitoneOn (fun t => v t + m * t) (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · exact (h.continuous_v.add (continuous_const.mul continuous_id)).continuousOn
    · intro t _
      exact ((h.hv t).add ((hasDerivAt_id t).const_mul m)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun t => v t + m * t) (-sin (x t) + m * 1) t :=
        (h.hv t).add ((hasDerivAt_id t).const_mul m)
      rw [hd.deriv]
      linarith [hsin_ge t (le_of_lt ht)]
  set t₂ : ℝ := 1 + (v 1 + 1) / m with ht₂
  have ht₂ge : 1 ≤ t₂ := by
    rw [ht₂]
    have : 0 ≤ (v 1 + 1) / m := div_nonneg (by linarith [hvpos 1 zero_le_one]) hmpos.le
    linarith
  have hA := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht₂ge) ht₂ge
  simp only at hA
  have hmt : m * t₂ = m + (v 1 + 1) := by
    rw [ht₂, mul_add, mul_one, mul_div_cancel₀ _ hmpos.ne']
  have hvt₂ := hvpos t₂ (by linarith)
  linarith

end IsSolution

/-- **Global existence** through every initial datum `(x₀, v₀)`. -/
theorem exists_solution (x₀ v₀ : ℝ) : ∃ x v : ℝ → ℝ, IsSolution x v ∧ x 0 = x₀ ∧ v 0 = v₀ := by
  obtain ⟨α, hα0, hα⟩ := ODE.exists_forall_hasDerivAt_of_lipschitzWith lipschitzWith_field (x₀, v₀) 0
  refine ⟨fun t => (α t).1, fun t => (α t).2, ⟨fun t => ?_, fun t => ?_⟩,
    by show (α 0).1 = x₀; rw [hα0], by show (α 0).2 = v₀; rw [hα0]⟩
  · have := (hα t).fst
    exact this
  · have := (hα t).snd
    exact this

/-- **Periodic solutions for every energy level below the separatrix.** For every `v₀ ∈ (0, 2)`
there is a solution of `x'' = -sin x` with `x(0) = 0`, `x'(0) = v₀`, which is periodic with some
period `T > 0` (as is its velocity) and nonconstant. -/
theorem exists_periodic_solution {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 2) :
    ∃ x v : ℝ → ℝ, IsSolution x v ∧ x 0 = 0 ∧ v 0 = v₀ ∧
      ∃ T : ℝ, 0 < T ∧ Function.Periodic x T ∧ Function.Periodic v T ∧
        ∀ c : ℝ, x ≠ fun _ => c := by
  obtain ⟨x, v, h, hx0, hv0⟩ := exists_solution 0 v₀
  obtain ⟨t₁, ht₁pos, ht₁⟩ := h.exists_zero_vel hx0 (hv0 ▸ hv₀.1) (hv0 ▸ hv₀.2)
  have hper := h.periodic_of_zero_vel hx0 ht₁
  refine ⟨x, v, h, hx0, hv0, 4 * t₁, by linarith, hper, h.periodic_v hper, fun c hc => ?_⟩
  have hd : HasDerivAt x 0 0 := by
    rw [hc]; exact hasDerivAt_const 0 c
  have := hd.unique (h.hx 0)
  rw [hv0] at this
  exact hv₀.1.ne this

/-- The phase-plane orbit of a solution. -/
def orbit (x v : ℝ → ℝ) : Set (ℝ × ℝ) := range fun t => (x t, v t)

/-- Solutions through `x(0) = 0` with different positive initial velocities have disjoint
orbits (they lie on different energy levels), hence are distinct periodic orbits. -/
theorem orbit_disjoint {x₁ v₁ x₂ v₂ : ℝ → ℝ} (h₁ : IsSolution x₁ v₁) (h₂ : IsSolution x₂ v₂)
    (hx₁ : x₁ 0 = 0) (hx₂ : x₂ 0 = 0) (hv₁ : 0 < v₁ 0) (hv₂ : 0 < v₂ 0) (hne : v₁ 0 ≠ v₂ 0) :
    Disjoint (orbit x₁ v₁) (orbit x₂ v₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, rfl⟩ ⟨s, hs⟩
  have hE₁ := h₁.energy_eq t
  have hE₂ := h₂.energy_eq s
  simp only [IsSolution.energy, hx₁, hx₂, cos_zero] at hE₁ hE₂
  have hp1 : x₂ s = x₁ t := congrArg Prod.fst hs
  have hp2 : v₂ s = v₁ t := congrArg Prod.snd hs
  rw [hp1, hp2] at hE₂
  have hsq : (v₁ 0 - v₂ 0) * (v₁ 0 + v₂ 0) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp hsq with h | h
  · exact hne (by linarith)
  · linarith

end Pendulum
