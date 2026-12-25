import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The method of characteristics for first-order equations in the plane

For a first-order equation `a u_x + b u_y = c` (with `a, b, c` possibly depending on the
point and on `u`), the *characteristic curves* solve `x' = a`, `y' = b`, and along them the
chain rule gives `(d/ds) u(x(s), y(s)) = a u_x + b u_y = c`.  This file records the pointwise
chain rule along a parametrised curve and its two standard consequences:

* `hasDerivAt_comp_curve` — `(d/ds) u(X s, Y s) = X' u_x + Y' u_y`
  (partials are `fderiv ℝ u p (1,0)`, `fderiv ℝ u p (0,1)`);
* `hasDerivAt_comp_characteristic_zero` — if `a u_x + b u_y = 0` at `γ(s)`, then
  `(d/ds) u(γ s) = 0` (solutions are constant along characteristics), and the interval
  version `eq_of_characteristic` (`u(γ s₀) = u(γ s₁)`);
* `hasDerivAt_exp_mul_comp_characteristic` — if `a u_x + b u_y = c·u` at `γ(s)` (constant
  `c`), then `(d/ds) (e^{−c s} u(γ s)) = 0`, and the interval version
  `exp_mul_eq_of_characteristic`.

The interval versions only need `u` differentiable at the points of the arc (the solution may
live on an open set containing the arc), via the mean value theorem
`eq_of_hasDerivAt_zero_Icc`.
-/

open Set

namespace Characteristics

/-- **Endpoint constancy.** A function continuous on `[s₀, s₁]` with zero derivative on
`(s₀, s₁)` takes the same value at both endpoints (mean value theorem). -/
theorem eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {s₀ s₁ : ℝ} (h : s₀ ≤ s₁)
    (hcont : ContinuousOn f (Icc s₀ s₁)) (hderiv : ∀ s ∈ Ioo s₀ s₁, HasDerivAt f 0 s) :
    f s₀ = f s₁ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rfl
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0:ℝ)) hlt hcont hderiv
  have hne : s₁ - s₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have : f s₁ - f s₀ = 0 := by
    have := hc'.symm
    rwa [div_eq_iff hne, zero_mul] at this
  linarith

variable {u : ℝ × ℝ → ℝ} {X Y : ℝ → ℝ} {X' Y' s : ℝ}

/-- **Chain rule along a curve:** `(d/ds) u(X s, Y s) = X' u_x + Y' u_y`. -/
theorem hasDerivAt_comp_curve (hu : DifferentiableAt ℝ u (X s, Y s))
    (hX : HasDerivAt X X' s) (hY : HasDerivAt Y Y' s) :
    HasDerivAt (fun s => u (X s, Y s))
      (X' * fderiv ℝ u (X s, Y s) (1, 0) + Y' * fderiv ℝ u (X s, Y s) (0, 1)) s := by
  have hγ : HasDerivAt (fun s => (X s, Y s)) ((X', Y') : ℝ × ℝ) s := hX.prodMk hY
  have hg := hu.hasFDerivAt.comp_hasDerivAt s hγ
  have hlin : fderiv ℝ u (X s, Y s) (X', Y')
      = X' * fderiv ℝ u (X s, Y s) (1, 0) + Y' * fderiv ℝ u (X s, Y s) (0, 1) := by
    have hsplit : ((X', Y') : ℝ × ℝ) = X' • ((1 : ℝ), (0 : ℝ)) + Y' • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin] at hg
  exact hg

/-- **Constancy along a characteristic (pointwise):** if `a u_x + b u_y = 0` at `γ(s)` and
`γ' = (a, b)`, then `(d/ds) u(γ s) = 0`. -/
theorem hasDerivAt_comp_characteristic_zero {a b : ℝ} (hu : DifferentiableAt ℝ u (X s, Y s))
    (hX : HasDerivAt X a s) (hY : HasDerivAt Y b s)
    (hpde : a * fderiv ℝ u (X s, Y s) (1, 0) + b * fderiv ℝ u (X s, Y s) (0, 1) = 0) :
    HasDerivAt (fun s => u (X s, Y s)) 0 s := by
  have h := hasDerivAt_comp_curve hu hX hY
  rwa [hpde] at h


/-- **Quasilinear characteristic principle (pointwise):** if `a u_x + b u_y = c` at `γ(s)` and
`γ' = (a, b)`, then `(d/ds) u(γ s) = c`. -/
theorem hasDerivAt_comp_characteristic {a b c : ℝ} (hu : DifferentiableAt ℝ u (X s, Y s))
    (hX : HasDerivAt X a s) (hY : HasDerivAt Y b s)
    (hpde : a * fderiv ℝ u (X s, Y s) (1, 0) + b * fderiv ℝ u (X s, Y s) (0, 1) = c) :
    HasDerivAt (fun s => u (X s, Y s)) c s := by
  have h := hasDerivAt_comp_curve hu hX hY
  rwa [hpde] at h


/-- **Burgers' characteristics.**  If `u` solves `u_t + u u_x = 0` at `(X t, t)` (coordinates
`p = (x, t)`) and `X' t = u (X t, t)`, then `u` is constant along the characteristic:
`(d/dt) u (X t, t) = 0`. -/
theorem burgers_hasDerivAt_comp_zero {u : ℝ × ℝ → ℝ} {X : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u (X t, t)) (hX : HasDerivAt X (u (X t, t)) t)
    (hpde : fderiv ℝ u (X t, t) (0, 1) + u (X t, t) * fderiv ℝ u (X t, t) (1, 0) = 0) :
    HasDerivAt (fun t => u (X t, t)) 0 t := by
  have h := hasDerivAt_comp_curve (Y := fun t => t) (Y' := 1) hu hX (hasDerivAt_id t)
  have e : u (X t, t) * fderiv ℝ u (X t, t) (1, 0) + 1 * fderiv ℝ u (X t, t) (0, 1) = 0 := by
    linarith
  rwa [e] at h


/-- The `x`-partial derivative of `u : ℝ × ℝ → ℝ` is the derivative of the horizontal slice. -/
theorem fderiv_apply_one_zero_eq_deriv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ u p (1, 0) = deriv (fun x => u (x, p.2)) p.1 := by
  have h := hasDerivAt_comp_curve (X := fun x => x) (Y := fun _ => p.2) (X' := 1) (Y' := 0)
    (s := p.1) (by simpa using hu) (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
  simp only [one_mul, zero_mul, add_zero] at h
  exact h.deriv.symm

/-- The `y`-partial derivative of `u : ℝ × ℝ → ℝ` is the derivative of the vertical slice. -/
theorem fderiv_apply_zero_one_eq_deriv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ u p (0, 1) = deriv (fun y => u (p.1, y)) p.2 := by
  have h := hasDerivAt_comp_curve (X := fun _ => p.1) (Y := fun y => y) (X' := 0) (Y' := 1)
    (s := p.2) (by simpa using hu) (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
  simp only [one_mul, zero_mul, zero_add] at h
  exact h.deriv.symm

/-- **Exponential transport along a characteristic (pointwise):** if `a u_x + b u_y = c·u` at
`γ(s)` and `γ' = (a, b)`, then `(d/ds) (e^{−c s} u(γ s)) = 0`. -/
theorem hasDerivAt_exp_mul_comp_characteristic {a b c : ℝ}
    (hu : DifferentiableAt ℝ u (X s, Y s)) (hX : HasDerivAt X a s) (hY : HasDerivAt Y b s)
    (hpde : a * fderiv ℝ u (X s, Y s) (1, 0) + b * fderiv ℝ u (X s, Y s) (0, 1)
      = c * u (X s, Y s)) :
    HasDerivAt (fun s => Real.exp (-c * s) * u (X s, Y s)) 0 s := by
  have h := hasDerivAt_comp_curve hu hX hY
  rw [hpde] at h
  have he : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (Real.exp (-c * s) * -c) s :=
    (Real.hasDerivAt_exp (-c * s)).comp s
      (((hasDerivAt_id' s).const_mul (-c)).congr_deriv (mul_one _))
  have hprod : HasDerivAt (fun s => Real.exp (-c * s) * u (X s, Y s))
      (Real.exp (-c * s) * -c * u (X s, Y s) + Real.exp (-c * s) * (c * u (X s, Y s))) s :=
    he.mul h
  exact hprod.congr_deriv (by ring)

/-- **Constancy along a characteristic arc:** on `[s₀, s₁]`, with `γ' = (a, b)` and
`a u_x + b u_y = 0` along the open arc, `u(γ s₀) = u(γ s₁)`. -/
theorem eq_of_characteristic {a b : ℝ → ℝ} {s₀ s₁ : ℝ} (h : s₀ ≤ s₁)
    (hcont : ContinuousOn (fun s => u (X s, Y s)) (Icc s₀ s₁))
    (hu : ∀ s ∈ Ioo s₀ s₁, DifferentiableAt ℝ u (X s, Y s))
    (hX : ∀ s ∈ Ioo s₀ s₁, HasDerivAt X (a s) s) (hY : ∀ s ∈ Ioo s₀ s₁, HasDerivAt Y (b s) s)
    (hpde : ∀ s ∈ Ioo s₀ s₁,
      a s * fderiv ℝ u (X s, Y s) (1, 0) + b s * fderiv ℝ u (X s, Y s) (0, 1) = 0) :
    u (X s₀, Y s₀) = u (X s₁, Y s₁) :=
  eq_of_hasDerivAt_zero_Icc h hcont fun s hs =>
    hasDerivAt_comp_characteristic_zero (hu s hs) (hX s hs) (hY s hs) (hpde s hs)

/-- **Exponential transport along a characteristic arc:** on `[s₀, s₁]`, with `γ' = (a, b)` and
`a u_x + b u_y = c·u` along the open arc, `e^{−c s₀} u(γ s₀) = e^{−c s₁} u(γ s₁)`. -/
theorem exp_mul_eq_of_characteristic {a b : ℝ → ℝ} {c s₀ s₁ : ℝ} (h : s₀ ≤ s₁)
    (hcont : ContinuousOn (fun s => u (X s, Y s)) (Icc s₀ s₁))
    (hu : ∀ s ∈ Ioo s₀ s₁, DifferentiableAt ℝ u (X s, Y s))
    (hX : ∀ s ∈ Ioo s₀ s₁, HasDerivAt X (a s) s) (hY : ∀ s ∈ Ioo s₀ s₁, HasDerivAt Y (b s) s)
    (hpde : ∀ s ∈ Ioo s₀ s₁,
      a s * fderiv ℝ u (X s, Y s) (1, 0) + b s * fderiv ℝ u (X s, Y s) (0, 1)
        = c * u (X s, Y s)) :
    Real.exp (-c * s₀) * u (X s₀, Y s₀) = Real.exp (-c * s₁) * u (X s₁, Y s₁) :=
  eq_of_hasDerivAt_zero_Icc h ((Continuous.continuousOn (by fun_prop)).mul hcont)
    fun s hs => hasDerivAt_exp_mul_comp_characteristic (hu s hs) (hX s hs) (hY s hs) (hpde s hs)

/-- **Constancy along a characteristic on a connected parameter interval.**  Let `I ⊆ ℝ` be an
interval (a convex set), let `γ = (X, Y)` be a characteristic of the autonomous field `(a, b)`
on `I` (`X' = a(X, Y)`, `Y' = b(X, Y)`, one-sided at endpoints of `I`), and let `u` be
differentiable at the points of the arc with `a u_x + b u_y = 0` there.  Then `u ∘ γ` is constant
on `I`: `u(γ s) = u(γ t)` for all `s, t ∈ I`.

This is the interval form of the method-of-characteristics principle "a solution of
`a u_x + b u_y = 0` is constant along each characteristic": chain rule
(`hasDerivAt_comp_characteristic_zero`) plus the mean value theorem on each sub-arc `[s, t]`
(`eq_of_characteristic`). -/
theorem eq_of_characteristic_convex {a b : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hu : ∀ s ∈ I, DifferentiableAt ℝ u (X s, Y s))
    (hX : ∀ s ∈ I, HasDerivWithinAt X (a (X s, Y s)) I s)
    (hY : ∀ s ∈ I, HasDerivWithinAt Y (b (X s, Y s)) I s)
    (hpde : ∀ s ∈ I, a (X s, Y s) * fderiv ℝ u (X s, Y s) (1, 0)
      + b (X s, Y s) * fderiv ℝ u (X s, Y s) (0, 1) = 0) :
    ∀ s ∈ I, ∀ t ∈ I, u (X s, Y s) = u (X t, Y t) := by
  -- By symmetry it suffices to treat `s ≤ t`.
  have key : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → u (X s, Y s) = u (X t, Y t) := by
    intro s hs t ht hst
    have hIcc : Icc s t ⊆ I := (convex_iff_ordConnected.mp hI).out hs ht
    have hIoo : Ioo s t ⊆ I := Ioo_subset_Icc_self.trans hIcc
    refine eq_of_characteristic (a := fun r => a (X r, Y r)) (b := fun r => b (X r, Y r)) hst ?_
      (fun r hr => hu r (hIoo hr)) (fun r hr => ?_) (fun r hr => ?_) (fun r hr => hpde r (hIoo hr))
    · -- `u ∘ γ` is continuous on `[s, t]` (the arc is `C⁰` within `I`, `u` differentiable).
      intro r hr
      have hrI : r ∈ I := hIcc hr
      have hγ : ContinuousWithinAt (fun r => (X r, Y r)) I r :=
        (hX r hrI).continuousWithinAt.prodMk (hY r hrI).continuousWithinAt
      have hc : ContinuousWithinAt (u ∘ fun r => (X r, Y r)) I r :=
        ContinuousAt.comp_continuousWithinAt (f := fun r => (X r, Y r)) (x := r)
          (hu r hrI).continuousAt hγ
      exact hc.mono hIcc
    · -- At interior points of the arc the one-sided derivative is a genuine derivative.
      exact (hX r (hIoo hr)).hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) hIoo)
    · exact (hY r (hIoo hr)).hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) hIoo)
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact key s hs t ht hst
  · exact (key t ht s hs hts).symm

/-- **Constancy along a global characteristic.**  If `γ = (X, Y)` solves `X' = a(X, Y)`,
`Y' = b(X, Y)` on all of `ℝ` and `u` is differentiable along `γ` with `a u_x + b u_y = 0` there,
then `u ∘ γ` is constant on `ℝ`. -/
theorem eq_of_characteristic_univ {a b : ℝ × ℝ → ℝ}
    (hu : ∀ s, DifferentiableAt ℝ u (X s, Y s))
    (hX : ∀ s, HasDerivAt X (a (X s, Y s)) s) (hY : ∀ s, HasDerivAt Y (b (X s, Y s)) s)
    (hpde : ∀ s, a (X s, Y s) * fderiv ℝ u (X s, Y s) (1, 0)
      + b (X s, Y s) * fderiv ℝ u (X s, Y s) (0, 1) = 0) (s t : ℝ) :
    u (X s, Y s) = u (X t, Y t) :=
  eq_of_characteristic_convex convex_univ (fun s _ => hu s)
    (fun s _ => (hX s).hasDerivWithinAt) (fun s _ => (hY s).hasDerivWithinAt)
    (fun s _ => hpde s) s (mem_univ s) t (mem_univ t)

/-- **Directional derivative from the partials:** `Du(p)·q = q₁ u_x(p) + q₂ u_y(p)`. -/
theorem fderiv_apply_eq_partials (u : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) :
    fderiv ℝ u p q = q.1 * fderiv ℝ u p (1, 0) + q.2 * fderiv ℝ u p (0, 1) := by
  have hsplit : fderiv ℝ u p q
      = fderiv ℝ u p (q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ))) := by
    congr 1; ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

end Characteristics
