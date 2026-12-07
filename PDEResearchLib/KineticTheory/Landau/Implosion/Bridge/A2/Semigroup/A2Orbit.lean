import PDEResearchLib.Toolkit.Calculus.Gluing.Borel
import PDEResearchLib.Toolkit.Calculus.Gluing.SmoothGluing
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Semigroup.FarField

/-!
# Orbits of radial test fields under `e^{sL_E}`

For the construction of `A₂` (BCGJVY (9.4)) only orbits `s ↦ e^{sL_E} h` of radial test fields
`h` are needed (`Bridge/A2/Representation/A2Repr.lean` turns them into functions of `(s, X)`):

* `contDiffOn_orbit` (abstract): if `x₀ ∈ D(A^∞)` along a chain `A xⱼ = xⱼ₊₁`, then
  `t ↦ T t x₀` is `C^∞` on `[0, ∞)` with `∂ₜʲ T t x₀ = T t xⱼ`;
* `ofRad_mem_domain`, `generator_ofRad`: radial test fields lie in the domain of part B's
  generator `L̄_E` and `L̄_E h = L_E h`; hence the orbit of a test field is `C^∞` on `[0, ∞)`
  (`contDiffOn_orbit_ofRad`), with derivatives the orbits of `L_Eʲ h`;
* `incl_orbit_ofRad`: the orbits at different levels `X^{n}_{ℂ,η}` are compatible with part B's
  inclusions (`incl_generator`, `intertwine_of_generator`).
-/

open Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability
open Toolkit.Calculus

/-! ### Abstract: orbits of `D(A^∞)` are smooth on `[0, ∞)` -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (T : C0Semigroup ℂ E)

/-- The orbit of `xⱼ` has the right derivative `T t xⱼ₊₁` on `[0, ∞)`. -/
theorem hasDerivWithinAt_orbit {x : ℕ → E}
    (hx : ∀ j, ∃ h : x j ∈ T.generator.domain, T.generator ⟨x j, h⟩ = x (j + 1)) (j : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => T s (x j)) (T t (x (j + 1))) (Ici 0) t := by
  obtain ⟨h, he⟩ := hx j
  have := T.hasDerivWithinAt_apply ⟨x j, h⟩ ht
  rwa [he] at this

/-- **Orbits of `D(A^∞)` are `C^∞` on `[0, ∞)`.** -/
theorem contDiffOn_orbit {x : ℕ → E}
    (hx : ∀ j, ∃ h : x j ∈ T.generator.domain, T.generator ⟨x j, h⟩ = x (j + 1)) (m : ℕ) :
    ∀ j, ContDiffOn ℝ m (fun t => T t (x j)) (Ici 0) := by
  induction m with
  | zero => exact fun j => contDiffOn_zero.2 (T.continuousOn_apply _)
  | succ m ih =>
    intro j
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (hasDerivWithinAt_orbit T hx j ht).differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    refine (ih (j + 1)).congr fun t ht => ?_
    exact (hasDerivWithinAt_orbit T hx j ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)

/-- If `∀ j, ∃ h : x j ∈ T.generator.domain, T.generator ⟨x j, h⟩ = x (j + 1)`, then the map `fun
t => T t (x j)` is smooth on `Ici 0`. -/
theorem contDiffOn_orbit_infty {x : ℕ → E}
    (hx : ∀ j, ∃ h : x j ∈ T.generator.domain, T.generator ⟨x j, h⟩ = x (j + 1)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun t => T t (x j)) (Ici 0) :=
  contDiffOn_infty.2 fun m => contDiffOn_orbit T hx m j

/-- The one-sided derivatives of the orbit: `∂ₜʲ T t xᵢ = T t xᵢ₊ⱼ` on `[0, ∞)`. -/
theorem iteratedDerivWithin_orbit {x : ℕ → E}
    (hx : ∀ j, ∃ h : x j ∈ T.generator.domain, T.generator ⟨x j, h⟩ = x (j + 1)) (j : ℕ) :
    ∀ i, ∀ t ∈ Ici (0 : ℝ), iteratedDerivWithin j (fun t => T t (x i)) (Ici 0) t =
      T t (x (i + j)) := by
  induction j with
  | zero => intro i t _; simp
  | succ j ih =>
    intro i t ht
    rw [iteratedDerivWithin_succ]
    have heq : EqOn (iteratedDerivWithin j (fun t => T t (x i)) (Ici 0))
        (fun t => T t (x (i + j))) (Ici 0) := fun s hs => ih i s hs
    rw [derivWithin_congr heq (heq ht)]
    rw [(hasDerivWithinAt_orbit T hx (i + j) ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)]
    rfl

/-- A smooth cutoff `ψ = 1` on `[−1/2, 1/2]`, `ψ = 0` off `(−1, 1)`. -/
theorem exists_cutoff : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, |t| ≤ 1 / 2 → ψ t = 1) ∧
    ∀ t, 1 ≤ |t| → ψ t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, fun t ht => b.one_of_mem_closedBall ?_, fun t ht => b.zero_of_le_dist ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht
  · rw [Real.dist_eq, sub_zero]; exact ht

/-- **Smooth extension of an orbit to `t < 0`** (Borel series of the jets `xⱼ`, explicit scales
`εⱼ` with `εⱼ‖xⱼ‖ ≤ 1` for large `j`). -/
theorem contDiff_orbit_extension {x : ℕ → E}
    (hx : ∀ j, ∃ h : x j ∈ T.generator.domain, T.generator ⟨x j, h⟩ = x (j + 1))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ1 : ∀ t, |t| ≤ 1 / 2 → ψ t = 1)
    (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j ∧ ε j ≤ 1) {j₀ : ℕ}
    (hv : ∀ j, j₀ ≤ j → ε j * ‖x j‖ ≤ 1) :
    ContDiff ℝ ∞ fun t => if 0 ≤ t then T t (x 0) else borel ψ ε x t := by
  obtain ⟨hB, hBj⟩ := contDiff_borel hψ hψ1 hψ0 hε hv
  refine contDiff_piecewise_of_jets (contDiffOn_orbit_infty T hx 0) hB fun j => ?_
  rw [iteratedDerivWithin_orbit T hx j 0 0 (mem_Ici.2 le_rfl), hBj, zero_add,
    C0Semigroup.map_zero_apply]

end Abstract

/-! ### Radial test fields -/

variable (P : ImplodingProfile) {p : XPar} {n : ℕ}

/-- If `T.generator = (preOpX p n (LERad P)).closure`, then `(ofRad W : XC p n)` belongs to
`T.generator.domain`. -/
theorem ofRad_mem_domain {T : C0Semigroup ℂ (XC p n)}
    (hT : T.generator = (preOpX p n (LERad P)).closure) (W : radialTest) :
    (ofRad W : XC p n) ∈ T.generator.domain := by
  rw [hT]
  exact (LinearPMap.le_closure _).1 ⟨W, rfl⟩

/-- If `T.generator = (preOpX p n (LERad P)).closure`, then `T.generator ⟨ofRad W,
ofRad_mem_domain P hT W⟩` equals `ofRad (LERad P W)`. -/
theorem generator_ofRad {T : C0Semigroup ℂ (XC p n)}
    (hT : T.generator = (preOpX p n (LERad P)).closure) (W : radialTest) :
    T.generator ⟨ofRad W, ofRad_mem_domain P hT W⟩ = ofRad (LERad P W) := by
  have hle := LinearPMap.le_closure (preOpX p n (LERad P))
  have hd : (ofRad W : XC p n) ∈ (preOpX p n (LERad P)).domain := ⟨W, rfl⟩
  have h1 : (preOpX p n (LERad P)).closure ⟨ofRad W, hle.1 hd⟩ = ofRad (LERad P W) := by
    rw [← preOpX_apply p n (LERad P) W]
    exact (hle.2 (x := ⟨_, hd⟩) rfl).symm
  have hgen : ∀ (A B : XC p n →ₗ.[ℂ] XC p n) (hAB : A = B) (x : XC p n) (hA : x ∈ A.domain)
      (hB : x ∈ B.domain), A ⟨x, hA⟩ = B ⟨x, hB⟩ := by
    rintro A B rfl x hA hB; rfl
  rw [hgen _ _ hT _ _ (hle.1 hd)]
  exact h1

/-- The chain `xⱼ = L_Eʲ h` of a radial test field. -/
theorem chain_ofRad {T : C0Semigroup ℂ (XC p n)}
    (hT : T.generator = (preOpX p n (LERad P)).closure) (W : radialTest) (j : ℕ) :
    ∃ h : (ofRad ((LERad P ^ j) W) : XC p n) ∈ T.generator.domain,
      T.generator ⟨ofRad ((LERad P ^ j) W), h⟩ = ofRad ((LERad P ^ (j + 1)) W) :=
  ⟨ofRad_mem_domain P hT _, by rw [generator_ofRad P hT, pow_succ', Module.End.mul_apply]⟩

/-- **Compatibility across levels**: part B's inclusions intertwine the orbits. -/
theorem incl_orbit {q : XPar} {m : ℕ} (I : XC q m →L[ℂ] XC p n)
    (hI : ∀ W, I (ofRad W) = ofRad W) {T : C0Semigroup ℂ (XC p n)}
    (hT : T.generator = (preOpX p n (LERad P)).closure) {T' : C0Semigroup ℂ (XC q m)}
    (hT' : T'.generator = (preOpX q m (LERad P)).closure) {t : ℝ} (ht : 0 ≤ t)
    (y : XC q m) : I (T' t y) = T t (I y) :=
  (intertwine_of_generator T T' I (incl_generator P I hI T' hT' T hT) ht y).symm

end KineticTheory.Landau.Implosion.A2
