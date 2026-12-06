import PDEResearchLib.FluidEquations.Euler.Compressible.LocalExistence.EuclideanHs.SoundSpeed
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Classical

/-!
# Isentropic compressible Euler: local well-posedness in the fluid variables

Data and solutions are perturbations `U = (σ', u') ∈ Hˢ(ℝⁿ; ℝ^{n+1})`, `s > n/2 + 1`, of a constant
state `(σ̄, ū)` in sound-speed variables. The fluid fields are

  `ρ = densityOf κ γ (σ̄ + σ')`,   `u = ū + u'`

(`density`, `velocity`), evaluated pointwise (`HyperbolicEquations.Quasilinear.pointwise`). If the
data satisfy `σ̄ + σ'₀ ≥ m₀ > 0`, there is a classical solution `(ρ, u)` of isentropic Euler in
conservative form on `(0, T) × ℝⁿ`, `T = c min(1, m₀)/(1 + ‖U₀‖)²`, with `σ̄ + σ' ≥ m₀/2` (so
`ρ ≥ densityOf (m₀/2) > 0`); it is unique among classical solutions with positive density whose
sound-speed perturbation is bounded in `Hˢ`.

Proof: `quasilinear_classicalWellPosed` for `eulerCoeff γ σ̄ ū`; the bound
`|U(t) − U(0)| ≤ K(1 + ‖U₀‖)² t` keeps `σ̄ + σ' ≥ m₀/2`; `isSoundSystemAt_iff_matrix` and
`isSoundSystemAt_iff_isEulerAt` translate the classical system to Euler and back.

## Main statements

* `isentropicEuler_fluidWellPosed`.
-/

open MeasureTheory Set Filter Topology HyperbolicEquations
  HyperbolicEquations.Quasilinear

noncomputable section

namespace FluidEquations.CompressibleEuler

variable {n : ℕ} {s κ γ : ℝ}

/-- The pointwise state `(t, x) ↦ U(t)(x) ∈ ℝ^{n+1}` of a path of real `Hˢ` fields. -/
def pathState (hs : (n : ℝ) / 2 + 1 < s) (w : ℝ → 𝐇ᵣ[n, n + 1] s) (t : ℝ) (x : Sp n) :
    Fin (n + 1) → ℝ :=
  pointwise n (n + 1) (half_lt_of_half_add_one_lt hs) (w t : 𝐇[n, n + 1] s) x

/-- The density `ρ = densityOf κ γ (σ̄ + σ')` of a perturbation `U = (σ', u')`. -/
def density (κ γ σc : ℝ) (U : ℝ → Sp n → Fin (n + 1) → ℝ) (t : ℝ) (x : Sp n) : ℝ :=
  densityOf κ γ (σc + U t x 0)

/-- The velocity `u = ū + u'` of a perturbation `U = (σ', u')`. -/
def velocity (uc : Fin n → ℝ) (U : ℝ → Sp n → Fin (n + 1) → ℝ) (t : ℝ) (x : Sp n) :
    Fin n → ℝ :=
  fun k => uc k + U t x k.succ

/-- The lifespan `c min(1, m₀)/(1 + N)²`. -/
def eulerTime (c m₀ N : ℝ) : ℝ := c * min 1 m₀ / (1 + N) ^ 2

/-- `AffineCoeff.eval` of the Euler coefficients is the Euler matrix at `(σ̄, ū) + U`. -/
theorem eulerCoeff_eval' (σc : ℝ) (uc : Fin n → ℝ) (k : Fin n) (U : Fin (n + 1) → ℝ) :
    (eulerCoeff γ σc uc).eval k U = eulerMatrix γ (σc + U 0) (uc + Fin.tail U) k :=
  eulerCoeff_eval γ σc uc U k

/-- At a point where `σ̄ + U₀ > 0` nearby and `U` is differentiable in `t` and in `x`, Euler for
the fluid variables of `U` is the classical system `∂ₜU = −Σₖ Aₖ(U) ∂ₖU` for the perturbation. -/
theorem isEulerAt_iff_hasDerivAt (hκ : 0 < κ) (hγ : 1 < γ) (σc : ℝ) (uc : Fin n → ℝ)
    {U : ℝ → Sp n → Fin (n + 1) → ℝ} {t : ℝ} {x : Sp n}
    (hpt : ∀ᶠ τ in 𝓝 t, 0 < σc + U τ x 0) (hpx : ∀ᶠ y in 𝓝 x, 0 < σc + U t y 0)
    (hUt : DifferentiableAt ℝ (fun τ => U τ x) t) (hUx : DifferentiableAt ℝ (U t) x) :
    IsEulerAt κ γ (density κ γ σc U) (velocity uc U) t x ↔
      HasDerivAt (fun τ => U τ x) (-classicalOp (eulerCoeff γ σc uc) (U t) x) t := by
  have hct : ∀ c, DifferentiableAt ℝ (fun τ => U τ x c) t := differentiableAt_pi.1 hUt
  have hcx : ∀ c, DifferentiableAt ℝ (fun y => U t y c) x := differentiableAt_pi.1 hUx
  have hS := isSoundSystemAt_iff_isEulerAt (κ := κ) hκ hγ (σ := fun τ y => σc + U τ y 0)
    (u := velocity uc U) hpt hpx ((hct 0).const_add σc) ((hcx 0).const_add σc)
    (fun i => (hct i.succ).const_add (uc i)) (fun i => (hcx i.succ).const_add (uc i))
  refine hS.symm.trans ((isSoundSystemAt_iff_matrix _ _ t x).trans ?_)
  set V : Fin (n + 1) → ℝ := Fin.cons σc uc with hV
  have hst : ∀ τ y c,
      state (fun τ y => σc + U τ y 0) (velocity uc U) τ y c = V c + U τ y c := by
    intro τ y c
    refine Fin.cases ?_ (fun i => ?_) c
    · simp [state, V]
    · simp [state, V, velocity]
  have hdt : ∀ c, dt (fun τ y => state (fun τ y => σc + U τ y 0) (velocity uc U) τ y c) t x =
      deriv (fun τ => U τ x) t c := by
    intro c
    simp only [dt, hst]
    rw [deriv_const_add, deriv_pi hct]
  have hdx : ∀ c k, dx (fun τ y => state (fun τ y => σc + U τ y 0) (velocity uc U) τ y c) t x k =
      fderiv ℝ (fun y => U t y c) x (ek k) := by
    intro c k
    simp only [dx, hst]
    rw [fderiv_const_add]
  have hM : ∀ k, eulerMatrix γ (σc + U t x 0) (velocity uc U t x) k =
      (eulerCoeff γ σc uc).eval k (U t x) := fun k => (eulerCoeff_eval' σc uc k (U t x)).symm
  simp only [hdt, hdx, hM]
  constructor
  · intro h
    have e : deriv (fun τ => U τ x) t = -classicalOp (eulerCoeff γ σc uc) (U t) x := by
      funext c
      simp only [classicalOp, Pi.neg_apply, Finset.sum_apply]
      linarith [h c]
    exact e ▸ hUt.hasDerivAt
  · intro h c
    simp [h.deriv, classicalOp, Finset.sum_apply]

/-- **Local well-posedness of isentropic Euler in the fluid variables.** -/
theorem isentropicEuler_fluidWellPosed (hκ : 0 < κ) (hγ : 1 < γ) (σc : ℝ) (uc : Fin n → ℝ)
    (hn : 0 < n) (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U₀ : 𝐇ᵣ[n, n + 1] s) (m₀ : ℝ), 0 < m₀ →
      (∀ x, m₀ ≤ σc + pointwise n (n + 1) (half_lt_of_half_add_one_lt hs)
        (U₀ : 𝐇[n, n + 1] s) x 0) →
      ∃ w : ℝ → 𝐇ᵣ[n, n + 1] s,
        w 0 = U₀ ∧ AEStronglyMeasurable w (volume.restrict (Ioc 0 (eulerTime c m₀ ‖U₀‖))) ∧
        (∀ t ∈ Icc 0 (eulerTime c m₀ ‖U₀‖), ‖w t‖ ≤ 2 * ‖U₀‖ + 1) ∧
        (∀ t ∈ Icc 0 (eulerTime c m₀ ‖U₀‖), ∀ x, m₀ / 2 ≤ σc + pathState hs w t x 0) ∧
        (∀ t, ContDiff ℝ 1 (pathState hs w t)) ∧
        (∀ x, ContinuousOn (fun t => pathState hs w t x) (Icc 0 (eulerTime c m₀ ‖U₀‖))) ∧
        (∀ t ∈ Ioo 0 (eulerTime c m₀ ‖U₀‖), ∀ x,
          DifferentiableAt ℝ (fun τ => pathState hs w τ x) t) ∧
        (∀ t ∈ Ioo 0 (eulerTime c m₀ ‖U₀‖), ∀ x,
          IsEulerAt κ γ (density κ γ σc (pathState hs w)) (velocity uc (pathState hs w)) t x) ∧
        ∀ w' : ℝ → 𝐇ᵣ[n, n + 1] s, w' 0 = U₀ →
          AEStronglyMeasurable w' (volume.restrict (Ioc 0 (eulerTime c m₀ ‖U₀‖))) →
          (∃ R, ∀ t ∈ Icc 0 (eulerTime c m₀ ‖U₀‖), ‖w' t‖ ≤ R) →
          (∀ t ∈ Icc 0 (eulerTime c m₀ ‖U₀‖), ∀ x, 0 < σc + pathState hs w' t x 0) →
          (∀ x, ContinuousOn (fun t => pathState hs w' t x) (Icc 0 (eulerTime c m₀ ‖U₀‖))) →
          (∀ t ∈ Ioo 0 (eulerTime c m₀ ‖U₀‖), ∀ x,
            DifferentiableAt ℝ (fun τ => pathState hs w' τ x) t) →
          (∀ t ∈ Ioo 0 (eulerTime c m₀ ‖U₀‖), ∀ x,
            IsEulerAt κ γ (density κ γ σc (pathState hs w')) (velocity uc (pathState hs w')) t x) →
          ∀ t ∈ Icc 0 (eulerTime c m₀ ‖U₀‖), w' t = w t := by
  obtain ⟨cq, K, hcq, hK, hwp⟩ :=
    quasilinear_classicalWellPosed (eulerCoeff γ σc uc) hn n.succ_pos hs
  have hc0 : 0 < min cq (1 / (2 * K + 2)) := lt_min hcq (by positivity)
  refine ⟨min cq (1 / (2 * K + 2)), hc0, ?_⟩
  intro U₀ m₀ hm₀ hU₀
  set c := min cq (1 / (2 * K + 2)) with hc
  set N := ‖U₀‖ with hNdef
  set T := eulerTime c m₀ N with hT
  have hN : 0 ≤ N := norm_nonneg _
  have hmin0 : 0 < min 1 m₀ := lt_min one_pos hm₀
  have hTpos : 0 < T := div_pos (mul_pos hc0 hmin0) (by positivity)
  have hTle : T ≤ cq / (1 + N) := by
    have h1 : T ≤ c / (1 + N) := by
      rw [hT, eulerTime, div_le_div_iff₀ (by positivity) (by positivity)]
      have := min_le_left 1 m₀
      have h2 : c * min 1 m₀ ≤ c := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 + N),
        mul_nonneg (mul_nonneg hc0.le (by positivity : (0 : ℝ) ≤ 1 + N)) hN]
    exact h1.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
  have hKc : K * c * min 1 m₀ ≤ m₀ / 2 := by
    have h1 : K * c ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right cq (1 / (2 * K + 2))) hK
      refine this.trans ?_
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have := mul_le_mul h1 (min_le_right 1 m₀) hmin0.le (by norm_num)
    linarith
  have hKT : K * (1 + N) ^ 2 * T = K * c * min 1 m₀ := by
    rw [hT, eulerTime]
    field_simp
  obtain ⟨w, -, hmeas, hw0, hbd, -, hcl, hdiff, huniq⟩ := hwp U₀ T hTpos hTle
  have hpos : ∀ t ∈ Icc 0 T, ∀ x, m₀ / 2 ≤ σc + pathState hs w t x 0 := by
    intro t ht x
    have h1 := (abs_le.1 (hdiff t ht x 0)).1
    have h2 : K * (1 + N) ^ 2 * t ≤ K * (1 + N) ^ 2 * T :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h3 := hU₀ x
    simp only [pathState] at h1 ⊢
    linarith
  have hloc : ∀ w' : ℝ → 𝐇ᵣ[n, n + 1] s,
      (∀ t ∈ Icc 0 T, ∀ x, 0 < σc + pathState hs w' t x 0) →
      ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun τ => pathState hs w' τ x) t →
      (IsEulerAt κ γ (density κ γ σc (pathState hs w')) (velocity uc (pathState hs w')) t x ↔
        HasDerivAt (fun τ => pathState hs w' τ x)
          (-classicalOp (eulerCoeff γ σc uc) (pathState hs w' t) x) t) := by
    intro w' hp t ht x hdt
    refine isEulerAt_iff_hasDerivAt hκ hγ σc uc ?_ ?_ hdt
      ((contDiff_pointwise hs _).differentiable one_ne_zero x)
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      exact hp τ (Ioo_subset_Icc_self hτ) x
    · exact Eventually.of_forall fun y => hp t (Ioo_subset_Icc_self ht) y
  have hpos' : ∀ t ∈ Icc 0 T, ∀ x, 0 < σc + pathState hs w t x 0 :=
    fun t ht x => (half_pos hm₀).trans_le (hpos t ht x)
  refine ⟨w, hw0, hmeas, hbd, hpos, fun t => contDiff_pointwise hs _, hcl.1,
    fun t ht x => (hcl.2 t ht x).2.differentiableAt,
    fun t ht x => (hloc w hpos' t ht x (hcl.2 t ht x).2.differentiableAt).2 (hcl.2 t ht x).2, ?_⟩
  intro w' hw'0 hmeas' hR' hpos'' hcont' hdt' heul'
  refine huniq w' hmeas' hR' hw'0 ⟨hcont', fun t ht x => ⟨?_, ?_⟩⟩
  · exact (contDiff_pointwise hs _).differentiable one_ne_zero x
  · exact (hloc w' hpos'' t ht x (hdt' t ht x)).1 (heul' t ht x)

end FluidEquations.CompressibleEuler

end
