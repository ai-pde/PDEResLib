import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscEnergy

/-!
# Joint measurability of the derivative of a measurable family

For a jointly measurable family `f : α → F → ℝ` (`F` a finite-dimensional inner product space)
with `f a` differentiable at every point of an open set `U` (for every `a`), the map
`(a, p) ↦ fderiv ℝ (f a) p` is jointly measurable on `α × U` (`measurable_fderiv_family`):
in an orthonormal basis, `D(f a)(p)` is determined by its directional derivatives, which are
pointwise limits of the jointly measurable difference quotients `n (f a (p + eᵢ/n) − f a p)`.

Application: `(t, p) ↦ |∇(η (U(t) − K)₊)|²(p)` is jointly measurable on `ℝ × {z > 0}` for
`U = aθ* + c` (`measurable_truncGradSq_time`), so the energy slices
`t ↦ ∫_{z>0} |∇(η (U(t) − K)₊)|²` are measurable (`measurable_truncGrad_time`). This is what
Chebyshev's inequality in time needs in Lemma 8.
-/

open MeasureTheory Filter Topology PDEResLib
open scoped ENNReal

open PDEResLib.Laplace (isOpen_lt_snd upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {α : Type*} [MeasurableSpace α]

/-- A continuous linear functional is `∑ᵢ L(bᵢ) ⟪bᵢ, ·⟫` in an orthonormal basis. -/
theorem clm_eq_sum_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F) (L : F →L[ℝ] ℝ) :
    L = ∑ i, L (b i) • (innerSL ℝ (b i)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [← b.sum_repr' v]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]; rfl

open Classical in
/-- **Joint measurability of the derivative**: `(a, p) ↦ D(f a)(p)` (set to `0` off `U`) is
measurable when `f` is jointly measurable and `f a` is differentiable on the open set `U`. -/
theorem measurable_fderiv_family {f : α → F → ℝ} (hf : Measurable (Function.uncurry f))
    {U : Set F} (hU : IsOpen U) (hdiff : ∀ a, ∀ p ∈ U, DifferentiableAt ℝ (f a) p) :
    Measurable fun q : α × F => if q.2 ∈ U then fderiv ℝ (f q.1) q.2 else 0 := by
  set b := stdOrthonormalBasis ℝ F
  -- the reconstruction map from directional derivatives
  set T : (Fin (Module.finrank ℝ F) → ℝ) → (F →L[ℝ] ℝ) := fun c => ∑ i, c i • (innerSL ℝ (b i))
  have hT : Continuous T := by
    refine continuous_finset_sum _ fun i _ => ?_
    exact (continuous_apply i).smul continuous_const
  -- the difference quotients
  set G : ℕ → α × F → (F →L[ℝ] ℝ) := fun n q =>
    if q.2 ∈ U then T (fun i => (n : ℝ) * (f q.1 (q.2 + (n : ℝ)⁻¹ • b i) - f q.1 q.2)) else 0
  have hGm : ∀ n, Measurable (G n) := by
    intro n
    refine Measurable.ite (hU.measurableSet.preimage measurable_snd) ?_ measurable_const
    refine hT.measurable.comp (measurable_pi_lambda _ fun i => ?_)
    refine ((hf.comp (measurable_fst.prodMk
      (measurable_snd.add_const ((n : ℝ)⁻¹ • b i)))).sub (hf.comp (measurable_fst.prodMk
        measurable_snd))).const_mul _
  have hlim : ∀ q : α × F, Tendsto (fun n => G n q) atTop
      (𝓝 (if q.2 ∈ U then fderiv ℝ (f q.1) q.2 else 0)) := by
    intro q
    by_cases hq : q.2 ∈ U
    · simp only [G, if_pos hq]
      have hd := (hdiff q.1 q.2 hq).hasFDerivAt
      have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := by
        simpa using tendsto_natCast_atTop_atTop (R := ℝ)
      have hcoord : ∀ i, Tendsto (fun n : ℕ => (n : ℝ) * (f q.1 (q.2 + (n : ℝ)⁻¹ • b i) - f q.1 q.2))
          atTop (𝓝 (fderiv ℝ (f q.1) q.2 (b i))) := fun i => by
        have := hd.lim (b i) hc
        simpa [smul_eq_mul] using this
      have htend : Tendsto (fun n : ℕ => fun i => (n : ℝ) *
          (f q.1 (q.2 + (n : ℝ)⁻¹ • b i) - f q.1 q.2)) atTop
          (𝓝 (fun i => fderiv ℝ (f q.1) q.2 (b i))) :=
        tendsto_pi_nhds.2 hcoord
      have := (hT.tendsto _).comp htend
      rw [show T (fun i => fderiv ℝ (f q.1) q.2 (b i)) = fderiv ℝ (f q.1) q.2 from
        (clm_eq_sum_inner b _).symm] at this
      exact this
    · simp only [G, if_neg hq]; exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hGm (tendsto_pi_nhds.2 hlim)

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- `(t, p) ↦ |∇(η (U(t) − K)₊)|²(p)` is jointly measurable on `ℝ × {z > 0}` for `U = aθ* + c`. -/
theorem measurable_truncGradSq_time {a c : ℝ} {θ : ℝ → E → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hL2 : ∀ t, MemLp (θ t) 2) {η : P → ℝ}
    (hη : Measurable η) (K : ℝ) :
    Measurable fun q : ℝ × P => (upperHalfSpace E).indicator
      (fun p => ENNReal.ofReal (truncGradSq η (affExt a c θ q.1) K p)) q.2 := by
  classical
  have hH : IsOpen (upperHalfSpace E) := isOpen_lt_snd 0
  have hHm : MeasurableSet {q : ℝ × P | q.2 ∈ upperHalfSpace E} :=
    hH.measurableSet.preimage measurable_snd
  have hU : Measurable (Function.uncurry (affExt a c θ)) := measurable_affExt hθm
  have hdiff : ∀ t, ∀ p ∈ upperHalfSpace E, DifferentiableAt ℝ (affExt a c θ t) p := fun t p hp =>
    (((contDiffAt_poissonExt (hL2 t) hp).differentiableAt one_ne_zero).const_mul a).add_const c
  have hD : Measurable fun q : ℝ × P =>
      if q.2 ∈ upperHalfSpace E then fderiv ℝ (affExt a c θ q.1) q.2 else 0 :=
    measurable_fderiv_family hU hH hdiff
  have hfη : Measurable fun q : ℝ × P => fderiv ℝ η q.2 :=
    (measurable_fderiv ℝ η).comp measurable_snd
  have hmax : Measurable fun q : ℝ × P => max (affExt a c θ q.1 q.2 - K) 0 :=
    (hU.sub_const K).max measurable_const
  have hind : Measurable fun q : ℝ × P => if K < affExt a c θ q.1 q.2 then η q.2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_const hU) (hη.comp measurable_snd) measurable_const
  have h1 : Measurable fun q : ℝ × P => max (affExt a c θ q.1 q.2 - K) 0 • fderiv ℝ η q.2 :=
    hmax.smul hfη
  have h2 : Measurable fun q : ℝ × P => (if K < affExt a c θ q.1 q.2 then η q.2 else 0) •
      (if q.2 ∈ upperHalfSpace E then fderiv ℝ (affExt a c θ q.1) q.2 else 0) := hind.smul hD
  have hg : Measurable fun q : ℝ × P => ENNReal.ofReal (‖max (affExt a c θ q.1 q.2 - K) 0 •
      fderiv ℝ η q.2 + (if K < affExt a c θ q.1 q.2 then η q.2 else 0) •
      (if q.2 ∈ upperHalfSpace E then fderiv ℝ (affExt a c θ q.1) q.2 else 0)‖ ^ 2) :=
    ((h1.add h2).norm.pow_const 2).ennreal_ofReal
  have e : (fun q : ℝ × P => (upperHalfSpace E).indicator
      (fun p => ENNReal.ofReal (truncGradSq η (affExt a c θ q.1) K p)) q.2) =
      {q : ℝ × P | q.2 ∈ upperHalfSpace E}.indicator (fun q => ENNReal.ofReal
        (‖max (affExt a c θ q.1 q.2 - K) 0 • fderiv ℝ η q.2 +
          (if K < affExt a c θ q.1 q.2 then η q.2 else 0) •
          (if q.2 ∈ upperHalfSpace E then fderiv ℝ (affExt a c θ q.1) q.2 else 0)‖ ^ 2)) := by
    funext q
    by_cases hq : q.2 ∈ upperHalfSpace E
    · rw [Set.indicator_of_mem (show q ∈ {q : ℝ × P | q.2 ∈ upperHalfSpace E} from hq),
        Set.indicator_of_mem hq, if_pos hq]
      rfl
    · rw [Set.indicator_of_notMem (show q ∉ {q : ℝ × P | q.2 ∈ upperHalfSpace E} from hq),
        Set.indicator_of_notMem hq]
  rw [e]
  exact hg.indicator hHm

/-- The energy slices `t ↦ ∫_{z>0} |∇(η (U(t) − K)₊)|²` are measurable. -/
theorem measurable_truncGrad_time {a c : ℝ} {θ : ℝ → E → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hL2 : ∀ t, MemLp (θ t) 2) {η : P → ℝ}
    (hη : Measurable η) (K : ℝ) :
    Measurable fun t => ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (truncGradSq η (affExt a c θ t) K p) := by
  have hH : MeasurableSet (upperHalfSpace E) := (isOpen_lt_snd 0).measurableSet
  have := Measurable.lintegral_prod_right' (ν := volume) (measurable_truncGradSq_time hθm hL2 hη K
    (a := a) (c := c))
  have e : (fun t => ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq η (affExt a c θ t) K p))
      =
      fun t => ∫⁻ p, (upperHalfSpace E).indicator
        (fun p => ENNReal.ofReal (truncGradSq η (affExt a c θ t) K p)) p :=
    funext fun t => (lintegral_indicator hH _).symm
  rw [e]
  exact this

end CaffarelliVasseur2010
