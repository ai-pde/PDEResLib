import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.LimitField
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitSobolev
import PDEResearchLib.ConvexIntegration.Library.Scheme.ExactPreservation

/-!
# Full dimensional concentration, VI: `u ∈ C([0,1]; W^{1,p̃})` for every admissible `p̃`

Fix `p̃ ≥ 1` with `1/p + 1/p̃ > 1 + 1/d` (condition (2.2)). There is `q₀` with `p̃ ≤ p̃_q` for
`q ≥ q₀` (`exists_le_ptq`), and then
`‖u_{q+1}(t) − u_q(t)‖_{W^{1,p̃}} ≤ ‖u_{q+1}(t) − u_q(t)‖_{W^{1,p̃_q}} ≤ a_{q+1}` (2.4c) is
summable. So the `W^{1,p̃}` observables `w_q(t) = (u_q(t), (∂ᵢ u_q(t))ᵢ)` of the library
(`ClassicalDefect.w`) converge uniformly on `[0,1]`, through `LocallySummableIncrements` with the
sets `I q = [0,1]` for `q ≥ q₀` and `∅` otherwise (`Iq`, reused from the 2019
test paper).

The identification of `u(t)` with the first component of the limit uses the `L^{p'}` convergence
`u_q(t) → u(t)` of `LimitField.lean` and the library's `ae_eq_fst_of_tendsto_w`; the conclusion
`ContinuousW1p u p̃ [0,1]` is the library's `continuousW1p_of_tendsto_w`
(`Scheme/LimitSobolev.lean`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

namespace IterationData


variable {n : ℕ} {p p' : ℝ} (D : IterationData n p p') (pt : ℝ≥0∞) [Fact (1 ≤ pt)]

/-- The `W^{1,p̃}` observable `(u_q(t), (∂ᵢ u_q(t))ᵢ)` of the `q`-th state. -/
noncomputable def wF (q : ℕ) (t : ℝ) : W1pSpace (Fin (n + 1)) pt := (D.sq q).w pt t

/-- The limit `(u_∞, ∇u_∞)` in `L^{p̃} × (L^{p̃})^{n+1}` (meaningful on `[0,1]` when `p̃ ≤ p̃_q`
for large `q`). -/
noncomputable def limw : ℝ → W1pSpace (Fin (n + 1)) pt := limit (D.wF pt)

variable {pt}

section fixedExponent

variable {q₀ : ℕ} (hq₀ : ∀ q, q₀ ≤ q → pt ≤ ENNReal.ofReal (ptq n p q))
include hq₀

theorem locallySummable_w :
    LocallySummableIncrements (D.wF pt) (Iq q₀) (fun q => D.a (q + 1)) where
  mono := Iq_mono q₀
  summable := (summable_nat_add_iff 1).2 D.summable_a
  dist_le q t ht := by
    rw [dist_eq_norm]
    exact ((D.sq q).norm_w_sub_le (D.sq (q + 1)) t).trans
      (D.w1pNorm_u_succ_sub_le q (hq₀ q ht.1) ht.2)

theorem tendsto_limw {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun q => (D.sq q).w pt t) atTop (𝓝 (D.limw pt t)) :=
  (D.locallySummable_w hq₀).tendsto_limit (q := q₀) ⟨le_rfl, ht⟩

theorem tendstoUniformlyOn_w : TendstoUniformlyOn (D.wF pt) (D.limw pt) atTop (Icc 0 1) := by
  have := (D.locallySummable_w hq₀).tendstoUniformlyOn q₀
  rwa [Iq_self] at this

theorem continuousOn_limw : ContinuousOn (D.limw pt) (Icc 0 1) :=
  (D.tendstoUniformlyOn_w hq₀).continuousOn
    (Eventually.of_forall fun q => (LpIterationData.continuous_w (D.sq q)).continuousOn).frequently

variable [Fact (1 ≤ ENNReal.ofReal p')]

/-- The `L^{p'}` limit `u(t)` and the first component of the `W^{1,p̃}` limit agree a.e. -/
theorem u_ae_eq_limw_fst {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D.u t =ᵐ[vol (Fin (n + 1))] ⇑((D.limw pt t).1) :=
  ae_eq_fst_of_tendsto_w D.sq (D.tendsto_limw hq₀ ht) (D.memLp_u ht).1
    (le_min Fact.out Fact.out) (min_le_right _ _) (min_le_left _ _) (D.tendsto_eLpNorm_u_sub ht)

/-- `u ∈ C([0,1]; W^{1,p̃})` whenever `p̃ ≤ p̃_q` for large `q`. -/
theorem continuousW1p : ContinuousW1p D.u pt (Icc 0 1) :=
  continuousW1p_of_tendsto_w D.sq (D.continuousOn_limw hq₀) (fun _ ht => D.tendsto_limw hq₀ ht)
    fun _ ht => D.u_ae_eq_limw_fst hq₀ ht

end fixedExponent

variable [Fact (1 ≤ ENNReal.ofReal p')]

/-- **Part (i) of Theorem 1.2, Sobolev part**: `u ∈ C([0,1]; W^{1,p̃}(𝕋^{n+1}))` for every
`p̃ ≥ 1` with `1/p + 1/p̃ > 1 + 1/d`. -/
theorem continuousW1p_of_admissible {pt : ℝ} (hpt : 1 ≤ pt)
    (h : 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt) :
    ContinuousW1p D.u (ENNReal.ofReal pt) (Icc 0 1) := by
  haveI : Fact (1 ≤ ENNReal.ofReal pt) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpt⟩
  obtain ⟨q₀, hq₀⟩ := exists_le_ptq D.hp D.hpd hpt h
  exact D.continuousW1p (pt := ENNReal.ofReal pt) fun q hq => ENNReal.ofReal_le_ofReal (hq₀ q hq)

end IterationData

end ConvexIntegration.ModenaSattig
