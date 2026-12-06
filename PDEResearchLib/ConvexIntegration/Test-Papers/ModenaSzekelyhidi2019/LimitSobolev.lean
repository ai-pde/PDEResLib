import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.LimitField
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitSobolev
import PDEResearchLib.ConvexIntegration.Library.Scheme.ExactPreservation

/-!
# Non-renormalized solutions, VI: `u ∈ ⋂_{1 ≤ p < d − 1} C([0,1]; W^{1,p}(𝕋^{n+1}))`

Fix `p < d − 1`. There is `q₀` with `p ≤ p_q` for `q ≥ q₀`, and then
`‖u_{q+1}(t) − u_q(t)‖_{W^{1,p}} ≤ ‖u_{q+1}(t) − u_q(t)‖_{W^{1,p_q}} ≤ a_{q+1}` is summable
(the computation after (44) in the paper). So the `W^{1,p}` observables
`w_q(t) = (u_q(t), (∂ᵢ u_q(t))ᵢ) ∈ L^p × (L^p)^{n+1}` of the 2018 library (`ClassicalDefect.w`)
converge uniformly on `[0,1]`, through `LocallySummableIncrements` with the sets `I q = [0,1]` for
`q ≥ q₀` and `∅` otherwise.

The identification of `u(t)` with the first component of the limit (`u_ae_eq_limw_fst`, via the
uniform convergence of `LimitField.lean`) is all that is paper-specific: the conclusion
`ContinuousW1p u p [0,1]` (`continuousW1p_of_lt`) is the library's
`continuousW1p_of_tendsto_w` (`Scheme/LimitSobolev.lean`), shared with the 2018 scheme.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

namespace IterationData

variable {n : ℕ} (D : IterationData n) (pt : ℝ≥0∞) [Fact (1 ≤ pt)]

/-- The `W^{1,p̃}` observable `(u_q(t), (∂ᵢ u_q(t))ᵢ)` of the `q`-th state. -/
noncomputable def wF (q : ℕ) (t : ℝ) : W1pSpace (Fin (n + 1)) pt := (D.sq q).w pt t

/-- The limit `(u_∞, ∇u_∞)` in `L^{p̃} × (L^{p̃})^{n+1}` (meaningful on `[0,1]` when `p̃ ≤ p_q` for
large `q`). -/
noncomputable def limw : ℝ → W1pSpace (Fin (n + 1)) pt := limit (D.wF pt)

variable {pt}

section fixedExponent

variable {q₀ : ℕ} (hq₀ : ∀ q, q₀ ≤ q → pt ≤ ENNReal.ofReal (pq n q))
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

/-- The uniform limit `u(t)` and the first component of the `W^{1,p̃}` limit agree a.e. -/
theorem u_ae_eq_limw_fst {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D.u t =ᵐ[vol (Fin (n + 1))] ⇑((D.limw pt t).1) :=
  ae_eq_fst_of_tendsto_w D.sq (D.tendsto_limw hq₀ ht) (D.continuous_u_slice ht).aestronglyMeasurable
    Fact.out le_rfl le_rfl (D.tendsto_eLpNorm_u_sub ht pt)

/-- `u ∈ C([0,1]; W^{1,p̃})` whenever `p̃ ≤ p_q` for large `q`. -/
theorem continuousW1p : ContinuousW1p D.u pt (Icc 0 1) :=
  continuousW1p_of_tendsto_w D.sq (D.continuousOn_limw hq₀) (fun _ ht => D.tendsto_limw hq₀ ht)
    fun _ ht => D.u_ae_eq_limw_fst hq₀ ht

end fixedExponent

/-- **Part (a) of Theorem 1.2, Sobolev part**: `u ∈ C([0,1]; W^{1,p}(𝕋^{n+1}))` for every
`p ∈ [1, d − 1)`. -/
theorem continuousW1p_of_lt {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n) :
    ContinuousW1p D.u (ENNReal.ofReal p) (Icc 0 1) := by
  haveI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1⟩
  obtain ⟨q₀, hq₀⟩ := exists_le_pq (n := n) hpn
  exact D.continuousW1p (pt := ENNReal.ofReal p) fun q hq => ENNReal.ofReal_le_ofReal (hq₀ q hq)

end IterationData

end ConvexIntegration.NonRenormalized
