import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.SmoothSeries
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! ## L134: Real analytic functions: flat functions, analyticity from derivative bounds, real analytic hypersurfaces -/

/-!
# Real analytic functions: flat functions, analyticity from derivative bounds, hypersurfaces

* `RefRoot.AnalyticAt.eventuallyEq_zero_of_iteratedFDeriv_eq_zero` — a function analytic at `x`
  all of whose iterated derivatives vanish at `x` vanishes near `x`;
* `RefRoot.expNegInvSq` — the flat function `e^{−1/x²}` (`0` at the origin), `C^∞`
  (`expNegInvSq.contDiff`) with all derivatives zero at `0` (`expNegInvSq.iteratedDeriv_zero`),
  not analytic at `0` (`expNegInvSq.not_analyticAt`); `RefRoot.expNegInvSqGlue` is its one-sided
  companion (`0` on `x ≤ 0`);
* `RealAnalytic.not_analyticAt_of_eq_exp_neg_inv_sq`, `RealAnalytic.not_analyticAt_exp_neg_inv_sq` —
  every `g` with `g x = e^{−1/x²}` for `x ≠ 0` fails to be analytic at `0`, whatever `g 0` is;
* `RealAnalytic.analyticAt_of_iteratedFDeriv_le`, `RealAnalytic.hasFPowerSeriesOnBall_of_iteratedFDeriv_le` —
  Cauchy-type bounds `‖Dᵏf(y)‖ ≤ C k! / rᵏ` on a ball make `f` analytic, with its Taylor series
  (`RealAnalytic.taylorFormalSeries`);
* `RealAnalytic.IsAnalyticHypersurface S μ` — `S` is a real analytic hypersurface with unit normal
  field `μ` (locally the regular zero set of an analytic function), on any real inner product space.
* `RefRoot.AnalyticAt.eventuallyEq_of_iteratedFDeriv_eq` — the identity theorem: two functions
  analytic at `x₀` with equal iterated derivatives of every order at `x₀` agree near `x₀`;
* `AnalyticAt.eventuallyEq_const_of_multiDeriv_eq_zero` — a real analytic `f : ℝⁿ → ℝ` all of
  whose multi-index derivatives `Dᵅf(x₀)`, `|α| ≥ 1`, vanish is constant near `x₀`;
* `AnalyticOnNhd.slice_sndFromLibrary` — slices `y ↦ u x y` of a function analytic on a set of a product are
  analytic;
* `AnalyticAt.hasSum_iteratedDeriv_div_factorial_mul_pow` — a real function analytic at `x₀` is the
  sum of its Taylor series `Σ w⁽ᵏ⁾(x₀)/k! tᵏ` for small `|t|`;
* `RealAnalytic.hasFPowerSeriesOnBall_cauchyMajorant` — the Cauchy majorant
  `Mρ/(ρ − t) = Σ (M/ρⁿ) tⁿ` on `|t| < ρ`; `RealAnalytic.hasSum_one_sub_rpow` — the binomial
  series `(1 − y)ᵃ = Σ (−1)ᵏ C(a, k) yᵏ`, `|y| < 1`;
* analyticity of primitives and of solutions of analytic scalar ODEs:
  `RealAnalytic.analyticAt_of_hasDerivAt_analyticAt`, `ODE.analyticAt_of_hasDerivAt_comp` (in
  `Library/ODE/ODEMethods.lean`, L19);
* `FactorialSeries.summable_pow_add`, `FactorialSeries.hasDerivAt_tsum_pow_add` — power series
  `Σ aₙ zⁿ⁺ᵐ` with factorially decaying coefficients `|aₙ| ≤ C Dⁿ/n!` converge on `ℝ` and may be
  differentiated termwise.

Real analyticity on a subset is Mathlib's `AnalyticOn`. Adapted from the reference modules
`PDE/Background/Calculus/{AnalyticVanishingDerivatives, ExpNegInvSqGlue, ExpNegInvSqNotAnalytic,
RealAnalyticDerivativeBounds, RealAnalyticHypersurface, IteratedSliceDerivatives,
FactorialPowerSeries}.lean`, `PDE/Methods/AnalyticMethods/CK/MajorantModel.lean` and
`PDE/Background/HarmonicAnalysis/BinomialSeriesAbsSummable.lean`.
-/

section

namespace Library
open RefRoot

open Filter Topology
open scoped Nat
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
namespace RefRoot

end RefRoot

end Library

end

section

namespace Library
open RefRoot

open Real
namespace RefRoot
/-- `ψ(q) = e^{−1/q²}` for `q < 0` and `ψ(q) = 0` for `q ≥ 0`. -/
noncomputable def expNegInvSqGlue (q : ℝ) : ℝ := if q < 0 then Real.exp (-1 / q ^ 2) else 0

end RefRoot
namespace expNegInvSqGlue

end expNegInvSqGlue

end Library

end

section

namespace Library
open RefRoot

open Filter Topology
open scoped ContDiff
namespace RefRoot
/-- The flat function `x ↦ e^{−1/x²}` (`x ≠ 0`), `0 ↦ 0`, as the sum of the one-sided glue and its
reflection. -/
noncomputable def expNegInvSq (x : ℝ) : ℝ := expNegInvSqGlue x + expNegInvSqGlue (-x)

end RefRoot
namespace expNegInvSq

end expNegInvSq
namespace RefRoot

end RefRoot
namespace expNegInvSqGlue

end expNegInvSqGlue
namespace expNegInvSq

end expNegInvSq
namespace RefRoot

end RefRoot

end Library

end

section

namespace Library
open RefRoot

open Filter Topology Set
open scoped ContDiff Nat
namespace RealAnalytic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
/-- The `k`-th derivative of `f` along the line `t ↦ x₀ + t • h`: `D^k f(x₀ + t h)[h, …, h]`. -/
noncomputable def lineDerivIter (f : E → F) (x₀ h : E) (k : ℕ) (t : ℝ) : F :=
  iteratedFDeriv ℝ k f (x₀ + t • h) (fun _ => h)

/-- `lineDerivIter f x₀ h 0 t` equals `f (x₀ + t • h)`. -/
@[simp] theorem lineDerivIter_zero (f : E → F) (x₀ h : E) (t : ℝ) :
    lineDerivIter f x₀ h 0 t = f (x₀ + t • h) := rfl

/-- `d/dt D^k f(x₀ + t h)[h, …, h] = D^{k+1} f(x₀ + t h)[h, …, h]` for `f` of class `C^n`,
`k + 1 ≤ n`, near `x₀ + t h`. -/
theorem hasDerivAt_lineDerivIter_of_le {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω) {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f Ω) {x₀ h : E} {t : ℝ} (ht : x₀ + t • h ∈ Ω) (k : ℕ)
    (hk : (k : WithTop ℕ∞) + 1 ≤ n) :
    HasDerivAt (lineDerivIter f x₀ h k) (lineDerivIter f x₀ h (k + 1) t) t := by
  have hA : HasDerivAt (fun s : ℝ => x₀ + s • h) h t := by
    have := ((hasDerivAt_id t).smul_const h).const_add x₀
    simpa using this
  have hc : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x₀ + t • h) := by
    have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k f) (x₀ + t • h) :=
      (hf.contDiffAt (hΩ.mem_nhds ht)).iteratedFDeriv_right (by rwa [add_comm])
    exact h1.differentiableAt one_ne_zero
  have hg : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k f (x₀ + s • h))
      (fderiv ℝ (iteratedFDeriv ℝ k f) (x₀ + t • h) h) t :=
    hc.hasFDerivAt.comp_hasDerivAt t hA
  have key := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F
    (fun _ => h)).hasFDerivAt.comp_hasDerivAt t hg
  have heq : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F (fun _ => h))
      (fderiv ℝ (iteratedFDeriv ℝ k f) (x₀ + t • h) h) = lineDerivIter f x₀ h (k + 1) t := by
    simp only [ContinuousMultilinearMap.apply_apply, lineDerivIter]
    exact (iteratedFDeriv_succ_apply_left (fun _ : Fin (k + 1) => h)).symm
  rw [heq] at key
  exact key

/-- `d/dt D^k f(x₀ + t h)[h, …, h] = D^{k+1} f(x₀ + t h)[h, …, h]` for `f` smooth near
`x₀ + t h`. -/
theorem hasDerivAt_lineDerivIter {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x₀ h : E} {t : ℝ} (ht : x₀ + t • h ∈ Ω) (k : ℕ) :
    HasDerivAt (lineDerivIter f x₀ h k) (lineDerivIter f x₀ h (k + 1) t) t :=
  hasDerivAt_lineDerivIter_of_le hΩ hf ht k (by exact_mod_cast le_top)

/-- On `[0, 1]`, the `k`-th derivative of `φ(t) = f(x₀ + t h)` is `D^k f(x₀ + t h)[h, …, h]`. -/
theorem iteratedDerivWithin_comp_line_eq {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x₀ h : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • h ∈ Ω) (k : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin k (fun s => f (x₀ + s • h)) (Icc 0 1) t = lineDerivIter f x₀ h k t := by
  induction k with
  | zero => intro t _; simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih t ht)]
    exact ((hasDerivAt_lineDerivIter hΩ hf (hseg t ht) k).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)

/-- The Taylor series of `f` at `x₀`: `p_k = D^k f(x₀) / k!`. -/
noncomputable def taylorFormalSeries (f : E → F) (x₀ : E) : FormalMultilinearSeries ℝ E F :=
  fun k => (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x₀

/-- **Analyticity from factorial derivative bounds** (power-series form). If `f` is `C^∞` on
`B(x₀, R)` and `‖D^k f(x)‖ ≤ C K^k k!` there for every `k`, then the Taylor series of `f` at `x₀`
converges to `f` on the ball of radius `min R K⁻¹`. -/
theorem hasFPowerSeriesOnBall_of_iteratedFDeriv_le {f : E → F} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ R)) {C K : ℝ} (hK : 0 < K)
    (hbound : ∀ k : ℕ, ∀ x ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ k f x‖ ≤ C * K ^ k * k !) :
    HasFPowerSeriesOnBall f (taylorFormalSeries f x₀) x₀ (ENNReal.ofReal (min R K⁻¹)) := by
  have hr : 0 < min R K⁻¹ := lt_min hR (inv_pos.mpr hK)
  have hrR : min R K⁻¹ ≤ R := min_le_left _ _
  have hrK : K * min R K⁻¹ ≤ 1 := by
    calc K * min R K⁻¹ ≤ K * K⁻¹ := by gcongr; exact min_le_right _ _
      _ = 1 := mul_inv_cancel₀ hK.ne'
  have hC : 0 ≤ C := by
    have := hbound 0 x₀ (Metric.mem_ball_self hR)
    simpa using (norm_nonneg _).trans this
  have hpk : ∀ k : ℕ, ‖taylorFormalSeries f x₀ k‖ ≤ C * K ^ k := by
    intro k
    have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    simp only [taylorFormalSeries, norm_smul, norm_inv, Real.norm_natCast]
    rw [inv_mul_le_iff₀ hk]
    calc ‖iteratedFDeriv ℝ k f x₀‖ ≤ C * K ^ k * k ! := hbound k x₀ (Metric.mem_ball_self hR)
      _ = k ! * (C * K ^ k) := by ring
  refine ⟨?_, ENNReal.ofReal_pos.mpr hr, ?_⟩
  · refine (taylorFormalSeries f x₀).le_radius_of_bound C (r := (min R K⁻¹).toNNReal) fun k => ?_
    rw [Real.coe_toNNReal _ hr.le]
    have hKr : 0 ≤ K * min R K⁻¹ := by positivity
    calc ‖taylorFormalSeries f x₀ k‖ * min R K⁻¹ ^ k ≤ C * K ^ k * min R K⁻¹ ^ k := by
          gcongr; exact hpk k
      _ = C * (K * min R K⁻¹) ^ k := by ring
      _ ≤ C * 1 ^ k := by gcongr
      _ = C := by simp
  · intro y hy
    rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
    have hKy : K * ‖y‖ < 1 := by
      calc K * ‖y‖ < K * min R K⁻¹ := by gcongr
        _ ≤ 1 := hrK
    have hKy0 : 0 ≤ K * ‖y‖ := by positivity
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • y ∈ Metric.ball x₀ R := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖y‖ ≤ 1 * ‖y‖ := by gcongr; exact ht.2
        _ = ‖y‖ := one_mul _
        _ < R := hy.trans_le hrR
    have hterm : ∀ k : ℕ, taylorFormalSeries f x₀ k (fun _ => y)
        = ((k ! : ℝ)⁻¹ * (1 - 0) ^ k) •
            iteratedDerivWithin k (fun s : ℝ => f (x₀ + s • y)) (Icc (0 : ℝ) 1) 0 := by
      intro k
      rw [iteratedDerivWithin_comp_line_eq Metric.isOpen_ball hf hseg k 0
        (left_mem_Icc.mpr zero_le_one)]
      simp [taylorFormalSeries, lineDerivIter]
    have hsumm : Summable fun k : ℕ => ‖taylorFormalSeries f x₀ k (fun _ => y)‖ := by
      refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one hKy0 hKy).mul_left C)
      calc ‖taylorFormalSeries f x₀ k (fun _ => y)‖
          ≤ ‖taylorFormalSeries f x₀ k‖ * ∏ _i : Fin k, ‖y‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖taylorFormalSeries f x₀ k‖ * ‖y‖ ^ k := by simp
        _ ≤ C * K ^ k * ‖y‖ ^ k := by gcongr; exact hpk k
        _ = C * (K * ‖y‖) ^ k := by ring
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm, ← tendsto_add_atTop_iff_nat 1]
    have hrem : ∀ n : ℕ,
        ‖(∑ i ∈ Finset.range (n + 1), taylorFormalSeries f x₀ i (fun _ => y)) - f (x₀ + y)‖
          ≤ C * (((n + 1 : ℕ) : ℝ) * (K * ‖y‖) ^ (n + 1)) := by
      intro n
      have hφC : ContDiffOn ℝ (n + 1) (fun s : ℝ => f (x₀ + s • y)) (Icc 0 1) := by
        have hA : ContDiff ℝ (n + 1) (fun s : ℝ => x₀ + s • y) := by fun_prop
        exact (hf.of_le (by exact_mod_cast le_top)).comp hA.contDiffOn fun t ht => hseg t ht
      have hT : taylorWithinEval (fun s : ℝ => f (x₀ + s • y)) n (Icc 0 1) 0 1
          = ∑ i ∈ Finset.range (n + 1), taylorFormalSeries f x₀ i (fun _ => y) := by
        rw [taylor_within_apply]
        exact Finset.sum_congr rfl fun i _ => (hterm i).symm
      have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖iteratedDerivWithin (n + 1) (fun s : ℝ => f (x₀ + s • y)) (Icc 0 1) t‖
            ≤ C * K ^ (n + 1) * (n + 1)! * ‖y‖ ^ (n + 1) := by
        intro t ht
        rw [iteratedDerivWithin_comp_line_eq Metric.isOpen_ball hf hseg (n + 1) t ht]
        unfold lineDerivIter
        calc ‖iteratedFDeriv ℝ (n + 1) f (x₀ + t • y) (fun _ => y)‖
            ≤ ‖iteratedFDeriv ℝ (n + 1) f (x₀ + t • y)‖ * ∏ _i : Fin (n + 1), ‖y‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ (n + 1) f (x₀ + t • y)‖ * ‖y‖ ^ (n + 1) := by simp
          _ ≤ C * K ^ (n + 1) * (n + 1)! * ‖y‖ ^ (n + 1) := by
              gcongr; exact hbound (n + 1) _ (hseg t ht)
      have := taylor_mean_remainder_bound zero_le_one hφC (right_mem_Icc.mpr zero_le_one) hbd
      rw [hT, norm_sub_rev] at this
      simp only [one_smul] at this
      refine this.trans (le_of_eq ?_)
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hlim : Tendsto (fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) * (K * ‖y‖) ^ (n + 1))) atTop
        (𝓝 0) := by
      have := (tendsto_self_mul_const_pow_of_lt_one hKy0 hKy).const_mul C
      rw [mul_zero] at this
      exact (tendsto_add_atTop_iff_nat 1).mpr this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) hrem hlim

/-- **Analyticity from factorial derivative bounds.** If `f` is `C^∞` on `B(x₀, R)` and
`‖D^k f(x)‖ ≤ C K^k k!` there for every `k`, then `f` is real analytic at `x₀`. -/
theorem analyticAt_of_iteratedFDeriv_le {f : E → F} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ R)) {C K : ℝ} (hK : 0 < K)
    (hbound : ∀ k : ℕ, ∀ x ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ k f x‖ ≤ C * K ^ k * k !) :
    AnalyticAt ℝ f x₀ :=
  (hasFPowerSeriesOnBall_of_iteratedFDeriv_le hR hf hK hbound).analyticAt

end RealAnalytic

end Library

end

section

namespace Library

namespace RealAnalytic

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end RealAnalytic

end Library

end


section

namespace Library

open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

namespace RefRoot

end RefRoot

end Library

end

section

namespace Library

open Filter Topology

namespace RealAnalytic

end RealAnalytic

end Library

end

section

namespace Library

namespace FactorialSeries

variable {a : ℕ → ℝ} {C D : ℝ}

end FactorialSeries

end Library

end

namespace Library

section
open Filter Topology
open scoped ContDiff

end

end Library

/-! ### Analyticity of functions of one of two variables; the tangent -/

namespace Library

namespace RealAnalytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

end RealAnalytic

end Library
