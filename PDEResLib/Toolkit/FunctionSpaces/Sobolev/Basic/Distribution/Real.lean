import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.Basic

/-!
# Real distributions on an open set

A complex distribution `u ∈ 𝓓'^{n}(Ω, ℂ)` is **real** (`Distribution.IsReal u`) if
`u (conj φ) = conj (u φ)` for every test function `φ`. Mathlib's test functions `𝓓^{n}(Ω, ℝ)` are
real-valued (`conj φ = φ`), so the condition reads `u φ = conj (u φ)`. This is the version on an
open set `Ω` of the realness of tempered distributions (`TemperedDistribution.IsReal`,
`Sobolev/Basic/Distribution/TemperedReal.lean`), the one notion of realness for complex
distributions in `Sobolev/Core`.

## Main definitions

* `Distribution.IsReal u`: `u φ = conj (u φ)` for every test function `φ ∈ 𝓓^{n}(Ω, ℝ)`.

## Main results

* Closure: `Distribution.isReal_zero`, `IsReal.add`, `IsReal.smul` (real scalars), `IsReal.neg`,
  `IsReal.sub`, `isReal_sum`, `isClosed_setOf_isReal`, `IsReal.lineDerivCLM`.
* `Distribution.isReal_toDistribution_iff`: for `f` locally integrable on `Ω`, the distribution
  `T_f` is real iff `f` is real-valued `μ`-a.e. on `Ω`.
-/

open MeasureTheory TopologicalSpace Distributions
open scoped ComplexConjugate

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n k : ℕ∞}

/-- A distribution `u ∈ 𝓓'^{n}(Ω, ℂ)` is **real** if `u (conj φ) = conj (u φ)` for every test
function `φ`; test functions are real-valued, so this is `u φ = conj (u φ)`. -/
def _root_.Distribution.IsReal (u : 𝓓'^{n}(Ω, ℂ)) : Prop :=
  ∀ φ : 𝓓^{n}(Ω, ℝ), u φ = conj (u φ)

/-- The zero distribution is real. -/
theorem _root_.Distribution.isReal_zero : (0 : 𝓓'^{n}(Ω, ℂ)).IsReal :=
  fun φ ↦ by simp

variable {u v : 𝓓'^{n}(Ω, ℂ)}

/-- The sum of two real distributions is real. -/
theorem _root_.Distribution.IsReal.add (hu : u.IsReal) (hv : v.IsReal) : (u + v).IsReal :=
  fun φ ↦ by simp [← hu φ, ← hv φ]

/-- A real multiple of a real distribution is real. -/
theorem _root_.Distribution.IsReal.smul (c : ℝ) (hu : u.IsReal) : (c • u).IsReal :=
  fun φ ↦ by
    simp only [smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, ← hu φ]

/-- The negative of a real distribution is real. -/
theorem _root_.Distribution.IsReal.neg (hu : u.IsReal) : (-u).IsReal :=
  fun φ ↦ by simp [← hu φ]

/-- The difference of two real distributions is real. -/
theorem _root_.Distribution.IsReal.sub (hu : u.IsReal) (hv : v.IsReal) : (u - v).IsReal :=
  fun φ ↦ by simp [← hu φ, ← hv φ]

/-- A finite sum of real distributions is real. -/
theorem _root_.Distribution.isReal_sum {ι : Type*} (S : Finset ι) {u : ι → 𝓓'^{n}(Ω, ℂ)}
    (hu : ∀ i ∈ S, (u i).IsReal) : (∑ i ∈ S, u i).IsReal := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Distribution.isReal_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- Real distributions form a closed set. -/
theorem _root_.Distribution.isClosed_setOf_isReal : IsClosed {u : 𝓓'^{n}(Ω, ℂ) | u.IsReal} := by
  simp only [Distribution.IsReal, Set.ofPred_forall]
  exact isClosed_iInter fun φ ↦ isClosed_eq (continuous_eval_const _)
    (Complex.continuous_conj.comp (continuous_eval_const _))

/-- Derivatives of real distributions are real. -/
theorem _root_.Distribution.IsReal.lineDerivCLM (w : E) {u : 𝓓'^{k}(Ω, ℂ)} (hu : u.IsReal) :
    (Distribution.lineDerivCLM w u : 𝓓'^{n}(Ω, ℂ)).IsReal :=
  fun φ ↦ by rw [Distribution.lineDerivCLM_apply, map_neg, ← hu]

/-- **Realness, function side**: for `f` locally integrable on `Ω`, the distribution `T_f` is real
iff `f` is real-valued `μ`-almost everywhere on `Ω`. -/
theorem _root_.Distribution.isReal_toDistribution_iff [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} {f : E → ℂ} (hf : LocallyIntegrableOn f Ω μ) :
    (toDistribution μ Ω f : 𝓓'^{n}(Ω, ℂ)).IsReal ↔ ∀ᵐ x ∂μ.restrict Ω, (f x).im = 0 := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hc : LocallyIntegrableOn (fun x ↦ C (f x)) Ω μ := C.locallyIntegrableOn_comp hf
  have e : (toDistribution μ Ω f : 𝓓'^{n}(Ω, ℂ)).IsReal ↔
      (toDistribution μ Ω f : 𝓓'^{n}(Ω, ℂ)) = toDistribution μ Ω (fun x ↦ C (f x)) := by
    rw [← mapCLM_toDistribution C hf, DFunLike.ext_iff]
    rfl
  rw [e, toDistribution_inj hf hc]
  exact ⟨fun h ↦ h.mono fun x hx ↦ Complex.conj_eq_iff_im.1 hx.symm,
    fun h ↦ h.mono fun x hx ↦ (Complex.conj_eq_iff_im.2 hx).symm⟩

end PDEResLib
