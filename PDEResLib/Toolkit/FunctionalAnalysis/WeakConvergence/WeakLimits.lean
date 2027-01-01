import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceHilbert
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Abstract weak-limit tools

No PDE content: weak-to-CLM convergence and weak-limit identification over a bare real
Hilbert space (kept abstract so `InnerProductSpace.toDual` stays cheap - instantiate at
concrete Bochner spaces only at the point of use), the fundamental lemma of the calculus
of variations on `[0,T]`, and dominated-integrability helpers.
Used by `PDE.Methods.Galerkin.Parabolic.LimitPassage`. -/

open MeasureTheory ENNReal Filter Topology NNReal

/-- On a real Hilbert space a continuous linear functional is sequentially weakly continuous:
if `xₙ ⇀ a` weakly (`⟪xₙ, ψ⟫ → ⟪a, ψ⟫` for all `ψ`), then `Ψ xₙ → Ψ a`.  Proof: Riesz-represent
`Ψ` and test the weak convergence against the representative.  Kept abstract over `E` so
`InnerProductSpace.toDual` stays cheap (instantiating at concrete Bochner spaces is done later). -/
lemma clm_tendsto_of_weak {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Ψ : E →L[ℝ] ℝ) {x : ℕ → E} {a : E}
    (h : ∀ ψ : E, Tendsto (fun n ↦ inner ℝ (x n) ψ) atTop (𝓝 (inner ℝ a ψ))) :
    Tendsto (fun n ↦ Ψ (x n)) atTop (𝓝 (Ψ a)) :=
  WeakConv.weakTendsto_of_tendsto_inner h Ψ

/-- If `Λ (xₙ) = bₙ → c` and `xₙ ⇀ x` weakly, then `Λ x = c`.  Abstract (no deep types), so it
absorbs the weak-limit uniqueness step without any heartbeat risk. -/
lemma weak_limit_eq_of_clm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Λ : E →L[ℝ] ℝ) {xseq : ℕ → E} {x : E} {b : ℕ → ℝ} {c : ℝ}
    (hweak : ∀ ψ : E, Tendsto (fun n ↦ inner ℝ (xseq n) ψ) atTop (𝓝 (inner ℝ x ψ)))
    (hb : Tendsto b atTop (𝓝 c)) (hkey : ∀ n, Λ (xseq n) = b n) :
    Λ x = c :=
  tendsto_nhds_unique (clm_tendsto_of_weak Λ hweak)
    (Filter.Tendsto.congr (fun n ↦ Eq.symm (hkey n)) hb)


/-- **(Fielded analytic lemma) Fundamental lemma of the calculus of variations on `[0,T]`.**  A
locally integrable `h` whose integral against every `C¹` bump supported in `(0,T)` vanishes is
zero a.e.  This is Mathlib's `ae_eq_zero_of_integral_contDiff_smul_eq_zero` transported to the
restricted measure on `[0,T]`; the `C¹`-vs-`C∞` and boundary bookkeeping is the reason it is
fielded here. -/
lemma fundamental_lemma_cov {T : ℝ} (h : ℝ → ℝ)
    (hint : IntegrableOn h (Set.Icc (0 : ℝ) T))
    (H : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
      ∫ t in Set.Icc (0 : ℝ) T, φ t * h t = 0) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), h t = 0 := by
  have hres := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hint.locallyIntegrable.locallyIntegrableOn _)
    fun g hg hc hs ↦ H g (hg.of_le (by norm_num)) hc hs
  -- the boundary `{0, T}` is null
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hres ⊢
  filter_upwards [hres, ae_restrict_mem measurableSet_Ioo] with x h1 h2 using h1 h2

/-- int(f*g) = 0 and f not 0, implies g = 0 a.e. -/
lemma dominated_time_integrable {T : ℝ} (φ h g : ℝ → ℝ) (C : ℝ)
    (hφm : AEStronglyMeasurable φ (volume.restrict (Set.Icc 0 T))) (hφb : ∀ t, |φ t| ≤ C)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hg : Integrable g (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hbound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), |h t| ≤ g t) :
    IntegrableOn (fun t ↦ φ t * h t) (Set.Icc (0 : ℝ) T) := by
  exact (hg.mono' hmeas hbound).bdd_mul hφm (.of_forall hφb)

--theorem 3

