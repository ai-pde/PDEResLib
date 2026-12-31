import Mathlib.Analysis.InnerProductSpace.Dual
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
    Tendsto (fun n ↦ Ψ (x n)) atTop (𝓝 (Ψ a)) := by
  have key : ∀ z : E, Ψ z = inner ℝ z ((InnerProductSpace.toDual ℝ E).symm Ψ) := fun z ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp only [key]
  exact h ((InnerProductSpace.toDual ℝ E).symm Ψ)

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
  -- `h = 0` a.e. on the open interior `Ioo 0 T` (Mathlib's fundamental lemma on open sets; the
  -- `C¹` test functions of `H` include all `C∞` ones).
  have hres : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) T)), x ∈ Set.Ioo (0 : ℝ) T → h x = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hint.locallyIntegrable.locallyIntegrableOn _) ?_
    intro g g_diff g_supp g_tsupp
    simpa only [smul_eq_mul] using H g (g_diff.of_le (by norm_num)) g_supp g_tsupp
  -- a.e. point of `Icc 0 T` lies in `Ioo 0 T` (the boundary `{0,T}` is null).
  have haeIoo : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) T)), x ∈ Set.Ioo (0 : ℝ) T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := T)] with x hx hxIcc
    exact hx.mpr hxIcc
  filter_upwards [hres, haeIoo] with x h1 h2
  exact h1 h2

/-- int(f*g) = 0 and f not 0, implies g = 0 a.e. -/
lemma dominated_time_integrable {T : ℝ} (φ h g : ℝ → ℝ) (C : ℝ)
    (hφm : AEStronglyMeasurable φ (volume.restrict (Set.Icc 0 T))) (hφb : ∀ t, |φ t| ≤ C)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hg : Integrable g (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hbound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), |h t| ≤ g t) :
    IntegrableOn (fun t ↦ φ t * h t) (Set.Icc (0 : ℝ) T) := by
  have hh_int : Integrable h (volume.restrict (Set.Icc (0 : ℝ) T)) := by
    refine Integrable.mono' hg hmeas ?_
    filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs]; exact ht
  refine Integrable.mono' (hh_int.norm.const_mul C)
    (hφm.mul hmeas) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hφb t) (abs_nonneg _)


--theorem 3

