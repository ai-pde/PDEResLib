import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GeneratorModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.ModeGeneration

/-!
# The null space of `L(µ) - v · ∇ₓ`, proved directly

AMSY Theorem 4.2 asserts that the eigenpairs of `L(µ) - v·∇ₓ` on `L²_{x,v}` are those of `L(µ)`
on `L²_v`. That is false (audit issue I4): on the `n`-th Fourier mode in `x` the operator is
`L(µ) - 2πi v·n`, whose eigenvalues differ from those of `L(µ)`. What survives at the eigenvalue
`0` is the null space, which this file computes directly, mode by mode, with no decay estimate:

  `ker (L(µ) - v·∇ₓ) = span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`, constant in `x`.

On a mode, `Lₙ f = 0` gives `‖T f‖² = -re ⟪Lₙ f, f⟫ = 0` (`re_inner_modeOperator_self`), so `f`
is macroscopic by the spectral gap on the form domain; for `n ≠ 0` the weak identity then gives
`⟪φ, Aₙ f⟫ = 0` for all test functions, so `⟪n, v⟫ f = 0` a.e. and `f = 0`, since the hyperplane
`⟪n, v⟫ = 0` is a null set.

The operator is the Gaussian realization `l` of `L(µ) - v·∇ₓ` of `Spectral/DMS`: the generator of
the phase-space semigroup assembled from mode semigroups `S n` with generators the weak mode
operators `Lₙ` (`modeOperator K n`).

## Main results

* `mem_macroSubspace_of_modeOperator_eq_zero`: `Lₙ f = 0 → f ∈ span{Φᵢ}`;
* `eq_zero_of_modeOperator_eq_zero`: `Lₙ f = 0 → f = 0` for `n ≠ 0`;
* `phaseSemigroup_generator_eq_zero_iff_mem`: **the null space of `L(µ) - v·∇ₓ`**.
-/

open MeasureTheory Filter Set PDEResLib
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

section Modes

variable {K : CollisionKernel 3} {γ s a c : ℝ} {C : ℝ≥0}
  (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
  (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
  (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))

include h hs hs' hγ ha haπ hc hk hlow

/-- On a mode, `Lₙ f = 0` forces `T f = 0`. -/
theorem coreCollisionDifferenceOp_eq_zero_of_modeOperator_eq_zero {n : Fin 3 → ℤ}
    {f : (modeOperator K n).domain} (hf : modeOperator K n f = 0) :
    coreCollisionDifferenceOp K (modeOperatorFormElem f) = 0 := by
  have he := re_inner_modeOperator_self h hs hs' hγ ha haπ hc hk hlow n f
  rw [hf, inner_zero_left, map_zero] at he
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (neg_eq_zero.1 he.symm))

/-- On a mode, `Lₙ f = 0` forces `f` to be macroscopic. -/
theorem mem_macroSubspace_of_modeOperator_eq_zero {n : Fin 3 → ℤ}
    {f : (modeOperator K n).domain} (hf : modeOperator K n f = 0) :
    (f : GaussianVelocitySpace 3) ∈ macroSubspace 3 := by
  obtain ⟨lam, hlam, hgap⟩ := exists_formDomain_spectralGap hs hs' hγ ha haπ hc hk hlow
  have hT := coreCollisionDifferenceOp_eq_zero_of_modeOperator_eq_zero h hs hs' hγ ha haπ hc hk
    hlow hf
  have hg := hgap (modeOperatorFormElem f)
  rw [hT, norm_zero, zero_pow two_ne_zero] at hg
  have h0 : ‖(f : GaussianVelocitySpace 3) - macroProjL2 (f : GaussianVelocitySpace 3)‖ = 0 := by
    have := nonpos_of_mul_nonpos_right hg hlam
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  rw [norm_eq_zero, sub_eq_zero] at h0
  rw [h0]
  exact macroProjL2_mem _

omit h hs hs' hγ ha haπ hc hk hlow in
/-- `Aₙ f = 0` with `n ≠ 0` forces `f = 0`: the hyperplane `⟪n, v⟫ = 0` is a null set. -/
theorem eq_zero_of_transportOp_eq_zero {n : Fin 3 → ℤ} (hn : n ≠ 0)
    (f : (transportOp n).domain) (hf : transportOp n f = 0) :
    (f : GaussianVelocitySpace 3) = 0 := by
  have hw : waveVector n ≠ 0 := by
    intro h0
    apply hn
    funext j
    have := congrArg (fun w : Vel 3 => w j) h0
    simpa [waveVector] using this
  set ℓ : Vel 3 →ₗ[ℝ] ℝ := (innerₛₗ ℝ (waveVector n))
  have hker : LinearMap.ker ℓ ≠ ⊤ := by
    intro htop
    apply hw
    have hmem : waveVector n ∈ LinearMap.ker ℓ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simpa [ℓ] using hmem
  have hnull : volume ((LinearMap.ker ℓ : Submodule ℝ (Vel 3)) : Set (Vel 3)) = 0 :=
    Measure.addHaar_submodule volume _ hker
  have hae : ∀ᵐ v ∂(volume : Measure (Vel 3)), ⟪waveVector n, v⟫ ≠ 0 := by
    refine measure_mono_null (fun v hv => ?_) hnull
    simpa [ℓ] using hv
  have h2 : (transportOp n f : Vel 3 → ℂ) =ᵐ[volume] (0 : Vel 3 → ℂ) := by
    rw [hf]
    exact Lp.coeFn_zero _ _ _
  refine Lp.ext ?_
  filter_upwards [coeFn_transportOp n f, hae, Lp.coeFn_zero ℂ 2 (volume : Measure (Vel 3)), h2]
    with v h1 hv h0 h2v
  rw [h0]
  have hzero : transportSymbol n v * (f : GaussianVelocitySpace 3) v = 0 := by
    rw [← h1, h2v]
    rfl
  have hsym : transportSymbol n v ≠ 0 := by
    simp only [transportSymbol, ne_eq, mul_eq_zero, Complex.I_ne_zero, or_false,
      Complex.ofReal_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or, Real.pi_ne_zero]
    exact hv
  simpa [hsym] using hzero

/-- On a nonzero mode, `Lₙ f = 0` forces `f = 0`. -/
theorem eq_zero_of_modeOperator_eq_zero {n : Fin 3 → ℤ} (hn : n ≠ 0)
    {f : (modeOperator K n).domain} (hf : modeOperator K n f = 0) :
    (f : GaussianVelocitySpace 3) = 0 := by
  have hmac := mem_macroSubspace_of_modeOperator_eq_zero h hs hs' hγ ha haπ hc hk hlow hf
  have hT := coreCollisionDifferenceOp_eq_zero_of_modeOperator_eq_zero h hs hs' hγ ha haπ hc hk
    hlow hf
  have hfA : (f : GaussianVelocitySpace 3) ∈ (transportOp n).domain :=
    macroSubspace_le_transportOp_domain n hmac
  set u : (transportOp n).domain := ⟨f, hfA⟩
  have horth : ∀ φ : modeTestSpace K n,
      ⟪(φ : GaussianVelocitySpace 3), transportOp n u⟫_ℂ = 0 := by
    intro φ
    have he := inner_modeOperator h (by norm_num) hs' hγ hk f φ
    rw [hf, inner_zero_right, hT, inner_zero_right, neg_zero, zero_sub] at he
    have hA := inner_transportOp_left n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩ u
    have : ⟪transportOp n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, (u : GaussianVelocitySpace 3)⟫_ℂ =
        0 := neg_eq_zero.1 he.symm
    rw [this] at hA
    exact neg_eq_zero.1 hA.symm
  have hD := dense_modeTestSpace K n h (by norm_num) hs' hγ hk
  have hAu : transportOp n u = 0 := by
    have hcl : ∀ x ∈ closure ((modeTestOp K n).domain : Set (GaussianVelocitySpace 3)),
        ⟪x, transportOp n u⟫_ℂ = 0 := by
      intro x hx
      refine (isClosed_eq (continuous_id.inner continuous_const)
        continuous_const).closure_subset_iff
        |>.2 (fun y hy => ?_) hx
      exact horth ⟨y, hy⟩
    have := hcl (transportOp n u) (hD.closure_eq ▸ Set.mem_univ _)
    exact inner_self_eq_zero.1 this
  exact eq_zero_of_transportOp_eq_zero hn u hAu

end Modes

section Phase

/-- A phase-space function whose nonzero Fourier modes vanish is constant in `x`. -/
theorem phaseConstEmbedding_eq_of_forall {x : GaussianPhaseSpace 3}
    (hx : ∀ n : Fin 3 → ℤ, n ≠ 0 → torusModeCoeff (GaussianVelocitySpace 3) n x = 0) :
    phaseConstEmbedding 3 (torusModeCoeff (GaussianVelocitySpace 3) 0 x) = x := by
  refine torusModeCoeff_injective (funext fun n => ?_)
  change torusModeCoeff (GaussianVelocitySpace 3) n (phaseConstEmbedding 3 _) =
    torusModeCoeff (GaussianVelocitySpace 3) n x
  rw [torusModeCoeff_phaseConstEmbedding]
  split_ifs with hn
  · rw [hn]
  · exact (hx n hn).symm

variable {K : CollisionKernel 3} (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
  (hSgen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)
  {γ s a c : ℝ} {C : ℝ≥0}
  (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
  (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
  (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))

include hSgen h hs hs' hγ ha haπ hc hk hlow

/-- **The null space of `L(µ) - v·∇ₓ`** on the Gaussian phase space is
`span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`, constant in `x` (AMSY Thm 4.2 at the eigenvalue `0`, the
part of its eigenpair claim that is true; proved directly, mode by mode). -/
theorem phaseSemigroup_generator_eq_zero_iff_mem (g : (phaseSemigroup S hS).generator.domain) :
    (phaseSemigroup S hS).generator g = 0 ↔
      (g : GaussianPhaseSpace 3) ∈ phaseMacroSubspace 3 := by
  refine ⟨fun h0 => ?_, fun hg =>
    (exists_phaseSemigroup_generator_eq_zero S hSgen hS h hs' hγ hk hg).2⟩
  have hmode (n : Fin 3 → ℤ) :
      ∃ hn : torusModeCoeff (GaussianVelocitySpace 3) n (g : GaussianPhaseSpace 3) ∈
        (modeOperator K n).domain, modeOperator K n ⟨_, hn⟩ = 0 := by
    have he := torusModeCoeff_phaseSemigroup_generator S hSgen hS g n
    have hz : torusModeCoeff (GaussianVelocitySpace 3) n ((phaseSemigroup S hS).generator g) = 0 :=
      (congrArg (torusModeCoeff (GaussianVelocitySpace 3) n) h0).trans (map_zero _)
    exact ⟨he.1, he.2.symm.trans hz⟩
  have hw : torusModeCoeff (GaussianVelocitySpace 3) 0 (g : GaussianPhaseSpace 3) ∈
      macroSubspace 3 :=
    Exists.elim (hmode 0) fun h0n h0e =>
      mem_macroSubspace_of_modeOperator_eq_zero h hs hs' hγ ha haπ hc hk hlow (f := ⟨_, h0n⟩) h0e
  have hn : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      torusModeCoeff (GaussianVelocitySpace 3) n (g : GaussianPhaseSpace 3) = 0 := fun n hn =>
    Exists.elim (hmode n) fun hnn hne =>
      eq_zero_of_modeOperator_eq_zero h hs hs' hγ ha haπ hc hk hlow hn (f := ⟨_, hnn⟩) hne
  exact mem_phaseMacroSubspace_iff.2 ⟨_, hw, phaseConstEmbedding_eq_of_forall hn⟩

end Phase

end KineticTheory.Boltzmann.AMSY
