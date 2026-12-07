import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Weyl
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GeneratorModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.ModeGeneration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.EnlargedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedMacroProjection
import PDEResearchLib.KineticTheory.AveragingLemma.FrequencyShift
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertBoundedSeqWeakSubseq
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

set_option synthInstance.maxSize 512

/-!
# AMSY Proposition 4.3: the spectrum of `L(µ)_D = -(Λ + v·∇ₓ)` by Lax–Milgram with viscosity

AMSY §4.1 splits `L(µ) = K - Λ` (4.3), proves the dissipativity of `-Λ` with an `H^s` gain
(Theorem 4.1, part PA), and sets `L(µ)_D = -(Λ + v·∇ₓ)`. **Proposition 4.3** places the spectrum
of `L(µ)_D` on `L²_{x,v}` in `{Re z ≤ -c₀κ₀}`. The proof solves `(λ - L(µ)_D) u = f`:

1. the problem is perturbed by a viscosity `ε L_P` (4.14) and written as a real `2 × 2` system
   (4.13), whose bilinear form is bounded and coercive on a Hilbert space `H` (4.15);
2. the Lax–Milgram theorem gives `u_ε ∈ H`;
3. the coercivity gives the bound (4.16) uniformly in `ε`, and a weak limit `u` solves the
   problem in the weak sense;
4. weak solutions are strong solutions (footnote 1; audit issue I5) and are unique by (4.16).

This file follows these steps, Fourier mode by Fourier mode in `x` (`L²_{x,v} = L²(𝕋³; L²_v)` is
the Hilbert sum of its modes, and `L(µ)_D` acts on the `n`-th mode as `-(Λ + 2πi v·n)`):

* **the realization.** `L(µ) - v·∇ₓ` is the operator `l` of `Spectral/DMS` (the generator of the
  phase semigroup built from the weak mode operators `Lₙ`), and `L(µ)_D = l - K` (with `K` acting
  pointwise in `x`); on the `n`-th mode `L(µ)_D` is `Lₙ - K` (`dissipativeModeOperator`). `Lₙ` is
  the maximal weak realization: `f ∈ D(Lₙ)` iff `f ∈ D(T)` (the form domain of `L(µ) = -T†T`) and
  the weak identity holds against `D(T) ∩ D(Aₙ)`, `Aₙ = -2πi v·n`. So "weak solutions are strong"
  holds by definition (`mem_modeOperator_domain_of`), and uniqueness is the dissipation identity
  `re ⟪Lₙ f, f⟫ = -‖T f‖²` of `Spectral/DMS/ModeGeneration` (audit issue I5, solved there).
* **Lax–Milgram** (`exists_forall_eq_inner_of_coercive`): for a coercive sesquilinear form on a
  complex Hilbert space, by the real splitting `u = u_R + i u_I` of (4.13) and Mathlib's real
  Lax–Milgram theorem; the antisymmetric `λ_I` block vanishes on the diagonal, as in the paper.
* **the viscous problem** (`exists_viscous_solution`), generic in closed `T`, skew closed `A` and
  bounded `K`: `H = D(T) ∩ D(A)` with the graph norm `‖φ‖² + ‖Tφ‖² + ‖Aφ‖²` and the form
  `z ⟪φ, u⟫ + ⟪φ, K u⟫ + ⟪Tφ, Tu⟫ + ⟪Aφ, u⟫ + η ⟪Aφ, Au⟫`.
* **the vanishing viscosity limit** (`exists_weak_solution`).

## Deviations from the paper's proof (none of them a change of the statement)

* **Viscosity.** AMSY's `L_P = ∇_v·⟨v⟩^{γ+2}∇_v + ⟨v⟩^{γ+2}Δₓ - ⟨v⟩^{γ+2}` and
  `H = H¹_{x,v}(⟨v⟩^{γ/2+1})²` need Proposition 2.2 (an upper bound of the `Λ`-form on `H¹`) to
  make the form bounded on `H`. Here the velocity part of `H` is the form domain of `L(µ)` itself
  (the energy space of `Λ`), and the viscosity is the transport-adapted `-η (v·∇ₓ)²`, which on a
  mode is `η ‖Aₙ u‖²`: the minimal term that makes `⟪Aφ, u⟫` bounded on `H`. No upper bound of
  the collision operator is used.
* **Mode by mode.** The problem is solved on each Fourier mode with the bound `(re z + κ)⁻¹`
  uniform in `n` and assembled by Parseval (the paper works on `L²_{x,v}` directly).
* **Theorem 4.1** enters through its `L²` part `κ ‖g‖² ≤ ‖T g‖² + re ⟪K g, g⟫` on the form domain
  (the form version of `κ ‖g‖² ≤ -re ⟪-Λ g, g⟫`; see `SpectrumLocalization` for the derivation
  from the premise `HΛ` of part PA).

## Main results

* `exists_forall_eq_inner_of_coercive`: complex Lax–Milgram (generic);
* `exists_subseq_tendsto_inner`, `exists_subseq_tendsto_inner_graph`: weak compactness (generic);
* `exists_viscous_solution`, `exists_weak_solution`: the viscosity method (generic);
* `mem_resolventSet_dissipativeModeOperator`: Proposition 4.3 on a mode;
* `mem_resolventSet_dissipativePhaseOperator`: **Proposition 4.3**.
-/

open Filter Topology MeasureTheory Set PDEResLib C0Semigroup
open scoped InnerProductSpace ENNReal NNReal FourierTransform PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

section LaxMilgram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real part of a sesquilinear form, as a real bilinear form (`B u w = re a(w, u)`). -/
noncomputable def reSesqForm (a : H →L⋆[ℂ] H →L[ℂ] ℂ) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    H →L[ℝ] H →L[ℝ] ℝ :=
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u w => RCLike.re (a w u))
      (fun u u' w => by simp [_root_.map_add])
      (fun r u w => by
        rw [show r • u = (r : ℂ) • u from (RCLike.real_smul_eq_coe_smul r u), map_smul,
          smul_eq_mul, smul_eq_mul]
        simp)
      (fun u w w' => by simp [_root_.map_add])
      (fun r u w => by
        rw [show r • w = (r : ℂ) • w from (RCLike.real_smul_eq_coe_smul r w), map_smulₛₗ,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        simp))
    ‖a‖ fun u w => by
      change ‖RCLike.re (a w u)‖ ≤ ‖a‖ * ‖u‖ * ‖w‖
      calc ‖RCLike.re (a w u)‖ ≤ ‖a w u‖ := by
            rw [Real.norm_eq_abs]; exact RCLike.abs_re_le_norm _
        _ ≤ ‖a w‖ * ‖u‖ := (a w).le_opNorm u
        _ ≤ ‖a‖ * ‖w‖ * ‖u‖ := mul_le_mul_of_nonneg_right (a.le_opNorm w) (norm_nonneg _)
        _ = ‖a‖ * ‖u‖ * ‖w‖ := by ring

/-- **Lax–Milgram for a coercive sesquilinear form**, by the real splitting `u = u_R + i u_I`. -/
theorem exists_forall_eq_inner_of_coercive (a : H →L⋆[ℂ] H →L[ℂ] ℂ) {α : ℝ} (hα : 0 < α)
    (hc : ∀ u, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u)) (F : H) :
    ∃ u : H, ∀ w, a w u = ⟪w, F⟫_ℂ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hB : IsCoercive (reSesqForm a) := ⟨α, hα, fun u => by
    change α * ‖u‖ * ‖u‖ ≤ RCLike.re (a u u)
    nlinarith [hc u]⟩
  refine ⟨hB.continuousLinearEquivOfBilin.symm F, fun w => ?_⟩
  set u := hB.continuousLinearEquivOfBilin.symm F
  have hre : ∀ w, RCLike.re (a w u) = RCLike.re ⟪w, F⟫_ℂ := by
    intro w
    have h1 := hB.continuousLinearEquivOfBilin_apply u w
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    change RCLike.re ⟪F, w⟫_ℂ = RCLike.re (a w u) at h1
    rw [← h1, ← inner_conj_symm, RCLike.conj_re]
  have him : RCLike.re (a (Complex.I • w) u) = RCLike.re ⟪Complex.I • w, F⟫_ℂ := hre _
  rw [map_smulₛₗ, FunLike.coe_smul, Pi.smul_apply, inner_smul_left] at him
  apply Complex.ext (hre w)
  simp only [smul_eq_mul, Complex.conj_I, RCLike.re_to_complex, Complex.mul_re,
    Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, zero_mul, neg_zero,
    zero_sub, neg_inj] at him
  linarith

end LaxMilgram

section Weak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- **Weak sequential compactness** of bounded sets in a separable complex Hilbert space. -/
theorem exists_subseq_tendsto_inner {x : ℕ → H} {C : ℝ} (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (s : ℕ → ℕ) (a : H), StrictMono s ∧
      ∀ v, Tendsto (fun k => ⟪v, x (s k)⟫_ℂ) atTop (𝓝 ⟪v, a⟫_ℂ) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  obtain ⟨s, a, hs, h⟩ := bounded_seq_weak_subseq hx
  refine ⟨s, a, hs, fun v => ?_⟩
  have hre : ∀ w : H, Tendsto (fun k => RCLike.re ⟪w, x (s k)⟫_ℂ) atTop
      (𝓝 (RCLike.re ⟪w, a⟫_ℂ)) := by
    intro w
    have := h w
    change Tendsto (fun k => RCLike.re ⟪x (s k), w⟫_ℂ) atTop (𝓝 (RCLike.re ⟪a, w⟫_ℂ)) at this
    simpa only [← inner_conj_symm (x _) w, ← inner_conj_symm a w, RCLike.conj_re] using this
  have him : Tendsto (fun k => RCLike.im ⟪v, x (s k)⟫_ℂ) atTop (𝓝 (RCLike.im ⟪v, a⟫_ℂ)) := by
    have := hre (Complex.I • v)
    simp only [inner_smul_left, Complex.conj_I, RCLike.re_to_complex, RCLike.im_to_complex,
      Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im] at this ⊢
    simpa using this
  have hc := ((Complex.continuous_ofReal.tendsto _).comp (hre v)).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  simpa only [Function.comp_def, RCLike.re_to_complex, RCLike.im_to_complex,
    Complex.re_add_im] using hc

end Weak



variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The graph of a partial map, as a subspace of the `L²` product `WithLp 2 (E × F)`. -/
def graphL2 (T : E →ₗ.[ℂ] F) : Submodule ℂ (WithLp 2 (E × F)) :=
  T.graph.comap (WithLp.linearEquiv 2 ℂ (E × F)).toLinearMap

omit [CompleteSpace E] [CompleteSpace F] in
/-- If `T.IsClosed`, then `(graphL2 T : Set (WithLp 2 (E × F)))` is closed. -/
theorem isClosed_graphL2 {T : E →ₗ.[ℂ] F} (hT : T.IsClosed) :
    IsClosed (graphL2 T : Set (WithLp 2 (E × F))) :=
  hT.preimage (WithLp.prod_continuous_ofLp 2 E F)

/-- The pair `φ ↦ (T φ, A φ)` on `D(T) ∩ D(A)`. -/
def pairOp (T : E →ₗ.[ℂ] F) (A : E →ₗ.[ℂ] E) : E →ₗ.[ℂ] WithLp 2 (F × E) where
  domain := T.domain ⊓ A.domain
  toFun := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
    ((T.toFun ∘ₗ Submodule.inclusion inf_le_left).prod
      (A.toFun ∘ₗ Submodule.inclusion inf_le_right))

variable {T : E →ₗ.[ℂ] F} {A : E →ₗ.[ℂ] E}

omit [CompleteSpace E] [CompleteSpace F] in
/-- `pairOp T A φ` equals `WithLp.toLp 2 (T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩, A ⟨φ,
(Submodule.mem_inf.1 φ.2).2⟩)`. -/
theorem pairOp_apply (φ : (pairOp T A).domain) :
    pairOp T A φ = WithLp.toLp 2 (T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩,
      A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩) := rfl

omit [CompleteSpace E] [CompleteSpace F] in
/-- The pair of two closed operators is closed. -/
theorem isClosed_pairOp (hT : T.IsClosed) (hA : A.IsClosed) : (pairOp T A).IsClosed := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  choose φ hφ using fun k => ((pairOp T A).mem_graph_iff).1 (hq k)
  have h1 : Tendsto (fun k => ((φ k : E))) atTop (𝓝 p.1) :=
    ((continuous_fst.tendsto _).comp hlim).congr fun k => (hφ k).1.symm
  have h2 : Tendsto (fun k => (WithLp.ofLp (pairOp T A (φ k))).1) atTop
      (𝓝 (WithLp.ofLp p.2).1) :=
    (((WithLp.continuous_fst 2 F E).tendsto _).comp ((continuous_snd.tendsto _).comp hlim)).congr
      fun k => by simp only [Function.comp_apply, ← (hφ k).2]; rfl
  have h3 : Tendsto (fun k => (WithLp.ofLp (pairOp T A (φ k))).2) atTop
      (𝓝 (WithLp.ofLp p.2).2) :=
    (((WithLp.continuous_snd 2 F E).tendsto _).comp ((continuous_snd.tendsto _).comp hlim)).congr
      fun k => by simp only [Function.comp_apply, ← (hφ k).2]; rfl
  have gT : (p.1, (WithLp.ofLp p.2).1) ∈ T.graph := hT.mem_of_tendsto (h1.prodMk_nhds h2)
    (Eventually.of_forall fun k => T.mem_graph ⟨φ k, (Submodule.mem_inf.1 (φ k).2).1⟩)
  have gA : (p.1, (WithLp.ofLp p.2).2) ∈ A.graph := hA.mem_of_tendsto (h1.prodMk_nhds h3)
    (Eventually.of_forall fun k => A.mem_graph ⟨φ k, (Submodule.mem_inf.1 (φ k).2).2⟩)
  obtain ⟨xT, hxT1, hxT2⟩ := (T.mem_graph_iff).1 gT
  obtain ⟨xA, hxA1, hxA2⟩ := (A.mem_graph_iff).1 gA
  have hmem : p.1 ∈ (pairOp T A).domain :=
    Submodule.mem_inf.2 ⟨hxT1 ▸ xT.2, hxA1 ▸ xA.2⟩
  refine ((pairOp T A).mem_graph_iff).2 ⟨⟨p.1, hmem⟩, rfl, ?_⟩
  rw [pairOp_apply]
  change WithLp.toLp 2 (T ⟨p.1, _⟩, A ⟨p.1, _⟩) = p.2
  have e1 : T ⟨p.1, (Submodule.mem_inf.1 hmem).1⟩ = (WithLp.ofLp p.2).1 := by
    have : (⟨p.1, (Submodule.mem_inf.1 hmem).1⟩ : T.domain) = xT := Subtype.ext hxT1.symm
    rw [this]; exact hxT2
  have e2 : A ⟨p.1, (Submodule.mem_inf.1 hmem).2⟩ = (WithLp.ofLp p.2).2 := by
    have : (⟨p.1, (Submodule.mem_inf.1 hmem).2⟩ : A.domain) = xA := Subtype.ext hxA1.symm
    rw [this]; exact hxA2
  rw [e1, e2]

section GraphWeak

variable [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F]

/-- **Weak compactness in the graph norm**: for a closed `T`, a sequence with `xₙ` and `T xₙ`
bounded has a subsequence converging weakly, together with its images, to some `u ∈ D(T)` and
`T u`. -/
theorem exists_subseq_tendsto_inner_graph {T : E →ₗ.[ℂ] F} (hT : T.IsClosed)
    {x : ℕ → T.domain} {C : ℝ} (hx : ∀ n, ‖(x n : E)‖ ≤ C) (hTx : ∀ n, ‖T (x n)‖ ≤ C) :
    ∃ (s : ℕ → ℕ) (u : T.domain), StrictMono s ∧
      (∀ v : E, Tendsto (fun k => ⟪v, (x (s k) : E)⟫_ℂ) atTop (𝓝 ⟪v, (u : E)⟫_ℂ)) ∧
      ∀ w : F, Tendsto (fun k => ⟪w, T (x (s k))⟫_ℂ) atTop (𝓝 ⟪w, T u⟫_ℂ) := by
  set G := graphL2 T
  haveI : CompleteSpace G := (isClosed_graphL2 hT).completeSpace_coe
  have hmem (n : ℕ) : WithLp.toLp 2 ((x n : E), T (x n)) ∈ G := T.mem_graph (x n)
  set y : ℕ → G := fun n => ⟨_, hmem n⟩
  have hy (n : ℕ) : ‖y n‖ ≤ 2 * C := by
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hx 0)
    have hsq : ‖y n‖ ^ 2 = ‖(x n : E)‖ ^ 2 + ‖T (x n)‖ ^ 2 :=
      (Submodule.norm_coe (y n)).symm ▸ WithLp.prod_norm_sq_eq_of_L2 _
    have : ‖y n‖ ^ 2 ≤ (2 * C) ^ 2 := by
      rw [hsq]; nlinarith [hx n, hTx n, norm_nonneg (x n : E), norm_nonneg (T (x n))]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  obtain ⟨s, g, hs, hg⟩ := exists_subseq_tendsto_inner hy
  obtain ⟨u, hu1, hu2⟩ := (T.mem_graph_iff).1 g.2
  have hpair : ∀ p : WithLp 2 (E × F), Tendsto (fun k => ⟪p, ((y (s k) : G) :
      WithLp 2 (E × F))⟫_ℂ) atTop (𝓝 ⟪p, (g : WithLp 2 (E × F))⟫_ℂ) := by
    intro p
    have := hg (G.orthogonalProjectionOnto p)
    simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using this
  have hg1 : (WithLp.ofLp (g : WithLp 2 (E × F))).1 = (u : E) := hu1.symm
  have hg2 : (WithLp.ofLp (g : WithLp 2 (E × F))).2 = T u := hu2.symm
  refine ⟨s, u, hs, fun v => ?_, fun w => ?_⟩
  · have := hpair (WithLp.toLp 2 (v, 0))
    simpa only [WithLp.prod_inner_apply, inner_zero_left, add_zero, hg1] using this
  · have := hpair (WithLp.toLp 2 (0, w))
    simpa only [WithLp.prod_inner_apply, inner_zero_left, zero_add, hg2] using this

end GraphWeak

section Viscous

variable (T A) (Kv : E →L[ℂ] E)

/-- The Lax–Milgram space of the viscous problem: `D(T) ∩ D(A)` with the graph norm
`‖φ‖² + ‖T φ‖² + ‖A φ‖²`. -/
abbrev viscousSpace := graphL2 (pairOp T A)

/-- The velocity component of an element of the viscous space. -/
def viscousFst : viscousSpace T A →L[ℂ] E :=
  (WithLp.fstL 2 ℂ E (WithLp 2 (F × E))).comp (viscousSpace T A).subtypeL

/-- The `T`-component. -/
def viscousT : viscousSpace T A →L[ℂ] F :=
  (WithLp.fstL 2 ℂ F E).comp ((WithLp.sndL 2 ℂ E (WithLp 2 (F × E))).comp
    (viscousSpace T A).subtypeL)

/-- The `A`-component. -/
def viscousA : viscousSpace T A →L[ℂ] E :=
  (WithLp.sndL 2 ℂ F E).comp ((WithLp.sndL 2 ℂ E (WithLp 2 (F × E))).comp
    (viscousSpace T A).subtypeL)

variable {T A}

omit [CompleteSpace E] [CompleteSpace F] in
/-- There exists `hx : viscousFst T A x ∈ (pairOp T A).domain` such that `viscousT T A x` equals
`T ⟨_, (Submodule.mem_inf.1 hx).1⟩` and `viscousA T A x` equals `A ⟨_, (Submodule.mem_inf.1
hx).2⟩`. -/
theorem exists_viscousFst_mem (x : viscousSpace T A) :
    ∃ hx : viscousFst T A x ∈ (pairOp T A).domain,
      viscousT T A x = T ⟨_, (Submodule.mem_inf.1 hx).1⟩ ∧
        viscousA T A x = A ⟨_, (Submodule.mem_inf.1 hx).2⟩ := by
  obtain ⟨y, hy1, hy2⟩ := ((pairOp T A).mem_graph_iff).1 x.2
  have hy1' : (y : E) = viscousFst T A x := hy1
  have hy2' : WithLp.ofLp (WithLp.ofLp (x : WithLp 2 (E × WithLp 2 (F × E)))).2 =
      WithLp.ofLp (pairOp T A y) := congrArg WithLp.ofLp hy2.symm
  have hmem : viscousFst T A x ∈ (pairOp T A).domain := hy1' ▸ y.2
  have hyT : T ⟨y, (Submodule.mem_inf.1 y.2).1⟩ = T ⟨_, (Submodule.mem_inf.1 hmem).1⟩ :=
    congrArg T (Subtype.ext hy1')
  have hyA : A ⟨y, (Submodule.mem_inf.1 y.2).2⟩ = A ⟨_, (Submodule.mem_inf.1 hmem).2⟩ :=
    congrArg A (Subtype.ext hy1')
  exact ⟨hmem, (congrArg Prod.fst hy2').trans hyT, (congrArg Prod.snd hy2').trans hyA⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- The squared norm of `x` equals `‖viscousFst T A x‖ ^ 2 + ‖viscousT T A x‖ ^ 2 + ‖viscousA T A
x‖ ^ 2`. -/
theorem norm_viscousSpace_sq (x : viscousSpace T A) :
    ‖x‖ ^ 2 = ‖viscousFst T A x‖ ^ 2 + ‖viscousT T A x‖ ^ 2 + ‖viscousA T A x‖ ^ 2 := by
  rw [← Submodule.norm_coe, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, add_assoc]
  rfl

/-- The element `(φ, T φ, A φ)` of the viscous space. -/
def toViscousSpace (φ : (pairOp T A).domain) : viscousSpace T A :=
  ⟨WithLp.toLp 2 ((φ : E), pairOp T A φ), (pairOp T A).mem_graph φ⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- `viscousFst T A (toViscousSpace φ)` equals `φ`. -/
theorem viscousFst_toViscousSpace (φ : (pairOp T A).domain) :
    viscousFst T A (toViscousSpace φ) = φ := rfl

omit [CompleteSpace E] [CompleteSpace F] in
/-- `viscousT T A (toViscousSpace φ)` equals `T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩`. -/
theorem viscousT_toViscousSpace (φ : (pairOp T A).domain) :
    viscousT T A (toViscousSpace φ) = T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩ := rfl

omit [CompleteSpace E] [CompleteSpace F] in
/-- `viscousA T A (toViscousSpace φ)` equals `A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩`. -/
theorem viscousA_toViscousSpace (φ : (pairOp T A).domain) :
    viscousA T A (toViscousSpace φ) = A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩ := rfl

omit [CompleteSpace E] [CompleteSpace F] in
/-- There exists `φ : (pairOp T A).domain` such that `toViscousSpace φ` equals `x`. -/
theorem exists_eq_toViscousSpace (x : viscousSpace T A) :
    ∃ φ : (pairOp T A).domain, toViscousSpace φ = x := by
  obtain ⟨y, hy1, hy2⟩ := ((pairOp T A).mem_graph_iff).1 x.2
  refine ⟨y, Subtype.ext ?_⟩
  change WithLp.toLp 2 ((y : E), pairOp T A y) = (x : WithLp 2 (E × WithLp 2 (F × E)))
  rw [hy1, hy2]
  rfl

variable (T A)

/-- The **viscous form** of AMSY (4.14) in weak form, on the viscous space:
`a(φ, u) = z ⟪φ, u⟫ + ⟪φ, K u⟫ + ⟪T φ, T u⟫ + ⟪A φ, u⟫ + η ⟪A φ, A u⟫`. -/
def viscousForm (z : ℂ) (η : ℝ) : viscousSpace T A →L⋆[ℂ] viscousSpace T A →L[ℂ] ℂ :=
  z • (innerSL ℂ).bilinearComp (viscousFst T A) (viscousFst T A) +
    (innerSL ℂ).bilinearComp (viscousFst T A) (Kv.comp (viscousFst T A)) +
    (innerSL ℂ).bilinearComp (viscousT T A) (viscousT T A) +
    (innerSL ℂ).bilinearComp (viscousA T A) (viscousFst T A) +
    (η : ℂ) • (innerSL ℂ).bilinearComp (viscousA T A) (viscousA T A)

variable {T A}

omit [CompleteSpace E] [CompleteSpace F] in
/-- `viscousForm T A Kv z η w x` equals `z * ⟪viscousFst T A w, viscousFst T A x⟫_ℂ + ⟪viscousFst
T A w, Kv (viscousFst T A x)⟫_ℂ + ⟪viscousT T A w, viscousT T A x⟫_ℂ + ⟪viscousA T A w, viscousFst
T A x⟫_ℂ + η * ⟪viscousA T A w, viscousA T A x⟫_ℂ`. -/
theorem viscousForm_apply (z : ℂ) (η : ℝ) (w x : viscousSpace T A) :
    viscousForm T A Kv z η w x = z * ⟪viscousFst T A w, viscousFst T A x⟫_ℂ +
      ⟪viscousFst T A w, Kv (viscousFst T A x)⟫_ℂ + ⟪viscousT T A w, viscousT T A x⟫_ℂ +
      ⟪viscousA T A w, viscousFst T A x⟫_ℂ +
      η * ⟪viscousA T A w, viscousA T A x⟫_ℂ := by
  simp [viscousForm, ContinuousLinearMap.bilinearComp_apply]


/-- **The viscous problem** (AMSY (4.14)), solved by Lax–Milgram on the viscous space: for
`re z > -κ` and `η > 0` there is `u ∈ D(T) ∩ D(A)` with
`z ⟪φ, u⟫ + ⟪φ, K u⟫ + ⟪T φ, T u⟫ + ⟪A φ, u⟫ + η ⟪A φ, A u⟫ = ⟪φ, f⟫` for all
`φ ∈ D(T) ∩ D(A)`. The coercivity is AMSY (4.15): the transport term `⟪A u, u⟫` is imaginary,
`‖T u‖² + re ⟪K u, u⟫ ≥ κ ‖u‖²` (Theorem 4.1), and the viscosity controls `‖A u‖²`. -/
theorem exists_viscous_solution (hT : T.IsClosed) (hA : A.IsClosed)
    (hskew : ∀ x : A.domain, RCLike.re ⟪A x, (x : E)⟫_ℂ = 0) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ g : T.domain, κ * ‖(g : E)‖ ^ 2 ≤ ‖T g‖ ^ 2 + RCLike.re ⟪Kv g, (g : E)⟫_ℂ)
    {z : ℂ} (hz : -κ < z.re) {η : ℝ} (hη : 0 < η) (f : E) :
    ∃ u : (pairOp T A).domain, ∀ φ : (pairOp T A).domain,
      z * ⟪(φ : E), u⟫_ℂ + ⟪(φ : E), Kv u⟫_ℂ +
        ⟪T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩, T ⟨u, (Submodule.mem_inf.1 u.2).1⟩⟫_ℂ +
        ⟪A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, (u : E)⟫_ℂ +
        η * ⟪A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, A ⟨u, (Submodule.mem_inf.1 u.2).2⟩⟫_ℂ =
      ⟪(φ : E), f⟫_ℂ := by
  have hcl : IsClosed ((viscousSpace T A : Submodule ℂ (WithLp 2 (E × WithLp 2 (F × E)))) :
      Set (WithLp 2 (E × WithLp 2 (F × E)))) := isClosed_graphL2 (isClosed_pairOp hT hA)
  haveI : CompleteSpace (viscousSpace T A) := hcl.completeSpace_coe
  set δ := z.re + κ with hδ
  have hδ0 : 0 < δ := by linarith
  set θ := δ / (2 * (κ + ‖Kv‖ + δ)) with hθ
  have hden : 0 < κ + ‖Kv‖ + δ := by positivity
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]; nlinarith [norm_nonneg Kv]
  have hθK : θ * (κ + ‖Kv‖) ≤ δ / 2 := by
    rw [hθ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg Kv]
  set α := min θ (min (δ / 2) η) with hα
  have hα0 : 0 < α := lt_min hθ0 (lt_min (by positivity) hη)
  set FH : viscousSpace T A := (InnerProductSpace.toDual ℂ (viscousSpace T A)).symm
    ((innerSL ℂ f).comp (viscousFst T A))
  refine (exists_forall_eq_inner_of_coercive (H := viscousSpace T A) (viscousForm T A Kv z η)
    hα0 ?_ FH).elim fun x hx => ?_
  · intro x
    obtain ⟨φ, rfl⟩ := exists_eq_toViscousSpace x
    have hQ := hκ ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩
    have hsk := hskew ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩
    have hK : RCLike.re ⟪Kv φ, (φ : E)⟫_ℂ ≥ -(‖Kv‖ * ‖(φ : E)‖ ^ 2) := by
      have h1 : |RCLike.re ⟪Kv φ, (φ : E)⟫_ℂ| ≤ ‖Kv‖ * ‖(φ : E)‖ ^ 2 :=
        (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
          rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (Kv.le_opNorm _)
            (norm_nonneg _)))
      linarith [neg_abs_le (RCLike.re ⟪Kv φ, (φ : E)⟫_ℂ)]
    have hre : RCLike.re (viscousForm T A Kv z η (toViscousSpace φ) (toViscousSpace φ)) =
        z.re * ‖(φ : E)‖ ^ 2 + RCLike.re ⟪Kv φ, (φ : E)⟫_ℂ +
          ‖T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩‖ ^ 2 +
          η * ‖A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩‖ ^ 2 := by
      rw [viscousForm_apply, viscousFst_toViscousSpace, viscousT_toViscousSpace,
        viscousA_toViscousSpace]
      have e1 : RCLike.re (z * ⟪(φ : E), (φ : E)⟫_ℂ) = z.re * ‖(φ : E)‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
      have e2 : RCLike.re ⟪(φ : E), Kv φ⟫_ℂ = RCLike.re ⟪Kv φ, (φ : E)⟫_ℂ := by
        rw [← inner_conj_symm, RCLike.conj_re]
      have e3 : RCLike.re ⟪T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩,
          T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩⟫_ℂ = ‖T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩‖ ^ 2 :=
        inner_self_eq_norm_sq _
      have e5 : RCLike.re ((η : ℂ) * ⟪A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩,
          A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩⟫_ℂ) =
            η * ‖A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
      simp only [_root_.map_add, e1, e2, e3, e5, hsk, add_zero]
    rw [norm_viscousSpace_sq, hre, viscousFst_toViscousSpace, viscousT_toViscousSpace,
      viscousA_toViscousSpace]
    have ht : 0 ≤ ‖T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩‖ ^ 2 := sq_nonneg _
    have hu2 : 0 ≤ ‖(φ : E)‖ ^ 2 := sq_nonneg _
    have ha2 : 0 ≤ ‖A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩‖ ^ 2 := sq_nonneg _
    have hm1 : α ≤ θ := min_le_left _ _
    have hm2 : α ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : α ≤ η := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right hm1 ht, mul_le_mul_of_nonneg_right hm2 hu2,
      mul_le_mul_of_nonneg_right hm3 ha2, mul_le_mul_of_nonneg_left hQ (sub_nonneg.2 hθ1),
      mul_le_mul_of_nonneg_left hK hθ0.le, mul_le_mul_of_nonneg_right hθK hu2]
  have hF (w : viscousSpace T A) : ⟪w, FH⟫_ℂ = ⟪viscousFst T A w, f⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) w FH, ← inner_conj_symm (𝕜 := ℂ) (viscousFst T A w) f]
    congr 1
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := w)
  obtain ⟨ψ, rfl⟩ := exists_eq_toViscousSpace x
  refine ⟨ψ, fun φ => ?_⟩
  have h := hx (toViscousSpace φ)
  rw [viscousForm_apply, hF] at h
  exact h

end Viscous

section WeakLimit

variable (Kv : E →L[ℂ] E) [TopologicalSpace.SeparableSpace E]
  [TopologicalSpace.SeparableSpace F]

/-- **The vanishing-viscosity limit** (AMSY Prop. 4.3, after (4.16)): the solutions of the
viscous problems with `η = 1/(k+1)` are bounded uniformly in `k` by the coercivity estimate, and a
weak limit `u ∈ D(T)` solves the weak problem
`z ⟪φ, u⟫ + ⟪φ, K u⟫ + ⟪T φ, T u⟫ + ⟪A φ, u⟫ = ⟪φ, f⟫` for all `φ ∈ D(T) ∩ D(A)`. -/
theorem exists_weak_solution (hT : T.IsClosed) (hA : A.IsClosed)
    (hskew : ∀ x : A.domain, RCLike.re ⟪A x, (x : E)⟫_ℂ = 0) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ g : T.domain, κ * ‖(g : E)‖ ^ 2 ≤ ‖T g‖ ^ 2 + RCLike.re ⟪Kv g, (g : E)⟫_ℂ)
    {z : ℂ} (hz : -κ < z.re) (f : E) :
    ∃ u : T.domain, ∀ φ : (pairOp T A).domain,
      z * ⟪(φ : E), u⟫_ℂ + ⟪(φ : E), Kv u⟫_ℂ +
        ⟪T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩, T u⟫_ℂ +
        ⟪A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, (u : E)⟫_ℂ = ⟪(φ : E), f⟫_ℂ := by
  set δ := z.re + κ
  have hδ : 0 < δ := by linarith
  have hη (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  choose U hU using fun k : ℕ =>
    exists_viscous_solution Kv hT hA hskew hκ0 hκ hz (hη k) f
  set m := ‖f‖ / δ
  have hm0 : 0 ≤ m := div_nonneg (norm_nonneg _) hδ.le
  -- the energy identity and the bounds
  have hbd (k : ℕ) : ‖(U k : E)‖ ≤ m ∧
      1 / ((k : ℝ) + 1) * ‖A ⟨U k, (Submodule.mem_inf.1 (U k).2).2⟩‖ ^ 2 ≤ m * ‖f‖ ∧
      ‖T ⟨U k, (Submodule.mem_inf.1 (U k).2).1⟩‖ ^ 2 ≤
        m * ‖f‖ + (|z.re| + ‖Kv‖) * m ^ 2 := by
    set u : E := (U k : E)
    set tT := T ⟨U k, (Submodule.mem_inf.1 (U k).2).1⟩
    set tA := A ⟨U k, (Submodule.mem_inf.1 (U k).2).2⟩
    set η : ℝ := 1 / ((k : ℝ) + 1)
    have he := congrArg RCLike.re (hU k (U k))
    have hsk := hskew ⟨U k, (Submodule.mem_inf.1 (U k).2).2⟩
    have hQ := hκ ⟨U k, (Submodule.mem_inf.1 (U k).2).1⟩
    have e1 : RCLike.re (z * ⟪u, u⟫_ℂ) = z.re * ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    have e2 : RCLike.re ⟪u, Kv u⟫_ℂ = RCLike.re ⟪Kv u, u⟫_ℂ := by
      rw [← inner_conj_symm, RCLike.conj_re]
    have e3 : RCLike.re ⟪tT, tT⟫_ℂ = ‖tT‖ ^ 2 := inner_self_eq_norm_sq _
    have e5 : RCLike.re ((η : ℂ) * ⟪tA, tA⟫_ℂ) = η * ‖tA‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    simp only [_root_.map_add, e1, e2, e3, e5, hsk, add_zero] at he
    have hf : RCLike.re ⟪u, f⟫_ℂ ≤ ‖u‖ * ‖f‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hK : |RCLike.re ⟪Kv u, u⟫_ℂ| ≤ ‖Kv‖ * ‖u‖ ^ 2 :=
      (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (Kv.le_opNorm u)
          (norm_nonneg _)))
    have hηA : 0 ≤ η * ‖tA‖ ^ 2 := mul_nonneg (hη k).le (sq_nonneg _)
    have hEn : δ * ‖u‖ ^ 2 + η * ‖tA‖ ^ 2 ≤ ‖u‖ * ‖f‖ := by
      change (z.re + κ) * ‖u‖ ^ 2 + η * ‖tA‖ ^ 2 ≤ ‖u‖ * ‖f‖
      nlinarith
    have hu : ‖u‖ ≤ m := by
      rw [le_div_iff₀ hδ]
      rcases (norm_nonneg u).eq_or_lt with h0 | hpos
      · rw [← h0]; simp [norm_nonneg]
      · nlinarith
    refine ⟨hu, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg f), sq_nonneg ‖u‖, hδ.le]
    · have hz' : -(|z.re| * ‖u‖ ^ 2) ≤ z.re * ‖u‖ ^ 2 := by
        nlinarith [neg_abs_le z.re, sq_nonneg ‖u‖]
      have hu2 : ‖u‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg f), neg_abs_le
        (RCLike.re ⟪Kv u, u⟫_ℂ), abs_nonneg z.re, norm_nonneg Kv,
        mul_le_mul_of_nonneg_left hu2 (add_nonneg (abs_nonneg z.re) (norm_nonneg Kv))]
  set M := m * ‖f‖ + (|z.re| + ‖Kv‖) * m ^ 2
  set C := max m (Real.sqrt M)
  let x : ℕ → T.domain := fun k => ⟨U k, (Submodule.mem_inf.1 (U k).2).1⟩
  have hx (k : ℕ) : ‖((x k : T.domain) : E)‖ ≤ C := (hbd k).1.trans (le_max_left _ _)
  have hTx (k : ℕ) : ‖T (x k)‖ ≤ C :=
    (Real.le_sqrt_of_sq_le (hbd k).2.2).trans (le_max_right _ _)
  obtain ⟨s, u, hs, h1, h2⟩ := exists_subseq_tendsto_inner_graph hT hx hTx
  refine ⟨u, fun φ => ?_⟩
  set aφ := A ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩
  -- the viscous term vanishes in the limit
  have hvis : Tendsto (fun k => ((1 / ((s k : ℝ) + 1) : ℝ) : ℂ) *
      ⟪aφ, A ⟨U (s k), (Submodule.mem_inf.1 (U (s k)).2).2⟩⟫_ℂ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => ‖aφ‖ * Real.sqrt (1 / ((s k : ℝ) + 1) * (m * ‖f‖)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k => 1 / ((s k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop
      have := ((h0.mul_const (m * ‖f‖)).sqrt).const_mul ‖aφ‖
      simpa using this
    refine squeeze_zero_norm (fun k => ?_) hlim
    set η : ℝ := 1 / ((s k : ℝ) + 1)
    set tA := A ⟨U (s k), (Submodule.mem_inf.1 (U (s k)).2).2⟩
    have hη0 : 0 ≤ η := (hη (s k)).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
    have hb := (hbd (s k)).2.1
    calc η * ‖⟪aφ, tA⟫_ℂ‖ ≤ η * (‖aφ‖ * ‖tA‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hη0
      _ = ‖aφ‖ * Real.sqrt ((η * ‖tA‖) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]; ring
      _ ≤ ‖aφ‖ * Real.sqrt (η * (m * ‖f‖)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
          have : (η * ‖tA‖) ^ 2 = η * (η * ‖tA‖ ^ 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hb hη0
  have hlim : Tendsto (fun k => z * ⟪(φ : E), (U (s k) : E)⟫_ℂ + ⟪(φ : E), Kv (U (s k))⟫_ℂ +
      ⟪T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩, T (x (s k))⟫_ℂ +
      ⟪aφ, (U (s k) : E)⟫_ℂ + ((1 / ((s k : ℝ) + 1) : ℝ) : ℂ) *
        ⟪aφ, A ⟨U (s k), (Submodule.mem_inf.1 (U (s k)).2).2⟩⟫_ℂ) atTop
      (𝓝 (z * ⟪(φ : E), u⟫_ℂ + ⟪(φ : E), Kv u⟫_ℂ +
        ⟪T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩, T u⟫_ℂ + ⟪aφ, (u : E)⟫_ℂ + 0)) := by
    have hK : ∀ w : E, ⟪(φ : E), Kv w⟫_ℂ = ⟪ContinuousLinearMap.adjoint Kv φ, w⟫_ℂ :=
      fun w => (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    simp only [hK]
    have hA1 := h1 aφ
    have hK1 := h1 (ContinuousLinearMap.adjoint Kv φ)
    have hφ1 := (h1 φ).const_mul z
    have hT1 := h2 (T ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩)
    exact (((hφ1.add hK1).add hT1).add hA1).add hvis
  have hconst := hlim.congr fun k => hU (s k) φ
  rw [add_zero] at hconst
  exact (tendsto_nhds_unique tendsto_const_nhds hconst).symm

end WeakLimit

end KineticTheory.Boltzmann.AMSY

/-! ### Two identities in an abstract space -/

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `⟪φ, z u + k - f⟫ = z ⟪φ, u⟫ + ⟪φ, k⟫ - ⟪φ, f⟫`, stated generically so that it is
instantiated on closed terms (implementation note: rewriting inner products on
`GaussianVelocitySpace 3` directly unifies two defeq `NormedSpace ℂ` instances and is slow). -/
private theorem inner_smul_add_sub_right_eq (φ u k f : E) (z : ℂ) :
    ⟪φ, z • u + k - f⟫_ℂ = z * ⟪φ, u⟫_ℂ + ⟪φ, k⟫_ℂ - ⟪φ, f⟫_ℂ := by
  rw [inner_sub_right, inner_add_right, inner_smul_right]

/-- `z • u - (z • u + k - f - k)` equals `f`. -/
private theorem smul_sub_add_sub_sub_eq (u k f : E) (z : ℂ) :
    z • u - (z • u + k - f - k) = f := by abel

/-- If `y = z • u - f`, then `z • u - y` equals `f`. -/
private theorem smul_sub_sub_eq (u y f : E) (z : ℂ) (h : y = z • u - f) : z • u - y = f := by
  rw [h, sub_sub_cancel]

end Algebra

/-! ### Proposition 4.3 on a Fourier mode -/

namespace KineticTheory.Boltzmann.AMSY

section Mode

/-- `L²(µ_B)` is separable: the collision measure is s-finite. -/
local instance instSFiniteCollisionMeasure (K : CollisionKernel 3) :
    SFinite K.collisionMeasure := by
  unfold CollisionKernel.collisionMeasure
  infer_instance

/-- `(2 : ℝ≥0∞)` is finite. -/
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- **AMSY's `L(µ)_D = -(Λ + v·∇ₓ)` on the `n`-th Fourier mode**: `Lₙ - K_{δ,ε}`, with `Lₙ` the
weak mode operator of `L(µ) - 2πi v·n`. -/
def dissipativeModeOperator (K : CollisionKernel 3) (χ : SpeedCutoff) (ε : ℝ) (n : Fin 3 → ℤ) :
    GaussianVelocitySpace 3 →ₗ.[ℂ] GaussianVelocitySpace 3 :=
  addBounded (modeOperator K n) (-gaussianBoundedPart K χ ε)

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {γ s a c : ℝ} {C : ℝ≥0}

/-- `re ⟪(Lₙ - K) x, x⟫ = -‖T x‖² - re ⟪K x, x⟫`. -/
theorem re_inner_dissipativeModeOperator_self (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Fin 3 → ℤ) (x : (dissipativeModeOperator K χ ε n).domain) :
    RCLike.re ⟪dissipativeModeOperator K χ ε n x, (x : GaussianVelocitySpace 3)⟫_ℂ =
      -‖coreCollisionDifferenceOp K (modeOperatorFormElem (K := K) (n := n) x)‖ ^ 2 -
        RCLike.re ⟪gaussianBoundedPart K χ ε x, (x : GaussianVelocitySpace 3)⟫_ℂ := by
  have he := re_inner_modeOperator_self h hs hs' hγ ha haπ hc hk hlow n x
  change RCLike.re ⟪modeOperator K n x + (-gaussianBoundedPart K χ ε) x,
    (x : GaussianVelocitySpace 3)⟫_ℂ = _
  rw [inner_add_left, _root_.map_add, he, neg_apply, inner_neg_left, _root_.map_neg]
  ring

/-- **The coercivity estimate (4.16) on a mode**: `(re z + κ) ‖x‖ ≤ ‖(z - Lₙ + K) x‖`, given the
form version `κ ‖g‖² ≤ ‖T g‖² + re ⟪K g, g⟫` of Theorem 4.1. -/
theorem norm_le_norm_smul_sub_dissipativeModeOperator (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) {κ : ℝ}
    (hκ : ∀ g : (coreCollisionDifferenceOp K).domain, κ * ‖(g : GaussianVelocitySpace 3)‖ ^ 2 ≤
      ‖coreCollisionDifferenceOp K g‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ)
    (n : Fin 3 → ℤ) (z : ℂ) (x : (dissipativeModeOperator K χ ε n).domain) :
    (z.re + κ) * ‖(x : GaussianVelocitySpace 3)‖ ≤
      ‖z • (x : GaussianVelocitySpace 3) - dissipativeModeOperator K χ ε n x‖ := by
  set y := z • (x : GaussianVelocitySpace 3) - dissipativeModeOperator K χ ε n x
  have hre : RCLike.re ⟪y, (x : GaussianVelocitySpace 3)⟫_ℂ =
      z.re * ‖(x : GaussianVelocitySpace 3)‖ ^ 2 +
        ‖coreCollisionDifferenceOp K (modeOperatorFormElem (K := K) (n := n) x)‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε x, (x : GaussianVelocitySpace 3)⟫_ℂ := by
    have he := re_inner_dissipativeModeOperator_self (χ := χ) (ε := ε) h hs hs' hγ ha haπ hc hk
      hlow n x
    rw [inner_sub_left, _root_.map_sub, he, inner_smul_left, inner_self_eq_norm_sq_to_K]
    have e : ((starRingEnd ℂ) z * ((‖(x : GaussianVelocitySpace 3)‖ : ℂ) ^ 2)).re =
        z.re * ‖(x : GaussianVelocitySpace 3)‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.conj_re]
    simp only [RCLike.re_to_complex]
    linear_combination e
  have hQ := hκ (modeOperatorFormElem (K := K) (n := n) x)
  have hle : RCLike.re ⟪y, (x : GaussianVelocitySpace 3)⟫_ℂ ≤
      ‖y‖ * ‖(x : GaussianVelocitySpace 3)‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsq : (z.re + κ) * ‖(x : GaussianVelocitySpace 3)‖ ^ 2 ≤
      ‖y‖ * ‖(x : GaussianVelocitySpace 3)‖ := by
    change κ * ‖(x : GaussianVelocitySpace 3)‖ ^ 2 ≤
      ‖coreCollisionDifferenceOp K (modeOperatorFormElem (K := K) (n := n) x)‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε x, (x : GaussianVelocitySpace 3)⟫_ℂ at hQ
    nlinarith
  rcases (norm_nonneg (x : GaussianVelocitySpace 3)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · nlinarith

/-- **Existence for the resolvent problem on a mode** (AMSY Prop. 4.3, (4.12)–(4.16)): for
`re z > -κ`, `(z - Lₙ + K) u = f` has a solution. Viscous problems are solved by Lax–Milgram
(`exists_viscous_solution`), the viscosity is removed in the limit (`exists_weak_solution`), and
the weak solution is a strong one because `Lₙ` is the maximal weak realization
(`mem_modeOperator_domain_of`). -/
theorem exists_smul_sub_dissipativeModeOperator_eq (h : NonCutoff.HasAngularTailBound K s C)
    (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ g : (coreCollisionDifferenceOp K).domain, κ * ‖(g : GaussianVelocitySpace 3)‖ ^ 2 ≤
      ‖coreCollisionDifferenceOp K g‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ)
    (n : Fin 3 → ℤ) {z : ℂ} (hz : -κ < z.re) (f : GaussianVelocitySpace 3) :
    ∃ x : (dissipativeModeOperator K χ ε n).domain,
      z • (x : GaussianVelocitySpace 3) - dissipativeModeOperator K χ ε n x = f := by
  have hA : (transportOp n).IsClosed := (transportGroup n).isClosed_generator
  obtain ⟨u, hu⟩ := exists_weak_solution (gaussianBoundedPart K χ ε)
    (isClosed_coreCollisionDifferenceOp K) hA (fun x => re_inner_transportOp_self n x) hκ0 hκ hz f
  have hsol : ∀ φ : modeTestSpace K n, ⟪(φ : GaussianVelocitySpace 3),
      z • (u : GaussianVelocitySpace 3) + gaussianBoundedPart K χ ε u - f⟫_ℂ =
      -⟪coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩,
          coreCollisionDifferenceOp K u⟫_ℂ -
        ⟪transportOp n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, (u : GaussianVelocitySpace 3)⟫_ℂ := by
    intro φ
    have e := hu ⟨φ, φ.2⟩
    refine (inner_smul_add_sub_right_eq (φ : GaussianVelocitySpace 3) u
      (gaussianBoundedPart K χ ε u) f z).trans ?_
    linear_combination e
  have hex := mem_modeOperator_domain_of h (by norm_num) hs' hγ hk u _ hsol
  refine ⟨⟨u, hex.1⟩, ?_⟩
  have e1 : dissipativeModeOperator K χ ε n ⟨u, hex.1⟩ =
      modeOperator K n ⟨u, hex.1⟩ - gaussianBoundedPart K χ ε u := by
    change modeOperator K n ⟨u, hex.1⟩ + (-gaussianBoundedPart K χ ε) u = _
    rw [neg_apply, ← sub_eq_add_neg]
  rw [e1, hex.2]
  exact smul_sub_add_sub_sub_eq _ _ _ _

/-- **AMSY Proposition 4.3 on a Fourier mode**: every `z` with `re z > -κ` is in the resolvent
set of `L(µ)_D = Lₙ - K` on the `n`-th mode, with `‖R(z)‖ ≤ (re z + κ)⁻¹`, given the form version
of Theorem 4.1. -/
theorem mem_resolventSet_dissipativeModeOperator (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) {κ : ℝ}
    (hκ0 : 0 < κ)
    (hκ : ∀ g : (coreCollisionDifferenceOp K).domain, κ * ‖(g : GaussianVelocitySpace 3)‖ ^ 2 ≤
      ‖coreCollisionDifferenceOp K g‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ)
    (n : Fin 3 → ℤ) {z : ℂ} (hz : -κ < z.re) :
    z ∈ Spectral.resolventSet (dissipativeModeOperator K χ ε n) ∧
      ‖Spectral.resolvent (dissipativeModeOperator K χ ε n) z‖ ≤ (z.re + κ)⁻¹ :=
  Spectral.mem_resolventSet_of_forall (by linarith)
    (norm_le_norm_smul_sub_dissipativeModeOperator h hs hs' hγ ha haπ hc hk hlow hκ n z)
    (exists_smul_sub_dissipativeModeOperator_eq h hs' hγ hk hκ0 hκ n hz)

end Mode

end KineticTheory.Boltzmann.AMSY

/-! ### Diagonal operators on `L²(𝕋^ι; H)` -/

namespace KineticTheory.Boltzmann.AMSY

section TorusDiag

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The operator acting on the `n`-th Fourier coefficient by `Aₙ`, for `‖Aₙ‖ ≤ C`. -/
def torusDiag (A : (ι → ℤ) → H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ n, ‖A n‖ ≤ C) :
    Lp H 2 (volume : Measure (UnitAddTorus ι)) →L[ℂ] Lp H 2 (volume : Measure (UnitAddTorus ι)) :=
  ((torusParseval (ι := ι) (H := H)).symm.toContinuousLinearEquiv :
      _ →L[ℂ] Lp H 2 (volume : Measure (UnitAddTorus ι))).comp
    ((lpDiag A hC hA).comp
      ((torusParseval (ι := ι) (H := H)).toContinuousLinearEquiv :
        Lp H 2 (volume : Measure (UnitAddTorus ι)) →L[ℂ] _))

/-- If `0 ≤ C` and `∀ n, ‖A n‖ ≤ C`, then `torusModeCoeff H n (torusDiag A hC hA f)` equals `A n
(torusModeCoeff H n f)`. -/
theorem torusModeCoeff_torusDiag (A : (ι → ℤ) → H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ n, ‖A n‖ ≤ C) (f : Lp H 2 (volume : Measure (UnitAddTorus ι))) (n : ι → ℤ) :
    torusModeCoeff H n (torusDiag A hC hA f) = A n (torusModeCoeff H n f) := by
  rw [← torusParseval_apply, ← torusParseval_apply]
  simp only [torusDiag, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
    lpDiag_apply]

end TorusDiag

/-! ### Proposition 4.3 on `L²_{x,v}` -/

/-- **AMSY's `L(µ)_D = -(Λ + v·∇ₓ)` on `L²_{x,v}`**: `l - K_{δ,ε}`, for a realization `l` of
`L(µ) - v·∇ₓ`, with `K_{δ,ε}` acting pointwise in `x`. -/
def dissipativePhaseOperator (l : GaussianPhaseSpace 3 →ₗ.[ℂ] GaussianPhaseSpace 3)
    (K : CollisionKernel 3) (χ : SpeedCutoff) (ε : ℝ) :
    GaussianPhaseSpace 3 →ₗ.[ℂ] GaussianPhaseSpace 3 :=
  addBounded l (-gaussianPhaseBoundedPart K χ ε)

section Phase

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ}
  (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
  (hSgen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)

/-- `torusModeCoeff (GaussianVelocitySpace 3) n ((-gaussianPhaseBoundedPart K χ ε) g)` equals
`(-gaussianBoundedPart K χ ε) (torusModeCoeff (GaussianVelocitySpace 3) n g)`. -/
private theorem torusModeCoeff_neg_gaussianPhaseBoundedPart (g : GaussianPhaseSpace 3)
    (n : Fin 3 → ℤ) :
    torusModeCoeff (GaussianVelocitySpace 3) n ((-gaussianPhaseBoundedPart K χ ε) g) =
      (-gaussianBoundedPart K χ ε) (torusModeCoeff (GaussianVelocitySpace 3) n g) := by
  have h1 : torusModeCoeff (GaussianVelocitySpace 3) n (-(gaussianPhaseBoundedPart K χ ε g)) =
      -torusModeCoeff (GaussianVelocitySpace 3) n (gaussianPhaseBoundedPart K χ ε g) :=
    map_neg _ _
  exact h1.trans (congrArg Neg.neg (torusModeCoeff_compLpL (gaussianBoundedPart K χ ε) n g))

include hSgen in
/-- `L(µ)_D` acts mode by mode: `(L(µ)_D g)^(n) = (Lₙ - K) ĝ(n)`. -/
theorem torusModeCoeff_dissipativePhaseOperator
    (g : (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε).domain)
    (n : Fin 3 → ℤ) :
    ∃ hn : torusModeCoeff (GaussianVelocitySpace 3) n (g : GaussianPhaseSpace 3) ∈
        (dissipativeModeOperator K χ ε n).domain,
      torusModeCoeff (GaussianVelocitySpace 3) n
          (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε g) =
        dissipativeModeOperator K χ ε n ⟨_, hn⟩ := by
  have he := torusModeCoeff_phaseSemigroup_generator S hSgen hS g n
  refine ⟨he.1, ?_⟩
  have e1 : torusModeCoeff (GaussianVelocitySpace 3) n
      (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε g) =
      torusModeCoeff (GaussianVelocitySpace 3) n ((phaseSemigroup S hS).generator g) +
        torusModeCoeff (GaussianVelocitySpace 3) n
          ((-gaussianPhaseBoundedPart K χ ε) (g : GaussianPhaseSpace 3)) :=
    map_add _ _ _
  exact e1.trans (congrArg₂ (· + ·) he.2 (torusModeCoeff_neg_gaussianPhaseBoundedPart g n))

include hSgen in
/-- Converse of `torusModeCoeff_dissipativePhaseOperator`. -/
theorem mem_dissipativePhaseOperator_domain_of_forall (f y : GaussianPhaseSpace 3)
    (hfy : ∀ n, ∃ hn : torusModeCoeff (GaussianVelocitySpace 3) n f ∈
        (dissipativeModeOperator K χ ε n).domain,
      torusModeCoeff (GaussianVelocitySpace 3) n y = dissipativeModeOperator K χ ε n ⟨_, hn⟩) :
    ∃ hf : f ∈ (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε).domain,
      dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε ⟨f, hf⟩ = y := by
  have hl : ∃ hf : f ∈ (phaseSemigroup S hS).generator.domain,
      (phaseSemigroup S hS).generator ⟨f, hf⟩ = y - (-gaussianPhaseBoundedPart K χ ε) f := by
    refine mem_phaseSemigroup_generator_domain_of_forall S hSgen hS f _ fun n => ?_
    refine (hfy n).elim fun hn he => ⟨hn, ?_⟩
    have h1 : torusModeCoeff (GaussianVelocitySpace 3) n
        (y - (-gaussianPhaseBoundedPart K χ ε) f) = torusModeCoeff (GaussianVelocitySpace 3) n y -
          torusModeCoeff (GaussianVelocitySpace 3) n ((-gaussianPhaseBoundedPart K χ ε) f) :=
      map_sub _ _ _
    refine h1.trans ((congrArg₂ (· - ·) he
      (torusModeCoeff_neg_gaussianPhaseBoundedPart f n)).trans ?_)
    exact add_sub_cancel_right _ _
  refine hl.elim fun hf he => ⟨hf, ?_⟩
  exact (congrArg (· + (-gaussianPhaseBoundedPart K χ ε) f) he).trans (sub_add_cancel _ _)

end Phase

end KineticTheory.Boltzmann.AMSY

namespace KineticTheory.Boltzmann.AMSY

/-! ### Resolvents of mode-diagonal operators -/

section DiagResolvent

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The space of square-integrable functions `Lp H 2 (volume : Measure (UnitAddTorus ι))`. -/
local notation "L²H" => Lp H 2 (volume : Measure (UnitAddTorus ι))

/-- **Resolvent of a mode-diagonal operator.** If `A` acts on the Fourier modes of
`L²(𝕋^ι; H)` as `Bₙ` (in both directions), and `z ∈ ρ(Bₙ)` with `‖Rₙ(z)‖ ≤ δ⁻¹` uniformly in
`n`, then `z ∈ ρ(A)` and `‖R(z)‖ ≤ δ⁻¹`. -/
theorem mem_resolventSet_of_modes
    {A : L²H →ₗ.[ℂ] L²H}
    {B : (ι → ℤ) → H →ₗ.[ℂ] H} {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hmode : ∀ (g : A.domain) (n : ι → ℤ), ∃ hn : torusModeCoeff H n (g : L²H) ∈
      (B n).domain, torusModeCoeff H n (A g) = B n ⟨_, hn⟩)
    (hconv : ∀ f y : L²H,
      (∀ n, ∃ hn : torusModeCoeff H n f ∈ (B n).domain, torusModeCoeff H n y = B n ⟨_, hn⟩) →
        ∃ hf : f ∈ A.domain, A ⟨f, hf⟩ = y)
    (hB : ∀ n, z ∈ Spectral.resolventSet (B n) ∧ ‖Spectral.resolvent (B n) z‖ ≤ δ⁻¹) :
    z ∈ Spectral.resolventSet A ∧ ‖Spectral.resolvent A z‖ ≤ δ⁻¹ := by
  refine Spectral.mem_resolventSet_of_forall hδ (fun x => ?_) (fun f => ?_)
  · have hcoef (n : ι → ℤ) : δ * ‖torusModeCoeff H n (x : L²H)‖ ≤
        ‖torusModeCoeff H n (z • (x : L²H) - A x)‖ := by
      obtain ⟨hn, he⟩ := hmode x n
      have h1 : torusModeCoeff H n (z • (x : L²H) - A x) =
          z • torusModeCoeff H n (x : L²H) - B n ⟨_, hn⟩ := by
        rw [map_sub, map_smul, he]
      rw [h1]
      have hR := Spectral.resolvent_smul_sub (hB n).1 ⟨_, hn⟩
      calc δ * ‖torusModeCoeff H n (x : L²H)‖ =
            δ * ‖Spectral.resolvent (B n) z (z • torusModeCoeff H n (x : L²H) -
              B n ⟨_, hn⟩)‖ := by rw [hR]
        _ ≤ δ * (δ⁻¹ * ‖z • torusModeCoeff H n (x : L²H) - B n ⟨_, hn⟩‖) :=
            mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hB n).2 (norm_nonneg _))) hδ.le
        _ = _ := by field_simp
    have hsq : (δ * ‖(x : L²H)‖) ^ 2 ≤ ‖z • (x : L²H) - A x‖ ^ 2 := by
      rw [mul_pow]
      refine hasSum_le (fun n => ?_) ((hasSum_sq_norm_torusModeCoeff _).mul_left _)
        (hasSum_sq_norm_torusModeCoeff _)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hcoef n) 2
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq
  · have hR (n : ι → ℤ) : ‖Spectral.resolvent (B n) z‖ ≤ δ⁻¹ := (hB n).2
    set u := torusDiag (fun n => Spectral.resolvent (B n) z) (inv_nonneg.2 hδ.le) hR f
    have hu (n : ι → ℤ) : torusModeCoeff H n u =
        Spectral.resolvent (B n) z (torusModeCoeff H n f) :=
      torusModeCoeff_torusDiag _ (inv_nonneg.2 hδ.le) hR f n
    obtain ⟨hdom, he⟩ := hconv u (z • u - f) fun n => by
      have hm := Spectral.resolvent_mem_domain (hB n).1 (torusModeCoeff H n f)
      have hs2 := Spectral.smul_sub_apply_resolvent (hB n).1 (torusModeCoeff H n f)
      have hm' : torusModeCoeff H n u ∈ (B n).domain := (hu n).symm ▸ hm
      refine ⟨hm', ?_⟩
      have h2 : B n ⟨_, hm'⟩ = B n ⟨_, hm⟩ := congrArg (B n) (Subtype.ext (hu n))
      calc torusModeCoeff H n (z • u - f) = z • torusModeCoeff H n u - torusModeCoeff H n f := by
            rw [map_sub, map_smul]
        _ = z • Spectral.resolvent (B n) z (torusModeCoeff H n f) - torusModeCoeff H n f := by
            rw [hu n]
        _ = B n ⟨_, hm⟩ := by
            nth_rewrite 2 [← hs2]
            abel
        _ = B n ⟨_, hm'⟩ := h2.symm
    exact ⟨⟨u, hdom⟩, by rw [he, sub_sub_cancel]⟩

end DiagResolvent

section Proposition43

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {γ s a c : ℝ} {C : ℝ≥0}
  (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
  (hSgen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)

include hSgen in
/-- **AMSY Proposition 4.3**: for `re z > -κ`, `z` is in the resolvent set of
`L(µ)_D = -(Λ + v·∇ₓ)` on `L²_{x,v}`, with `‖(z - L(µ)_D)⁻¹‖ ≤ (re z + κ)⁻¹`. Here `κ` is the
constant of Theorem 4.1 (`c₀κ₀` in the paper), entering through its form version
`κ ‖g‖² ≤ ‖T g‖² + re ⟪K g, g⟫` on the form domain. -/
theorem mem_resolventSet_dissipativePhaseOperator (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) {κ : ℝ}
    (hκ0 : 0 < κ)
    (hκ : ∀ g : (coreCollisionDifferenceOp K).domain, κ * ‖(g : GaussianVelocitySpace 3)‖ ^ 2 ≤
      ‖coreCollisionDifferenceOp K g‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ)
    {z : ℂ} (hz : -κ < z.re) :
    z ∈ Spectral.resolventSet (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε) ∧
      ‖Spectral.resolvent (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε) z‖ ≤
        (z.re + κ)⁻¹ :=
  mem_resolventSet_of_modes (by linarith) (torusModeCoeff_dissipativePhaseOperator S hSgen hS)
    (mem_dissipativePhaseOperator_domain_of_forall S hSgen hS)
    fun n => mem_resolventSet_dissipativeModeOperator h hs hs' hγ ha haπ hc hk hlow hκ0 hκ n hz

include hSgen in
/-- **AMSY Proposition 4.3**, spectral form: the spectrum of `L(µ)_D` on `L²_{x,v}` lies in
`{Re z ≤ -κ}`. -/
theorem spectrum_dissipativePhaseOperator_subset (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) {κ : ℝ}
    (hκ0 : 0 < κ)
    (hκ : ∀ g : (coreCollisionDifferenceOp K).domain, κ * ‖(g : GaussianVelocitySpace 3)‖ ^ 2 ≤
      ‖coreCollisionDifferenceOp K g‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ) :
    Spectral.spectrum (dissipativePhaseOperator (phaseSemigroup S hS).generator K χ ε) ⊆
      {z : ℂ | z.re ≤ -κ} := fun z hz => by
  by_contra hlt
  exact hz (mem_resolventSet_dissipativePhaseOperator S hSgen hS h hs hs' hγ ha haπ hc hk hlow
    hκ0 hκ (not_le.1 hlt)).1

end Proposition43

end KineticTheory.Boltzmann.AMSY
