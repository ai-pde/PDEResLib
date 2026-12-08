import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.ModeGeneration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GeneratorModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedMacroProjection
import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

/-!
# The weighted pairing on the domain of the Gaussian generator

AMSY Theorem 4.3 is an estimate of `⟨-B_{δ,ε} h, h ⟨v⟩^{2k}⟩` for smooth `h`. The enlargement
(`Spectral/DMS/Enlargement`, premise (D)) needs it on the core `i(D(l))` of `L²(⟨v⟩^k)`, where
`l` is the Gaussian generator of `L(µ) - v · ∇ₓ` (weak mode realization) and
`-B_{δ,ε}(i g) = i (l g - K_{δ,ε} g)`. This file reduces (D) to an inequality on Schwartz
functions, which is where AMSY's computation takes place.

In the conjugated variable `g` (`f = µ^{1/2} g`), `⟪i u, i g⟫_{L²(⟨v⟩^k)} = ⟪u, µ⟨v⟩^{2k} g⟫`.
Write `m = µ⟨v⟩^{2k}/M` (`M ≥ sup µ⟨v⟩^{2k}`, so `|m| ≤ 1`):

1. `m f` lies in the form domain `D(T)` for `f ∈ D(T)`, with `‖T (m f)‖² ≤ C (‖T f‖² + ‖f‖²)`
   (`exists_gaussianWeightL2_mem_domain`): the Dirichlet form under a bounded Lipschitz multiplier
   (`exists_complexDirichletForm_mul_le`), the weighted bound on `D(T)`, and closedness of `T`;
2. `m f` is a test function of the weak mode operator `Lₙ`, with vanishing transport pairing, so
   `re ⟪Lₙ f, m f⟫ = -re ⟪T (m f), T f⟫` for `f ∈ D(Lₙ)`;
3. the inequality `M (-re ⟪T (m f), T f⟫ - re ⟪K f, m f⟫) ≤ ω ‖i f‖²` passes from Schwartz `f`
   to `D(T)` (graph-norm density);
4. Parseval in `x` sums the mode inequalities.

## Main results

* `inner_gaussianEmbedding`: `⟪i u, i g⟫ = M ⟪u, m g⟫`;
* `exists_gaussianWeightL2_mem_domain`: stability of `D(T)` under `m`;
* `re_inner_modeOperator_gaussianWeightL2`: the weak identity tested with `m f`;
* `re_inner_gaussianPhaseEmbedding_le_of_schwartz`: (D) from the Schwartz inequality.
-/

open MeasureTheory Filter Set PDEResLib LinearPMap Complex FourierMultiplierL2
open scoped ENNReal NNReal SchwartzMap InnerProductSpace Topology ComplexConjugate
open scoped PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### The weight `µ ⟨v⟩^{2k}` -/

/-- The weight `µ(v) ⟨v⟩^{2k}` of the `L²(⟨v⟩^k)` pairing in the conjugated variable. -/
def gaussianWeight (k : ℝ) : 𝓢(Vel 3, ℝ) :=
  weightedSchwartzCLM (2 * k) (stdMaxwellianPowerRealSchwartz 3 1 one_pos)

/-- `gaussianWeight k v` equals `bracket v ^ (2 * k) * stdMaxwellian 3 v`. -/
theorem gaussianWeight_apply (k : ℝ) (v : Vel 3) :
    gaussianWeight k v = bracket v ^ (2 * k) * stdMaxwellian 3 v := by
  simp [gaussianWeight, weightedSchwartzCLM_apply]

/-- The normalization `M = sup µ⟨·⟩^{2k} + 1` (the sup as the Schwartz seminorm). -/
def gaussianWeightBound (k : ℝ) : ℝ := SchwartzMap.seminorm ℝ 0 0 (gaussianWeight k) + 1

/-- `gaussianWeightBound k` is positive. -/
theorem gaussianWeightBound_pos (k : ℝ) : 0 < gaussianWeightBound k := by
  have := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) (gaussianWeight k)
  unfold gaussianWeightBound
  linarith

/-- The normalized weight `m = µ⟨v⟩^{2k}/M`, with `0 ≤ m ≤ 1`. -/
def normalizedGaussianWeight (k : ℝ) (v : Vel 3) : ℝ :=
  gaussianWeight k v / gaussianWeightBound k

/-- `normalizedGaussianWeight k v` is nonnegative. -/
theorem normalizedGaussianWeight_nonneg (k : ℝ) (v : Vel 3) : 0 ≤ normalizedGaussianWeight k v := by
  unfold normalizedGaussianWeight
  rw [gaussianWeight_apply]
  exact div_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (stdMaxwellian_pos v).le)
    (gaussianWeightBound_pos k).le

/-- The absolute value of `normalizedGaussianWeight k v` is bounded above by `1`. -/
theorem abs_normalizedGaussianWeight_le_one (k : ℝ) (v : Vel 3) :
    |normalizedGaussianWeight k v| ≤ 1 := by
  unfold normalizedGaussianWeight
  rw [abs_div, abs_of_pos (gaussianWeightBound_pos k), div_le_one (gaussianWeightBound_pos k)]
  have h := SchwartzMap.norm_le_seminorm ℝ (gaussianWeight k) v
  rw [Real.norm_eq_abs] at h
  unfold gaussianWeightBound
  linarith

/-- `normalizedGaussianWeight k` is continuous. -/
theorem continuous_normalizedGaussianWeight (k : ℝ) :
    Continuous (normalizedGaussianWeight k) :=
  (gaussianWeight k).continuous.div_const _

/-- The normalized weight is Lipschitz. -/
theorem exists_abs_normalizedGaussianWeight_sub_le (k : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ v w : Vel 3,
      |normalizedGaussianWeight k v - normalizedGaussianWeight k w| ≤ L * ‖v - w‖ := by
  set m := gaussianWeight k
  set B := gaussianWeightBound k
  have hB := gaussianWeightBound_pos k
  let D := SchwartzMap.fderivCLM ℝ (Vel 3) ℝ m
  let L₀ : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D, apply_nonneg _ _⟩
  have hLip : LipschitzWith L₀ m := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) m.differentiable fun v => ?_
    change ‖D v‖₊ ≤ L₀
    exact_mod_cast SchwartzMap.norm_le_seminorm ℝ D v
  refine ⟨(L₀ : ℝ) / B + 1, by positivity, fun v w => ?_⟩
  have h := hLip.dist_le_mul v w
  rw [Real.dist_eq, dist_eq_norm] at h
  unfold normalizedGaussianWeight
  rw [← sub_div, abs_div, abs_of_pos hB, div_le_iff₀ hB]
  calc |m v - m w| ≤ L₀ * ‖v - w‖ := h
    _ ≤ ((L₀ : ℝ) / B + 1) * ‖v - w‖ * B := by
        rw [add_mul, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc,
          div_self hB.ne', mul_one]
        nlinarith [norm_nonneg (v - w), NNReal.coe_nonneg L₀]

/-- The complexified normalized weight as a Schwartz function. -/
def normalizedGaussianWeightSchwartz (k : ℝ) : 𝓢(Vel 3, ℂ) :=
  ((gaussianWeightBound k)⁻¹ : ℂ) • (gaussianWeight k).postcompCLM Complex.ofRealCLM

/-- `normalizedGaussianWeightSchwartz k v` equals `(normalizedGaussianWeight k v : ℂ)`. -/
theorem normalizedGaussianWeightSchwartz_apply (k : ℝ) (v : Vel 3) :
    normalizedGaussianWeightSchwartz k v = (normalizedGaussianWeight k v : ℂ) := by
  simp [normalizedGaussianWeightSchwartz, normalizedGaussianWeight, div_eq_inv_mul]

/-- Multiplication by `m = µ⟨v⟩^{2k}/M` on the Gaussian velocity space. -/
def gaussianWeightL2 (k : ℝ) : GaussianVelocitySpace 3 →L[ℂ] GaussianVelocitySpace 3 :=
  C0Semigroup.mulL2 (fun v => (normalizedGaussianWeight k v : ℂ))
    (Complex.continuous_ofReal.comp (continuous_normalizedGaussianWeight k)).aestronglyMeasurable
    1 fun v => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_normalizedGaussianWeight_le_one k v

/-- `(gaussianWeightL2 k f : Vel 3 → ℂ)` agrees with the map `fun v => (normalizedGaussianWeight k
v : ℂ) * f v` almost everywhere with respect to `volume`. -/
theorem coeFn_gaussianWeightL2 (k : ℝ) (f : GaussianVelocitySpace 3) :
    (gaussianWeightL2 k f : Vel 3 → ℂ) =ᵐ[volume]
      fun v => (normalizedGaussianWeight k v : ℂ) * f v :=
  C0Semigroup.coeFn_mulL2 _ _ _ _ f

/-- If `f ∈ schwartzCore 3`, then `gaussianWeightL2 k f` belongs to `schwartzCore 3`. -/
theorem gaussianWeightL2_mem_schwartzCore (k : ℝ) {f : GaussianVelocitySpace 3}
    (hf : f ∈ schwartzCore 3) : gaussianWeightL2 k f ∈ schwartzCore 3 := by
  obtain ⟨φ, rfl⟩ := mem_schwartzCore.1 hf
  have hT := (normalizedGaussianWeightSchwartz k).hasTemperateGrowth
  refine mem_schwartzCore.2 ⟨SchwartzMap.smulLeftCLM ℂ (normalizedGaussianWeightSchwartz k) φ,
    Lp.ext ?_⟩
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ
    (normalizedGaussianWeightSchwartz k) φ) 2 volume,
    coeFn_gaussianWeightL2 k (φ.toLp 2 volume), φ.coeFn_toLp 2 volume] with v h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply hT, smul_eq_mul,
    normalizedGaussianWeightSchwartz_apply]

/-! ### The pairing of `L²(⟨v⟩^k)` in the Gaussian variable -/

/-- `⟪i u, i g⟫_{L²(⟨v⟩^k)} = M ⟪u, m g⟫`, `m = µ⟨v⟩^{2k}/M`. -/
theorem inner_gaussianEmbedding (k : ℝ) (u g : GaussianVelocitySpace 3) :
    ⟪gaussianEmbedding 3 k u, gaussianEmbedding 3 k g⟫_ℂ =
      (gaussianWeightBound k : ℂ) * ⟪u, gaussianWeightL2 k g⟫_ℂ := by
  rw [← (weightedL2Equiv 3 k).inner_map_map, weightedL2Equiv_gaussianEmbedding,
    weightedL2Equiv_gaussianEmbedding, L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 (gaussianWeightSymbol 3 k) u,
    coeFn_mulL2 (gaussianWeightSymbol 3 k) g, coeFn_gaussianWeightL2 k g] with v h1 h2 h3
  rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply]
  simp only [gaussianWeightSymbol, normalizedGaussianWeight, gaussianWeight_apply, map_mul,
    Complex.conj_ofReal]
  have hB : (gaussianWeightBound k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (gaussianWeightBound_pos k).ne'
  have hsq : (Real.sqrt (stdMaxwellian 3 v) * bracket v ^ k) *
      (Real.sqrt (stdMaxwellian 3 v) * bracket v ^ k) =
        bracket v ^ (2 * k) * stdMaxwellian 3 v := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (stdMaxwellian_pos v).le,
      ← Real.rpow_add (bracket_pos v), ← two_mul, mul_comm]
  rw [Complex.ofReal_div]
  field_simp
  rw [← hsq]
  push_cast
  ring

/-! ### Stability of the form domain under `m` -/

/-- `MemLp` of the collision difference from finite energy (as in `DMS/CutoffStability`). -/
theorem mem_collisionDifferenceDomain_of_ne_top {K : CollisionKernel 3}
    {g : GaussianVelocitySpace 3} (hg : complexDirichletForm K (g : Vel 3 → ℂ) ≠ ⊤) :
    g ∈ collisionDifferenceDomain K := by
  have hsm := Lp.aestronglyMeasurable g
  have hm : Measurable (collisionDifference (hsm.mk _)) :=
    measurable_pairDifference measurable_sqrt_stdMaxwellian hsm.stronglyMeasurable_mk.measurable
  have hae : collisionDifference (g : Vel 3 → ℂ) =ᵐ[K.collisionMeasure]
      collisionDifference (hsm.mk _) :=
    ae_pairDifference_congr K _ hsm.ae_eq_mk
  have h4 : ∫⁻ x, ‖collisionDifference (g : Vel 3 → ℂ) x‖ₑ ^ 2 ∂K.collisionMeasure < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => hg ?_
    rw [complexDirichletForm, htop, ENNReal.mul_top (by norm_num)]
  refine ⟨hm.aestronglyMeasurable.congr hae.symm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h4

/-- **Closure step**: a bounded operator `P` that preserves the Schwartz core and satisfies an
energy bound on the whole form domain maps the form domain into itself, with the same bound.
(The private `exists_cutoffL2_mem_domain_of_le` of `DMS/CutoffStability` is the case
`P = χ_R ·`.) -/
theorem exists_mem_domain_of_complexDirichletForm_le {K : CollisionKernel 3}
    (P : GaussianVelocitySpace 3 →L[ℂ] GaussianVelocitySpace 3)
    (hP : ∀ f ∈ schwartzCore 3, P f ∈ schwartzCore 3) {α β : ℝ≥0∞} (hα : α ≠ ⊤) (hβ : β ≠ ⊤)
    (hkey : ∀ g : (coreCollisionDifferenceOp K).domain,
      complexDirichletForm K (P (g : GaussianVelocitySpace 3) : Vel 3 → ℂ) ≤
        α * ‖coreCollisionDifferenceOp K g‖ₑ ^ 2 + β * ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2)
    (f : (coreCollisionDifferenceOp K).domain) :
    ∃ hf : P (f : GaussianVelocitySpace 3) ∈ (coreCollisionDifferenceOp K).domain,
      ‖coreCollisionDifferenceOp K ⟨_, hf⟩‖ₑ ^ 2 ≤
        α * ‖coreCollisionDifferenceOp K f‖ₑ ^ 2 + β * ‖(f : GaussianVelocitySpace 3)‖ₑ ^ 2 := by
  have htop (g : (coreCollisionDifferenceOp K).domain) :
      α * ‖coreCollisionDifferenceOp K g‖ₑ ^ 2 + β * ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hα (ENNReal.pow_ne_top enorm_ne_top),
      ENNReal.mul_ne_top hβ (ENNReal.pow_ne_top enorm_ne_top)⟩
  have hmax (g : (coreCollisionDifferenceOp K).domain) :
      P (g : GaussianVelocitySpace 3) ∈ collisionDifferenceDomain K :=
    mem_collisionDifferenceDomain_of_ne_top (ne_top_of_le_ne_top (htop g) (hkey g))
  have hseq := exists_seq_schwartz_tendsto K f
  obtain ⟨φ, hφS, hφ1, hφ2⟩ := hseq
  have hcore (j : ℕ) : P (φ j : GaussianVelocitySpace 3) ∈
      (coreCollisionDifferenceOp K).domain :=
    (le_closure _).1 ⟨hP _ (hφS j), hmax (φ j)⟩
  have hTk (j : ℕ) : coreCollisionDifferenceOp K ⟨_, hcore j⟩ =
      collisionDifferenceOp K ⟨_, hmax (φ j)⟩ :=
    (coreCollisionDifferenceOp_le K).2 rfl
  have hdiff (j : ℕ) : ‖collisionDifferenceOp K ⟨_, hmax f⟩ -
      coreCollisionDifferenceOp K ⟨_, hcore j⟩‖ₑ ^ 2 ≤
        α * ‖coreCollisionDifferenceOp K (f - φ j)‖ₑ ^ 2 +
          β * ‖((f - φ j : (coreCollisionDifferenceOp K).domain) :
            GaussianVelocitySpace 3)‖ₑ ^ 2 := by
    rw [hTk, ← LinearPMap.map_sub]
    have hsub : (⟨P f, hmax f⟩ : (collisionDifferenceOp K).domain) -
        ⟨_, hmax (φ j)⟩ = ⟨_, hmax (f - φ j)⟩ := by
      ext1
      simp only [Submodule.coe_sub]
      exact (_root_.map_sub P _ _).symm
    rw [hsub, enorm_collisionDifferenceOp_sq]
    exact hkey (f - φ j)
  have hlim : Tendsto (fun j => α * ‖coreCollisionDifferenceOp K (f - φ j)‖ₑ ^ 2 +
      β * ‖((f - φ j : (coreCollisionDifferenceOp K).domain) : GaussianVelocitySpace 3)‖ₑ ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ‖coreCollisionDifferenceOp K (f - φ j)‖ₑ) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hφ2)
      simp only [ENNReal.ofReal_zero, ofReal_norm] at this
      refine this.congr fun j => ?_
      rw [LinearPMap.map_sub, enorm_sub_rev]
    have h2 : Tendsto (fun j => ‖((f - φ j : (coreCollisionDifferenceOp K).domain) :
        GaussianVelocitySpace 3)‖ₑ) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hφ1)
      simp only [ENNReal.ofReal_zero, ofReal_norm] at this
      refine this.congr fun j => ?_
      rw [Submodule.coe_sub, enorm_sub_rev]
    have := (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow h1 (n := 2)) (Or.inr hα)).add
      (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow h2 (n := 2)) (Or.inr hβ))
    have h0 : α * (0 : ℝ≥0∞) ^ 2 + β * 0 ^ 2 = 0 := by
      rw [zero_pow two_ne_zero, mul_zero, mul_zero, add_zero]
    rwa [h0] at this
  have hTy : Tendsto (fun j => coreCollisionDifferenceOp K ⟨_, hcore j⟩) atTop
      (𝓝 (collisionDifferenceOp K ⟨_, hmax f⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun j => ‖collisionDifferenceOp K ⟨_, hmax f⟩ -
        coreCollisionDifferenceOp K ⟨_, hcore j⟩‖ₑ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hdiff
    have hen := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hsq
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hen
    have hen' : Tendsto (fun j => ‖collisionDifferenceOp K ⟨_, hmax f⟩ -
        coreCollisionDifferenceOp K ⟨_, hcore j⟩‖ₑ) atTop (𝓝 0) := by
      refine hen.congr fun j => ?_
      simp only [Function.comp_apply]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hen'
    rw [ENNReal.toReal_zero] at this
    refine this.congr fun j => ?_
    rw [Function.comp_apply, toReal_enorm]
    exact norm_sub_rev _ _
  have hxk : Tendsto (fun j => P (φ j : GaussianVelocitySpace 3)) atTop (𝓝 (P f)) :=
    (P.continuous.tendsto _).comp hφ1
  have hgraph : (P (f : GaussianVelocitySpace 3), collisionDifferenceOp K ⟨_, hmax f⟩) ∈
      (coreCollisionDifferenceOp K).graph :=
    (isClosed_coreCollisionDifferenceOp K).mem_of_tendsto (hxk.prodMk_nhds hTy)
      (Eventually.of_forall fun j => (coreCollisionDifferenceOp K).mem_graph ⟨_, hcore j⟩)
  have hz := ((coreCollisionDifferenceOp K).mem_graph_iff).1 hgraph
  obtain ⟨z, hz1, hz2⟩ := hz
  have hz1' : (z : GaussianVelocitySpace 3) = P f := hz1
  have hz2' : coreCollisionDifferenceOp K z = collisionDifferenceOp K ⟨_, hmax f⟩ := hz2
  have hfmem : P (f : GaussianVelocitySpace 3) ∈ (coreCollisionDifferenceOp K).domain :=
    hz1' ▸ z.2
  refine ⟨hfmem, ?_⟩
  have hzz : z = ⟨_, hfmem⟩ := Subtype.ext hz1'
  rw [← hzz, hz2', enorm_collisionDifferenceOp_sq]
  exact hkey f

/-- **Stability of the form domain under `m = µ⟨v⟩^{2k}/M`**: `m f ∈ D(T)` and
`‖T (m f)‖² ≤ C (‖T f‖² + ‖f‖²)` for `f ∈ D(T)`. -/
theorem exists_gaussianWeightL2_mem_domain {K : CollisionKernel 3} {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) (k : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : (coreCollisionDifferenceOp K).domain,
      ∃ hf : gaussianWeightL2 k (f : GaussianVelocitySpace 3) ∈
          (coreCollisionDifferenceOp K).domain,
        ‖coreCollisionDifferenceOp K ⟨_, hf⟩‖ ^ 2 ≤
          M * (‖coreCollisionDifferenceOp K f‖ ^ 2 + ‖(f : GaussianVelocitySpace 3)‖ ^ 2) := by
  have hL := exists_abs_normalizedGaussianWeight_sub_le k
  obtain ⟨L, hL0, hLip⟩ := hL
  have hb := exists_complexDirichletForm_mul_le h hs hs' (by linarith) hk hL0
  obtain ⟨A, B, hA, hB, hbd⟩ := hb
  have hW := exists_lintegral_bracket_rpow_le hs hs' hγ ha haπ hc hk hlow
  obtain ⟨CW, hCW, hW⟩ := hW
  have hαt : A + B * CW ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA, ENNReal.mul_ne_top hB hCW⟩
  have hβt : B * CW ≠ ⊤ := ENNReal.mul_ne_top hB hCW
  refine ⟨(A + B * CW).toReal + (B * CW).toReal, by positivity, fun f => ?_⟩
  have hkey (g : (coreCollisionDifferenceOp K).domain) :
      complexDirichletForm K (gaussianWeightL2 k (g : GaussianVelocitySpace 3) : Vel 3 → ℂ) ≤
        (A + B * CW) * ‖coreCollisionDifferenceOp K g‖ₑ ^ 2 +
          B * CW * ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2 := by
    have hm := Lp.aestronglyMeasurable (g : GaussianVelocitySpace 3)
    have hg' : ((g : GaussianVelocitySpace 3) : Vel 3 → ℂ) =ᵐ[volume] hm.mk _ := hm.ae_eq_mk
    have he : (gaussianWeightL2 k (g : GaussianVelocitySpace 3) : Vel 3 → ℂ) =ᵐ[volume]
        fun v => (normalizedGaussianWeight k v : ℂ) * hm.mk _ v := by
      filter_upwards [coeFn_gaussianWeightL2 k (g : GaussianVelocitySpace 3), hg'] with v h1 h2
      rw [h1, h2]
    rw [complexDirichletForm_congr_ae K he]
    refine (hbd (continuous_normalizedGaussianWeight k).measurable
      hm.stronglyMeasurable_mk.measurable (abs_normalizedGaussianWeight_le_one k) hLip).trans ?_
    rw [← complexDirichletForm_congr_ae K hg', ← enorm_coreCollisionDifferenceOp_sq]
    have hWg : ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) * ‖hm.mk _ v‖ₑ ^ 2 ≤
        CW * (‖coreCollisionDifferenceOp K g‖ₑ ^ 2 + ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2) := by
      refine le_of_eq_of_le (lintegral_congr_ae ?_) (hW g)
      filter_upwards [hg'] with v hv
      rw [hv]
    refine (add_le_add le_rfl (mul_le_mul_right hWg B)).trans_eq ?_
    ring
  have hex := exists_mem_domain_of_complexDirichletForm_le (gaussianWeightL2 k)
    (fun _ hf => gaussianWeightL2_mem_schwartzCore k hf) hαt hβt hkey f
  obtain ⟨hf, hbound⟩ := hex
  refine ⟨hf, ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hαt (ENNReal.pow_ne_top enorm_ne_top),
      ENNReal.mul_ne_top hβt (ENNReal.pow_ne_top enorm_ne_top)⟩) hbound
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hαt (ENNReal.pow_ne_top enorm_ne_top))
      (ENNReal.mul_ne_top hβt (ENNReal.pow_ne_top enorm_ne_top)), ENNReal.toReal_mul,
    ENNReal.toReal_mul (a := B * CW), ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_pow, toReal_enorm, toReal_enorm, toReal_enorm] at hreal
  refine hreal.trans ?_
  have h1 : 0 ≤ (A + B * CW).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (B * CW).toReal := ENNReal.toReal_nonneg
  nlinarith [sq_nonneg ‖coreCollisionDifferenceOp K f‖, sq_nonneg ‖(f : GaussianVelocitySpace 3)‖]

/-! ### The weak mode identity tested with `m f` -/

/-- `m f` lies in the transport domain: `⟪n, v⟫ m(v)` is bounded. -/
theorem gaussianWeightL2_mem_transportOp_domain (n : Fin 3 → ℤ) (k : ℝ)
    (f : GaussianVelocitySpace 3) : gaussianWeightL2 k f ∈ (transportOp n).domain := by
  rw [mem_transportOp_domain_iff]
  have hB := gaussianWeightBound_pos k
  have hcont : Continuous fun v => transportSymbol n v * (normalizedGaussianWeight k v : ℂ) :=
    (continuous_transportSymbol n).mul
      (Complex.continuous_ofReal.comp (continuous_normalizedGaussianWeight k))
  set c := 2 * Real.pi * ‖waveVector n‖ *
    (SchwartzMap.seminorm ℝ 1 0 (gaussianWeight k) / gaussianWeightBound k)
  have hb (v : Vel 3) : ‖transportSymbol n v * (normalizedGaussianWeight k v : ℂ)‖ ≤ c := by
    have h1 := norm_transportSymbol_le n v
    have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ (gaussianWeight k) 1 v
    rw [pow_one, Real.norm_eq_abs] at h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hm : |normalizedGaussianWeight k v| = |gaussianWeight k v| / gaussianWeightBound k := by
      rw [normalizedGaussianWeight, abs_div, abs_of_pos hB]
    rw [hm]
    calc ‖transportSymbol n v‖ * (|gaussianWeight k v| / gaussianWeightBound k)
        ≤ 2 * Real.pi * ‖waveVector n‖ * ‖v‖ * (|gaussianWeight k v| / gaussianWeightBound k) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * Real.pi * ‖waveVector n‖ * (‖v‖ * |gaussianWeight k v| / gaussianWeightBound k) := by
          ring
      _ ≤ c := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right h2 hB.le
  refine ((Lp.memLp f).mul (memLp_top_of_bound hcont.aestronglyMeasurable c
    (ae_of_all _ hb))).ae_eq ?_
  filter_upwards [coeFn_gaussianWeightL2 k f] with v hv
  rw [hv, Pi.mul_apply]
  ring

/-- The transport pairing of `m f` vanishes: `re ⟪Aₙ (m f), f⟫ = 0` (`m` real, the symbol
imaginary). -/
theorem re_inner_transportOp_gaussianWeightL2 (n : Fin 3 → ℤ) (k : ℝ)
    (f : GaussianVelocitySpace 3) :
    RCLike.re ⟪transportOp n ⟨gaussianWeightL2 k f,
      gaussianWeightL2_mem_transportOp_domain n k f⟩, f⟫_ℂ = 0 := by
  set u := transportOp n ⟨gaussianWeightL2 k f, gaussianWeightL2_mem_transportOp_domain n k f⟩
  have hint : Integrable fun v => ⟪(u : Vel 3 → ℂ) v, (f : Vel 3 → ℂ) v⟫_ℂ :=
    L2.integrable_inner u f
  rw [L2.inner_def, ← integral_re hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_transportOp n ⟨gaussianWeightL2 k f,
      gaussianWeightL2_mem_transportOp_domain n k f⟩,
    coeFn_gaussianWeightL2 k f] with v h1 h2
  change RCLike.re ⟪(u : Vel 3 → ℂ) v, (f : Vel 3 → ℂ) v⟫_ℂ = 0
  have h1' : (u : Vel 3 → ℂ) v = transportSymbol n v * (gaussianWeightL2 k f : Vel 3 → ℂ) v :=
    h1
  rw [h1', h2, RCLike.inner_apply]
  have e : (f : Vel 3 → ℂ) v * (starRingEnd ℂ) (transportSymbol n v *
      ((normalizedGaussianWeight k v : ℂ) * (f : Vel 3 → ℂ) v)) =
        (starRingEnd ℂ) (transportSymbol n v) *
          ((normalizedGaussianWeight k v * ‖(f : Vel 3 → ℂ) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.mul_conj']
    ring
  rw [e, RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.conj_re, re_transportSymbol,
    zero_mul]

/-- **The weak identity tested with `m f`**: for `f ∈ D(Lₙ)` with `m f ∈ D(T)`,
`re ⟪Lₙ f, m f⟫ = -re ⟪T (m f), T f⟫` (the transport pairing vanishes). -/
theorem re_inner_modeOperator_gaussianWeightL2 {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (n : Fin 3 → ℤ) (k : ℝ) (f : (modeOperator K n).domain)
    (hmf : gaussianWeightL2 k (f : GaussianVelocitySpace 3) ∈
      (coreCollisionDifferenceOp K).domain) :
    RCLike.re ⟪modeOperator K n f, gaussianWeightL2 k (f : GaussianVelocitySpace 3)⟫_ℂ =
      -RCLike.re ⟪coreCollisionDifferenceOp K ⟨_, hmf⟩,
        coreCollisionDifferenceOp K (modeOperatorFormElem f)⟫_ℂ := by
  let φ : modeTestSpace K n := ⟨gaussianWeightL2 k (f : GaussianVelocitySpace 3),
    Submodule.mem_inf.2 ⟨hmf, gaussianWeightL2_mem_transportOp_domain n k f⟩⟩
  have h1 := inner_modeOperator h (by norm_num) hs hγ hk f φ
  have h3 := re_inner_transportOp_gaussianWeightL2 n k (f : GaussianVelocitySpace 3)
  have h2 : RCLike.re ⟪modeOperator K n f, gaussianWeightL2 k (f : GaussianVelocitySpace 3)⟫_ℂ =
      RCLike.re ⟪(φ : GaussianVelocitySpace 3), modeOperator K n f⟫_ℂ := by
    rw [← inner_conj_symm, RCLike.conj_re]
  rw [h2, h1, _root_.map_sub, _root_.map_neg]
  change -RCLike.re ⟪coreCollisionDifferenceOp K ⟨_, hmf⟩, _⟫_ℂ - RCLike.re ⟪transportOp n
    ⟨gaussianWeightL2 k f, gaussianWeightL2_mem_transportOp_domain n k f⟩, _⟫_ℂ = _
  rw [h3, sub_zero]

/-! ### From Schwartz functions to the form domain -/

/-- Graph-norm convergence passes through `m`: if `φⱼ → f` in the graph norm of `T`, then
`T (m φⱼ) → T (m f)`. -/
theorem tendsto_coreCollisionDifferenceOp_gaussianWeightL2 {K : CollisionKernel 3} {k M : ℝ}
    (hM : ∀ f : (coreCollisionDifferenceOp K).domain,
      ∃ hf : gaussianWeightL2 k (f : GaussianVelocitySpace 3) ∈
          (coreCollisionDifferenceOp K).domain,
        ‖coreCollisionDifferenceOp K ⟨_, hf⟩‖ ^ 2 ≤
          M * (‖coreCollisionDifferenceOp K f‖ ^ 2 + ‖(f : GaussianVelocitySpace 3)‖ ^ 2))
    {f : (coreCollisionDifferenceOp K).domain}
    (hf : gaussianWeightL2 k (f : GaussianVelocitySpace 3) ∈ (coreCollisionDifferenceOp K).domain)
    {φ : ℕ → (coreCollisionDifferenceOp K).domain}
    (hmem : ∀ j, gaussianWeightL2 k (φ j : GaussianVelocitySpace 3) ∈
      (coreCollisionDifferenceOp K).domain)
    (hφ1 : Tendsto (fun j => (φ j : GaussianVelocitySpace 3)) atTop
      (𝓝 (f : GaussianVelocitySpace 3)))
    (hφ2 : Tendsto (fun j => coreCollisionDifferenceOp K (φ j)) atTop
      (𝓝 (coreCollisionDifferenceOp K f))) :
    Tendsto (fun j => coreCollisionDifferenceOp K ⟨_, hmem j⟩) atTop
      (𝓝 (coreCollisionDifferenceOp K ⟨_, hf⟩)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb (j : ℕ) : ‖coreCollisionDifferenceOp K ⟨_, hmem j⟩ -
      coreCollisionDifferenceOp K ⟨_, hf⟩‖ ^ 2 ≤
        M * (‖coreCollisionDifferenceOp K (φ j) - coreCollisionDifferenceOp K f‖ ^ 2 +
          ‖(φ j : GaussianVelocitySpace 3) - f‖ ^ 2) := by
    have hd := hM (φ j - f)
    obtain ⟨hd', hdb⟩ := hd
    have he : (⟨_, hmem j⟩ : (coreCollisionDifferenceOp K).domain) - ⟨_, hf⟩ = ⟨_, hd'⟩ := by
      ext1
      simp only [Submodule.coe_sub, _root_.map_sub]
    rw [← LinearPMap.map_sub, he]
    refine hdb.trans_eq ?_
    rw [LinearPMap.map_sub, Submodule.coe_sub]
  have hlim : Tendsto (fun j => M * (‖coreCollisionDifferenceOp K (φ j) -
      coreCollisionDifferenceOp K f‖ ^ 2 + ‖(φ j : GaussianVelocitySpace 3) - f‖ ^ 2))
      atTop (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hφ2).pow 2
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hφ1).pow 2
    have := (h1.add h2).const_mul M
    simpa using this
  have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => sq_nonneg _) hb
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- The weighted dissipation inequality passes from Schwartz functions to the form domain:
`M (-re ⟪T (m f), T f⟫ - re ⟪K f, m f⟫) ≤ ω ‖i f‖²`. -/
theorem form_le_of_schwartz {K : CollisionKernel 3} {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (χ : SpeedCutoff) (ε k ω : ℝ)
    (hschw : ∀ f : (coreCollisionDifferenceOp K).domain,
      (f : GaussianVelocitySpace 3) ∈ schwartzCore 3 →
      ∀ hf : gaussianWeightL2 k (f : GaussianVelocitySpace 3) ∈
        (coreCollisionDifferenceOp K).domain,
      gaussianWeightBound k * (-RCLike.re ⟪coreCollisionDifferenceOp K ⟨_, hf⟩,
          coreCollisionDifferenceOp K f⟫_ℂ -
        RCLike.re ⟪gaussianBoundedPart K χ ε f, gaussianWeightL2 k (f : GaussianVelocitySpace 3)⟫_ℂ)
        ≤ ω * ‖gaussianEmbedding 3 k f‖ ^ 2)
    (f : (coreCollisionDifferenceOp K).domain)
    (hf : gaussianWeightL2 k (f : GaussianVelocitySpace 3) ∈ (coreCollisionDifferenceOp K).domain) :
    gaussianWeightBound k * (-RCLike.re ⟪coreCollisionDifferenceOp K ⟨_, hf⟩,
        coreCollisionDifferenceOp K f⟫_ℂ -
      RCLike.re ⟪gaussianBoundedPart K χ ε f, gaussianWeightL2 k (f : GaussianVelocitySpace 3)⟫_ℂ)
      ≤ ω * ‖gaussianEmbedding 3 k f‖ ^ 2 := by
  have hst := exists_gaussianWeightL2_mem_domain h hs hs' hγ ha haπ hc hk hlow k
  obtain ⟨M, hM0, hM⟩ := hst
  have hseq := exists_seq_schwartz_tendsto K f
  obtain ⟨φ, hφS, hφ1, hφ2⟩ := hseq
  have hmem (j : ℕ) : gaussianWeightL2 k (φ j : GaussianVelocitySpace 3) ∈
      (coreCollisionDifferenceOp K).domain := (hM (φ j)).1
  -- `T (m φⱼ) → T (m f)`
  have hTm : Tendsto (fun j => coreCollisionDifferenceOp K ⟨_, hmem j⟩) atTop
      (𝓝 (coreCollisionDifferenceOp K ⟨_, hf⟩)) :=
    tendsto_coreCollisionDifferenceOp_gaussianWeightL2 hM hf hmem hφ1 hφ2
  have hK := ((gaussianBoundedPart K χ ε).continuous.tendsto _).comp hφ1
  have hm := ((gaussianWeightL2 k).continuous.tendsto _).comp hφ1
  have hi := ((gaussianEmbedding 3 k).continuous.tendsto _).comp hφ1
  have hre := RCLike.continuous_re (K := ℂ)
  have hlhs := ((((hre.tendsto _).comp (hTm.inner hφ2)).neg.sub
      ((hre.tendsto _).comp (hK.inner hm))).const_mul (gaussianWeightBound k)).sub
      (((hi.norm).pow 2).const_mul ω)
  refine sub_nonpos.1 (le_of_tendsto' hlhs fun j => sub_nonpos.2 ?_)
  exact hschw (φ j) (hφS j) (hmem j)

/-! ### Parseval and premise (D) -/

/-- Parseval's identity for inner products, `⟪f, g⟫ = Σₙ ⟪f̂(n), ĝ(n)⟫`. -/
theorem hasSum_inner_torusModeCoeff {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f g : Lp H 2 (volume : Measure (UnitAddTorus ι))) :
    HasSum (fun n => ⟪torusModeCoeff H n f, torusModeCoeff H n g⟫_ℂ) ⟪f, g⟫_ℂ := by
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp (d := ι) (H := H)).linearIsometryEquiv
  have h := lp.hasSum_inner (𝕜 := ℂ) (U f) (U g)
  rw [U.inner_map_map] at h
  have e (u : Lp H 2 (volume : Measure (UnitAddTorus ι))) (n : ι → ℤ) :
      torusModeCoeff H n u = (U u : ∀ n, H) n :=
    (torusModeCoeff_apply n u).trans
      (UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply u n).symm
  have he : (fun n => ⟪torusModeCoeff H n f, torusModeCoeff H n g⟫_ℂ) =
      fun n => ⟪(U f : ∀ n, H) n, (U g : ∀ n, H) n⟫_ℂ := funext fun n => by rw [e, e]
  rw [he]
  exact h

/-- **Premise (D) on one Fourier mode**: for `f ∈ D(Lₙ)`,
`re ⟪i (Lₙ f - K f), i f⟫ ≤ ω ‖i f‖²`, given the Schwartz inequality. -/
theorem re_inner_gaussianEmbedding_modeOperator_le_of_schwartz {K : CollisionKernel 3}
    {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (χ : SpeedCutoff) (ε k ω : ℝ)
    (hschw : ∀ f : (coreCollisionDifferenceOp K).domain,
      (f : GaussianVelocitySpace 3) ∈ schwartzCore 3 →
      ∀ hf : gaussianWeightL2 k (f : GaussianVelocitySpace 3) ∈
        (coreCollisionDifferenceOp K).domain,
      gaussianWeightBound k * (-RCLike.re ⟪coreCollisionDifferenceOp K ⟨_, hf⟩,
          coreCollisionDifferenceOp K f⟫_ℂ -
        RCLike.re ⟪gaussianBoundedPart K χ ε f, gaussianWeightL2 k (f : GaussianVelocitySpace 3)⟫_ℂ)
        ≤ ω * ‖gaussianEmbedding 3 k f‖ ^ 2)
    (n : Fin 3 → ℤ) (f : (modeOperator K n).domain) :
    RCLike.re ⟪gaussianEmbedding 3 k (modeOperator K n f - gaussianBoundedPart K χ ε f),
      gaussianEmbedding 3 k (f : GaussianVelocitySpace 3)⟫_ℂ ≤
        ω * ‖gaussianEmbedding 3 k (f : GaussianVelocitySpace 3)‖ ^ 2 := by
  have hst := exists_gaussianWeightL2_mem_domain h hs hs' hγ ha haπ hc hk hlow k
  obtain ⟨M, -, hM⟩ := hst
  have hmf := (hM (modeOperatorFormElem f)).1
  have hform := form_le_of_schwartz h hs hs' hγ ha haπ hc hk hlow χ ε k ω hschw
    (modeOperatorFormElem f) hmf
  have hmode := re_inner_modeOperator_gaussianWeightL2 h hs' hγ hk n k f hmf
  have hinner := inner_gaussianEmbedding k (modeOperator K n f - gaussianBoundedPart K χ ε f)
    (f : GaussianVelocitySpace 3)
  rw [hinner, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    inner_sub_left, _root_.map_sub, hmode]
  exact hform

/-- **Premise (D) of `Spectral/DMS/Enlargement` from the Schwartz inequality**: for every `g` in
the domain of the Gaussian generator `l` (weak mode realization),
`re ⟪i (l g - K_{δ,ε} g), i g⟫_𝓔 ≤ ω ‖i g‖²_𝓔`, mode by mode and by Parseval. -/
theorem re_inner_gaussianPhaseEmbedding_le_of_schwartz {K : CollisionKernel 3} {γ s a c : ℝ}
    {C : ℝ≥0} (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
    (hSgen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (χ : SpeedCutoff) (ε : ℝ) (k : ℝ≥0) (ω : ℝ)
    (hschw : ∀ f : (coreCollisionDifferenceOp K).domain,
      (f : GaussianVelocitySpace 3) ∈ schwartzCore 3 →
      ∀ hf : gaussianWeightL2 k (f : GaussianVelocitySpace 3) ∈
        (coreCollisionDifferenceOp K).domain,
      gaussianWeightBound k * (-RCLike.re ⟪coreCollisionDifferenceOp K ⟨_, hf⟩,
          coreCollisionDifferenceOp K f⟫_ℂ -
        RCLike.re ⟪gaussianBoundedPart K χ ε f, gaussianWeightL2 k (f : GaussianVelocitySpace 3)⟫_ℂ)
        ≤ ω * ‖gaussianEmbedding 3 k f‖ ^ 2)
    (g : (phaseSemigroup S hS).generator.domain) :
    RCLike.re ⟪gaussianPhaseEmbedding 3 k ((phaseSemigroup S hS).generator g -
      gaussianPhaseBoundedPart K χ ε g), gaussianPhaseEmbedding 3 k g⟫_ℂ ≤
        ω * ‖gaussianPhaseEmbedding 3 k g‖ ^ 2 := by
  have hP := hasSum_inner_torusModeCoeff
    (gaussianPhaseEmbedding 3 k ((phaseSemigroup S hS).generator g -
      gaussianPhaseBoundedPart K χ ε g)) (gaussianPhaseEmbedding 3 k g)
  have hPre := Complex.reCLM.hasSum hP
  have hN := (hasSum_sq_norm_torusModeCoeff (gaussianPhaseEmbedding 3 k g)).mul_left ω
  refine hasSum_le (fun n => ?_) hPre hN
  have hgen := torusModeCoeff_phaseSemigroup_generator S hSgen hS g n
  refine hgen.elim fun hn hl => ?_
  have hY : torusModeCoeff (WeightedVelocitySpace 3 k) n (gaussianPhaseEmbedding 3 k g) =
      gaussianEmbedding 3 k (torusModeCoeff (GaussianVelocitySpace 3) n g) :=
    torusModeCoeff_compLpL (gaussianEmbedding 3 k) n _
  have hX : torusModeCoeff (WeightedVelocitySpace 3 k) n
      (gaussianPhaseEmbedding 3 k ((phaseSemigroup S hS).generator g -
        gaussianPhaseBoundedPart K χ ε g)) =
      gaussianEmbedding 3 k (modeOperator K n ⟨_, hn⟩ -
        gaussianBoundedPart K χ ε (torusModeCoeff (GaussianVelocitySpace 3) n g)) := by
    have h1 := torusModeCoeff_compLpL (gaussianEmbedding 3 k) n
      ((phaseSemigroup S hS).generator g - gaussianPhaseBoundedPart K χ ε g)
    have h2 := torusModeCoeff_compLpL (gaussianBoundedPart K χ ε) n (g : GaussianPhaseSpace 3)
    refine h1.trans (congrArg (gaussianEmbedding 3 k) ?_)
    refine (_root_.map_sub _ _ _).trans ?_
    exact congrArg₂ (· - ·) hl h2
  have hmode := re_inner_gaussianEmbedding_modeOperator_le_of_schwartz h hs hs' hγ ha haπ hc hk
    hlow χ ε k ω hschw n ⟨_, hn⟩
  have e1 := congrArg₂ (fun a b => Complex.re ⟪a, b⟫_ℂ) hX hY
  have e2 := congrArg (fun a => ω * ‖a‖ ^ 2) hY
  exact (le_of_eq e1).trans (hmode.trans (le_of_eq e2.symm))

end KineticTheory.Boltzmann.AMSY
