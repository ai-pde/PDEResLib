import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.MacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Absorption
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.SchwartzProjection

/-!
# Null space and spectral gap of the linearized operator

AMSY §4.1: `Ker L(µ) = span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`, and `L(µ)` has a spectral gap
on the orthogonal complement (AMSY §1, the coercivity estimate quoted from [4, 9, 16]).

The gap comes from the weighted coercivity of Mouhot–Strain (B2, library
`exists_weightedVelocityEnergy_sub_macroProj_le_dirichletForm`), which needs the microscopic
part in `L²(⟨v⟩^{γ+2s})`. Schwartz functions satisfy this premise. The form domain of
`L(µ)` is the closure of the Schwartz functions in the energy norm (`LinearizedOperator`), and
Fatou's lemma carries the weighted bound to every element of it, with no premise. On the real
and imaginary parts the complex form and projection reduce to the real ones of the library.

## Hypotheses

`d = 3`; the kinetic factor `|z|^γ` off the diagonal; the angular tail bound of order `2s`; the
local lower bound `c θ^{-1-2s} ≤ sin θ b(cos θ)` on `(0, a]`; `0 < s < 1` and `γ + 2s ≥ 0`.
AMSY's (1.3) with `0 < γ ≤ 1` implies all of them.

## Main results

* `exists_weighted_spectralGap`: `∫ ⟨v⟩^{γ+2s} |g - Π g|² ≤ D' · ¼ ∫ |Δg|²` on the form domain;
* `exists_spectralGap`: `λ ‖g - Π g‖² ≤ -⟪L(µ) g, g⟫` on the domain of `L(µ)`;
* `linearizedOperator_eq_zero_iff`, `macroSubspace_le_linearizedOperator_domain`: the null space
  of `L(µ)` is `span{Φᵢ}`.
-/

open MeasureTheory Metric Filter Set PDEResLib LinearPMap Complex
open scoped ENNReal NNReal SchwartzMap InnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-! ### Real and imaginary parts of the collision difference -/

/-- `(collisionDifference g x).re` equals `linearizedDifference (fun v => (g v).re) x`. -/
theorem re_collisionDifference (g : Vel d → ℂ) (x : Z) :
    (collisionDifference g x).re = linearizedDifference (fun v => (g v).re) x := by
  simp only [collisionDifference, pairDifference, linearizedDifference, perturbationTest,
    collisionPair, Prod.swap, sub_re, add_re, re_ofReal_mul]

/-- `(collisionDifference g x).im` equals `linearizedDifference (fun v => (g v).im) x`. -/
theorem im_collisionDifference (g : Vel d → ℂ) (x : Z) :
    (collisionDifference g x).im = linearizedDifference (fun v => (g v).im) x := by
  simp only [collisionDifference, pairDifference, linearizedDifference, perturbationTest,
    collisionPair, Prod.swap, sub_im, add_im, im_ofReal_mul]

/-- `‖collisionDifference g x‖ₑ ^ 2` equals `ENNReal.ofReal (linearizedDifference (fun v => (g
v).re) x ^ 2) + ENNReal.ofReal (linearizedDifference (fun v => (g v).im) x ^ 2)`. -/
theorem enorm_collisionDifference_sq (g : Vel d → ℂ) (x : Z) :
    ‖collisionDifference g x‖ₑ ^ 2 =
      ENNReal.ofReal (linearizedDifference (fun v => (g v).re) x ^ 2) +
        ENNReal.ofReal (linearizedDifference (fun v => (g v).im) x ^ 2) := by
  rw [← re_collisionDifference, ← im_collisionDifference,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  ring_nf

/-- The complex form is the sum of the real Dirichlet forms of the real and imaginary parts. -/
theorem complexDirichletForm_eq (K : CollisionKernel d) {g : Vel d → ℂ} (hg : Measurable g) :
    complexDirichletForm K g = linearizedDirichletForm K (fun v => (g v).re) +
      linearizedDirichletForm K (fun v => (g v).im) := by
  have hm : Measurable fun x : Z =>
      ENNReal.ofReal (linearizedDifference (fun v => (g v).re) x ^ 2) := by
    have he : (fun x : Z => ENNReal.ofReal (linearizedDifference (fun v => (g v).re) x ^ 2)) =
        fun x => ENNReal.ofReal ((collisionDifference g x).re ^ 2) := by
      funext x
      rw [re_collisionDifference]
    rw [he]
    exact ((Complex.measurable_re.comp (measurable_pairDifference
      measurable_sqrt_stdMaxwellian hg)).pow_const 2).ennreal_ofReal
  unfold complexDirichletForm linearizedDirichletForm
  simp_rw [enorm_collisionDifference_sq]
  rw [lintegral_add_left hm, mul_add]

/-- `complexDirichletForm K g` equals `complexDirichletForm K h`. -/
theorem complexDirichletForm_congr_ae (K : CollisionKernel d) {g h : Vel d → ℂ}
    (he : g =ᵐ[volume] h) : complexDirichletForm K g = complexDirichletForm K h := by
  unfold complexDirichletForm
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pairDifference_congr K _ he] with x hx
  rw [collisionDifference, hx]
  rfl

/-! ### The microscopic part pointwise -/

/-- For almost every `v` with respect to `volume`, `‖((g - macroProjL2 g : GaussianVelocitySpace
d) : Vel d → ℂ) v‖ₑ ^ 2` equals `ENNReal.ofReal (((g v).re - macroProj 0 1 (fun w => (g w).re) v)
^ 2) + ENNReal.ofReal (((g v).im - macroProj 0 1 (fun w => (g w).im) v) ^ 2)`. -/
private theorem enorm_sub_macroProjL2_sq (g : GaussianVelocitySpace d) :
    ∀ᵐ v ∂volume, ‖((g - macroProjL2 g : GaussianVelocitySpace d) : Vel d → ℂ) v‖ₑ ^ 2 =
      ENNReal.ofReal (((g v).re - macroProj 0 1 (fun w => (g w).re) v) ^ 2) +
        ENNReal.ofReal (((g v).im - macroProj 0 1 (fun w => (g w).im) v) ^ 2) := by
  filter_upwards [Lp.coeFn_sub g (macroProjL2 g), coeFn_macroProjL2 g] with v h1 h2
  rw [h1, Pi.sub_apply, h2, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, sub_im, add_im, mul_im]
  ring_nf

/-- `macroProj 0 1 f` equals `macroProj 0 1 g`. -/
private theorem macroProj_congr_ae {f g : Vel d → ℝ} (h : f =ᵐ[volume] g) :
    macroProj 0 1 f = macroProj 0 1 g := by
  funext v
  unfold macroProj
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with w hw
  rw [hw]

/-! ### The gap on the Schwartz core -/

/-- B2 on the real and imaginary parts of a complex Schwartz function. -/
theorem exists_weighted_gap_schwartz {K : CollisionKernel 3} {γ s a c : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ φ : 𝓢(Vel 3, ℂ),
      ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) *
        ‖((φ.toLp 2 volume - macroProjL2 (φ.toLp 2 volume) : GaussianVelocitySpace 3) :
          Vel 3 → ℂ) v‖ₑ ^ 2 ≤ D * complexDirichletForm K φ := by
  obtain ⟨D, hD, hgap⟩ := exists_weightedVelocityEnergy_sub_macroProj_le_dirichletForm
    (by linarith) hs.le ha haπ hc hk hlow
  refine ⟨D, hD, fun φ => ?_⟩
  set p := γ + 2 * s
  set g := φ.toLp 2 volume
  let r : 𝓢(Vel 3, ℝ) := φ.postcompCLM Complex.reCLM
  let i : 𝓢(Vel 3, ℝ) := φ.postcompCLM Complex.imCLM
  have hr (v : Vel 3) : r v = (φ v).re := rfl
  have hi (v : Vel 3) : i v = (φ v).im := rfl
  have hg : (g : Vel 3 → ℂ) =ᵐ[volume] φ := φ.coeFn_toLp 2 volume
  have hPr : macroProj 0 1 (fun w => (g w).re) = macroProj 0 1 r :=
    macroProj_congr_ae (hg.mono fun v hv => by simp only [hv, hr])
  have hPi : macroProj 0 1 (fun w => (g w).im) = macroProj 0 1 i :=
    macroProj_congr_ae (hg.mono fun v hv => by simp only [hv, hi])
  have hwr := hgap r.continuous.measurable (r.memLp 2 volume)
    (memLp_bracket_rpow_mul_sub_macroProj (p / 2) r)
  have hwi := hgap i.continuous.measurable (i.memLp 2 volume)
    (memLp_bracket_rpow_mul_sub_macroProj (p / 2) i)
  have hmeasP (f : Vel 3 → ℝ) : Measurable (macroProj 0 1 f) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (continuous_macroBasis j).measurable
  have hm : Measurable fun v : Vel 3 =>
      ENNReal.ofReal (bracket v ^ p * (r v - macroProj 0 1 r v) ^ 2) :=
    ((continuous_bracket_rpow p).measurable.mul
      ((r.continuous.measurable.sub (hmeasP _)).pow_const 2)).ennreal_ofReal
  calc ∫⁻ v, ENNReal.ofReal (bracket v ^ p) *
        ‖((g - macroProjL2 g : GaussianVelocitySpace 3) : Vel 3 → ℂ) v‖ₑ ^ 2
      = ∫⁻ v, (ENNReal.ofReal (bracket v ^ p * (r v - macroProj 0 1 r v) ^ 2) +
          ENNReal.ofReal (bracket v ^ p * (i v - macroProj 0 1 i v) ^ 2)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [enorm_sub_macroProjL2_sq g, hg] with v h1 h2
        rw [h1, hPr, hPi, h2, ← hr, ← hi, mul_add,
          ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
          ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
    _ = weightedVelocityEnergy p (fun v => r v - macroProj 0 1 r v) +
        weightedVelocityEnergy p (fun v => i v - macroProj 0 1 i v) := by
        rw [lintegral_add_left hm]
        rfl
    _ ≤ D * linearizedDirichletForm K r + D * linearizedDirichletForm K i := add_le_add hwr hwi
    _ = D * complexDirichletForm K φ := by
        rw [← mul_add, complexDirichletForm_eq K φ.continuous.measurable]
        rfl

/-! ### The gap on the form domain -/

/-- **Weighted spectral gap** on the form domain of `L(µ)`, with the moment gain
`⟨v⟩^{γ+2s}` of the coercivity estimate in AMSY §1. No moment premise is needed: the bound
passes from the Schwartz core to its closure by Fatou's lemma. The angular tail bound is not
needed here; it only makes the Schwartz core part of the domain. -/
theorem exists_weighted_spectralGap {K : CollisionKernel 3} {γ s a c : ℝ}
    (hs : 0 < s) (hs' : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : (coreCollisionDifferenceOp K).domain,
      ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) *
        ‖(((g : GaussianVelocitySpace 3) - macroProjL2 g : GaussianVelocitySpace 3) :
          Vel 3 → ℂ) v‖ₑ ^ 2 ≤
        D * complexDirichletForm K ((g : GaussianVelocitySpace 3) : Vel 3 → ℂ) := by
  obtain ⟨D, hD, hφ⟩ := exists_weighted_gap_schwartz hs hs' hγ ha haπ hc hk hlow
  refine ⟨D, hD, fun g => ?_⟩
  set p := γ + 2 * s
  let T₀ := (collisionDifferenceOp K).domRestrict (schwartzCore 3)
  have hcl := isClosable_domRestrict_schwartzCore K
  -- approximate `(g, T g)` from the graph of `T₀`
  have hmem : ((g : GaussianVelocitySpace 3), coreCollisionDifferenceOp K g) ∈
      _root_.closure (T₀.graph : Set (GaussianVelocitySpace 3 × Lp ℂ 2 K.collisionMeasure)) := by
    have h1 : ((g : GaussianVelocitySpace 3), coreCollisionDifferenceOp K g) ∈ T₀.closure.graph :=
      (coreCollisionDifferenceOp K).mem_graph g
    rw [← hcl.graph_closure_eq_closure_graph] at h1
    exact h1
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose y hy using fun n => (T₀.mem_graph_iff).1 (hu n)
  -- energy and microscopic parts along the sequence
  have hE (n : ℕ) : ∫⁻ v, ENNReal.ofReal (bracket v ^ p) *
      ‖((((u n).1 : GaussianVelocitySpace 3) - macroProjL2 (u n).1 :
        GaussianVelocitySpace 3) : Vel 3 → ℂ) v‖ₑ ^ 2 ≤ D * ‖(u n).2‖ₑ ^ 2 := by
    obtain ⟨φ, hφe⟩ := mem_schwartzCore.1 (Submodule.mem_inf.1 (y n).2).1
    have hyn : (y n : GaussianVelocitySpace 3) = (u n).1 := (hy n).1
    have hT : T₀ (y n) = collisionDifferenceOp K ⟨y n, (Submodule.mem_inf.1 (y n).2).2⟩ :=
      domRestrict_apply rfl
    rw [← (hy n).2, hT, enorm_collisionDifferenceOp_sq, ← hyn]
    have hφ' := hφ φ
    rw [hφe] at hφ'
    refine hφ'.trans_eq ?_
    congr 1
    exact complexDirichletForm_congr_ae K (by rw [← hφe]; exact (φ.coeFn_toLp 2 volume).symm)
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 (g : GaussianVelocitySpace 3)) :=
    ((continuous_fst.tendsto _).comp hlim)
  have h2 : Tendsto (fun n => ‖(u n).2‖ₑ ^ 2) atTop
      (𝓝 (complexDirichletForm K ((g : GaussianVelocitySpace 3) : Vel 3 → ℂ))) := by
    rw [← enorm_coreCollisionDifferenceOp_sq]
    exact (ENNReal.continuous_pow 2).tendsto _ |>.comp
      ((continuous_enorm.tendsto _).comp ((continuous_snd.tendsto _).comp hlim))
  let Q : GaussianVelocitySpace 3 →L[ℂ] GaussianVelocitySpace 3 := 1 - macroProjL2
  have hQ : Tendsto (fun n => Q (u n).1) atTop (𝓝 (Q g)) := (Q.continuous.tendsto _).comp h1
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae
  let F (k : ℕ) (v : Vel 3) : ℝ≥0∞ :=
    ENNReal.ofReal (bracket v ^ p) * ‖(Q (u (ns k)).1 : Vel 3 → ℂ) v‖ₑ ^ 2
  have hFm (k : ℕ) : AEMeasurable (F k) volume :=
    ((continuous_bracket_rpow p).measurable.ennreal_ofReal.mul
      ((Lp.stronglyMeasurable _).measurable.enorm.pow_const 2)).aemeasurable
  have hlimF : ∀ᵐ v ∂volume, Tendsto (fun k => F k v) atTop
      (𝓝 (ENNReal.ofReal (bracket v ^ p) * ‖(Q g : Vel 3 → ℂ) v‖ₑ ^ 2)) := by
    filter_upwards [hae] with v hv
    exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_pow 2).tendsto _ |>.comp
      ((continuous_enorm.tendsto _).comp hv)) (Or.inr ENNReal.ofReal_ne_top)
  have hQg : Q g = (g : GaussianVelocitySpace 3) - macroProjL2 g := rfl
  have hQu (n : ℕ) : Q (u n).1 = (u n).1 - macroProjL2 (u n).1 := rfl
  calc ∫⁻ v, ENNReal.ofReal (bracket v ^ p) *
        ‖(((g : GaussianVelocitySpace 3) - macroProjL2 g : GaussianVelocitySpace 3) :
          Vel 3 → ℂ) v‖ₑ ^ 2
      = ∫⁻ v, liminf (fun k => F k v) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlimF] with v hv
        rw [hv.liminf_eq, hQg]
    _ ≤ liminf (fun k => ∫⁻ v, F k v) atTop := lintegral_liminf_le' hFm
    _ ≤ liminf (fun k => D * ‖(u (ns k)).2‖ₑ ^ 2) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
        simp only [F, hQu]
        exact hE (ns k)
    _ = D * complexDirichletForm K ((g : GaussianVelocitySpace 3) : Vel 3 → ℂ) :=
        (ENNReal.Tendsto.const_mul (h2.comp hns.tendsto_atTop) (Or.inr hD)).liminf_eq

/-! ### The null space -/

/-- If `0 < d`, then `linearizedDifference (macroBasis 0 1 i) x` vanishes. -/
private theorem linearizedDifference_macroBasis (hd : 0 < d) (i : HydroIdx d) (x : Z) :
    linearizedDifference (macroBasis 0 1 i) x = 0 := by
  rw [← macroProj_macroBasis one_pos hd i]
  exact linearizedDifference_macroProj_eq_zero _ x

/-- The basis functions lie in the Schwartz core. -/
theorem macroBasisL2_mem_schwartzCore (i : HydroIdx d) : macroBasisL2 i ∈ schwartzCore d := by
  refine ⟨(macroBasisSchwartz i).postcompCLM Complex.ofRealCLM, ?_⟩
  change SchwartzMap.toLp _ 2 volume = _
  refine Lp.ext ?_
  filter_upwards [SchwartzMap.coeFn_toLp ((macroBasisSchwartz i).postcompCLM Complex.ofRealCLM)
    2 volume, coeFn_macroBasisL2 i] with v h1 h2
  rw [h1, h2, SchwartzMap.postcompCLM_apply, macroBasisSchwartz_apply]
  rfl

/-- The null space lies in the form domain, and `T` vanishes on it. -/
theorem exists_coreCollisionDifferenceOp_eq_zero {K : CollisionKernel d} {s γ : ℝ}
    {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) {w : GaussianVelocitySpace d}
    (hw : w ∈ macroSubspace d) :
    ∃ hw' : w ∈ (coreCollisionDifferenceOp K).domain,
      coreCollisionDifferenceOp K ⟨w, hw'⟩ = 0 := by
  have hdom := schwartzCore_le_coreCollisionDifferenceOp_domain h hd hs hγ hk
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    have hmem := hdom (macroBasisL2_mem_schwartzCore i)
    refine ⟨hmem, ?_⟩
    have hle := coreCollisionDifferenceOp_le K
    rw [hle.2 (y := ⟨_, hle.1 hmem⟩) rfl]
    refine Lp.ext ?_
    filter_upwards [coeFn_collisionDifferenceOp K ⟨_, hle.1 hmem⟩,
      ae_pairDifference_congr K (fun v => Real.sqrt (stdMaxwellian d v))
        (coeFn_macroBasisL2 i), Lp.coeFn_zero ℂ 2 K.collisionMeasure] with x h1 h2 h3
    rw [h1, h3, Pi.zero_apply]
    change (1 / 2 : ℂ) * collisionDifference _ x = 0
    have hz : collisionDifference (fun v => (macroBasis 0 1 i v : ℂ)) x = 0 := by
      apply Complex.ext
      · rw [re_collisionDifference]
        simp only [ofReal_re]
        exact linearizedDifference_macroBasis (by omega) i x
      · rw [im_collisionDifference]
        simp only [ofReal_im]
        simp [linearizedDifference, perturbationTest]
    rw [collisionDifference, h2, ← collisionDifference, hz, mul_zero]
  | zero => exact ⟨Submodule.zero_mem _, LinearPMap.map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx', hx0⟩ := hx
    obtain ⟨hy', hy0⟩ := hy
    refine ⟨Submodule.add_mem _ hx' hy', ?_⟩
    have := map_add (coreCollisionDifferenceOp K) ⟨x, hx'⟩ ⟨y, hy'⟩
    rw [hx0, hy0, add_zero] at this
    exact this
  | smul c x _ hx =>
    obtain ⟨hx', hx0⟩ := hx
    refine ⟨Submodule.smul_mem _ c hx', ?_⟩
    have := map_smul (coreCollisionDifferenceOp K) c ⟨x, hx'⟩
    rw [hx0, smul_zero] at this
    exact this

end KineticTheory.Boltzmann.AMSY
