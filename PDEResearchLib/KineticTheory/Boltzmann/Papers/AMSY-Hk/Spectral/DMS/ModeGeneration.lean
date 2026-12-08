import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.ModeOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.CutoffStability
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.FormCore
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.LumerPhillips
import PDEResearchLib.Toolkit.FunctionalAnalysis.Duality.DualityExistence

/-!
# Generation for the Fourier modes of `L(µ) - v · ∇ₓ`

The weak mode operator `Lₙ = L(µ) - 2πi (v · n)` (`ModeOperator`) generates a contraction
semigroup on the Gaussian velocity space, for the whole parameter range of AMSY:

* **range** (`exists_sub_modeOperator_eq`): `1 - Lₙ` is onto. The weak solution comes from Lions'
  projection lemma on the form domain (the graph of `T`, a Hilbert space), with the
  Schwartz-dense test space `D(T) ∩ D(Aₙ)`; the transport term has zero real part, so the form
  `⟪φ, φ⟫ + ⟪T φ, T φ⟫ + ⟪Aₙ φ, φ⟫` is coercive on test functions. This replaces the viscosity
  argument of AMSY Prop. 4.3.
* **dissipation** (`re_inner_modeOperator_self`): `re ⟪Lₙ f, f⟫ = -‖T f‖²`. The weak identity
  holds for test functions only; it reaches `f ∈ D(Lₙ)` through the velocity cutoffs `χ_k f`,
  which are test functions (`exists_cutoffL2_mem_domain`) with vanishing transport pairing, and
  converge to `f` with `‖T (χ_k f)‖` bounded. This is the uniqueness of weak solutions of
  `λ u - Lₙ u = g` that AMSY Prop. 4.3 (footnote 1) uses (audit issue I5).
* **generation** (`exists_modeSemigroup`): Lumer–Phillips.

## Hypotheses

The angular tail bound of order `2s`, `0 < s < 1`, `γ + 2s ≥ 0`, the kinetic factor `r^γ` and the
local lower bound near grazing. AMSY's (1.3) (`b(cos θ) sin θ ∼ θ^{-1-2s}`, `0 < γ ≤ 1`,
`0 < s < 1`) implies them. An earlier version assumed `γ + 2s ≥ 1` for the dissipation; the
cutoff argument removes it.

## Main results

* `cutoffL2_mem_transportOp_domain`, `re_inner_transportOp_cutoffL2`: cutoffs are transport
  test functions with vanishing transport pairing;
* `exists_sub_modeOperator_eq`: `1 - Lₙ` is onto;
* `re_inner_modeOperator_self`: `re ⟪Lₙ f, f⟫ = -‖T f‖²`;
* `exists_modeSemigroup`: `Lₙ` generates a contraction semigroup.
-/

open MeasureTheory Filter Set PDEResLib LinearPMap Complex
open scoped ENNReal NNReal SchwartzMap InnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### The transport pairing of a cutoff -/

/-- A velocity cutoff of any `f ∈ L²` lies in the transport domain: `⟪n, v⟫ χ_k(v)` is continuous
with compact support. -/
theorem cutoffL2_mem_transportOp_domain (n : Fin 3 → ℤ) (R : ℕ) (f : GaussianVelocitySpace 3) :
    cutoffL2 R f ∈ (transportOp n).domain := by
  rw [mem_transportOp_domain_iff]
  have hcont : Continuous fun v => transportSymbol n v * (Landau.cutoff R v : ℂ) :=
    (continuous_transportSymbol n).mul
      (Complex.continuous_ofReal.comp (Landau.contDiff_cutoff R).continuous)
  obtain ⟨c, hb⟩ := hcont.bounded_above_of_compact_support
    (((Landau.hasCompactSupport_cutoff R).comp_left Complex.ofReal_zero).mul_left)
  refine ((Lp.memLp f).mul (memLp_top_of_bound hcont.aestronglyMeasurable c
    (ae_of_all _ hb))).ae_eq ?_
  filter_upwards [coeFn_cutoffL2 R f] with v hv
  rw [hv, Pi.mul_apply]
  ring

/-- The transport pairing of a real cutoff vanishes: `re ⟪Aₙ (χ_k f), f⟫ = 0`, since `Aₙ` is
multiplication by an imaginary symbol and `χ_k` is real. -/
theorem re_inner_transportOp_cutoffL2 (n : Fin 3 → ℤ) (R : ℕ) (f : GaussianVelocitySpace 3) :
    RCLike.re ⟪transportOp n ⟨cutoffL2 R f, cutoffL2_mem_transportOp_domain n R f⟩, f⟫_ℂ = 0 := by
  set u := transportOp n ⟨cutoffL2 R f, cutoffL2_mem_transportOp_domain n R f⟩
  have hint : Integrable fun v => ⟪(u : Vel 3 → ℂ) v, (f : Vel 3 → ℂ) v⟫_ℂ :=
    L2.integrable_inner u f
  rw [L2.inner_def, ← integral_re hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_transportOp n ⟨cutoffL2 R f, cutoffL2_mem_transportOp_domain n R f⟩,
    coeFn_cutoffL2 R f] with v h1 h2
  change RCLike.re ⟪(u : Vel 3 → ℂ) v, (f : Vel 3 → ℂ) v⟫_ℂ = 0
  have h1' : (u : Vel 3 → ℂ) v = transportSymbol n v * (cutoffL2 R f : Vel 3 → ℂ) v := h1
  rw [h1', h2, RCLike.inner_apply]
  have e : (f : Vel 3 → ℂ) v * (starRingEnd ℂ) (transportSymbol n v *
      ((Landau.cutoff R v : ℂ) * (f : Vel 3 → ℂ) v)) =
        (starRingEnd ℂ) (transportSymbol n v) *
          ((Landau.cutoff R v * ‖(f : Vel 3 → ℂ) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.mul_conj']
    ring
  rw [e, RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.conj_re, re_transportSymbol,
    zero_mul]

/-! ### Dissipation -/

/-- **Dissipation** `re ⟪Lₙ f, f⟫ = -‖T f‖²`, for the full parameter range of AMSY. The weak
identity is tested against the cutoffs `χ_k f`, which lie in `D(T)` (`exists_cutoffL2_mem_domain`)
and in `D(Aₙ)`, with vanishing transport pairing; as `k → ∞`, `χ_k f → f` in `L²` with
`‖T (χ_k f)‖` bounded, so `⟪T (χ_k f), T f⟫ → ‖T f‖²`
(`LinearPMap.tendsto_inner_apply_of_tendsto`). -/
theorem re_inner_modeOperator_self {K : CollisionKernel 3} {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Fin 3 → ℤ) (f : (modeOperator K n).domain) :
    RCLike.re ⟪modeOperator K n f, (f : GaussianVelocitySpace 3)⟫_ℂ =
      -‖coreCollisionDifferenceOp K (modeOperatorFormElem f)‖ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_cutoffL2_mem_domain h hs hs' hγ ha haπ hc hk hlow
  choose hdom hbd using fun k : ℕ => hM k (modeOperatorFormElem f)
  have hW (k : ℕ) : cutoffL2 k (f : GaussianVelocitySpace 3) ∈ modeTestSpace K n :=
    ⟨hdom k, cutoffL2_mem_transportOp_domain n k f⟩
  have hid (k : ℕ) : RCLike.re ⟪cutoffL2 k (f : GaussianVelocitySpace 3),
      modeOperator K n f⟫_ℂ = -RCLike.re ⟪coreCollisionDifferenceOp K ⟨_, hdom k⟩,
        coreCollisionDifferenceOp K (modeOperatorFormElem f)⟫_ℂ := by
    have e := inner_modeOperator h (by norm_num) hs' hγ hk f ⟨_, hW k⟩
    have e2 := re_inner_transportOp_cutoffL2 n k (f : GaussianVelocitySpace 3)
    change RCLike.re ⟪((⟨_, hW k⟩ : modeTestSpace K n) : GaussianVelocitySpace 3),
      modeOperator K n f⟫_ℂ = _
    rw [e, _root_.map_sub, _root_.map_neg]
    change -_ - RCLike.re ⟪transportOp n ⟨cutoffL2 k (f : GaussianVelocitySpace 3),
      cutoffL2_mem_transportOp_domain n k f⟩, (f : GaussianVelocitySpace 3)⟫_ℂ = _
    rw [e2, sub_zero]
    rfl
  have hconv := tendsto_cutoffL2 (f : GaussianVelocitySpace 3)
  have hL : Tendsto (fun k : ℕ => RCLike.re ⟪cutoffL2 k (f : GaussianVelocitySpace 3),
      modeOperator K n f⟫_ℂ) atTop
      (𝓝 (RCLike.re ⟪(f : GaussianVelocitySpace 3), modeOperator K n f⟫_ℂ)) :=
    (RCLike.continuous_re.tendsto _).comp (hconv.inner tendsto_const_nhds)
  have hbound (k : ℕ) : ‖coreCollisionDifferenceOp K ⟨_, hdom k⟩‖ ≤
      Real.sqrt (M * (‖coreCollisionDifferenceOp K (modeOperatorFormElem f)‖ ^ 2 +
        ‖(f : GaussianVelocitySpace 3)‖ ^ 2)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (hbd k))
  have hweak := LinearPMap.tendsto_inner_apply_of_tendsto
    (dense_coreCollisionDifferenceOp_domain h (by norm_num) hs' hγ hk)
    (isClosed_coreCollisionDifferenceOp K) (x := fun k => ⟨_, hdom k⟩)
    (y := modeOperatorFormElem f) hconv hbound (modeOperatorFormElem f)
  have hR' : Tendsto (fun k : ℕ => -RCLike.re ⟪coreCollisionDifferenceOp K ⟨_, hdom k⟩,
      coreCollisionDifferenceOp K (modeOperatorFormElem f)⟫_ℂ) atTop
      (𝓝 (-‖coreCollisionDifferenceOp K (modeOperatorFormElem f)‖ ^ 2)) := by
    have := ((RCLike.continuous_re.tendsto _).comp hweak).neg
    rwa [Function.comp_def, inner_self_eq_norm_sq] at this
  have hlimEq := tendsto_nhds_unique hL (hR'.congr fun k => (hid k).symm)
  rw [← hlimEq, ← inner_conj_symm, RCLike.conj_re]

/-! ### Range: Lions' projection lemma -/

section Lions

variable (K : CollisionKernel 3) (n : Fin 3 → ℤ)

/-- The pair space `L²(ℝ³) × L²(µ_B)` containing the graph of `T`. -/
private abbrev GraphPairSpace := WithLp 2 (GaussianVelocitySpace 3 × Lp ℂ 2 K.collisionMeasure)

/-- The graph of `T`, a closed subspace: the form domain with its graph norm. -/
private def graphSpace : Submodule ℂ (GraphPairSpace K) :=
  (coreCollisionDifferenceOp K).graph.comap
    (WithLp.linearEquiv 2 ℂ (GaussianVelocitySpace 3 × Lp ℂ 2 K.collisionMeasure)).toLinearMap

/-- `graphSpace K` is complete. -/
private instance : CompleteSpace (graphSpace K) :=
  ((isClosed_coreCollisionDifferenceOp K).preimage
    (WithLp.prod_continuous_ofLp 2 (GaussianVelocitySpace 3)
      (Lp ℂ 2 K.collisionMeasure))).completeSpace_coe

/-- The test map `φ ↦ (φ + Aₙ φ, T φ)` of Lions' lemma. -/
private def lionsTestMap : modeTestSpace K n →ₗ[ℂ] GraphPairSpace K :=
  (WithLp.linearEquiv 2 ℂ (GaussianVelocitySpace 3 × Lp ℂ 2 K.collisionMeasure)).symm.toLinearMap
    ∘ₗ (((modeTestSpace K n).subtype +
      (transportOp n).toFun ∘ₗ Submodule.inclusion inf_le_right).prod
      ((coreCollisionDifferenceOp K).toFun ∘ₗ Submodule.inclusion inf_le_left))

/-- `(WithLp.ofLp (lionsTestMap K n φ)).1` equals `(φ : GaussianVelocitySpace 3) + transportOp n
⟨φ, (Submodule.mem_inf.1 φ.2).2⟩`. -/
private theorem lionsTestMap_fst (φ : modeTestSpace K n) :
    (WithLp.ofLp (lionsTestMap K n φ)).1 =
      (φ : GaussianVelocitySpace 3) + transportOp n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩ :=
  rfl

/-- `(WithLp.ofLp (lionsTestMap K n φ)).2` equals `coreCollisionDifferenceOp K ⟨φ,
(Submodule.mem_inf.1 φ.2).1⟩`. -/
private theorem lionsTestMap_snd (φ : modeTestSpace K n) :
    (WithLp.ofLp (lionsTestMap K n φ)).2 =
      coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩ :=
  rfl

/-- The graph vector `(φ, T φ)` of a test function. -/
private def graphVec (φ : modeTestSpace K n) : graphSpace K :=
  ⟨WithLp.toLp 2 ((φ : GaussianVelocitySpace 3),
    coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩),
    (coreCollisionDifferenceOp K).mem_graph ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩⟩

/-- `⟪x, y⟫_ℂ` equals `⟪(WithLp.ofLp x).1, (WithLp.ofLp y).1⟫_ℂ + ⟪(WithLp.ofLp x).2, (WithLp.ofLp
y).2⟫_ℂ`. -/
private theorem inner_pair (x y : GraphPairSpace K) :
    ⟪x, y⟫_ℂ = ⟪(WithLp.ofLp x).1, (WithLp.ofLp y).1⟫_ℂ +
      ⟪(WithLp.ofLp x).2, (WithLp.ofLp y).2⟫_ℂ :=
  WithLp.prod_inner_apply x y

/-- Coercivity of Lions' form on test functions: `‖φ‖ ≤ ‖P (φ + Aₙ φ, T φ)‖`. -/
private theorem norm_le_norm_lionsTestMap (φ : modeTestSpace K n) :
    ‖(φ : GaussianVelocitySpace 3)‖ ≤
      ‖(graphSpace K).orthogonalProjectionOnto (lionsTestMap K n φ)‖ := by
  set w := graphVec K n φ
  set Tφ := coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩
  set Aφ := transportOp n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩
  set φ₀ : GaussianVelocitySpace 3 := ↑φ
  have hw : ‖(w : GraphPairSpace K)‖ ^ 2 = ‖φ₀‖ ^ 2 + ‖Tφ‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have hA : RCLike.re ⟪Aφ, φ₀⟫_ℂ = 0 :=
    re_inner_transportOp_self n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩
  have hin : RCLike.re ⟪(graphSpace K).orthogonalProjectionOnto (lionsTestMap K n φ), w⟫_ℂ =
      ‖(w : GraphPairSpace K)‖ ^ 2 := by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, inner_pair, lionsTestMap_fst,
      lionsTestMap_snd]
    change RCLike.re (⟪φ₀ + Aφ, φ₀⟫_ℂ + ⟪Tφ, Tφ⟫_ℂ) = _
    rw [inner_add_left, _root_.map_add, _root_.map_add, inner_self_eq_norm_sq,
      inner_self_eq_norm_sq, hw, hA]
    ring
  set Lφ := (graphSpace K).orthogonalProjectionOnto (lionsTestMap K n φ)
  have hle : ‖(w : GraphPairSpace K)‖ ^ 2 ≤ ‖Lφ‖ * ‖(w : GraphPairSpace K)‖ := by
    rw [← hin]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hwφ : ‖φ₀‖ ≤ ‖(w : GraphPairSpace K)‖ := by
    have : ‖φ₀‖ ^ 2 ≤ ‖(w : GraphPairSpace K)‖ ^ 2 := by rw [hw]; nlinarith [sq_nonneg ‖Tφ‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  rcases (norm_nonneg (w : GraphPairSpace K)).eq_or_lt with h0 | hpos
  · rw [← h0] at hwφ; exact hwφ.trans (norm_nonneg _)
  · have : ‖(w : GraphPairSpace K)‖ ≤ ‖Lφ‖ := by nlinarith
    exact hwφ.trans this

end Lions

set_option maxHeartbeats 1600000 in
/-- **Range condition**: `1 - Lₙ` is onto. The solution is the weak solution given by Lions'
projection lemma on the graph space of `T`, tested against `D(T) ∩ D(Aₙ)`. -/
theorem exists_sub_modeOperator_eq {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (n : Fin 3 → ℤ) (g : GaussianVelocitySpace 3) :
    ∃ u : (modeOperator K n).domain,
      (1 : ℝ) • (u : GaussianVelocitySpace 3) - modeOperator K n u = g := by
  set V := graphSpace K
  let Lin : modeTestSpace K n →ₗ[ℂ] V :=
    V.orthogonalProjectionOnto.toLinearMap ∘ₗ lionsTestMap K n
  let ℓ : modeTestSpace K n →ₗ[ℂ] ℂ := (innerₛₗ ℂ g).comp (modeTestSpace K n).subtype
  obtain ⟨ustar, hustar, -⟩ := LinearMap.exists_strongDual_comp_eq_of_norm_le Lin ℓ
    (norm_nonneg g) fun φ => by
      change ‖⟪g, (φ : GaussianVelocitySpace 3)⟫_ℂ‖ ≤ ‖g‖ * ‖V.orthogonalProjectionOnto
        (lionsTestMap K n φ)‖
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_le_norm_lionsTestMap K n φ) (norm_nonneg _))
  have hũ : ∀ φ : modeTestSpace K n, ⟪lionsTestMap K n φ,
      (((InnerProductSpace.toDual ℂ V).symm ustar : V) : GraphPairSpace K)⟫_ℂ =
      ⟪(φ : GaussianVelocitySpace 3), g⟫_ℂ := by
    intro φ
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ← inner_conj_symm,
      InnerProductSpace.toDual_symm_apply]
    change (starRingEnd ℂ) (ustar (Lin φ)) = _
    rw [hustar φ]
    change (starRingEnd ℂ) ⟪g, (φ : GaussianVelocitySpace 3)⟫_ℂ = _
    rw [inner_conj_symm]
  generalize (InnerProductSpace.toDual ℂ V).symm ustar = ũ at hũ
  obtain ⟨u₀, hu1, hu2⟩ := ((coreCollisionDifferenceOp K).mem_graph_iff).1 ũ.2
  have hsol : ∀ φ : modeTestSpace K n, ⟪(φ : GaussianVelocitySpace 3), (u₀ : _) - g⟫_ℂ =
      -⟪coreCollisionDifferenceOp K ⟨φ, (Submodule.mem_inf.1 φ.2).1⟩,
          coreCollisionDifferenceOp K u₀⟫_ℂ -
        ⟪transportOp n ⟨φ, (Submodule.mem_inf.1 φ.2).2⟩, (u₀ : GaussianVelocitySpace 3)⟫_ℂ := by
    intro φ
    have h1 := hũ φ
    rw [inner_pair, lionsTestMap_fst, lionsTestMap_snd] at h1
    have e1 : (WithLp.ofLp (ũ : GraphPairSpace K)).1 = (u₀ : GaussianVelocitySpace 3) :=
      hu1.symm
    have e2 : (WithLp.ofLp (ũ : GraphPairSpace K)).2 = coreCollisionDifferenceOp K u₀ :=
      hu2.symm
    rw [e1, e2, inner_add_left] at h1
    rw [inner_sub_right]
    linear_combination h1
  obtain ⟨hdom, hG⟩ := mem_modeOperator_domain_of h (by norm_num) hs' hγ hk u₀ _ hsol
  refine ⟨⟨u₀, hdom⟩, ?_⟩
  rw [hG, one_smul, sub_sub_cancel]

/-! ### Generation -/

/-- **Generation.** The mode operator `Lₙ = L(µ) - 2πi (v · n)` generates a contraction
semigroup on the Gaussian velocity space. -/
theorem exists_modeSemigroup {K : CollisionKernel 3} {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Fin 3 → ℤ) :
    ∃ S : C0Semigroup ℂ (GaussianVelocitySpace 3),
      S.generator = modeOperator K n ∧ S.IsBound 1 0 := by
  refine C0Semigroup.exists_generator_eq_of_re_inner_le (modeOperator K n) 0 (fun x => ?_)
    zero_lt_one fun y => exists_sub_modeOperator_eq h hs' hγ hk n y
  rw [re_inner_modeOperator_self h hs hs' hγ ha haπ hc hk hlow n x, zero_mul, neg_nonpos]
  positivity

end KineticTheory.Boltzmann.AMSY
