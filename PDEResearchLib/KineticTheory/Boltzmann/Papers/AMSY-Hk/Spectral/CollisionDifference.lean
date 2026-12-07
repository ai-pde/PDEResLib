import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Involution
import PDEResearchLib.KineticTheory.Maxwellian
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.GaussianSpace
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# The collision difference as a closed operator

For the linearized operator of AMSY §4.1, `f = µ + µ^{1/2} h`, the quadratic form is
`-⟨L(µ) h, h⟩ = ¼ ∫∫∫ B |Δh|²`, where
`Δh = µ^{1/2}(v⋆′) h(v′) + µ^{1/2}(v′) h(v⋆′) - µ^{1/2}(v⋆) h(v) - µ^{1/2}(v) h(v⋆)`
is the collision difference of the symmetrized product `µ^{1/2} ⊗ h`. This file defines `Δ` for
complex inputs, shows that it respects equality almost everywhere, and builds the maximal
operator `h ↦ Δh / 2` from `L²(ℝᵈ_v; ℂ)` to `L²` of the collision measure. The operator is
closed. No hypothesis on the kernel is needed.

## Main definitions

* `pairDifference q g`: the collision difference of `(v, v⋆) ↦ q(v⋆) g(v) + q(v) g(v⋆)`;
* `collisionDifference g`: the case `q = µ^{1/2}`;
* `complexDirichletForm K g = ¼ ∫ |Δg|² dµ_B`, the quadratic form of `-L(µ)`;
* `collisionDifferenceOp K`: `h ↦ Δh / 2` on its maximal domain.

## Main results

* `ae_collisionMeasure_of_ae`: a property holding for almost every velocity holds at all four
  velocities of almost every collision;
* `isClosed_collisionDifferenceOp`: the maximal operator is closed;
* `norm_collisionDifferenceOp_sq`: `‖Δh / 2‖² = complexDirichletForm K h`.
-/

open MeasureTheory Metric Filter Set PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- The collision difference of the symmetrized product `(v, v⋆) ↦ q(v⋆) g(v) + q(v) g(v⋆)`:
its value at the post-collisional pair minus its value at the pre-collisional pair. -/
def pairDifference (q : Vel d → ℝ) (g : Vel d → ℂ) (x : Z) : ℂ :=
  ((q (postVelStar x.1.1 x.1.2 x.2) : ℂ) * g (postVel x.1.1 x.1.2 x.2) +
      (q (postVel x.1.1 x.1.2 x.2) : ℂ) * g (postVelStar x.1.1 x.1.2 x.2)) -
    ((q x.1.2 : ℂ) * g x.1.1 + (q x.1.1 : ℂ) * g x.1.2)

/-- The collision difference of AMSY §4.1 in the conjugated variable, `q = µ^{1/2}`. -/
def collisionDifference (g : Vel d → ℂ) : Z → ℂ :=
  pairDifference (fun v => Real.sqrt (stdMaxwellian d v)) g

/-- The quadratic form of `-L(µ)` in the conjugated variable: `¼ ∫ |Δg|² dµ_B`. The lower
integral allows infinite energy. -/
def complexDirichletForm (K : CollisionKernel d) (g : Vel d → ℂ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) * ∫⁻ x, ‖collisionDifference g x‖ₑ ^ 2 ∂K.collisionMeasure

/-- `pairDifference q` preserves addition. -/
theorem pairDifference_add (q : Vel d → ℝ) (g h : Vel d → ℂ) :
    pairDifference q (g + h) = pairDifference q g + pairDifference q h := by
  funext x
  simp only [pairDifference, Pi.add_apply]
  ring

/-- `pairDifference q` preserves scalar multiplication. -/
theorem pairDifference_smul (q : Vel d → ℝ) (c : ℂ) (g : Vel d → ℂ) :
    pairDifference q (c • g) = c • pairDifference q g := by
  funext x
  simp only [pairDifference, Pi.smul_apply, smul_eq_mul]
  ring

/-- `pairDifference q (0 : Vel d → ℂ)` vanishes. -/
theorem pairDifference_zero (q : Vel d → ℝ) : pairDifference q (0 : Vel d → ℂ) = 0 := by
  funext x
  simp [pairDifference]

/-- If `q` is measurable and `g` is measurable, then `pairDifference q g` is measurable. -/
theorem measurable_pairDifference {q : Vel d → ℝ} {g : Vel d → ℂ} (hq : Measurable q)
    (hg : Measurable g) : Measurable (pairDifference q g) := by
  have hv : Measurable fun x : Z => x.1.1 := measurable_fst.fst
  have hw : Measurable fun x : Z => x.1.2 := measurable_fst.snd
  have hp : Measurable fun x : Z => postVel x.1.1 x.1.2 x.2 :=
    (Continuous.postVel (by fun_prop) (by fun_prop) (by fun_prop)).measurable
  have hs : Measurable fun x : Z => postVelStar x.1.1 x.1.2 x.2 :=
    (Continuous.postVelStar (by fun_prop) (by fun_prop) (by fun_prop)).measurable
  have hQ (f : Z → Vel d) (hf : Measurable f) : Measurable fun x => ((q (f x) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hq.comp hf)
  unfold pairDifference
  exact (((hQ _ hs).mul (hg.comp hp)).add ((hQ _ hp).mul (hg.comp hs))).sub
    (((hQ _ hw).mul (hg.comp hv)).add ((hQ _ hv).mul (hg.comp hw)))

/-- `fun v : Vel d => Real.sqrt (stdMaxwellian d v)` is measurable. -/
theorem measurable_sqrt_stdMaxwellian : Measurable fun v : Vel d => Real.sqrt (stdMaxwellian d v) :=
  (continuous_maxwellian (ρ := 1) (u := 0) (θ := 1)).sqrt.measurable

/-! ### Null sets of the collision measure -/

/-- A property of almost every velocity holds at the four velocities of almost every collision.
The post-collisional velocities are handled by the pre/post exchange symmetry of the collision
measure with the unit kernel, and the collision measure is absolutely continuous with respect
to it. -/
theorem ae_collisionMeasure_of_ae (K : CollisionKernel d) {p : Vel d → Prop}
    (h : ∀ᵐ v, p v) :
    ∀ᵐ x ∂K.collisionMeasure, p x.1.1 ∧ p x.1.2 ∧ p (postVel x.1.1 x.1.2 x.2) ∧
      p (postVelStar x.1.1 x.1.2 x.2) := by
  obtain ⟨t, hpt, ht, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  let ν : Measure (Vel d × Vel d) := volume.prod volume
  let μ : Measure Z := ν.prod (sphereMeasure d)
  let I : CollisionKernel d :=
    { kin := fun _ => 1
      ang := fun _ => 1
      kin_nonneg := fun _ => zero_le_one
      ang_nonneg := fun _ => zero_le_one }
  have hI : I.collisionMeasure = μ := by
    unfold CollisionKernel.collisionMeasure
    simp [I, μ, ν, CollisionKernel.B]
  have hs := map_collisionPair_eq I measurable_const measurable_const
  rw [hI] at hs
  have hnt : ∀ᵐ v : Vel d, v ∉ t := measure_eq_zero_iff_ae_notMem.1 ht0
  have hPair : ∀ᵐ q : Vel d × Vel d ∂ν, q.1 ∉ t ∧ q.2 ∉ t := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hnt,
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hnt] with q h₁ h₂
    exact ⟨h₁, h₂⟩
  have hPre : ∀ᵐ x : Z ∂μ, x.1.1 ∉ t ∧ x.1.2 ∉ t :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := sphereMeasure d)).ae hPair
  have hp : Measurable (collisionPair (d := d)) := continuous_collisionPair.measurable
  have hS : MeasurableSet {r : (Vel d × Vel d) × (Vel d × Vel d) | r.1.1 ∉ t ∧ r.1.2 ∉ t} :=
    (measurable_fst.fst ht).compl.inter (measurable_fst.snd ht).compl
  have hFrom : ∀ᵐ r ∂μ.map collisionPair, r.1.1 ∉ t ∧ r.1.2 ∉ t :=
    (ae_map_iff hp.aemeasurable hS).2 hPre
  rw [hs] at hFrom
  have hPost := ae_of_ae_map (measurable_swap.comp hp).aemeasurable hFrom
  have hac : K.collisionMeasure ≪ μ := withDensity_absolutelyContinuous _ _
  have hp' (v : Vel d) (hv : v ∉ t) : p v := by
    by_contra hn
    exact hv (hpt hn)
  filter_upwards [hac hPre, hac hPost] with x hx hy
  exact ⟨hp' _ hx.1, hp' _ hx.2, hp' _ hy.1, hp' _ hy.2⟩

/-- The collision difference respects equality almost everywhere. -/
theorem ae_pairDifference_congr (K : CollisionKernel d) (q : Vel d → ℝ) {g h : Vel d → ℂ}
    (he : g =ᵐ[volume] h) : pairDifference q g =ᵐ[K.collisionMeasure] pairDifference q h := by
  filter_upwards [ae_collisionMeasure_of_ae K he] with x hx
  simp only [pairDifference, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-! ### The maximal operator -/

/-- `collisionDifference ⇑(g + h)` agrees with `collisionDifference ⇑g + collisionDifference ⇑h`
almost everywhere with respect to `K.collisionMeasure`. -/
private theorem collisionDifference_coeFn_add (K : CollisionKernel d)
    (g h : GaussianVelocitySpace d) :
    collisionDifference ⇑(g + h) =ᵐ[K.collisionMeasure]
      collisionDifference ⇑g + collisionDifference ⇑h := by
  filter_upwards [ae_pairDifference_congr K (fun v => Real.sqrt (stdMaxwellian d v))
    (Lp.coeFn_add g h)] with x hx
  change pairDifference _ _ x = pairDifference _ _ x + pairDifference _ _ x
  rw [hx, pairDifference_add]
  rfl

/-- `collisionDifference ⇑(c • g)` agrees with `c • collisionDifference ⇑g` almost everywhere with
respect to `K.collisionMeasure`. -/
private theorem collisionDifference_coeFn_smul (K : CollisionKernel d) (c : ℂ)
    (g : GaussianVelocitySpace d) :
    collisionDifference ⇑(c • g) =ᵐ[K.collisionMeasure] c • collisionDifference ⇑g := by
  filter_upwards [ae_pairDifference_congr K (fun v => Real.sqrt (stdMaxwellian d v))
    (Lp.coeFn_smul c g)] with x hx
  change pairDifference _ _ x = c • pairDifference _ _ x
  rw [hx, pairDifference_smul]
  rfl

/-- The maximal domain `{h ∈ L² | Δh ∈ L²(µ_B)}`. -/
def collisionDifferenceDomain (K : CollisionKernel d) :
    Submodule ℂ (GaussianVelocitySpace d) where
  carrier := {g | MemLp (collisionDifference (g : Vel d → ℂ)) 2 K.collisionMeasure}
  add_mem' {g h} hg hh := by
    exact (hg.add hh).ae_eq (collisionDifference_coeFn_add K g h).symm
  zero_mem' := by
    refine (MemLp.zero : MemLp (0 : Z → ℂ) 2 K.collisionMeasure).ae_eq ?_
    filter_upwards [ae_pairDifference_congr K (fun v => Real.sqrt (stdMaxwellian d v))
      (Lp.coeFn_zero ℂ 2 (volume : Measure (Vel d)))] with x hx
    change (0 : ℂ) = pairDifference _ _ x
    rw [hx, pairDifference_zero]
    rfl
  smul_mem' c g hg := by
    exact (hg.const_smul c).ae_eq (collisionDifference_coeFn_smul K c g).symm

/-- `g` belongs to `collisionDifferenceDomain K` if and only if `collisionDifference (g : Vel d →
ℂ)` belongs to $L^2$ with respect to `K.collisionMeasure`. -/
theorem mem_collisionDifferenceDomain {K : CollisionKernel d} {g : GaussianVelocitySpace d} :
    g ∈ collisionDifferenceDomain K ↔
      MemLp (collisionDifference (g : Vel d → ℂ)) 2 K.collisionMeasure :=
  Iff.rfl

/-- The maximal collision-difference operator `h ↦ Δh / 2` from `L²(ℝᵈ_v; ℂ)` to `L²(µ_B)`.
The factor `1/2` makes `‖T h‖²` the Dirichlet form `¼ ∫ |Δh|²`. -/
def collisionDifferenceOp (K : CollisionKernel d) :
    GaussianVelocitySpace d →ₗ.[ℂ] Lp ℂ 2 K.collisionMeasure where
  domain := collisionDifferenceDomain K
  toFun :=
    { toFun := fun g => (1 / 2 : ℂ) • MemLp.toLp _ (mem_collisionDifferenceDomain.1 g.2)
      map_add' := fun g h => by
        rw [← smul_add, ← MemLp.toLp_add]
        congr 1
        exact MemLp.toLp_congr _ _ (collisionDifference_coeFn_add K g h)
      map_smul' := fun c g => by
        rw [RingHom.id_apply, smul_comm c]
        congr 1
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (collisionDifference_coeFn_smul K c g) }

/-- `(collisionDifferenceOp K).domain` equals `collisionDifferenceDomain K`. -/
theorem collisionDifferenceOp_domain (K : CollisionKernel d) :
    (collisionDifferenceOp K).domain = collisionDifferenceDomain K :=
  rfl

/-- The underlying function of `collisionDifferenceOp K g` agrees with `fun x => (1 / 2 : ℂ) *
collisionDifference (g : Vel d → ℂ) x` almost everywhere with respect to `K.collisionMeasure`. -/
theorem coeFn_collisionDifferenceOp (K : CollisionKernel d)
    (g : (collisionDifferenceOp K).domain) :
    ⇑(collisionDifferenceOp K g) =ᵐ[K.collisionMeasure]
      fun x => (1 / 2 : ℂ) * collisionDifference (g : Vel d → ℂ) x := by
  change ⇑((1 / 2 : ℂ) • MemLp.toLp _ (mem_collisionDifferenceDomain.1 g.2)) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (MemLp.toLp _ (mem_collisionDifferenceDomain.1 g.2)),
    MemLp.coeFn_toLp (mem_collisionDifferenceDomain.1 g.2)] with x hx hy
  rw [hx, Pi.smul_apply, hy, smul_eq_mul]

/-- `‖Δh / 2‖² = ¼ ∫ |Δh|²`. -/
theorem enorm_collisionDifferenceOp_sq (K : CollisionKernel d)
    (g : (collisionDifferenceOp K).domain) :
    ‖collisionDifferenceOp K g‖ₑ ^ 2 = complexDirichletForm K (g : Vel d → ℂ) := by
  rw [← lintegral_enorm_sq_eq_enorm_sq, complexDirichletForm,
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_collisionDifferenceOp K g] with x hx
  rw [hx, enorm_mul, mul_pow]
  congr 1
  have h2 : ‖(2 : ℂ)‖ₑ = 2 := by
    rw [← ofReal_norm]
    norm_num
  rw [one_div, enorm_inv (by norm_num), h2, ← ENNReal.inv_pow]
  norm_num

/-- `‖Δh / 2‖² = (¼ ∫ |Δh|²).toReal`, and the form is finite on the domain. -/
theorem norm_collisionDifferenceOp_sq (K : CollisionKernel d)
    (g : (collisionDifferenceOp K).domain) :
    ‖collisionDifferenceOp K g‖ ^ 2 = (complexDirichletForm K (g : Vel d → ℂ)).toReal := by
  rw [← enorm_collisionDifferenceOp_sq, ENNReal.toReal_pow, toReal_enorm]

/-- `complexDirichletForm K (g : Vel d → ℂ)` is finite. -/
theorem complexDirichletForm_ne_top (K : CollisionKernel d)
    (g : (collisionDifferenceOp K).domain) :
    complexDirichletForm K (g : Vel d → ℂ) ≠ ⊤ := by
  rw [← enorm_collisionDifferenceOp_sq]
  exact ENNReal.pow_ne_top enorm_ne_top

/-- **Closedness.** If `hₙ → h` in `L²` and `Δhₙ / 2 → F` in `L²(µ_B)`, then a subsequence
converges almost everywhere on both sides, so `Δh / 2 = F` almost everywhere. -/
theorem isClosed_collisionDifferenceOp (K : CollisionKernel d) :
    (collisionDifferenceOp K).IsClosed := by
  let T := collisionDifferenceOp K
  change _root_.IsClosed (T.graph : Set (GaussianVelocitySpace d × Lp ℂ 2 K.collisionMeasure))
  refine isSeqClosed_iff_isClosed.1 fun u p hu hlim => ?_
  choose g hg using fun n => (T.mem_graph_iff).1 (hu n)
  have h1 : Tendsto (fun n => ((g n : GaussianVelocitySpace d))) atTop (𝓝 p.1) := by
    have := (continuous_fst.tendsto p).comp hlim
    refine this.congr fun n => ?_
    exact (hg n).1.symm
  have h2 : Tendsto (fun n => T (g n)) atTop (𝓝 p.2) := by
    have := (continuous_snd.tendsto p).comp hlim
    refine this.congr fun n => ?_
    exact (hg n).2.symm
  obtain ⟨ns, hns, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h2.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hae₁' : ∀ᵐ v, Tendsto (fun k => (g (ns (ms k)) : Vel d → ℂ) v) atTop (𝓝 (p.1 v)) := by
    filter_upwards [hae₁] with v hv
    exact hv.comp hms.tendsto_atTop
  have hq : Continuous fun v : Vel d => ((Real.sqrt (stdMaxwellian d v) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_maxwellian (ρ := 1) (u := 0) (θ := 1)).sqrt
  have hΔ : ∀ᵐ x ∂K.collisionMeasure, Tendsto
      (fun k => (1 / 2 : ℂ) * collisionDifference ((g (ns (ms k)) : Vel d → ℂ)) x) atTop
      (𝓝 ((1 / 2 : ℂ) * collisionDifference (p.1 : Vel d → ℂ) x)) := by
    filter_upwards [ae_collisionMeasure_of_ae K hae₁'] with x hx
    refine Tendsto.const_mul _ ?_
    unfold collisionDifference pairDifference
    exact (((tendsto_const_nhds.mul hx.2.2.1).add (tendsto_const_nhds.mul hx.2.2.2)).sub
      ((tendsto_const_nhds.mul hx.1).add (tendsto_const_nhds.mul hx.2.1)))
  have hT : ∀ᵐ x ∂K.collisionMeasure, ∀ k, (T (g (ns (ms k))) : _ → ℂ) x =
      (1 / 2 : ℂ) * collisionDifference ((g (ns (ms k)) : Vel d → ℂ)) x :=
    ae_all_iff.2 fun k => coeFn_collisionDifferenceOp K (g (ns (ms k)))
  have hF : (p.2 : _ → ℂ) =ᵐ[K.collisionMeasure]
      fun x => (1 / 2 : ℂ) * collisionDifference (p.1 : Vel d → ℂ) x := by
    filter_upwards [hae₂, hΔ, hT] with x hx hy hz
    simp only [Function.comp_apply, hz] at hx
    exact tendsto_nhds_unique hx hy
  have hmem : MemLp (collisionDifference (p.1 : Vel d → ℂ)) 2 K.collisionMeasure := by
    refine ((Lp.memLp p.2).const_smul (2 : ℂ)).ae_eq ?_
    filter_upwards [hF] with x hx
    rw [Pi.smul_apply, hx, smul_eq_mul]
    ring
  refine (T.mem_graph_iff).2 ⟨⟨p.1, hmem⟩, rfl, ?_⟩
  refine Lp.ext ?_
  filter_upwards [coeFn_collisionDifferenceOp K ⟨p.1, hmem⟩, hF] with x hx hy
  rw [hx, hy]

end KineticTheory.Boltzmann.AMSY
