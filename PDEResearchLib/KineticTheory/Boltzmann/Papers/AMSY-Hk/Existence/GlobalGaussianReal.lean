import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianCollisionBridge
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianMild
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianCutoff

/-! # Conjugation of the Gaussian velocity form and transport modes -/

open MeasureTheory Set Filter Metric
open scoped Topology NNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The Gaussian velocity space in dimension three. -/
local notation "G" => GaussianVelocitySpace 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- Pointwise complex conjugation on Gaussian $L^2$, viewed as a real-linear map. -/
def gaussianLpConj {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 μ

/-- The underlying function of `gaussianLpConj μ u` agrees with the map `fun x => (starRingEnd ℂ)
(u x)` almost everywhere with respect to `μ`. -/
private theorem ae_gaussianLpConj {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (u : Lp ℂ 2 μ) :
    ⇑(gaussianLpConj μ u) =ᵐ[μ] fun x => (starRingEnd ℂ) (u x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL u

/-- `gaussianLpConj volume (g.toLp 2 volume)` equals `(SchwartzMap.conjCLM g).toLp 2 volume`. -/
private theorem gaussianLpConj_schwartz (g : 𝓢(V, ℂ)) :
    gaussianLpConj volume (g.toLp 2 volume) = (SchwartzMap.conjCLM g).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [ae_gaussianLpConj (g.toLp 2 volume), (g.memLp 2 volume).coeFn_toLp,
    ((SchwartzMap.conjCLM g).memLp 2 volume).coeFn_toLp] with v hv hg hc
  change gaussianLpConj volume (g.toLp 2 volume) v =
    ((SchwartzMap.conjCLM g).toLp 2 volume) v
  change (g.toLp 2 volume) v = g v at hg
  change ((SchwartzMap.conjCLM g).toLp 2 volume) v = SchwartzMap.conjCLM g v at hc
  rw [hv, hg, hc, SchwartzMap.conjCLM_apply]

/-- `collisionDifference (fun v => (starRingEnd ℂ) (g v)) x` equals `(starRingEnd ℂ)
(collisionDifference g x)`. -/
private theorem collisionDifference_conj (g : V → ℂ) (x : Z) :
    collisionDifference (fun v => (starRingEnd ℂ) (g v)) x =
      (starRingEnd ℂ) (collisionDifference g x) := by
  simp only [collisionDifference, pairDifference, map_sub, map_add, map_mul, Complex.conj_ofReal]

/-- Assume `NonCutoff.HasAngularTailBound K s B`, `s < 1`, `0 ≤ γ + 2 * s`, and `∀ r > 0, K.kin r
= r ^ γ`. Then `(gaussianLpConj volume u.val, gaussianLpConj K.collisionMeasure (coreCollision hK
hs hγ hkin u))` belongs to `(coreCollisionDifferenceOp K).graph`. -/
private theorem gaussianLpConj_schwartz_graph {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (u : schwartzCore 3) :
    (gaussianLpConj volume u.val, gaussianLpConj K.collisionMeasure
      (coreCollision hK hs hγ hkin u)) ∈ (coreCollisionDifferenceOp K).graph := by
  obtain ⟨g, hg⟩ := u.property
  have hu : u = (⟨g.toLp 2 volume, ⟨g, rfl⟩⟩ : schwartzCore 3) := Subtype.ext hg.symm
  subst u
  let D := coreCollisionDifferenceOp K
  let z : schwartzCore 3 := ⟨(SchwartzMap.conjCLM g).toLp 2 volume, ⟨_, rfl⟩⟩
  let v : D.domain :=
    ⟨z.val, schwartzCore_le_coreCollisionDifferenceOp_domain hK (by norm_num) hs hγ hkin z.2⟩
  have hEq : D v = gaussianLpConj K.collisionMeasure
      (coreCollision hK hs hγ hkin ⟨g.toLp 2 volume, ⟨g, rfl⟩⟩) := by
    change coreCollision hK hs hγ hkin z = _
    apply Lp.ext
    filter_upwards [ae_coreCollision_schwartz hK hs hγ hkin (SchwartzMap.conjCLM g),
      ae_coreCollision_schwartz hK hs hγ hkin g,
      ae_gaussianLpConj (coreCollision hK hs hγ hkin ⟨g.toLp 2 volume, ⟨g, rfl⟩⟩)]
      with x hx hy hconj
    change coreCollision hK hs hγ hkin z x = _
    change coreCollision hK hs hγ hkin z x =
      (1 / 2 : ℂ) * collisionDifference (SchwartzMap.conjCLM g) x at hx
    rw [hx, hconj, hy, map_mul, map_div₀, map_one, map_ofNat]
    congr 1
    exact collisionDifference_conj g x
  change (gaussianLpConj volume (g.toLp 2 volume), _) ∈ D.graph
  rw [gaussianLpConj_schwartz]
  exact (LinearPMap.mem_graph_iff D).mpr ⟨v, rfl, hEq⟩

/-- The real structure of the collision difference persists in the closed
form domain used by the Gaussian generation theorem. -/
theorem gaussianLpConj_collision_graph {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (u : (coreCollisionDifferenceOp K).domain) :
    (gaussianLpConj volume u.val, gaussianLpConj K.collisionMeasure
      (coreCollisionDifferenceOp K u)) ∈ (coreCollisionDifferenceOp K).graph := by
  obtain ⟨g, hg, hu, hD⟩ := exists_seq_schwartz_tendsto K u
  have hy := ((gaussianLpConj K.collisionMeasure).continuous.tendsto _).comp hD
  have hx := ((gaussianLpConj volume).continuous.tendsto _).comp hu
  exact (isClosed_coreCollisionDifferenceOp K).mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall fun j => gaussianLpConj_schwartz_graph hK hs hγ hkin ⟨g j, hg j⟩)

/-- `⟪gaussianLpConj μ a, gaussianLpConj μ b⟫_ℂ` equals `(starRingEnd ℂ) ⟪a, b⟫_ℂ`. -/
private theorem inner_gaussianLpConj {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a b : Lp ℂ 2 μ) :
    ⟪gaussianLpConj μ a, gaussianLpConj μ b⟫_ℂ = (starRingEnd ℂ) ⟪a, b⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_gaussianLpConj a, ae_gaussianLpConj b] with v ha hb
  rw [ha, hb]
  change (starRingEnd ℂ) (b v) * (starRingEnd ℂ) ((starRingEnd ℂ) (a v)) =
    (starRingEnd ℂ) (b v * (starRingEnd ℂ) (a v))
  rw [map_mul]

/-- `gaussianLpConj μ (gaussianLpConj μ a)` equals `a`. -/
private theorem gaussianLpConj_involutive {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : Lp ℂ 2 μ) : gaussianLpConj μ (gaussianLpConj μ a) = a := by
  apply Lp.ext
  filter_upwards [ae_gaussianLpConj a, ae_gaussianLpConj (gaussianLpConj μ a)] with x hx hx'
  rw [hx', hx]
  exact star_star _

/-- `transportSymbol (-n) v` equals `(starRingEnd ℂ) (transportSymbol n v)`. -/
private theorem transportSymbol_neg_mode (n : Fin 3 → ℤ) (v : V) :
    transportSymbol (-n) v = (starRingEnd ℂ) (transportSymbol n v) := by
  rw [conj_transportSymbol]
  unfold transportSymbol
  rw [inner_waveVector, inner_waveVector]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg,
    Complex.ofReal_neg]

/-- If `∀ v, transportSymbol m v = (starRingEnd ℂ) (transportSymbol n v)`, then there exists `hf :
gaussianLpConj volume f.val ∈ (transportOp m).domain` such that `transportOp m ⟨gaussianLpConj
volume f.val, hf⟩` equals `gaussianLpConj volume (transportOp n f)`. -/
private theorem gaussianLpConj_transport {n m : Fin 3 → ℤ}
    (hSymbol : ∀ v, transportSymbol m v = (starRingEnd ℂ) (transportSymbol n v))
    (f : (transportOp n).domain) :
    ∃ hf : gaussianLpConj volume f.val ∈ (transportOp m).domain,
      transportOp m ⟨gaussianLpConj volume f.val, hf⟩ =
        gaussianLpConj volume (transportOp n f) := by
  let z := gaussianLpConj volume (transportOp n f)
  have he : (z : V → ℂ) =ᵐ[volume] fun v =>
      transportSymbol m v * gaussianLpConj volume f.val v := by
    filter_upwards [ae_gaussianLpConj f.val, ae_gaussianLpConj (transportOp n f),
      coeFn_transportOp n f] with v hv hz ht
    change z v = _
    rw [hz, ht, hv, hSymbol, map_mul]
  have h := mem_transportOp_domain_iff.mpr ((Lp.memLp z).ae_eq he)
  refine ⟨h, Lp.ext ((coeFn_transportOp m ⟨_, h⟩).trans he.symm)⟩

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Complex conjugation takes the Gaussian mode test and its transport action to those at the
opposite frequency. -/
private theorem gaussianLpConj_modeTest {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (n : Fin 3 → ℤ) (φ : modeTestSpace K (-n)) :
    let D := coreCollisionDifferenceOp K
    let J := gaussianLpConj (volume : Measure V)
    let J₁ := gaussianLpConj K.collisionMeasure
    ∃ θ : modeTestSpace K n,
      θ.val = J φ.val ∧
      D ⟨θ.val, (Submodule.mem_inf.1 θ.2).1⟩ =
        J₁ (D ⟨φ.val, (Submodule.mem_inf.1 φ.2).1⟩) ∧
      transportOp n ⟨θ.val, (Submodule.mem_inf.1 θ.2).2⟩ =
        J (transportOp (-n) ⟨φ.val, (Submodule.mem_inf.1 φ.2).2⟩) := by
  intro D J J₁
  let φ₀ : D.domain := ⟨φ.val, (Submodule.mem_inf.1 φ.property).1⟩
  let φ₁ : (transportOp (-n)).domain := ⟨φ.val, (Submodule.mem_inf.1 φ.property).2⟩
  have hφ := gaussianLpConj_collision_graph hK hs hγ hkin φ₀
  have hSymbol (v : V) : transportSymbol n v = (starRingEnd ℂ) (transportSymbol (-n) v) := by
    rw [transportSymbol_neg_mode]
    exact (star_star _).symm
  obtain ⟨hθ, hA⟩ := gaussianLpConj_transport hSymbol φ₁
  let θ : modeTestSpace K n :=
    ⟨J φ.val, Submodule.mem_inf.2 ⟨LinearPMap.mem_domain_of_mem_graph hφ, hθ⟩⟩
  have hD : D ⟨θ.val, (Submodule.mem_inf.1 θ.2).1⟩ = J₁ (D φ₀) := by
    obtain ⟨z, hz, hDz⟩ := (LinearPMap.mem_graph_iff D).mp hφ
    exact (congrArg D (Subtype.ext hz.symm)).trans hDz
  exact ⟨θ, rfl, hD, hA⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Complex conjugation reverses the spatial Fourier mode of the
linearized Gaussian generator. -/
theorem gaussianLpConj_modeOperator {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (n : Fin 3 → ℤ) (f : (modeOperator K n).domain) :
    ∃ hf : gaussianLpConj volume f.val ∈ (modeOperator K (-n)).domain,
      modeOperator K (-n) ⟨gaussianLpConj volume f.val, hf⟩ =
        gaussianLpConj volume (modeOperator K n f) := by
  let D := coreCollisionDifferenceOp K
  let J := gaussianLpConj (volume : Measure V)
  let J₁ := gaussianLpConj K.collisionMeasure
  let f₀ := modeOperatorFormElem f
  have hF := gaussianLpConj_collision_graph hK hs hγ hkin f₀
  let u : D.domain := ⟨J f.val, LinearPMap.mem_domain_of_mem_graph hF⟩
  have hFu : D u = J₁ (D f₀) := by
    obtain ⟨z, hz, hDz⟩ := (LinearPMap.mem_graph_iff D).mp hF
    exact (congrArg D (Subtype.ext hz.symm)).trans hDz
  refine mem_modeOperator_domain_of hK (by norm_num) hs hγ hkin u
    (J (modeOperator K n f)) fun φ => ?_
  obtain ⟨θ, hθ, hD, hA⟩ := gaussianLpConj_modeTest hK hs hγ hkin n φ
  have he := inner_modeOperator hK (by norm_num) hs hγ hkin f θ
  rw [hD, hA, hθ] at he
  have hc₀ (x y : G) : (starRingEnd ℂ) ⟪J x, y⟫_ℂ = ⟪x, J y⟫_ℂ := by
    rw [← inner_gaussianLpConj, gaussianLpConj_involutive]
  have hc₁ (x y : Lp ℂ 2 K.collisionMeasure) :
      (starRingEnd ℂ) ⟪J₁ x, y⟫_ℂ = ⟪x, J₁ y⟫_ℂ := by
    rw [← inner_gaussianLpConj, gaussianLpConj_involutive]
  have hh := congrArg (starRingEnd ℂ) he
  rw [map_sub, map_neg, hc₀, hc₁, hc₀] at hh
  change ⟪φ.val, J (modeOperator K n f)⟫_ℂ =
    -⟪D ⟨φ.val, (Submodule.mem_inf.1 φ.2).1⟩, D u⟫_ℂ -
      ⟪transportOp (-n) ⟨φ.val, (Submodule.mem_inf.1 φ.2).2⟩, J f.val⟫_ℂ
  rw [hFu]
  exact hh

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mode semigroup preserves the conjugacy relation between opposite
spatial Fourier modes. -/
theorem gaussianLpConj_modeSemigroup {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (n : Fin 3 → ℤ) (S U : C0Semigroup ℂ G)
    (hS : S.generator = modeOperator K n) (hU : U.generator = modeOperator K (-n))
    {t : ℝ} (ht : 0 ≤ t) (u : G) :
    gaussianLpConj volume (S t u) = U t (gaussianLpConj volume u) := by
  let J := gaussianLpConj (volume : Measure V)
  have hc : IsClosed {x : G | J (S t x) = U t (J x)} :=
    isClosed_eq (J.continuous.comp (S t).continuous) ((U t).continuous.comp J.continuous)
  have hcore : (S.generator.domain : Set G) ⊆ {x : G | J (S t x) = U t (J x)} := by
    intro x hx
    let x₀ : S.generator.domain := ⟨x, hx⟩
    let a (r : ℝ) := S r x
    let b (r : ℝ) := J (a r)
    have hd (r : ℝ) (hr : r ∈ Icc 0 t) : a r ∈ S.generator.domain :=
      S.apply_mem_domain hx hr.1
    have hstep (r : ℝ) (hr : r ∈ Icc 0 t) :
        ∃ hb : b r ∈ U.generator.domain,
          U.generator ⟨b r, hb⟩ = J (S.generator ⟨a r, hd r hr⟩) := by
      let pv : (modeOperator K n).domain := ⟨a r, hS ▸ hd r hr⟩
      obtain ⟨hy, he⟩ := gaussianLpConj_modeOperator hK hs hγ hkin n pv
      have hu : b r ∈ U.generator.domain := hU.symm ▸ hy
      refine ⟨hu, ?_⟩
      have hSG : S.generator ⟨a r, hd r hr⟩ = modeOperator K n pv := by
        obtain ⟨z, hz, hOut⟩ := (LinearPMap.mem_graph_iff (modeOperator K n)).mp
          ((congrArg LinearPMap.graph hS) ▸ S.generator.mem_graph ⟨a r, hd r hr⟩)
        exact hOut.symm.trans (congrArg (modeOperator K n) (Subtype.ext hz))
      have hUG : U.generator ⟨b r, hu⟩ = modeOperator K (-n) ⟨b r, hy⟩ := by
        obtain ⟨z, hz, hOut⟩ := (LinearPMap.mem_graph_iff (modeOperator K (-n))).mp
          ((congrArg LinearPMap.graph hU) ▸ U.generator.mem_graph ⟨b r, hu⟩)
        exact hOut.symm.trans (congrArg (modeOperator K (-n)) (Subtype.ext hz))
      rw [hSG, hUG]
      exact he
    have hDer (r : ℝ) (hr : r ∈ Icc 0 t) :
        HasDerivWithinAt b (U.generator ⟨b r, (hstep r hr).choose⟩ + 0) (Icc 0 t) r := by
      have hD := (S.hasDerivWithinAt_apply x₀ hr.1).mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
      have hEq : S r (S.generator x₀) = S.generator ⟨a r, hd r hr⟩ :=
        (S.generator_apply_apply x₀ hr.1).symm
      rw [hEq] at hD
      rw [add_zero, (hstep r hr).choose_spec]
      exact J.hasFDerivAt.comp_hasDerivWithinAt r hD
    have hh := U.eq_mild_of_classical (f := fun _ => 0) continuousOn_const
      (fun r hr => (hstep r hr).choose) hDer t ⟨ht, le_rfl⟩
    have hb : b 0 = J x := by simp [b, a]
    change J (S t x) = U t (J x)
    simpa only [hb, C0Semigroup.mild, map_zero, intervalIntegral.integral_zero, add_zero] using hh
  exact closure_minimal hcore hc (S.dense_domain u)

/-- `gaussianLpConj μ` preserves scalar multiplication. -/
private theorem gaussianLpConj_complex_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (c : ℂ) (z : Lp ℂ 2 μ) :
    gaussianLpConj μ (c • z) = (starRingEnd ℂ) c • gaussianLpConj μ z := by
  apply Lp.ext
  filter_upwards [ae_gaussianLpConj (c • z), ae_gaussianLpConj z, Lp.coeFn_smul c z,
    Lp.coeFn_smul ((starRingEnd ℂ) c) (gaussianLpConj μ z)] with v h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, Pi.smul_apply, Pi.smul_apply, h₂, smul_eq_mul, smul_eq_mul, map_mul]

/-- Real-linear conjugation in both variables for a Gaussian phase field. -/
def gaussianPhaseConj : GaussianPhaseSpace 3 →L[ℝ] GaussianPhaseSpace 3 :=
  (gaussianLpConj (volume : Measure V)).compLpL 2 volume

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Spatial Fourier transform takes pointwise conjugation to conjugation
at the reflected mode. -/
theorem torusModeCoeff_gaussianPhaseConj (n : Fin 3 → ℤ) (u : GaussianPhaseSpace 3) :
    torusModeCoeff G n (gaussianPhaseConj u) =
      gaussianLpConj volume (torusModeCoeff G (-n) u) := by
  let J := gaussianLpConj (volume : Measure V)
  have hI : Integrable (fun x : Position => UnitAddTorus.mFourier n x • u x) volume := by
    refine ((Lp.memLp u).integrable one_le_two).norm.mono'
      ((UnitAddTorus.mFourier n).continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable u)) (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (((UnitAddTorus.mFourier n).norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le)
  rw [torusModeCoeff_apply, torusModeCoeff_apply, UnitAddTorus.mFourierCoeff,
    UnitAddTorus.mFourierCoeff, neg_neg]
  change _ = J (∫ x : Position, UnitAddTorus.mFourier n x • u x)
  rw [← J.integral_comp_comm hI]
  refine integral_congr_ae (μ := (volume : Measure Position)) ?_
  filter_upwards [J.coeFn_compLpL u] with x hx
  change UnitAddTorus.mFourier (-n) x • (J.compLpL 2 volume u) x =
    J (UnitAddTorus.mFourier n x • u x)
  rw [hx, gaussianLpConj_complex_smul, UnitAddTorus.mFourier_neg]

/-- A phase field fixed by conjugation is real in almost every velocity
slice, the representative condition used in the physical weak equation. -/
theorem ae_im_gaussianPhase_eq_zero {u : GaussianPhaseSpace 3}
    (hu : gaussianPhaseConj u = u) :
    ∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume, (u x v).im = 0 := by
  have he := (gaussianLpConj (volume : Measure V)).coeFn_compLpL u
  change ⇑(gaussianPhaseConj u) =ᵐ[(volume : Measure Position)] _ at he
  rw [hu] at he
  filter_upwards [he] with x hx
  filter_upwards [ae_gaussianLpConj (u x)] with v hv
  have hz : u x v = (starRingEnd ℂ) (u x v) :=
    (congrArg (fun z : G => z v) hx).trans hv
  have hi := congrArg Complex.im hz
  rw [Complex.conj_im] at hi
  linarith

/-- If `∀ᵐ v : V ∂volume, (u v).im = 0`, then `gaussianLpConj volume u` equals `u`. -/
private theorem gaussianLpConj_eq_self_of_im {u : G}
    (hu : ∀ᵐ v : V ∂volume, (u v).im = 0) : gaussianLpConj volume u = u := by
  apply Lp.ext
  filter_upwards [ae_gaussianLpConj u, hu] with v hv hz
  rw [hv]
  exact Complex.conj_eq_iff_im.mpr hz

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cutoff of real polynomial data lies in the real Gaussian phase space. -/
theorem gaussianPhaseConj_gaussianSpatialCutoff {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) {f : WeightedJet 0 m₀ k}
    (hf : f.IsReal) (a : SpatialDerivative) :
    gaussianPhaseConj ((gaussianSpatialCutoff R hk f).component a) =
      (gaussianSpatialCutoff R hk f).component a := by
  let u := (gaussianSpatialCutoff R hk f).component a
  let J := gaussianLpConj (volume : Measure V)
  apply Lp.ext
  change ⇑(J.compLpL 2 volume u) =ᵐ[(volume : Measure Position)] u
  filter_upwards [J.coeFn_compLpL u, hf a, ae_gaussianSpatialCutoff_component R hk f a]
    with x hx hr hCut
  rw [hx]
  apply gaussianLpConj_eq_self_of_im
  filter_upwards [hCut, ae_velocityRepresentative_im_eq_zero (f.component a x) hr]
    with v hv hv'
  change u x v = _ at hv
  have hInv (a : ℝ) : ((a⁻¹ : ℝ) : ℂ) = (a : ℂ)⁻¹ := Complex.ofReal_inv a
  rw [hv, ← hInv, ← Complex.ofReal_mul, Complex.im_ofReal_mul, hv', mul_zero]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian cutoff and embedding compose to velocity multiplication
by the physical cutoff in each Gaussian spatial component. -/
theorem gaussianSpatialCutoff_gaussianSpatialEmbedding_component {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (u : GaussianSpatialSpace) (a : SpatialDerivative) :
    (gaussianSpatialCutoff R hk (gaussianSpatialEmbedding m₀ k u)).component a =
      (cutoffL2 R).compLpL 2 volume (u.component a) := by
  let f := gaussianSpatialEmbedding m₀ k u
  let E := gaussianEmbedding 3 (derivativeWeight m₀ k a)
  let z : GaussianPhaseSpace 3 := u.component a
  let y : GaussianPhaseSpace 3 := (gaussianSpatialCutoff R hk f).component a
  let C := cutoffL2 R
  have hE : f.component a = E.compLpL 2 volume z :=
    gaussianSpatialEmbedding_component m₀ k u a
  have he : ⇑(f.component a) =ᵐ[(volume : Measure Position)] fun x => E (z x) :=
    hE.symm ▸ E.coeFn_compLpL z
  apply Lp.ext
  change ⇑y =ᵐ[(volume : Measure Position)] ⇑(C.compLpL 2 volume z)
  filter_upwards [ae_gaussianSpatialCutoff_component R hk f a, C.coeFn_compLpL z, he]
    with x hx hc he'
  refine (Lp.ext ?_).trans hc.symm
  have hSlice : velocityRepresentative (f.component a x) =ᵐ[volume]
      fun v => (Real.sqrt (stdMaxwellian 3 v) : ℂ) * z x v :=
    he'.symm ▸ ae_velocityRepresentative_gaussianEmbedding (derivativeWeight m₀ k a) (z x)
  filter_upwards [hx, hSlice, coeFn_cutoffL2 R (z x)] with v hv hv' hc'
  change y x v = C (z x) v
  rw [hv, hv', hc']
  have hμ : (Real.sqrt (stdMaxwellian 3 v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (stdMaxwellian_pos v)).ne'
  field_simp

/-- `gaussianLpConj volume (cutoffL2 R u)` equals `cutoffL2 R (gaussianLpConj volume u)`. -/
private theorem gaussianLpConj_cutoffL2 (R : ℕ) (u : G) :
    gaussianLpConj volume (cutoffL2 R u) = cutoffL2 R (gaussianLpConj volume u) := by
  apply Lp.ext
  filter_upwards [ae_gaussianLpConj u, ae_gaussianLpConj (cutoffL2 R u),
    coeFn_cutoffL2 R u, coeFn_cutoffL2 R (gaussianLpConj volume u)] with v hu hc hv hv'
  rw [hc, hv, hv', hu, map_mul, Complex.conj_ofReal]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- `gaussianPhaseConj ((cutoffL2 R).compLpL 2 volume u)` equals `(cutoffL2 R).compLpL 2 volume
(gaussianPhaseConj u)`. -/
private theorem gaussianPhaseConj_cutoffL2 (R : ℕ) (u : GaussianPhaseSpace 3) :
    gaussianPhaseConj ((cutoffL2 R).compLpL 2 volume u) =
      (cutoffL2 R).compLpL 2 volume (gaussianPhaseConj u) := by
  apply Lp.ext
  let J := gaussianLpConj (volume : Measure V)
  let C := cutoffL2 R
  filter_upwards [J.coeFn_compLpL (C.compLpL 2 volume u), J.coeFn_compLpL u,
    C.coeFn_compLpL u, C.coeFn_compLpL (J.compLpL 2 volume u)] with x h₁ h₂ h₃ h₄
  change (J.compLpL 2 volume (C.compLpL 2 volume u)) x =
    (C.compLpL 2 volume (J.compLpL 2 volume u)) x
  rw [h₁, h₄, h₂, h₃]
  exact gaussianLpConj_cutoffL2 R (u x)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian phase semigroup commutes with pointwise conjugation. -/
theorem gaussianPhaseConj_phaseSemigroup {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ G) (hGen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0) {t : ℝ} (ht : 0 ≤ t) (u : GaussianPhaseSpace 3) :
    gaussianPhaseConj (phaseSemigroup S hS t u) = phaseSemigroup S hS t (gaussianPhaseConj u) := by
  apply torusModeCoeff_injective
  funext n
  change torusModeCoeff G n (gaussianPhaseConj (phaseSemigroup S hS t u)) =
    torusModeCoeff G n (phaseSemigroup S hS t (gaussianPhaseConj u))
  let J := gaussianLpConj (volume : Measure V)
  calc
    _ = J (torusModeCoeff G (-n) (phaseSemigroup S hS t u)) :=
      torusModeCoeff_gaussianPhaseConj n _
    _ = J (S (-n) t (torusModeCoeff G (-n) u)) :=
      congrArg J (torusModeCoeff_phaseSemigroup S hS ht u (-n))
    _ = S n t (J (torusModeCoeff G (-n) u)) := by
      have he : (S n).generator = modeOperator K (-(-n)) :=
        (hGen n).trans (congrArg (modeOperator K) (neg_neg n).symm)
      exact gaussianLpConj_modeSemigroup hK hs hγ hkin
        (-n) (S (-n)) (S n) (hGen (-n)) he ht (torusModeCoeff G (-n) u)
    _ = S n t (torusModeCoeff G n (gaussianPhaseConj u)) :=
      congrArg (S n t) (torusModeCoeff_gaussianPhaseConj n u).symm
    _ = _ := (torusModeCoeff_phaseSemigroup S hS ht (gaussianPhaseConj u) n).symm

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Realness of the phase Volterra solution follows from uniqueness for
the bounded cutoff feedback and the symmetry of the mode semigroups. -/
theorem gaussianPhaseVolterra_isReal
    (S : C0Semigroup ℂ (GaussianPhaseSpace 3)) (hS : S.IsBound 1 0)
    (hConj : ∀ r ≥ 0, ∀ z, gaussianPhaseConj (S r z) = S r (gaussianPhaseConj z))
    (R : ℕ) (M : ℝ) {T : ℝ} (F u : ℝ → GaussianPhaseSpace 3)
    (hu : ContinuousOn u (Icc 0 T))
    (hReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), gaussianPhaseConj (F t) = F t)
    (h :
      let C : GaussianPhaseSpace 3 →L[ℂ] GaussianPhaseSpace 3 :=
    (M : ℂ) • (cutoffL2 R).compLpL 2 (volume : Measure Position)
      ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => S (t - r) (F r - C (u r))) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - C (u r))) :
    ∀ t ∈ Icc 0 T, gaussianPhaseConj (u t) = u t := by
  let J := gaussianPhaseConj
  let C : GaussianPhaseSpace 3 →L[ℂ] GaussianPhaseSpace 3 :=
    (M : ℂ) • (cutoffL2 R).compLpL 2 (volume : Measure Position)
  have hC (z : GaussianPhaseSpace 3) : J (C z) = C (J z) := by
    change J (M • (cutoffL2 R).compLpL 2 volume z) =
      M • (cutoffL2 R).compLpL 2 volume (J z)
    rw [map_smul, gaussianPhaseConj_cutoffL2]
  exact gaussianVolterra_fixed_of_commutes S hS C J hConj hC hu hReal h

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the Volterra equation used in the splitting, real polynomial data
produce a real Gaussian zeroth spatial component. -/
theorem gaussianSpatialVolterra_real_top {K : CollisionKernel 3} {s γ T k : ℝ}
    {B m₀ : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ G) (hGen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0)
    (R : ℕ) (M : ℝ) (hk : 0 ≤ k - 2 * m₀)
    (f : ℝ → WeightedJet 0 m₀ k) (u : ℝ → GaussianSpatialSpace)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal)
    (hu : ContinuousOn u (Icc 0 T))
    (hEq :
      let A := gaussianSpatialCutoff R hk
      let E := gaussianSpatialEmbedding m₀ k
      let H (t : ℝ) := (M : ℂ) • A (f t - E (u t))
      ∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r => gaussianSpatialSemigroup S hS (t - r) (H r)) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (H r)) :
    ∀ t ∈ Icc 0 T, gaussianPhaseConj ((u t).component none) = (u t).component none := by
  let A := gaussianSpatialCutoff R hk
  let E := gaussianSpatialEmbedding m₀ k
  let H (t : ℝ) := (M : ℂ) • A (f t - E (u t))
  let P := GaussianSpatialSpace.component none
  let F (t : ℝ) : GaussianPhaseSpace 3 := M • P (A (f t))
  let U (t : ℝ) := P (u t)
  let C : GaussianPhaseSpace 3 →L[ℂ] GaussianPhaseSpace 3 :=
    (M : ℂ) • (cutoffL2 R).compLpL 2 (volume : Measure Position)
  have hP (t : ℝ) : P (H t) = F t - C (U t) := by
    have he : P (A (E (u t))) = (cutoffL2 R).compLpL 2 volume (U t) :=
      gaussianSpatialCutoff_gaussianSpatialEmbedding_component R hk (u t) none
    calc
      P (H t) = (M : ℂ) • P (A (f t - E (u t))) := P.map_smul _ _
      _ = (M : ℂ) • (P (A (f t)) - P (A (E (u t)))) :=
        congrArg ((M : ℂ) • ·) ((P.comp A).map_sub (f t) (E (u t)))
      _ = F t - C (U t) :=
        (smul_sub _ _ _).trans (congrArg₂ (· - ·) rfl (congrArg ((M : ℂ) • ·) he))
  have hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), gaussianPhaseConj (F t) = F t := by
    filter_upwards [hf] with t ht
    change gaussianPhaseConj (M • P (A (f t))) = M • P (A (f t))
    have he : gaussianPhaseConj (P (A (f t))) = P (A (f t)) :=
      gaussianPhaseConj_gaussianSpatialCutoff R hk ht none
    exact (gaussianPhaseConj.map_smul M (P (A (f t)))).trans (congrArg (M • ·) he)
  have hU : ContinuousOn U (Icc 0 T) := P.continuous.comp_continuousOn hu
  refine gaussianPhaseVolterra_isReal (phaseSemigroup S hS) (phaseSemigroup_isBound S hS)
    (fun r hr => gaussianPhaseConj_phaseSemigroup hK hs hγ hkin S hGen hS hr)
    R M F U hU hF ?_
  intro C' t ht
  have he (r : ℝ) (hr : r ∈ uIcc 0 t) :
      P (gaussianSpatialSemigroup S hS (t - r) (H r)) =
        phaseSemigroup S hS (t - r) (F r - C (U r)) := by
    rw [uIcc_of_le ht.1] at hr
    exact (gaussianSpatialSemigroup_component S hS (sub_nonneg.mpr hr.2) (H r) none).trans
      (congrArg (phaseSemigroup S hS (t - r)) (hP r))
  have hI : IntervalIntegrable (fun r => P (gaussianSpatialSemigroup S hS (t - r) (H r)))
      volume 0 t :=
    ⟨P.integrable_comp (hEq t ht).1.1, P.integrable_comp (hEq t ht).1.2⟩
  refine ⟨hI.congr fun r hr => he r (uIoc_subset_uIcc hr), ?_⟩
  change P (u t) = _
  calc
    _ = P (∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (H r)) :=
      congrArg P (hEq t ht).2
    _ = ∫ r in (0 : ℝ)..t, P (gaussianSpatialSemigroup S hS (t - r) (H r)) :=
      (P.intervalIntegral_comp_comm (hEq t ht).1).symm
    _ = _ := intervalIntegral.integral_congr he

end KineticTheory.Boltzmann.AMSY
