import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionVelocity

/-! # Complex Fourier coefficients for the spatial collision estimate -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap FourierTransform Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Complex Schwartz functions on `V`. -/
local notation "Sℂ" => 𝓢(V, ℂ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- Local notation for `‖(WeightedBesselPotentialSpace.ofSchwartz f : H s w 2)‖`. -/
local notation "Hnorm[" s "," w "," f "]" =>
  ‖(WeightedBesselPotentialSpace.ofSchwartz f : H s w 2)‖

set_option maxHeartbeats 800000 in
/-- The extended norm of `(WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.conjCLM φ) : H s w
2)` equals the extended norm of `(WeightedBesselPotentialSpace.ofSchwartz φ : H s w 2)`. -/
private theorem enorm_ofSchwartz_conj_eq (s w : ℝ) (φ : Sℂ) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.conjCLM φ) : H s w 2)‖ₑ =
      ‖(WeightedBesselPotentialSpace.ofSchwartz φ : H s w 2)‖ₑ := by
  let u := SchwartzMap.smulLeftCLM ℂ (bracketWeight w) φ
  have hconj :
      SchwartzMap.smulLeftCLM ℂ (bracketWeight w) (SchwartzMap.conjCLM φ) =
        SchwartzMap.conjCLM u := by
    ext v
    rw [smulLeftCLM_bracketWeight_apply, SchwartzMap.conjCLM_apply, SchwartzMap.conjCLM_apply]
    change _ = (starRingEnd ℂ) ((SchwartzMap.smulLeftCLM ℂ (bracketWeight w) φ) v)
    rw [smulLeftCLM_bracketWeight_apply, Complex.real_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
  let A (z : Sℂ) := eLpNorm (fun v : V => bracket v ^ s • z v) 2 volume
  have h₁ : ‖(WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.conjCLM φ) : H s w 2)‖ₑ =
      A (𝓕 (SchwartzMap.conjCLM u)) :=
    (enorm_ofSchwartz s w (SchwartzMap.conjCLM φ)).trans
      (congrArg (fun z : Sℂ => A (𝓕 z)) hconj)
  have h₂ : ‖(WeightedBesselPotentialSpace.ofSchwartz φ : H s w 2)‖ₑ = A (𝓕 u) :=
    enorm_ofSchwartz s w φ
  calc
    _ = A (𝓕 (SchwartzMap.conjCLM u)) := h₁
    _ = A (SchwartzMap.conjCLM (𝓕⁻ u)) := congrArg A (SchwartzMap.fourier_conjCLM u)
    _ = A (𝓕 u) := ?_
    _ = _ := h₂.symm
  let f (v : V) := bracket v ^ s • (𝓕 u) v
  have hm : AEStronglyMeasurable f volume :=
    ((continuous_bracket_rpow s).smul (𝓕 u).continuous).aestronglyMeasurable
  have hnorm (v : V) :
      ‖bracket v ^ s • (SchwartzMap.conjCLM (𝓕⁻ u)) v‖ = ‖(f ∘ Neg.neg) v‖ := by
    change ‖bracket v ^ s • (SchwartzMap.conjCLM (𝓕⁻ u)) v‖ =
      ‖bracket (-v) ^ s • (𝓕 u) (-v)‖
    rw [SchwartzMap.conjCLM_apply, norm_smul, norm_smul, Complex.norm_conj,
      SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, bracket_neg]
    have h : (𝓕⁻ (u : V → ℂ)) v = (𝓕 (u : V → ℂ)) (-v) := by
      simp only [Real.fourierInv_eq, Real.fourier_eq, inner_neg_right, neg_neg]
    rw [h]
  exact (eLpNorm_congr_norm_ae (ae_of_all _ hnorm)).trans
    (eLpNorm_comp_measurePreserving hm (Measure.measurePreserving_neg volume))

/-- Taking the real or imaginary part of a Schwartz velocity mode is
contractive in the weighted velocity norm used by the Fourier pairing. -/
theorem norm_ofSchwartz_real_imag_le (s w : ℝ) (φ : Sℂ) :
    Hnorm[s,w,cS (SchwartzMap.postcompCLM Complex.reCLM φ)] ≤ Hnorm[s,w,φ] ∧
    Hnorm[s,w,cS (SchwartzMap.postcompCLM Complex.imCLM φ)] ≤ Hnorm[s,w,φ] := by
  let j : Sℂ →ₗ[ℂ] H s w 2 :=
    { toFun := WeightedBesselPotentialSpace.ofSchwartz
      map_add' := fun u v => by
        apply WeightedBesselPotentialSpace.toDistribution_injective
        simp only [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
          WeightedBesselPotentialSpace.toDistribution_add, map_add]
      map_smul' := fun c u => by
        apply WeightedBesselPotentialSpace.toDistribution_injective
        simp only [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
          WeightedBesselPotentialSpace.toDistribution_smul, map_smul, RingHom.id_apply] }
  have hconj : ‖j (SchwartzMap.conjCLM φ)‖ = ‖j φ‖ := by
    simpa only [j, LinearMap.coe_mk, AddHom.coe_mk, toReal_enorm] using
      congrArg ENNReal.toReal (enorm_ofSchwartz_conj_eq s w φ)
  have hre : cS (SchwartzMap.postcompCLM Complex.reCLM φ) =
      ((1 / 2 : ℝ) : ℂ) • (φ + SchwartzMap.conjCLM φ) := by
    ext v
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      smul_apply, add_apply, SchwartzMap.conjCLM_apply, smul_eq_mul]
    apply Complex.ext <;> (simp <;> ring)
  have him : cS (SchwartzMap.postcompCLM Complex.imCLM φ) =
      (-Complex.I * ((1 / 2 : ℝ) : ℂ)) • (φ - SchwartzMap.conjCLM φ) := by
    ext v
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply,
      smul_apply, sub_apply, SchwartzMap.conjCLM_apply, smul_eq_mul]
    apply Complex.ext <;> (simp <;> ring)
  constructor
  · change ‖j _‖ ≤ ‖j φ‖
    rw [hre, map_smul, map_add, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq ?_
    rw [hconj]
    ring
  · change ‖j _‖ ≤ ‖j φ‖
    rw [him, map_smul, map_sub, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans_eq ?_
    rw [hconj]
    ring


/-- The real part of the Schwartz test for index zero and its imaginary part otherwise. -/
private def realComponent (i : Fin 2) (f : Sℂ) : S :=
  if i = 0 then SchwartzMap.postcompCLM Complex.reCLM f
  else SchwartzMap.postcompCLM Complex.imCLM f

/-- Sesquilinear testing of a collision involving complex spatial Fourier
coefficients. The test is conjugate-linear. On real inputs this is the
cancellation-form pairing with both copies of the spatial velocity weight. -/
def weightedCollisionFourierTest (K : CollisionKernel 3) (k : ℝ) (f g h : Sℂ) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
    (Complex.I ^ (i.val + j.val) * (-Complex.I) ^ l.val) *
    weakCollision K (realComponent i f) (realComponent j g)
      (cS (weightedSchwartzCLM k (weightedSchwartzCLM k (realComponent l h))))

/-- Angular truncations converge in the weighted collision test for complex
Schwartz velocity modes. Each real component uses the same angular cutoff. -/
theorem tendsto_weightedCollisionFourierTest_angularTruncation {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (f g h : Sℂ) :
    Tendsto (fun ε => weightedCollisionFourierTest (K.angularTruncation ε) k f g h)
      (𝓝[>] 0) (𝓝 (weightedCollisionFourierTest K k f g h)) := by
  have hgrad := hK.hasFiniteMomentumTransfer (by norm_num) hs
  unfold weightedCollisionFourierTest
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun l _ => Tendsto.const_mul _ ?_
  let φ := weightedSchwartzCLM k (weightedSchwartzCLM k (realComponent l h))
  have ht := tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin
    (realComponent i f) (realComponent j g) φ
  rw [show (cS φ : V → ℂ) = fun v => (φ v : ℂ) from rfl,
    weakCollision_ofReal_schwartz_test _ _ _ _ φ.differentiable]
  refine ((Complex.continuous_ofReal.tendsto _).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  change ((Cutoff.weakCollision (K.angularTruncation ε) (realComponent i f)
    (realComponent j g) φ : ℝ) : ℂ) =
    weakCollision (K.angularTruncation ε) (realComponent i f) (realComponent j g) (cS φ)
  rw [show (cS φ : V → ℂ) = fun v => (φ v : ℂ) from rfl,
    weakCollision_ofReal_schwartz_test _ _ _ _ φ.differentiable,
    weakCollision_eq_cutoff_weakCollision (K.isGradCutoff_angularTruncation hgrad hp)
      φ.continuous]

/-- `Hnorm[s,w,cS (realComponent i f)]` is bounded above by `Hnorm[s,w,f]`. -/
private theorem norm_realComponent_le (s w : ℝ) (f : Sℂ) (i : Fin 2) :
    Hnorm[s,w,cS (realComponent i f)] ≤ Hnorm[s,w,f] := by
  by_cases h : i = 0
  · simpa only [realComponent, if_pos h] using (norm_ofSchwartz_real_imag_le s w f).1
  · simpa only [realComponent, if_neg h] using (norm_ofSchwartz_real_imag_le s w f).2

set_option maxHeartbeats 950000 in
/-- The velocity estimate of (3.26) applied to complex Fourier coefficients. -/
theorem exists_norm_weightedCollisionFourierTest_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let Y (a : Sℂ) := Hnorm[0,k,a]
    let D (a : Sℂ) := Hnorm[s,k + γ / 2,a]
    let E (a : Sℂ) := Hnorm[s,k + γ / 2 + 2 * s,a]
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f g h : Sℂ,
      ‖weightedCollisionFourierTest K k f g h‖ ≤
        A * (Y f * (D g + E g) + D f * Y g) * D h := by
  intro Y D E
  obtain ⟨A, hA, hb⟩ := exists_norm_weakCollision_spatial_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨8 * A, by positivity, fun f g h => ?_⟩
  let M := A * (Y f * (D g + E g) + D f * Y g) * D h
  let J (i j l : Fin 2) :=
    (Complex.I ^ (i.val + j.val) * (-Complex.I) ^ l.val) *
      weakCollision K (realComponent i f) (realComponent j g)
        (cS (weightedSchwartzCLM k (weightedSchwartzCLM k (realComponent l h))))
  have hi (i j l : Fin 2) : ‖J i j l‖ ≤ M := by
    dsimp only [J]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I,
      one_pow, one_pow, one_mul, one_mul]
    refine (hb (realComponent i f) (realComponent j g) (realComponent l h)).trans ?_
    dsimp only [M, Y, D, E]
    gcongr
    all_goals exact norm_realComponent_le _ _ _ _
  change ‖∑ i, ∑ j, ∑ l, J i j l‖ ≤ _
  calc
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, M :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hi i j l)))
    _ = _ := by simp only [Fin.sum_univ_two, M]; ring


/-- `realComponent 0` preserves scalar multiplication. -/
private theorem realComponent_zero_smul (z : ℂ) (f : Sℂ) :
    realComponent 0 (z • f) = z.re • realComponent 0 f - z.im • realComponent 1 f := by
  ext v
  simp [realComponent, SchwartzMap.postcompCLM_apply, Complex.mul_re, smul_eq_mul]

/-- `realComponent 1` preserves scalar multiplication. -/
private theorem realComponent_one_smul (z : ℂ) (f : Sℂ) :
    realComponent 1 (z • f) = z.im • realComponent 0 f + z.re • realComponent 1 f := by
  ext v
  simp [realComponent, SchwartzMap.postcompCLM_apply, Complex.mul_im, smul_eq_mul, add_comm]

set_option maxHeartbeats 1200000 in
/-- Scalar factors of three Fourier modes pull out of the weighted weak
collision pairing. The third factor is conjugated in the test. -/
theorem weightedCollisionFourierTest_smul {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hk : 0 ≤ k)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (x y z : ℂ) (f g h : Sℂ) :
    weightedCollisionFourierTest K k (x • f) (y • g) (z • h) =
      (x * y * (starRingEnd ℂ) z) * weightedCollisionFourierTest K k f g h := by
  obtain ⟨T, hT⟩ := exists_weighted_schwartzCollision_trilinear hK hfwd hs₀ hs hγ hk hkin
  have hsplit (c : ℂ) : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hsplitStar (c : ℂ) : (starRingEnd ℂ) c =
      (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simp only [weightedCollisionFourierTest, ← hT, Fin.sum_univ_two,
    realComponent_zero_smul, realComponent_one_smul, Fin.val_zero, Fin.val_one]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Complex.real_smul]
  conv_rhs =>
    lhs
    lhs
    rw [hsplit x, hsplit y]
  rw [hsplitStar z]
  ring_nf
  have hpow₃ : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, Complex.I_sq]
    ring
  have hpow₄ : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]
    norm_num
  have hpow₅ : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_succ, hpow₄, one_mul]
  have hpow₆ : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 by norm_num, pow_add, hpow₄, Complex.I_sq, one_mul]
  simp only [Complex.I_sq, hpow₃, hpow₄, hpow₅, hpow₆]
  ring

set_option maxHeartbeats 600000 in
/-- The Fourier coefficient pairing reduces to the ordinary weighted
weak collision for real velocity arguments. -/
theorem weightedCollisionFourierTest_ofReal {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hk : 0 ≤ k)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (f g h : S) :
    weightedCollisionFourierTest K k (cS f) (cS g) (cS h) =
      weakCollision K f g (cS (weightedSchwartzCLM k (weightedSchwartzCLM k h))) := by
  obtain ⟨T, hT⟩ := exists_weighted_schwartzCollision_trilinear hK hfwd hs₀ hs hγ hk hkin
  have hr (f : S) : realComponent 0 (cS f) = f := by
    ext v
    simp [realComponent, SchwartzMap.postcompCLM_apply]
  have hi (f : S) : realComponent 1 (cS f) = 0 := by
    ext v
    simp [realComponent, SchwartzMap.postcompCLM_apply]
  simp only [weightedCollisionFourierTest, ← hT, Fin.sum_univ_two, hr, hi,
    Fin.val_zero, Fin.val_one, pow_zero, one_mul, map_zero,
    LinearMap.zero_apply, mul_zero, add_zero]


/-- With real collision inputs, the real and imaginary parts of the
velocity test enter with the signs of complex conjugation. -/
theorem weightedCollisionFourierTest_real_inputs {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hk : 0 ≤ k)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (f g : S) (h : Sℂ) :
    let φ (p : S) := cS (weightedSchwartzCLM k (weightedSchwartzCLM k p))
    weightedCollisionFourierTest K k (cS f) (cS g) h =
      weakCollision K f g (φ (h.postcompCLM Complex.reCLM)) -
        Complex.I * weakCollision K f g (φ (h.postcompCLM Complex.imCLM)) := by
  intro φ
  obtain ⟨T, hT⟩ := exists_weighted_schwartzCollision_trilinear hK hfwd hs₀ hs hγ hk hkin
  have hr (u : S) : realComponent 0 (cS u) = u := by
    ext v
    simp [realComponent, SchwartzMap.postcompCLM_apply]
  have hi (u : S) : realComponent 1 (cS u) = 0 := by
    ext v
    simp [realComponent, SchwartzMap.postcompCLM_apply]
  have h₀ : realComponent 0 h = h.postcompCLM Complex.reCLM := by
    simp [realComponent]
  have h₁ : realComponent 1 h = h.postcompCLM Complex.imCLM := by
    simp [realComponent, show (1 : Fin 2) ≠ 0 by decide]
  dsimp only [φ]
  simp only [weightedCollisionFourierTest, ← hT, Fin.sum_univ_two, hr, hi,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, map_zero,
    LinearMap.zero_apply, mul_zero, add_zero, h₀, h₁, neg_mul, sub_eq_add_neg]

/-- `realComponent i` preserves addition. -/
private theorem realComponent_add (i : Fin 2) (f g : Sℂ) :
    realComponent i (f + g) = realComponent i f + realComponent i g := by
  by_cases h : i = 0 <;> simp [realComponent, h]

set_option maxHeartbeats 1000000 in
/-- The Fourier test is a real trilinear map, suitable for extension
from Schwartz coefficients by the real trilinear extension theorem. -/
theorem exists_weightedCollisionFourierTest_trilinear {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hk : 0 ≤ k)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ A : Sℂ →ₗ[ℝ] Sℂ →ₗ[ℝ] Sℂ →ₗ[ℝ] ℂ,
      ∀ f g h : Sℂ, A f g h = weightedCollisionFourierTest K k f g h := by
  obtain ⟨T, hT⟩ := exists_weighted_schwartzCollision_trilinear hK hfwd hs₀ hs hγ hk hkin
  let F := weightedCollisionFourierTest K k
  have a₁ (f f' g h : Sℂ) : F (f + f') g h = F f g h + F f' g h := by
    simp only [F, weightedCollisionFourierTest, ← hT, realComponent_add, map_add,
      LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
  have a₂ (f g g' h : Sℂ) : F f (g + g') h = F f g h + F f g' h := by
    simp only [F, weightedCollisionFourierTest, ← hT, realComponent_add, map_add,
      LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
  have a₃ (f g h h' : Sℂ) : F f g (h + h') = F f g h + F f g h' := by
    simp only [F, weightedCollisionFourierTest, ← hT]
    simp only [realComponent_add, map_add, mul_add, Finset.sum_add_distrib]
  have hsmul (r : ℝ) (f : Sℂ) : r • f = (r : ℂ) • f := by
    ext x
    rw [smul_apply, smul_apply, Complex.real_smul, smul_eq_mul]
  have s₁ (r : ℝ) (f g h : Sℂ) : F (r • f) g h = r • F f g h := by
    rw [hsmul, Complex.real_smul]
    simpa only [F, one_smul, mul_one, map_one] using
      weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hk hkin (r : ℂ) 1 1 f g h
  have s₂ (r : ℝ) (f g h : Sℂ) : F f (r • g) h = r • F f g h := by
    rw [hsmul, Complex.real_smul]
    simpa only [F, one_smul, one_mul, mul_one, map_one] using
      weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hk hkin 1 (r : ℂ) 1 f g h
  have s₃ (r : ℝ) (f g h : Sℂ) : F f g (r • h) = r • F f g h := by
    rw [hsmul, Complex.real_smul]
    simpa only [F, one_smul, one_mul, Complex.conj_ofReal] using
      weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hk hkin 1 1 (r : ℂ) f g h
  let G (f g : Sℂ) : Sℂ →ₗ[ℝ] ℂ :=
    { toFun := F f g
      map_add' := a₃ f g
      map_smul' := fun r h => s₃ r f g h }
  let A := LinearMap.mk₂ ℝ G
    (fun f f' g => LinearMap.ext fun h => a₁ f f' g h)
    (fun r f g => LinearMap.ext fun h => s₁ r f g h)
    (fun f g g' => LinearMap.ext fun h => a₂ f g g' h)
    (fun r f g => LinearMap.ext fun h => s₂ r f g h)
  exact ⟨A, fun f g h => rfl⟩

/-- The viscous-domain estimate on complex Fourier coefficients, obtained
from the velocity estimate by its eight real component terms. -/
theorem exists_norm_weightedCollisionFourierTest_viscous_le {K : CollisionKernel 3}
    {s γ w r : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hkin : ∀ q ≥ 0, K.kin q = q ^ γ)
    (hr : 3 / 2 + γ + 2 * s < r) (hw : r ≤ w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ F f h : Sℂ, ‖weightedCollisionFourierTest K w F f h‖ ≤
      A * Hnorm[0,w,F] * Hnorm[1,w + r,f] * Hnorm[1,w + r,h] := by
  obtain ⟨A, hA, hf⟩ := exists_norm_weakCollision_viscous_core_le hK hfwd hs₀ hs hγ hkin hr hw
  refine ⟨8 * A, by positivity, fun F f h => ?_⟩
  let M := A * Hnorm[0,w,F] * Hnorm[1,w + r,f] * Hnorm[1,w + r,h]
  let J (i j l : Fin 2) := (Complex.I ^ (i.val + j.val) * (-Complex.I) ^ l.val) *
    weakCollision K (realComponent i F) (realComponent j f)
      (cS (weightedSchwartzCLM w (weightedSchwartzCLM w (realComponent l h))))
  have hi (i j l : Fin 2) : ‖J i j l‖ ≤ M := by
    dsimp only [J]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I,
      one_pow, one_pow, one_mul, one_mul]
    have he : weightedSchwartzCLM w (weightedSchwartzCLM w (realComponent l h)) =
        weightedSchwartzCLM (2 * w) (realComponent l h) := by
      ext z
      rw [weightedSchwartzCLM_apply, weightedSchwartzCLM_apply, weightedSchwartzCLM_apply]
      rw [show 2 * w = w + w by ring, Real.rpow_add (bracket_pos z), mul_assoc]
    rw [he]
    refine (hf (realComponent i F) (realComponent j f) (realComponent l h)).trans ?_
    simp only [M, WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ]
    gcongr <;> exact norm_realComponent_le _ _ _ _
  change ‖∑ i, ∑ j, ∑ l, J i j l‖ ≤ _
  calc
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, M :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hi i j l)))
    _ = _ := by simp only [Fin.sum_univ_two, M]; ring


end KineticTheory.Boltzmann.AMSY
