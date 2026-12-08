import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.PolynomialRemainder

/-! # Momentum separation in the Gaussian remainder

The Gaussian-localized ("invariant") remainder in the proof of Theorem 1.2 pairs `f_* g - f'_* g'`
with a test difference `X(v, v_*) - X(v', v'_*)`, where `X` carries `μ^τ(v) μ^τ(v_*)`. For
Proposition 4.7 (p. 981) the background carries a polynomial `P(v_*)` from a derivative of
`μ^{1/2}`. This file removes that polynomial. By `eval_eq_momentumSeparated`, `P(v_*)` is a finite
sum of products `Q₁(v'_*) Q₂(v') Q₃(v)`, the same before and after the collision. So the remainder
splits into finitely many ordinary Gaussian-localized pairings with polynomially multiplied inputs,
each handled by `PolynomialRemainder.lean`.

## Main result

* `IsPowerLawNonCutoff.exists_invariantRemainder_bound`: at every positive angular cutoff the
  remainder is integrable. As the cutoff vanishes it converges to a limit `q` with
  `‖q‖ ≤ B (globalInputSquare f g)^{1/2} |||u|||`, on the global range `γ + 2s > -3/2`.

The proof splits the remainder at positive cutoff (`angularTruncation_invariantRemainder_eq_sum`)
and passes to the limit term by term.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "VV" => (V × V)
local notation "Z" => VV × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "Poly" => VelocityPolynomial

/-! ### Multipliers and integrands -/

/-- Multiplication of a Schwartz function by a velocity polynomial, as a continuous linear map. -/
private def polynomialMul (P : Poly) : S →L[ℝ] S := SchwartzMap.smulLeftCLM ℝ P.eval

/-- Pointwise value of `polynomialMul`: `P(v) f(v)`. -/
private theorem polynomialMul_apply (P : Poly) (f : S) (v : V) :
    polynomialMul P f v = P.eval v * f v :=
  SchwartzMap.smulLeftCLM_apply_apply P.hasTemperateGrowth_eval f v

/-- Multiplication by the Gaussian profile `P(v) μ(v)^c`, as a continuous linear map on Schwartz
space. -/
private def gaussianPolynomialMul (P : Poly) (c : ℝ) (hc : 0 < c) : S →L[ℝ] S :=
  SchwartzMap.smulLeftCLM ℝ (P.gaussianProfile c hc : V → ℝ)

/-- Pointwise value of `gaussianPolynomialMul`: `P(v) μ(v)^c u(v)`. -/
private theorem gaussianPolynomialMul_apply (P : Poly) {c : ℝ} (hc : 0 < c) (u : S) (v : V) :
    gaussianPolynomialMul P c hc u v = P.eval v * M v ^ c * u v := by
  rw [gaussianPolynomialMul,
    SchwartzMap.smulLeftCLM_apply_apply (P.gaussianProfile c hc).hasTemperateGrowth,
    VelocityPolynomial.gaussianProfile_apply, smul_eq_mul]

/-- The Gaussian-localized test `μ^τ(v) μ^τ(v_*) u(v)` on a velocity pair. -/
private def gaussianPairTest (τ : ℝ) (u : S) (p : VV) : ℝ := M p.1 ^ τ * M p.2 ^ τ * u p.1

/-- The symmetric collision integrand of the undifferentiated Gaussian remainder: the input
difference times the difference of `gaussianPairTest` before and after the collision. -/
private def gaussianSymmetricIntegrand (τ : ℝ) (f g u : S) (x : Z) : ℝ :=
  perturbationInputDifference f g (collisionPair x) *
    (gaussianPairTest τ u (collisionPair x).1 - gaussianPairTest τ u (collisionPair x).2)

/-- The test of the differentiated remainder, `μ^τ(v) μ^τ(v_*) μ^c(v) P(v_*) u(v)`, with the
polynomial factor on the partner velocity. -/
private def remainderTest (τ c : ℝ) (P : Poly) (u : S) (p : V × V) : ℝ :=
  M p.1 ^ τ * M p.2 ^ τ * M p.1 ^ c * P.eval p.2 * u p.1

/-- The symmetric collision integrand of the differentiated remainder, with `remainderTest` in place
of `gaussianPairTest`. -/
private def remainderIntegrand (τ c : ℝ) (P : Poly) (f g u : S) (x : Z) : ℝ :=
  perturbationInputDifference f g (collisionPair x) *
    (remainderTest τ c P u (collisionPair x).1 - remainderTest τ c P u (collisionPair x).2)

/-! ### Pointwise momentum separation -/

/-- A mapped list sum of `c a + d b` splits linearly. -/
private theorem sum_map_linear {α : Type*} (l : List α) (a b : α → ℝ) (c d : ℝ) :
    (l.map fun i => c * a i + d * b i).sum = c * (l.map a).sum + d * (l.map b).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A mapped list sum of `a + b` splits additively. -/
private theorem sum_map_add {α : Type*} (l : List α) (a b : α → ℝ) :
    (l.map fun i => a i + b i).sum = (l.map a).sum + (l.map b).sum := by
  simpa only [one_mul] using sum_map_linear l a b 1 1

/-- Pointwise momentum separation: the differentiated integrand is the finite sum, over
`P.momentumSeparated`, of undifferentiated integrands with inputs `Q₁ f`, `Q₂ g` and test
`Q₃ μ^c u`. It uses `v' + v'_* = v + v_*`. -/
private theorem remainderIntegrand_eq_sum (τ : ℝ) {c : ℝ} (hc : 0 < c)
    (P : Poly) (f g u : S) (x : Z) :
    remainderIntegrand τ c P f g u x = (P.momentumSeparated.map fun q =>
      gaussianSymmetricIntegrand τ (polynomialMul q.1 f) (polynomialMul q.2.1 g)
        (gaussianPolynomialMul q.2.2 c hc u) x).sum := by
  let v := x.1.1
  let w := x.1.2
  let v' := postVel v w x.2
  let w' := postVelStar v w x.2
  have hm : w' + v' = w + v := by
    rw [add_comm w' v', add_comm w v]
    exact postVel_add_postVelStar v w x.2
  let A := M v ^ τ * M w ^ τ * M v ^ c * u v
  let B := M v' ^ τ * M w' ^ τ * M v' ^ c * u v'
  let C := f w' * g v'
  let D := f w * g v
  let l := P.momentumSeparated
  let p (w v t : V) (q : Poly × Poly × Poly) :=
    q.1.eval w * q.2.1.eval v * q.2.2.eval t
  have hPre : (l.map (p w v v)).sum = P.eval w := (P.eval_eq_momentumSeparated rfl).symm
  have hPost : (l.map (p w' v' v')).sum = P.eval w' := (P.eval_eq_momentumSeparated rfl).symm
  have hCross₁ : (l.map (p w' v' v)).sum = P.eval w := (P.eval_eq_momentumSeparated hm).symm
  have hCross₂ : (l.map (p w v v')).sum = P.eval w' := (P.eval_eq_momentumSeparated hm.symm).symm
  have hEq (q : Poly × Poly × Poly) :
      gaussianSymmetricIntegrand τ (polynomialMul q.1 f) (polynomialMul q.2.1 g)
        (gaussianPolynomialMul q.2.2 c hc u) x =
      (A * C) * p w' v' v q + (-(A * D)) * p w v v q +
        ((-(B * C)) * p w' v' v' q + (B * D) * p w v v' q) := by
    simp only [gaussianSymmetricIntegrand, gaussianPairTest, perturbationInputDifference,
      collisionPair, polynomialMul_apply, gaussianPolynomialMul_apply]
    simp only [A, B, C, D, p, v, w, v', w']
    ring
  simp_rw [hEq]
  have hsum : (l.map (fun q => (A * C) * p w' v' v q + (-(A * D)) * p w v v q +
        ((-(B * C)) * p w' v' v' q + (B * D) * p w v v' q))).sum =
      (A * C * P.eval w + (-(A * D)) * P.eval w) +
        ((-(B * C)) * P.eval w' + B * D * P.eval w') := by
    rw [sum_map_add l, sum_map_linear, sum_map_linear,
      hPre, hPost, hCross₁, hCross₂]
  rw [hsum]
  simp only [remainderIntegrand, remainderTest, perturbationInputDifference, collisionPair,
    A, B, C, D, v, w, v', w']
  ring

/-- At positive angular cutoff `ε`, the undifferentiated Gaussian integrand is integrable for
Schwartz inputs. -/
private theorem integrable_gaussianSymmetricIntegrand {K : CollisionKernel 3} {s γ : ℝ} {A : ℝ≥0}
    (hA : HasAngularTailBound K s A) (hγ : -3 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (f g u : S) :
    Integrable (gaussianSymmetricIntegrand τ f g u) (K.angularTruncation ε).collisionMeasure := by
  let J := K.angularTruncation ε
  let m := stdMaxwellianPowerRealSchwartz 3 τ hτ
  let F := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) f
  let G := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) g
  have hF (v : V) : F v = M v ^ τ * f v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth,
      smul_eq_mul, stdMaxwellianPowerRealSchwartz_apply]
  have hG (v : V) : G v = M v ^ τ * g v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth,
      smul_eq_mul, stdMaxwellianPowerRealSchwartz_apply]
  have hkin' (r : ℝ) (hr : 0 ≤ r) : K.kin r ≤ 1 * r ^ γ := by rw [one_mul, hkin r hr]
  have hI := hA.integrable_incoming_schwartz_angularTruncation (by decide) (by simpa using hγ)
    hk zero_le_one hkin' hε F G
  let Q (y : VV × VV) := F y.1.2 * G y.1.1
  have hQ : Measurable Q := by unfold Q; fun_prop
  have hI' : Integrable (fun x : Z => Q (collisionPair x).swap) J.collisionMeasure :=
    (integrable_comp_collisionPair_iff J hk
      (K.measurable_angularTruncation_ang hA.measurable_ang ε) hQ.stronglyMeasurable).mp hI
  have hTest : Measurable (fun x : Z => u (collisionPair x).1.1 - u (collisionPair x).2.1) := by
    fun_prop
  have hU (x : Z) : ‖u (collisionPair x).1.1 - u (collisionPair x).2.1‖ ≤
      2 * SchwartzMap.seminorm ℝ 0 0 u := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (SchwartzMap.norm_le_seminorm ℝ u _) (SchwartzMap.norm_le_seminorm ℝ u _))
  have hJ := (hI'.sub (show Integrable (fun x : Z => Q (collisionPair x)) J.collisionMeasure
    from hI)).mul_bdd hTest.aestronglyMeasurable (ae_of_all _ hU)
  refine hJ.congr (ae_of_all _ fun x => ?_)
  simp only [gaussianSymmetricIntegrand, gaussianPairTest, perturbationInputDifference,
    collisionPair, Pi.sub_apply, Q, Prod.fst_swap, hF, hG]
  rw [stdMaxwellian_rpow_mul_post x.1.1 x.1.2 x.2 (norm_eq_of_mem_sphere x.2) τ]
  have hM := stdMaxwellian_rpow_mul_post x.1.1 x.1.2 x.2 (norm_eq_of_mem_sphere x.2) τ
  rw [show M (postVelStar x.1.1 x.1.2 x.2) ^ τ * (f (postVelStar x.1.1 x.1.2 x.2)) *
      (M (postVel x.1.1 x.1.2 x.2) ^ τ * g (postVel x.1.1 x.1.2 x.2)) =
    M x.1.1 ^ τ * M x.1.2 ^ τ * (f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) by
      rw [← hM]; ring]
  ring

/-! ### Finite sums of integrals and limits -/

/-- Integrate a finite list of absolutely integrable scalar functions: the sum is integrable and its
integral is the sum of the integrals. -/
theorem integral_list_map {α β : Type*} [MeasurableSpace β] {μ : Measure β}
    (l : List α) (f : α → β → ℝ) (hf : ∀ i ∈ l, Integrable (f i) μ) :
    Integrable (fun x => (l.map fun i => f i x).sum) μ ∧
      ∫ x, (l.map fun i => f i x).sum ∂μ = (l.map fun i => ∫ x, f i x ∂μ).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := hf i List.mem_cons_self
    obtain ⟨hJ, he⟩ := ih fun j hj => hf j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hi.add hJ, (integral_add hi hJ).trans (congrArg (∫ x, f i x ∂μ + ·) he)⟩

/-- At positive angular cutoff the polynomial Maxwellian remainder separates into finitely many
ordinary Gaussian-localized pairings, one for each triple of `P.momentumSeparated`. -/
private theorem angularTruncation_invariantRemainder_eq_sum
    {K : CollisionKernel 3} {s γ : ℝ} {A : ℝ≥0}
    (hA : HasAngularTailBound K s A) (hγ : -3 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ε τ c : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hc : 0 < c) (P : Poly) (f g u : S) :
    let X (p : V × V) := M p.1 ^ τ * M p.2 ^ τ * M p.1 ^ c * P.eval p.2 * u p.1
    let J := K.angularTruncation ε
    (∫ x : Z, perturbationInputDifference f g (collisionPair x) *
        (X (collisionPair x).1 - X (collisionPair x).2) ∂J.collisionMeasure) =
      (P.momentumSeparated.map fun q =>
        ∫ x : Z, gaussianSymmetricIntegrand τ (polynomialMul q.1 f) (polynomialMul q.2.1 g)
          (gaussianPolynomialMul q.2.2 c hc u) x ∂J.collisionMeasure).sum := by
  intro X J
  let F (q : Poly × Poly × Poly) :=
    gaussianSymmetricIntegrand τ (polynomialMul q.1 f) (polynomialMul q.2.1 g)
      (gaussianPolynomialMul q.2.2 c hc u)
  change (∫ x : Z, remainderIntegrand τ c P f g u x ∂J.collisionMeasure) =
    (P.momentumSeparated.map fun q => ∫ x : Z, F q x ∂J.collisionMeasure).sum
  simp_rw [remainderIntegrand_eq_sum τ hc]
  exact (integral_list_map P.momentumSeparated F (fun q _ =>
    integrable_gaussianSymmetricIntegrand hA hγ hk hkin hε hτ _ _ _)).2

/-- A finite sum of convergent complex-valued families converges to the sum of the limits. -/
private theorem tendsto_list_sum {α β : Type*} {F : Filter α} (l : List β)
    (f : β → α → ℂ) (q : β → ℂ) (h : ∀ i ∈ l, Tendsto (f i) F (𝓝 (q i))) :
    Tendsto (fun x => (l.map fun i => f i x).sum) F (𝓝 (l.map q).sum) := by
  induction l with
  | nil => simpa using tendsto_const_nhds (x := (0 : ℂ))
  | cons i l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- If each term is bounded by `B i · X · U`, the finite sum is bounded by `(∑ B i) · X · U`. -/
private theorem enorm_list_sum_le {α : Type*} (l : List α) (q : α → ℂ)
    (B : α → ℝ≥0∞) (X U : ℝ≥0∞) (h : ∀ i ∈ l, ‖q i‖ₑ ≤ B i * X * U) :
    ‖(l.map q).sum‖ₑ ≤ (l.map B).sum * X * U := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact (enorm_add_le _ _).trans
      (add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- The polynomial Gaussian remainder converges, as the angular cutoff vanishes, with the same input
and test norms as the undifferentiated perturbative pairing: the Theorem 1.2 input side and the
non-isotropic norm of `u`. The limit exists term by term, since each term of the separated sum is an
undifferentiated Gaussian-localized pairing with a cutoff limit. The bound of each limit is
`exists_signedWeakCollision_polynomialGaussian_le`, and `enorm_list_sum_le` sums the bounds. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_invariantRemainder_bound
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) (P : Poly) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g u : S, ∃ q : ℂ,
      let X (p : V × V) := M p.1 ^ τ * M p.2 ^ τ * M p.1 ^ c * P.eval p.2 * u p.1
      (∀ ε > 0, Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
        (X (collisionPair x).1 - X (collisionPair x).2)) (K.angularTruncation ε).collisionMeasure) ∧
      Tendsto (fun ε => (((1 / 2 : ℝ) * ∫ x : Z,
        perturbationInputDifference f g (collisionPair x) *
          (X (collisionPair x).1 - X (collisionPair x).2)
          ∂(K.angularTruncation ε).collisionMeasure : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 q) ∧
      ‖q‖ₑ ≤ B * globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ) *
        nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  let l := P.momentumSeparated
  choose B hB hBound using fun q : Poly × Poly × Poly =>
    hK.exists_signedWeakCollision_polynomialGaussian_le (by linarith) hk hkin hτ hc q.1 q.2.1 q.2.2
  have hFin : (l.map B).sum ≠ ⊤ := by
    induction l with
    | nil => simp
    | cons i l ih => simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.mpr ⟨hB i,
      ih⟩
  refine ⟨(l.map B).sum, hFin, fun f g u => ?_⟩
  obtain ⟨b₀, hb₀, hAsymp⟩ := hK.grazing_asymptotic
  obtain ⟨A, hA, _⟩ := exists_hasAngularTailBound_and_local_lower_of_tendsto
    K hK.s_pos hb₀ hK.measurable_angular hK.angular_mass_finite hAsymp
  let F (q : Poly × Poly × Poly) :=
    gaussianSymmetricIntegrand τ (polynomialMul q.1 f) (polynomialMul q.2.1 g)
      (gaussianPolynomialMul q.2.2 c hc u)
  let Q (q : Poly × Poly × Poly) := signedWeakCollision K K.kin
    (fun v => M v ^ τ * (q.1.eval v * f v)) (fun v => M v ^ τ * (q.2.1.eval v * g v))
    ((gaussianPolynomialMul q.2.2 c hc u).postcompCLM Complex.ofRealCLM)
  let a (q : Poly × Poly × Poly) (ε : ℝ) : ℂ :=
    (((1 / 2 : ℝ) * ∫ x : Z, F q x ∂(K.angularTruncation ε).collisionMeasure : ℝ) : ℂ)
  refine ⟨(l.map Q).sum, ?_, ?_, enorm_list_sum_le l Q B _ _ (fun q _ => hBound q f g u)⟩
  · intro ε hε
    change Integrable (remainderIntegrand τ c P f g u) (K.angularTruncation ε).collisionMeasure
    rw [show remainderIntegrand τ c P f g u = fun x => (l.map fun q => F q x).sum from
      funext (remainderIntegrand_eq_sum τ hc P f g u)]
    exact (integral_list_map l F (fun q _ =>
      integrable_gaussianSymmetricIntegrand hA hK.neg_three_lt_gamma hk hkin hε hτ _ _ _)).1
  · have hlim (q : Poly × Poly × Poly) : Tendsto (a q) (𝓝[>] (0 : ℝ)) (𝓝 (Q q)) := by
      have h := hA.tendsto_integral_gaussian_collision_angularTruncation hK.s_pos hK.s_lt_one
        hK.neg_three_lt_gamma hk hkin hτ (polynomialMul q.1 f) (polynomialMul q.2.1 g)
          (gaussianPolynomialMul q.2.2 c hc u)
      simp_rw [polynomialMul_apply] at h
      exact h
    refine (tendsto_list_sum l a Q (fun q _ => hlim q)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hr := angularTruncation_invariantRemainder_eq_sum hA hK.neg_three_lt_gamma hk hkin hε
      hτ hc P f g u
    dsimp only at hr
    rw [hr]
    let b (q : Poly × Poly × Poly) := ∫ x : Z, F q x ∂(K.angularTruncation ε).collisionMeasure
    change (l.map fun i => (((1 / 2 : ℝ) * b i : ℝ) : ℂ)).sum =
      (((1 / 2 : ℝ) * (l.map b).sum : ℝ) : ℂ)
    clear hlim hr
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.sum_cons, mul_add, Complex.ofReal_add, ih]

end KineticTheory.Boltzmann.AMUXY.JFA
