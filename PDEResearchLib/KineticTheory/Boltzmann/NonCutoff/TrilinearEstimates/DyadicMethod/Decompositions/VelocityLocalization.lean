import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Geometry
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.BobylevFormula.KineticFactor
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.KernelClasses
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.WeakForm.SignedForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Calculations.IntegralPartition

/-!
# Velocity localization of the collision form

He (2.1) separates the dyadic blocks of the relative velocity and incoming
partner velocity. The test function and the second input can be localized on
the same annulus in the separated regimes and on a low-frequency cutoff in
the comparable regime. Here the cutoffs act on velocity, as multiplication.
-/

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The common velocity cutoff for the second input and the test function in
the three regimes of He (2.1). Index zero is the inhomogeneous low block. -/
def collisionVelocityCutoff (χ : Besov.Cutoff (Vel d)) (k j : ℕ) (v : Vel d) : ℝ :=
  if j + 5 ≤ k then χ.low (k + 2) v - χ.low (k - 4) v
  else if k + 5 ≤ j then χ.low (j + 2) v - χ.low (j - 4) v
  else χ.low (k + 6) v

/-- If `n ≤ k`, then `(2 : ℝ) ^ (k - n) * 2 ^ n` equals `2 ^ k`. -/
private theorem dyadic_pow_sub_eq {k n : ℕ} (h : n ≤ k) :
    (2 : ℝ) ^ (k - n) * 2 ^ n = 2 ^ k := by
  rw [← pow_add, Nat.sub_add_cancel h]

/-- Assume `5 ≤ n`, `(2 : ℝ) ^ n / 8 ≤ ‖w‖`, and `‖w‖ ≤ 4 * (2 : ℝ) ^ n`. Then `χ.low (n + 2) w -
χ.low (n - 4) w` equals one. -/
private theorem cutoff_annulus_eq_one (χ : Besov.Cutoff (Vel d)) {n : ℕ} (hn : 5 ≤ n)
    {w : Vel d} (hl : (2 : ℝ) ^ n / 8 ≤ ‖w‖) (hu : ‖w‖ ≤ 4 * (2 : ℝ) ^ n) :
    χ.low (n + 2) w - χ.low (n - 4) w = 1 := by
  rw [χ.low_eq_one (by rw [pow_add]; simpa [mul_comm, show (2 : ℝ) ^ 2 = 4 by norm_num] using hu)]
  have h := dyadic_pow_sub_eq (n := 3) (show 3 ≤ n by omega)
  have h' : (2 : ℝ) ^ (n - 4 + 1) ≤ ‖w‖ := by
    rw [show n - 4 + 1 = n - 3 by omega]
    norm_num at h
    linarith
  rw [χ.low_eq_zero h', sub_zero]

/-- Assume `χ.block k u ≠ 0`, `χ.block j w ≠ 0`, `‖u‖ / 2 ≤ ‖z‖`, and `‖z‖ ≤ ‖u‖`. Then
`collisionVelocityCutoff χ k j (w + z)` equals one. -/
private theorem cutoff_add_eq_one (χ : Besov.Cutoff (Vel d)) {k j : ℕ}
    {u w : Vel d} (hk : χ.block k u ≠ 0) (hj : χ.block j w ≠ 0)
    {z : Vel d} (hz₁ : ‖u‖ / 2 ≤ ‖z‖) (hz₂ : ‖z‖ ≤ ‖u‖) :
    collisionVelocityCutoff χ k j (w + z) = 1 := by
  have hku := (χ.norm_lt_of_block_ne_zero hk).le
  have hjw := (χ.norm_lt_of_block_ne_zero hj).le
  have hsum := norm_add_le w z
  have h₁ : ‖z‖ ≤ ‖w + z‖ + ‖w‖ := by
    simpa using norm_sub_le (w + z) w
  have h₂ : ‖w‖ ≤ ‖w + z‖ + ‖z‖ := by
    simpa using norm_sub_le (w + z) z
  unfold collisionVelocityCutoff
  split_ifs with hkj hjk
  · have hk5 : 5 ≤ k := by omega
    have hkl := (χ.lt_norm_of_block_ne_zero (by omega) hk).le
    have hk₁ := dyadic_pow_sub_eq (n := 1) (show 1 ≤ k by omega)
    have hsmall : (2 : ℝ) ^ (j + 1) * 16 ≤ (2 : ℝ) ^ k := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_succ] at hku
    norm_num at hk₁
    exact cutoff_annulus_eq_one χ hk5 (by linarith) (by linarith)
  · have hj5 : 5 ≤ j := by omega
    have hjl := (χ.lt_norm_of_block_ne_zero (by omega) hj).le
    have hj₁ := dyadic_pow_sub_eq (n := 1) (show 1 ≤ j by omega)
    have hsmall : (2 : ℝ) ^ (k + 1) * 16 ≤ (2 : ℝ) ^ j := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_succ] at hjw
    norm_num at hj₁
    exact cutoff_annulus_eq_one χ hj5 (by linarith) (by linarith)
  · apply χ.low_eq_one
    have hjk' : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (k + 5) :=
      pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_succ] at hku
    rw [pow_add (2 : ℝ) k 5] at hjk'
    rw [pow_add]
    norm_num at hjk' ⊢
    linarith

/-- Both test evaluations and the second input lie in the velocity
localization for the interacting blocks in He (2.1). -/
theorem collisionVelocityCutoff_eq_one_pair (χ : Besov.Cutoff (Vel d))
    {k j : ℕ} {v vs σ : Vel d} (hk : χ.block k (v - vs) ≠ 0)
    (hj : χ.block j vs ≠ 0) (hσ : ‖σ‖ = 1) (hf : 0 ≤ ⟪v - vs, σ⟫) :
    collisionVelocityCutoff χ k j v = 1 ∧
      collisionVelocityCutoff χ k j (postVel v vs σ) = 1 := by
  have hu : ‖v - vs‖ / 2 ≤ ‖v - vs‖ := by linarith [norm_nonneg (v - vs)]
  have hpre := cutoff_add_eq_one χ hk hj hu le_rfl
  rw [add_comm, sub_add_cancel] at hpre
  have hpost := cutoff_add_eq_one χ hk hj (half_norm_le_norm_postVel_zero hσ hf)
    (norm_postVel_zero_le hσ)
  rw [← postVel_sub, add_comm, sub_add_cancel] at hpost
  exact ⟨hpre, hpost⟩

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The three-variable integrand of the angular-cutoff weak collision form. -/
def cutoffCollisionDensity (K : CollisionKernel d) (g h : Vel d → ℝ) (f : Vel d → E)
    (x : (Vel d × Vel d) × sphere (0 : Vel d) 1) : E :=
  (K.B (x.1.1 - x.1.2) x.2 * g x.1.2 * h x.1.1) •
    (f (postVel x.1.1 x.1.2 x.2) - f x.1.1)

/-- One term of (2.1), with kinetic block `k`, first input block `j`, and
the common localized cutoff on the second input and the test function. -/
def velocityLocalizedCollisionDensity (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (g h : Vel d → ℝ) (f : Vel d → E) (k j : ℕ)
    (x : (Vel d × Vel d) × sphere (0 : Vel d) 1) : E :=
  χ.block k (x.1.1 - x.1.2) • cutoffCollisionDensity K
    (fun v => χ.block j v * g v) (fun v => collisionVelocityCutoff χ k j v * h v)
    (fun v => collisionVelocityCutoff χ k j v • f v) x

/-- Velocity localization leaves each blocked collision integrand unchanged. -/
theorem velocityLocalizedCollisionDensity_eq (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (hforward : NonCutoff.IsForwardSupported K) (g h : Vel d → ℝ) (f : Vel d → E) (k j : ℕ)
    (x : (Vel d × Vel d) × sphere (0 : Vel d) 1) :
    velocityLocalizedCollisionDensity χ K g h f k j x =
      χ.block k (x.1.1 - x.1.2) • χ.block j x.1.2 • cutoffCollisionDensity K g h f x := by
  rcases x with ⟨⟨v, vs⟩, σ⟩
  have hσ : ‖(σ : Vel d)‖ = 1 := norm_eq_of_mem_sphere σ
  dsimp only [velocityLocalizedCollisionDensity, cutoffCollisionDensity]
  by_cases hk : χ.block k (v - vs) = 0
  · simp [hk]
  by_cases hj : χ.block j vs = 0
  · simp [hj]
  by_cases hf : 0 ≤ ⟪v - vs, (σ : Vel d)⟫
  · obtain ⟨hv, hv'⟩ := collisionVelocityCutoff_eq_one_pair χ hk hj hσ hf
    rw [hv, hv', one_mul, one_smul, one_smul]
    simp only [smul_smul]
    congr 1
    ring
  · have h0 : K.B (v - vs) σ = 0 := by
      simp [CollisionKernel.B, hforward.ang_div_norm_eq_zero_of_inner_neg hσ (lt_of_not_ge hf)]
    simp [h0]

/-- Finite velocity localization is multiplication by the two low
cutoffs on the relative velocity and first input. -/
theorem integral_low_mul_eq_sum_velocityLocalizedCollisionDensity
    (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (hforward : NonCutoff.IsForwardSupported K) (g h : Vel d → ℝ) (f : Vel d → E)
    (hF : Integrable (cutoffCollisionDensity K g h f)
      ((volume.prod volume).prod (sphereMeasure d))) (N : ℕ) :
    (∫ x, (χ.low N (x.1.1 - x.1.2) * χ.low N x.1.2) • cutoffCollisionDensity K g h f x
      ∂((volume.prod volume).prod (sphereMeasure d))) =
      ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ∫ x, velocityLocalizedCollisionDensity χ K g h f k j x
          ∂((volume.prod volume).prod (sphereMeasure d)) := by
  let μ : Measure ((Vel d × Vel d) × sphere (0 : Vel d) 1) :=
    (volume.prod volume).prod (sphereMeasure d)
  let z : Fin 2 → ((Vel d × Vel d) × sphere (0 : Vel d) 1) → Vel d :=
    ![fun x => x.1.1 - x.1.2, fun x => x.1.2]
  have hz (i : Fin 2) : Measurable (z i) := by
    fin_cases i <;> dsimp [z] <;> fun_prop
  simp_rw [← χ.sum_range_block N, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
  have hi (k j : ℕ) : Integrable (fun x =>
      (χ.block k (x.1.1 - x.1.2) * χ.block j x.1.2) • cutoffCollisionDensity K g h f x) μ := by
    simpa only [z, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul] using
      χ.integrable_block_smul (hz 0) (χ.integrable_block_smul (hz 1) hF j) k
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [velocityLocalizedCollisionDensity_eq χ K hforward, smul_smul])
    · exact fun j _ => hi k j
  · exact fun k _ => integrable_finsetSum _ fun j _ => hi k j

/-- The velocity localization of He (2.1), as the limit of rectangular
partial sums. The absolute-integrability requirement is imposed on the
unlocalized cutoff density, before inserting any block. -/
theorem tendsto_sum_velocityLocalizedCollisionDensity (χ : Besov.Cutoff (Vel d))
    (K : CollisionKernel d) (hforward : NonCutoff.IsForwardSupported K)
    (g h : Vel d → ℝ) (f : Vel d → E)
    (hF : Integrable (cutoffCollisionDensity K g h f)
      ((volume.prod volume).prod (sphereMeasure d))) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      ∫ x, velocityLocalizedCollisionDensity χ K g h f k j x
        ∂((volume.prod volume).prod (sphereMeasure d))) atTop
      (𝓝 (Cutoff.weakCollision K g h f)) := by
  let μ : Measure ((Vel d × Vel d) × sphere (0 : Vel d) 1) :=
    (volume.prod volume).prod (sphereMeasure d)
  let z : Fin 2 → ((Vel d × Vel d) × sphere (0 : Vel d) 1) → Vel d :=
    ![fun x => x.1.1 - x.1.2, fun x => x.1.2]
  have hz (i : Fin 2) : Measurable (z i) := by
    fin_cases i <;> dsimp [z] <;> fun_prop
  have hbase := χ.tendsto_integral_prod_low_smul hz hF
  have heq : (∫ x, cutoffCollisionDensity K g h f x ∂μ) = Cutoff.weakCollision K g h f := by
    rw [integral_prod _ hF, integral_prod _ hF.integral_prod_left]
    rfl
  rw [heq] at hbase
  refine hbase.congr' (Eventually.of_forall fun N => ?_)
  change (∫ x, (∏ i : Fin 2, χ.low N (z i x)) • cutoffCollisionDensity K g h f x ∂μ) = _
  simp only [Fin.prod_univ_two]
  exact integral_low_mul_eq_sum_velocityLocalizedCollisionDensity χ K hforward g h f hF N

/-- The three disjoint velocity regimes of (2.1) in order. Separation by
exactly five steps belongs to the corresponding separated regime. -/
def velocityInteraction (k j : ℕ) : Fin 3 :=
  if j + 5 ≤ k then 0 else if k + 5 ≤ j then 1 else 2

/-- Rectangular partial sums in the three velocity regimes of (2.1). -/
def velocityInteractionPartialSum (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (g h : Vel d → ℝ) (f : Vel d → E) (N : ℕ) : E :=
  ∑ i : Fin 3,
    ∑ a ∈ ((Finset.range (N + 1)).product (Finset.range (N + 1))).filter
        (fun a => velocityInteraction a.1 a.2 = i),
    ∫ x, velocityLocalizedCollisionDensity χ K g h f a.1 a.2 x
      ∂((volume.prod volume).prod (sphereMeasure d))

/-- The three regimes in the velocity localization (2.1), with explicitly
grouped rectangular partial sums. -/
theorem tendsto_sum_velocityInteractions (χ : Besov.Cutoff (Vel d))
    (K : CollisionKernel d) (hforward : NonCutoff.IsForwardSupported K)
    (g h : Vel d → ℝ) (f : Vel d → E)
    (hF : Integrable (cutoffCollisionDensity K g h f)
      ((volume.prod volume).prod (sphereMeasure d))) :
    Tendsto (velocityInteractionPartialSum χ K g h f) atTop
      (𝓝 (Cutoff.weakCollision K g h f)) := by
  refine (tendsto_sum_velocityLocalizedCollisionDensity χ K hforward g h f hF).congr' ?_
  filter_upwards with N
  unfold velocityInteractionPartialSum
  rw [Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ
    (velocityInteraction a.1 a.2))]
  simp only [Finset.product_eq_sprod, Finset.sum_product]

/-- The lower first-input blocks in the first regime of (2.1) combine
into one velocity low cutoff. -/
theorem sum_velocityLocalizedCollisionDensity_eq_low (χ : Besov.Cutoff (Vel d))
    (K : CollisionKernel d) (g h : Vel d → ℝ) (f : Vel d → E)
    {k J : ℕ} (hgap : J + 5 ≤ k)
    (x : (Vel d × Vel d) × sphere (0 : Vel d) 1) :
    (∑ j ∈ Finset.range (J + 1), velocityLocalizedCollisionDensity χ K g h f k j x) =
      χ.block k (x.1.1 - x.1.2) • cutoffCollisionDensity K (fun v => χ.low J v * g v)
        (fun v => collisionVelocityCutoff χ k 0 v * h v)
        (fun v => collisionVelocityCutoff χ k 0 v • f v) x := by
  have hcut (j : ℕ) (hj : j ∈ Finset.range (J + 1)) (v : Vel d) :
      collisionVelocityCutoff χ k j v = collisionVelocityCutoff χ k 0 v := by
    simp [collisionVelocityCutoff, show j + 5 ≤ k by
      have := Finset.mem_range.mp hj
      omega, show 0 + 5 ≤ k by omega]
  simp only [velocityLocalizedCollisionDensity]
  rw [← Finset.smul_sum]
  apply congrArg ((χ.block k (x.1.1 - x.1.2)) • ·)
  simp only [cutoffCollisionDensity]
  rw [← χ.sum_range_block J x.1.2]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [hcut j hj]

/-- For a radial relative-velocity block, the localized term in (2.1) is
the library's signed weak form with that kinetic block. -/
theorem integral_velocityLocalizedCollisionDensity_eq_signedWeakCollision
    (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (hforward : NonCutoff.IsForwardSupported K) (g h : Vel d → ℝ) (f : Vel d → E)
    (k j : ℕ) (ψ : ℝ → ℝ) (hψ : ∀ u, χ.block k u = ψ ‖u‖)
    (hF : Integrable (cutoffCollisionDensity K g h f)
      ((volume.prod volume).prod (sphereMeasure d))) :
    (∫ x, velocityLocalizedCollisionDensity χ K g h f k j x
        ∂((volume.prod volume).prod (sphereMeasure d))) =
      Cutoff.signedWeakCollision K (fun r => ψ r * K.kin r)
        (fun v => χ.block j v * g v) (fun v => collisionVelocityCutoff χ k j v * h v)
        (fun v => collisionVelocityCutoff χ k j v • f v) := by
  have hi := χ.integrable_block_smul (measurable_fst.fst.sub measurable_fst.snd)
    (χ.integrable_block_smul measurable_fst.snd hF j) k
  have hloc : Integrable (velocityLocalizedCollisionDensity χ K g h f k j)
      ((volume.prod volume).prod (sphereMeasure d)) := by
    exact hi.congr (ae_of_all _ fun x =>
      (velocityLocalizedCollisionDensity_eq χ K hforward g h f k j x).symm)
  rw [← integral_integral_integral_eq_integral_prod hloc]
  unfold Cutoff.signedWeakCollision
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs =>
    integral_congr_ae (ae_of_all _ fun σ => ?_)))
  dsimp only [velocityLocalizedCollisionDensity, cutoffCollisionDensity]
  simp only [hψ, smul_smul, CollisionKernel.B, CollisionKernel.angularKernel_kin,
    CollisionKernel.angularKernel_ang, one_mul]
  congr 1
  ring

/-- A bounded measurable test gives an integrable cutoff density once the
loss term is integrable. -/
theorem integrable_cutoffCollisionDensity {K : CollisionKernel d} (hK : Cutoff.IsGradCutoff K)
    (hb : Measurable K.ang) (hΦ : AEStronglyMeasurable (fun z : Vel d => K.kin ‖z‖))
    {g h : Vel d → ℝ} (hg : AEStronglyMeasurable g) (hh : AEStronglyMeasurable h)
    (hgh : Integrable (fun x : Vel d × Vel d => g x.2 * h x.1 * K.kin ‖x.1 - x.2‖)
      (volume.prod volume)) {f : Vel d → E} (hf : StronglyMeasurable f)
    {M : ℝ} (hM : ∀ v, ‖f v‖ ≤ M) :
    Integrable (cutoffCollisionDensity K g h f) ((volume.prod volume).prod (sphereMeasure d)) := by
  have hW := hK.integrable_B_mul_mul hb hΦ hg hh hgh
  have hpost : Measurable (fun x : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      postVel x.1.1 x.1.2 x.2) := by unfold postVel; fun_prop
  refine (hW.norm.mul_const (M + M)).mono' (hW.aestronglyMeasurable.smul
    ((hf.comp_measurable hpost).sub (hf.comp_measurable (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
  rw [cutoffCollisionDensity, norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _)))
    (norm_nonneg _)

/-- First perform (2.1) on each angular truncation, then remove the angular
cutoff with the existing non-cutoff weak-form convergence theorem. -/
theorem velocityInteractions_angularTruncation [CompleteSpace E] (χ : Besov.Cutoff (Vel d))
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
    (hb : Measurable K.ang) (hk : Measurable K.kin) (hforward : NonCutoff.IsForwardSupported K)
    {g h : Vel d → ℝ} (hg : AEStronglyMeasurable g) (hh : AEStronglyMeasurable h)
    {f : Vel d → E} (hf : Differentiable ℝ f) {M M₁ : ℝ} {L : NNReal}
    (hM : ∀ v, ‖f v‖ ≤ M) (hM₁ : ∀ v, ‖fderiv ℝ f v‖ ≤ M₁)
    (hL : LipschitzWith L (fderiv ℝ f))
    (hgh : Integrable (fun x : Vel d × Vel d => g x.2 * h x.1 * K.kin ‖x.1 - x.2‖)
      (volume.prod volume))
    (hrem : Integrable (fun p : Vel d × Vel d =>
      g p.2 * h p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2)))) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (velocityInteractionPartialSum χ (K.angularTruncation ε) g h f) atTop
        (𝓝 (Cutoff.weakCollision (K.angularTruncation ε) g h f))) ∧
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) g h f) (𝓝[>] 0)
      (𝓝 (weakCollision K g h f)) := by
  refine ⟨fun ε hε => ?_, tendsto_weakCollision_angularTruncation hK hk hg.aemeasurable
    hh.aemeasurable hf hM hM₁ hL hrem⟩
  exact tendsto_sum_velocityInteractions χ _ (hforward.angularTruncation ε) g h f
    (integrable_cutoffCollisionDensity (K.isGradCutoff_angularTruncation hK hε)
      (K.measurable_angularTruncation_ang hb ε) (hk.comp measurable_norm).aestronglyMeasurable
      hg hh hgh hf.continuous.stronglyMeasurable hM)

end Integral

end KineticTheory.Boltzmann
