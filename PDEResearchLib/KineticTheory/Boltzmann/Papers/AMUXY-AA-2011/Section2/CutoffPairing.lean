import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.GaussianDifference
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundWeightCommutator
/-! # Cutoff identity for the three terms in AA Proposition 2.4 -/
open MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "P" => V × V
local notation "Z" => P × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "q" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)
/-- Change the order of velocity and angular integration in the cutoff
pairing with a complexified real test. -/
private theorem cutoffWeakCollision_eq_pairIntegral {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (f g u : V → ℝ)
    (hI : Integrable (fun x : Z => f x.1.2 * g x.1.1 *
      (u (postVel x.1.1 x.1.2 x.2) - u x.1.1)) J.collisionMeasure) :
    Cutoff.weakCollision J f g (fun v => (u v : ℂ)) =
      Complex.ofReal (∫ x : Z, f x.1.2 * g x.1.1 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1)
        ∂J.collisionMeasure) := by
  have hR : Cutoff.weakCollision J f g u =
      ∫ x : Z, f x.1.2 * g x.1.1 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1)
          ∂J.collisionMeasure := by
    rw [integral_collisionMeasure J hk hb]
    have hh := (integrable_collisionMeasure_iff J hk hb).mp hI
    rw [← integral_integral_integral_eq_integral_prod hh]
    unfold Cutoff.weakCollision
    apply integral_congr_ae
    exact ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun w =>
      integral_congr_ae (ae_of_all _ fun σ => by simp only [smul_eq_mul]; ring))
  rw [← hR]
  simp only [Cutoff.weakCollision, Complex.real_smul, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, integral_complex_ofReal, smul_eq_mul]
/-- Interchanging the incoming particle labels also interchanges their
outgoing labels in the cutoff collision integral. -/
private theorem measurePreserving_collisionLabels {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) :
    MeasurePreserving exchangeParticleLabels J.collisionMeasure J.collisionMeasure := by
  apply measurePreserving_exchangeParticleLabels_withDensity
  · exact (J.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  · rintro ⟨⟨v, w⟩, σ⟩
    change ENNReal.ofReal (J.B (w - v) (-(σ : V))) = ENNReal.ofReal (J.B (v - w) σ)
    rw [show w - v = -(v - w) by abel]
    simp only [CollisionKernel.B, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
/-- The cutoff perturbative pairing splits into the Gaussian-input (Q)
term and the two Gaussian corrections (D_1,D_2). -/
theorem cutoff_pairing_eq_gaussian_terms {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (f g u : S)
    (hI : Integrable (fun x : Z => f x.1.2 * g x.1.1) J.collisionMeasure) :
    (symmetricPerturbationPairing J f g u : ℂ) =
      Cutoff.weakCollision J (fun v => q v * f v) g (fun v => (u v : ℂ)) +
        Complex.ofReal (∫ x : Z, gaussianDifferenceIntegrand f g u (collisionPair x)
          ∂J.collisionMeasure) +
        Cutoff.weakCollision J (fun v => g v * u v) f (fun v => (q v : ℂ)) := by
  let F (p : P × P) := f p.1.2 * g p.1.1
  let G (p : P × P) := q p.1.2 * (u p.2.1 - u p.1.1)
  let H (p : P × P) := (q p.2.2 - q p.1.2) * u p.1.1
  let I (p : P × P) := q p.1.2 * u p.1.1
  let T (p : P × P) := q p.1.2 * u p.2.1 + q p.2.2 * u p.1.1 - q p.1.2 * u p.1.1
  have hF : Measurable F := by unfold F; fun_prop
  have hSwapI : Integrable (fun x : Z => F (collisionPair x).swap) J.collisionMeasure :=
    (integrable_comp_collisionPair_iff J hk hb hF.stronglyMeasurable).mp hI
  let Qbound := SchwartzMap.seminorm ℝ 0 0 q
  let Ubound := SchwartzMap.seminorm ℝ 0 0 u
  have hq (v : V) : ‖q v‖ ≤ Qbound := SchwartzMap.norm_le_seminorm ℝ q v
  have hu (v : V) : ‖u v‖ ≤ Ubound := SchwartzMap.norm_le_seminorm ℝ u v
  have hQU (v w : V) : ‖q v * u w‖ ≤ Qbound * Ubound := by
    rw [norm_mul]
    exact mul_le_mul (hq v) (hu w) (norm_nonneg _) (apply_nonneg _ _)
  have hInt {A : P × P → ℝ} (hA : Measurable A) (C : ℝ) (hC : ∀ p, ‖A p‖ ≤ C) :
      Integrable (fun x : Z => F (collisionPair x) * A (collisionPair x)) J.collisionMeasure :=
    hI.mul_bdd (hA.comp continuous_collisionPair.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => hC (collisionPair x))
  have hGI : Integrable (fun x : Z => F (collisionPair x) * G (collisionPair x))
      J.collisionMeasure := by
    apply hInt (by unfold G; fun_prop) (2 * (Qbound * Ubound))
    intro p
    dsimp only [G]
    rw [mul_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hQU _ _) (hQU _ _))
  have hHI : Integrable (fun x : Z => F (collisionPair x) * H (collisionPair x))
      J.collisionMeasure := by
    apply hInt (by unfold H; fun_prop) (2 * (Qbound * Ubound))
    intro p
    dsimp only [H]
    rw [sub_mul, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hQU _ _) (hQU _ _))
  have hTI : Integrable (fun x : Z => F (collisionPair x) * T (collisionPair x))
      J.collisionMeasure := by
    apply hInt (by unfold T; fun_prop) ((Qbound * Ubound + Qbound * Ubound) + Qbound * Ubound)
    intro p
    unfold T
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hQU _ _) (hQU _ _))) (hQU _ _))
  have hD : Integrable (fun x : Z => gaussianDifferenceIntegrand f g u (collisionPair x))
      J.collisionMeasure := by
    let A (p : P × P) := (q p.1.2 - q p.2.2) * (u p.1.1 - u p.2.1)
    have hA : Measurable A := by unfold A; fun_prop
    have hbA (p : P × P) : ‖A p‖ ≤ (Qbound + Qbound) * (Ubound + Ubound) := by
      unfold A
      rw [norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hq _) (hq _)))
        ((norm_sub_le _ _).trans (add_le_add (hu _) (hu _))) (norm_nonneg _)
        (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    refine (hSwapI.mul_bdd (hA.comp continuous_collisionPair.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => hbA (collisionPair x))).congr (ae_of_all _ fun x => ?_)
    simp only [A, F, Prod.fst_swap, gaussianDifferenceIntegrand, Function.comp_apply,
      stdMaxwellianPowerRealSchwartz_apply]
    ring
  have hSymm : Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
      perturbationTest u (collisionPair x).1) J.collisionMeasure := by
    have hI' : Measurable I := by unfold I; fun_prop
    have hMeas : AEStronglyMeasurable (fun x : Z => I (collisionPair x))
        J.collisionMeasure := (hI'.comp continuous_collisionPair.measurable).aestronglyMeasurable
    have h := (hSwapI.sub hI).mul_bdd hMeas
      (ae_of_all _ fun x => hQU (collisionPair x).1.2 (collisionPair x).1.1)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, I, F, Prod.fst_swap, perturbationInputDifference,
      perturbationTest, stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]
    rfl
  have hQ1 : Cutoff.weakCollision J (fun v => q v * f v) g (fun v => (u v : ℂ)) =
      Complex.ofReal (∫ x : Z, F (collisionPair x) * G (collisionPair x) ∂J.collisionMeasure) := by
    have he (x : Z) : (q x.1.2 * f x.1.2) * g x.1.1 *
        (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) = F (collisionPair x) * G (collisionPair x) := by
      simp only [F, G, collisionPair]
      ring
    rw [cutoffWeakCollision_eq_pairIntegral hk hb (fun v => q v * f v) g u
      (hGI.congr (ae_of_all _ fun x => (he x).symm))]
    simp_rw [he]
  have hQ2 : Cutoff.weakCollision J (fun v => g v * u v) f (fun v => (q v : ℂ)) =
      Complex.ofReal (∫ x : Z, F (collisionPair x) * H (collisionPair x) ∂J.collisionMeasure) := by
    let A (p : P × P) := F p * H p
    let e : Z ≃ᵐ Z := exchangeParticleLabels
    have he : MeasurePreserving e J.collisionMeasure J.collisionMeasure :=
      measurePreserving_collisionLabels hk hb
    have hA (x : Z) : g x.1.2 * u x.1.2 * f x.1.1 *
        (q (postVel x.1.1 x.1.2 x.2) - q x.1.1) = A (collisionPair (e x)) := by
      change _ = A (collisionPair (exchangeParticleLabels x))
      rw [collisionPair_exchangeParticleLabels]
      simp only [A, F, H, collisionPair, Prod.fst_swap, Prod.snd_swap]
      ring
    have hI₂ := (he.integrable_comp_emb e.measurableEmbedding).mpr hHI
    rw [cutoffWeakCollision_eq_pairIntegral hk hb (fun v => g v * u v) f q
      (hI₂.congr (ae_of_all _ fun x => (hA x).symm))]
    simp_rw [hA]
    exact congrArg Complex.ofReal
      (he.integral_comp e.measurableEmbedding (fun x : Z => A (collisionPair x)))
  rw [hQ1, hQ2, symmetricPerturbationPairing_eq_integral J hk hb
    f.continuous.measurable g.continuous.measurable u.continuous.measurable hSymm]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 1
  let A (p : P × P) := F p * T p
  have hA : Measurable A := by unfold A F T; fun_prop
  have hSwapT := (integrable_comp_collisionPair_iff J hk hb hA.stronglyMeasurable).mp hTI
  have hZero : ∫ x : Z, A (collisionPair x).swap - A (collisionPair x) ∂J.collisionMeasure = 0 := by
    rw [integral_sub hSwapT hTI,
      ← integral_comp_collisionPair_eq J hk hb hA.stronglyMeasurable, sub_self]
  have hPoint (x : Z) :
      perturbationInputDifference f g (collisionPair x) * perturbationTest u (collisionPair x).1 =
      F (collisionPair x) * G (collisionPair x) +
        gaussianDifferenceIntegrand f g u (collisionPair x) +
        F (collisionPair x) * H (collisionPair x) +
        (A (collisionPair x).swap - A (collisionPair x)) := by
    simp only [perturbationInputDifference, perturbationTest, F, G, H, A, T,
      Prod.fst_swap, Prod.snd_swap, gaussianDifferenceIntegrand,
      stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]
    ring
  simp_rw [hPoint]
  have hSplit₁ := integral_add ((hGI.add hD).add hHI) (hSwapT.sub hTI)
  have hSplit₂ := integral_add (hGI.add hD) hHI
  have hSplit₃ := integral_add hGI hD
  simp only [Pi.add_apply, Pi.sub_apply] at hSplit₁ hSplit₂ hSplit₃
  dsimp only [A] at hSplit₁ hZero ⊢
  rw [hSplit₁, hSplit₂, hSplit₃, hZero, add_zero]
/-- With a Schwartz background, the same splitting holds for the tested
cutoff form used in the differentiated collision operator. -/
theorem cutoff_testedCollisionT_eq_collision_terms {K : CollisionKernel 3} {s γ ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hε : 0 < ε) (m f g u : S) :
    let J := K.angularTruncation ε
    (testedCollisionT J f g m u : ℂ) =
      Cutoff.weakCollision J (fun v => m v * f v) g (fun v => (u v : ℂ)) +
        Complex.ofReal (∫ x : Z, backgroundDifferenceIntegrand m f g u (collisionPair x)
          ∂J.collisionMeasure) +
        Cutoff.weakCollision J (fun v => g v * u v) f (fun v => (m v : ℂ)) := by
  intro J
  let F (x : Z) := f x.1.2 * g x.1.1
  let Q (x : Z) := F x * (m x.1.2 * (u (collisionPair x).2.1 - u x.1.1))
  let D (x : Z) := backgroundDifferenceIntegrand m f g u (collisionPair x)
  let L (x : Z) := F x * ((m (collisionPair x).2.2 - m x.1.2) * u x.1.1)
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  have hF : Integrable F J.collisionMeasure :=
    hC.integrable_incoming_schwartz_angularTruncation (by decide)
      (by simpa using hK.neg_three_lt_gamma) hk zero_le_one
      (fun r hr => by rw [hkin r hr, one_mul]) hε f g
  have bound (a : S) (v w : V) :
      ‖a v - a w‖ ≤ 2 * SchwartzMap.seminorm ℝ 0 0 a :=
    (norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (SchwartzMap.norm_le_seminorm ℝ a v) (SchwartzMap.norm_le_seminorm ℝ a w))
  have mul_bdd {a b : Z → ℝ} (ha : Measurable a) (hb : Measurable b)
      {A B : ℝ} (hA : ∀ x, ‖a x‖ ≤ A) (hB : ∀ x, ‖b x‖ ≤ B) :
      Integrable (fun x => F x * (a x * b x)) J.collisionMeasure :=
    hF.mul_bdd (ha.mul hb).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_mul _ _).trans_le
        (mul_le_mul (hA x) (hB x) (norm_nonneg _) ((norm_nonneg (a x)).trans (hA x))))
  have hQ : Integrable Q J.collisionMeasure :=
    mul_bdd (by fun_prop) (by fun_prop) (fun x => SchwartzMap.norm_le_seminorm ℝ m x.1.2)
      (fun x => bound u (collisionPair x).2.1 x.1.1)
  have hL : Integrable L J.collisionMeasure :=
    mul_bdd (by fun_prop) (by fun_prop) (fun x => bound m (collisionPair x).2.2 x.1.2)
      (fun x => SchwartzMap.norm_le_seminorm ℝ u x.1.1)
  have hD : Integrable D J.collisionMeasure :=
    mul_bdd (by fun_prop) (by fun_prop) (fun x => bound m (collisionPair x).2.2 x.1.2)
      (fun x => bound u (collisionPair x).2.1 x.1.1)
  have hQ₁ : Cutoff.weakCollision J (fun v => m v * f v) g (fun v => (u v : ℂ)) =
      Complex.ofReal (∫ x, Q x ∂J.collisionMeasure) := by
    have he (x : Z) : (m x.1.2 * f x.1.2) * g x.1.1 *
        (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) = Q x := by
      simp only [Q, F, collisionPair]
      ring
    rw [cutoffWeakCollision_eq_pairIntegral (J := J) hk hb (fun v => m v * f v) g u
      (hQ.congr (ae_of_all _ fun x => (he x).symm))]
    simp_rw [he]
  have hQ₂ : Cutoff.weakCollision J (fun v => g v * u v) f (fun v => (m v : ℂ)) =
      Complex.ofReal (∫ x, L x ∂J.collisionMeasure) := by
    let e : Z ≃ᵐ Z := exchangeParticleLabels
    have he : MeasurePreserving e J.collisionMeasure J.collisionMeasure :=
      measurePreserving_collisionLabels hk hb
    have heL (x : Z) : g x.1.2 * u x.1.2 * f x.1.1 *
        (m (postVel x.1.1 x.1.2 x.2) - m x.1.1) = L (e x) := by
      change _ = _ * ((m (collisionPair (exchangeParticleLabels x)).2.2 -
        m (e x).1.2) * u (e x).1.1)
      rw [collisionPair_exchangeParticleLabels]
      change _ = (f x.1.1 * g x.1.2) *
        ((m (postVel x.1.1 x.1.2 x.2) - m x.1.1) * u x.1.2)
      ring
    have hI := (he.integrable_comp_emb e.measurableEmbedding).mpr hL
    rw [cutoffWeakCollision_eq_pairIntegral (J := J) hk hb (fun v => g v * u v) f m
      (hI.congr (ae_of_all _ fun x => (heL x).symm))]
    simp_rw [heL]
    exact congrArg Complex.ofReal (he.integral_comp e.measurableEmbedding L)
  obtain ⟨_, hIn, _, _⟩ := testedCollisionT_cutoff_eq_incoming hK hk hkin hε m f g u
  rw [hIn, hQ₁, hQ₂, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 1
  have he (x : Z) : F x * (m (collisionPair x).2.2 * u (collisionPair x).2.1 -
      m x.1.2 * u x.1.1) = Q x + D x + L x := by
    simp only [F, Q, D, L, backgroundDifferenceIntegrand, collisionPair]
    ring
  change (∫ x : Z, F x * (m (collisionPair x).2.2 * u (collisionPair x).2.1 -
      m x.1.2 * u x.1.1) ∂J.collisionMeasure) = _
  simp_rw [he]
  have h₁ := integral_add (hQ.add hD) hL
  have h₂ := integral_add hQ hD
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁, h₂]
end KineticTheory.Boltzmann.AMUXY.AA
