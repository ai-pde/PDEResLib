import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianPairing

/-! # Velocity norms in the spatial commutator of AMSY Proposition 3.4 -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- The weighted embedding of Schwartz functions into the velocity Lebesgue space. -/
local notation "jL" => weightedSchwartzToLp (E := V)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * g v) q volume`. -/
local notation "N[" w "," q "," g "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * g v) q volume

/-- The norm of `jH s a (weightedSchwartzCLM b g)` equals the norm of `jH s (a + b) g`. -/
private theorem norm_ofRealSchwartz_weight_shift (s a b : ℝ) (g : S) :
    ‖jH s a (weightedSchwartzCLM b g)‖ = ‖jH s (a + b) g‖ := by
  rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
    WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ, ← toReal_enorm, ← toReal_enorm]
  have h : SchwartzMap.smulLeftCLM ℂ (bracketWeight a) (cS (weightedSchwartzCLM b g)) =
      SchwartzMap.smulLeftCLM ℂ (bracketWeight (a + b)) (cS g) := by
    ext v
    rw [smulLeftCLM_bracketWeight_apply, smulLeftCLM_bracketWeight_apply]
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, weightedSchwartzCLM_apply,
      Complex.real_smul, ← Complex.ofReal_mul, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
  rw [enorm_ofSchwartz s a, enorm_ofSchwartz s (a + b), h]

/-- If `3 / 2 + p < k` and `0 ≤ k`, then there exists `A : ℝ` such that `A` is nonnegative and for
every `f : S`, the norm of `weightedSchwartzToIntersection p 0 f` is bounded above by `A * ‖jL k 2
f‖`. -/
private theorem norm_intersection_le_weighted_two {p k : ℝ} (hpk : 3 / 2 + p < k)
    (hk : 0 ≤ k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : S,
      ‖weightedSchwartzToIntersection p 0 f‖ ≤ A * ‖jL k 2 f‖ := by
  obtain ⟨D, hD, h⟩ := exists_eLpNorm_weighted_one_le_two hpk
  refine ⟨D.toReal + 1, by positivity, fun f => ?_⟩
  have ht (w : ℝ) (q : ℝ≥0∞) : N[w,q,f] ≠ ⊤ := weightedSchwartz_eLpNorm_ne_top w q f
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top hD (ht k 2)) (h f.continuous.measurable)
  have h₂ := ENNReal.toReal_mono (ht k 2) (weightedNorm_mono hk 2 f)
  rw [norm_weightedSchwartzToIntersection, norm_weightedSchwartzToLp, add_mul, one_mul]
  exact add_le_add (by simpa only [ENNReal.toReal_mul] using h₁) h₂

set_option maxHeartbeats 800000 in
/-- The velocity estimate for the term T₇,₂ in (3.28). The k weight has
been moved entirely inside the second input and the test. -/
theorem exists_norm_weakCollision_spatial_weighted_second_le {K : CollisionKernel 3}
    {s γ k w : ℝ} {A : ℝ≥0} (hK : HasAngularTailBound K s A) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 3 / 2 + (γ + 2 * s) < w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f g h : S,
      ‖weakCollision K f (weightedSchwartzCLM k g) (cS (weightedSchwartzCLM k h))‖ ≤
        D * ‖jL w 2 f‖ * ‖jH s (k + γ / 2 + 2 * s) g‖ * ‖jH s (k + γ / 2) h‖ := by
  have hExt := exists_weakCollision_weighted_extension
    (m := 0) (σ := 0) hK hfwd hs₀ hs hγ le_rfl (by linarith) hs₀.le hkin
  obtain ⟨C, hC, Q, hQ, he⟩ := hExt
  let p := max (0 - γ / 2) 0 + γ + 2 * s
  have hp : 3 / 2 + p < w := by
    dsimp [p]
    rw [max_eq_right (show 0 - γ / 2 ≤ 0 by linarith), zero_add]
    linarith
  obtain ⟨B, hB, hb⟩ := norm_intersection_le_weighted_two hp (by linarith)
  refine ⟨C * B, by positivity, fun f g h => ?_⟩
  let u := weightedSchwartzCLM k g
  let v := weightedSchwartzCLM k h
  have hF := hb f
  have hE : ‖weakCollision K f u (cS v)‖ ≤ C * ‖weightedSchwartzToIntersection p 0 f‖ *
      ‖jH s (γ / 2 + 2 * s) u‖ * ‖jH s (γ / 2) v‖ := by
    have hef := he f u v
    have hbound := hQ (weightedSchwartzToIntersection p 0 f)
      (jH (s + 0) (γ / 2 + 2 * s + 0) u) (jH (s - 0) (γ / 2 - 0) v)
    rw [hef] at hbound
    have hu : ‖jH (s + 0) (γ / 2 + 2 * s + 0) u‖ = ‖jH s (γ / 2 + 2 * s) u‖ :=
      congrArg₂ (fun r w => ‖jH r w u‖) (add_zero s) (add_zero (γ / 2 + 2 * s))
    have hv : ‖jH (s - 0) (γ / 2 - 0) v‖ = ‖jH s (γ / 2) v‖ :=
      congrArg₂ (fun r w => ‖jH r w v‖) (sub_zero s) (sub_zero (γ / 2))
    rw [hu, hv] at hbound
    exact hbound
  refine hE.trans ?_
  have hg : ‖jH s (γ / 2 + 2 * s) u‖ = ‖jH s (k + γ / 2 + 2 * s) g‖ := by
    rw [norm_ofRealSchwartz_weight_shift,
      show γ / 2 + 2 * s + k = k + γ / 2 + 2 * s by ring]
  have hh : ‖jH s (γ / 2) v‖ = ‖jH s (k + γ / 2) h‖ := by
    rw [norm_ofRealSchwartz_weight_shift, add_comm (γ / 2)]
  rw [hg, hh, mul_assoc C B]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hC) (norm_nonneg _))
    (norm_nonneg _)


/-- The extended norm of `(WeightedBesselPotentialSpace.ofSchwartz (cS g) : H 0 w 2)` equals
`N[w,2,g]`. -/
private theorem enorm_ofRealSchwartz_zero (w : ℝ) (g : S) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) : H 0 w 2)‖ₑ = N[w,2,g] := by
  rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    BesselPotentialSpace.enorm_ofSchwartz_zero]
  apply eLpNorm_congr_norm_ae
  refine ae_of_all _ fun v => ?_
  rw [smulLeftCLM_bracketWeight_apply]
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, norm_smul, Complex.norm_real,
    norm_mul]

/-- If `r ≤ s`, then the extended norm of `(WeightedBesselPotentialSpace.ofSchwartz g : H r w 2)`
is bounded above by the extended norm of `(WeightedBesselPotentialSpace.ofSchwartz g : H s w 2)`.
-/
private theorem enorm_ofSchwartz_order_le {r s : ℝ} (hrs : r ≤ s) (w : ℝ)
    (g : 𝓢(V, ℂ)) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz g : H r w 2)‖ₑ ≤
      ‖(WeightedBesselPotentialSpace.ofSchwartz g : H s w 2)‖ₑ := by
  rw [enorm_ofSchwartz, enorm_ofSchwartz]
  apply eLpNorm_mono
  intro v
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _),
    Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hrs) (norm_nonneg _)

/-- If `u ≤ w` and `0 ≤ s`, then `N[u,2,g]` is bounded above by the extended norm of
`(WeightedBesselPotentialSpace.ofSchwartz (cS g) : H s w 2)`. -/
private theorem enorm_weighted_two_le_ofSchwartz {u w : ℝ} (huw : u ≤ w)
    {s : ℝ} (hs : 0 ≤ s) (g : S) :
    N[u,2,g] ≤ ‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) : H s w 2)‖ₑ := by
  refine (weightedNorm_mono huw 2 g).trans ?_
  rw [← enorm_ofRealSchwartz_zero w g]
  exact enorm_ofSchwartz_order_le hs w (cS g)

set_option maxHeartbeats 900000 in
/-- The velocity commutator term T₇,₁ of (3.29), at the large velocity
weights used for Theorem 1.1. The right side displays the two choices
of factor carrying velocity Sobolev regularity. -/
theorem exists_enorm_spatial_velocity_commutator_weightedL2_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f g h : S,
      ‖weakCollision K f g (weightedSchwartzCLM k (weightedSchwartzCLM k h)) -
          weakCollision K f (weightedSchwartzCLM k g) (weightedSchwartzCLM k h)‖ₑ ≤
        A * (N[k,2,f] * ‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
            H s (k + γ / 2) 2)‖ₑ +
          N[k + γ / 2,2,f] * N[k,2,g]) *
        ‖(WeightedBesselPotentialSpace.ofSchwartz (cS h) : H s (k + γ / 2) 2)‖ₑ := by
  have hw₁ : (3 / 2 : ℝ) + (4 + γ) < k :=
    by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hw₂ : (3 / 2 : ℝ) + (3 + γ + 2 * s) < k :=
    by linarith [le_max_right (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨D, hD, hb⟩ := exists_enorm_weight_commutator_le (k := k) hK hfwd hk hkin hs₀.le hs
    hγ hγ₁ (by linarith)
  let P := partnerAngularMoment K γ k
  have hP : P ≠ ⊤ := partnerAngularMoment_ne_top hK hfwd hs₀.le (by linarith)
  obtain ⟨B, hB, hmoment⟩ := exists_eLpNorm_weighted_one_le_two hw₁
  obtain ⟨E, hE, hodd⟩ := exists_eLpNorm_weighted_one_le_two hw₂
  let t := (3 * s - 1) / 2
  let q := γ / 2 + t - 1
  have hq : q + k ≤ k + γ / 2 := by dsimp [q, t]; linarith
  obtain ⟨L, hL, hnorm⟩ := WeightedBesselPotentialSpace.exists_norm_le_of_weight_le
    (E := V) (F := ℂ) s hq
  let A := P * B + D * (3 * B + (E + 1) * ENNReal.ofReal L)
  have threeFinite : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine ⟨A, by unfold A; finiteness, fun f g h => ?_⟩
  let v := weightedSchwartzCLM k h
  let F := N[k,2,f]
  let G := N[k,2,g]
  let X (a : S) := ‖(WeightedBesselPotentialSpace.ofSchwartz (cS a) : H s (k + γ / 2) 2)‖ₑ
  have hm (a : S) {p : ℝ} (hp : p ≤ 4 + γ) : N[p,1,a] ≤ B * N[k,2,a] :=
    (weightedNorm_mono hp _ a).trans (hmoment a.continuous.measurable)
  have hwTest (q : ℝ) : N[q,2,v] = N[q + k,2,h] := by
    simp only [v, weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos _)]
  have hv₁ : N[γ / 2,2,v] ≤ X h := by
    rw [hwTest, add_comm (γ / 2)]
    exact enorm_weighted_two_le_ofSchwartz le_rfl hs₀.le h
  have hv₀ : N[0,2,v] ≤ X h :=
    (weightedNorm_mono (by positivity : (0 : ℝ) ≤ γ / 2) 2 v).trans hv₁
  have hbG : N[k + γ / 2,2,g] ≤ X g := enorm_weighted_two_le_ofSchwartz le_rfl hs₀.le g
  have hF : F ≤ N[k + γ / 2,2,f] := weightedNorm_mono (by linarith) 2 f
  have hG : G ≤ X g := enorm_weighted_two_le_ofSchwartz (by linarith) hs₀.le g
  have he : weightCommutatorSobolevError s γ k f g v ≤
      ((E + 1) * ENNReal.ofReal L) * (F * X g) * X h := by
    by_cases hsm : s < 1 / 2
    · simp only [weightCommutatorSobolevError, if_pos hsm, zero_le]
    let u := cS (weightedSchwartzCLM k g)
    have ht : t ≤ s := by dsimp [t]; linarith
    have h₀ : N[3 + γ + 2 * s,1,f] + N[1,2,f] ≤ (E + 1) * F := by
      rw [add_mul, one_mul]
      exact add_le_add (hodd f.continuous.measurable)
        (weightedNorm_mono (by linarith) 2 f)
    have h₁ : ‖(WeightedBesselPotentialSpace.ofSchwartz u : H t q 2)‖ₑ ≤
        ENNReal.ofReal L * X g := by
      have hs' := enorm_ofSchwartz_order_le ht q u
      have hshift : ‖(WeightedBesselPotentialSpace.ofSchwartz u : H s q 2)‖ₑ =
          ‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) : H s (q + k) 2)‖ₑ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
        simpa only [toReal_enorm, WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ, u] using
          norm_ofRealSchwartz_weight_shift s q k g
      have hinc := hnorm
        (WeightedBesselPotentialSpace.ofSchwartz (cS g) : H s (k + γ / 2) 2)
        (WeightedBesselPotentialSpace.ofSchwartz (cS g) : H s (q + k) 2)
        (by simp only [WeightedBesselPotentialSpace.toDistribution_ofSchwartz])
      have he' := ENNReal.ofReal_le_ofReal hinc
      rw [ENNReal.ofReal_mul hL, ofReal_norm, ofReal_norm] at he'
      exact hs'.trans (hshift.le.trans he')
    simp only [weightCommutatorSobolevError, if_neg hsm]
    exact (mul_le_mul' (mul_le_mul' h₀ h₁) hv₁).trans_eq (by ac_rfl)
  let Z := F * X g + N[k + γ / 2,2,f] * G
  have hA1 : N[k + γ / 2,2,f] * G ≤ Z := le_add_of_nonneg_left (zero_le)
  have hA2 : F * X g ≤ Z := le_add_of_nonneg_right (zero_le)
  have hlead :
      P * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,v] ≤ P * B * Z * X h := by
    calc
      _ ≤ P * (B * G) * N[k + γ / 2,2,f] * X h :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (hm g (by linarith))) le_rfl) hv₁
      _ = P * B * (N[k + γ / 2,2,f] * G) * X h := by ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hA1) le_rfl
  have hregular1 : N[1 + γ,1,g] * N[k,2,f] * N[0,2,v] ≤ B * Z * X h := by
    calc
      _ ≤ (B * G) * N[k + γ / 2,2,f] * X h :=
        mul_le_mul' (mul_le_mul' (hm g (by linarith)) hF) hv₀
      _ = B * (N[k + γ / 2,2,f] * G) * X h := by ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hA1) le_rfl
  have hregular2 : N[4 + γ,1,f] * N[k,2,g] * N[0,2,v] ≤ B * Z * X h := by
    calc
      _ ≤ (B * F) * X g * X h := mul_le_mul' (mul_le_mul' (hm f le_rfl) hG) hv₀
      _ = B * (F * X g) * X h := by ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hA2) le_rfl
  have hregular3 : N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,v] ≤ B * Z * X h := by
    calc
      _ ≤ (B * F) * X g * X h :=
        mul_le_mul' (mul_le_mul' (hm f (by linarith)) hbG) hv₁
      _ = B * (F * X g) * X h := by ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hA2) le_rfl
  have hodd' := he.trans (mul_le_mul' (mul_le_mul' le_rfl hA2) (le_rfl (a := X h)))
  have hW₁ : (weightedSchwartzCLM k v : V → ℝ) = fun x => bracket x ^ k * v x :=
    funext (weightedSchwartzCLM_apply k v)
  have hW₂ : (weightedSchwartzCLM k g : V → ℝ) = fun x => bracket x ^ k * g x :=
    funext (weightedSchwartzCLM_apply k g)
  change ‖weakCollision K f g (weightedSchwartzCLM k v) -
    weakCollision K f (weightedSchwartzCLM k g) v‖ₑ ≤ A * Z * X h
  rw [hW₁, hW₂]
  refine (hb f g v).trans ((add_le_add hlead (mul_le_mul' le_rfl
    (add_le_add (add_le_add (add_le_add hregular1 hregular2) hregular3) hodd'))).trans_eq ?_)
  unfold A
  rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num]
  simp only [add_mul, mul_add, one_mul, mul_assoc, add_assoc]


/-- The commutator bound on the fractional dissipation space. -/
theorem exists_enorm_spatial_velocity_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f g h : S,
      ‖weakCollision K f g (weightedSchwartzCLM k (weightedSchwartzCLM k h)) -
          weakCollision K f (weightedSchwartzCLM k g) (weightedSchwartzCLM k h)‖ₑ ≤
        A * (N[k,2,f] * ‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
            H s (k + γ / 2) 2)‖ₑ +
          ‖(WeightedBesselPotentialSpace.ofSchwartz (cS f) : H s (k + γ / 2) 2)‖ₑ * N[k,2,g]) *
        ‖(WeightedBesselPotentialSpace.ofSchwartz (cS h) : H s (k + γ / 2) 2)‖ₑ := by
  obtain ⟨A, hA, h⟩ := exists_enorm_spatial_velocity_commutator_weightedL2_le
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨A, hA, fun f g v => (h f g v).trans ?_⟩
  gcongr
  exact enorm_weighted_two_le_ofSchwartz le_rfl hs₀.le f

/-- The norm of `weakCollision K f g (cS h)` equals the norm of `weakCollision K f g h`. -/
private theorem norm_weakCollision_test_ofReal_eq (K : CollisionKernel 3)
    (f g h : S) : ‖weakCollision K f g (cS h)‖ = ‖weakCollision K f g h‖ := by
  have he : (cS h : V → ℂ) = fun v => (h v : ℂ) := by
    funext v
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  rw [he, weakCollision_ofReal_schwartz_test K f g h h.differentiable, Complex.norm_real]

/-- The norm of `(WeightedBesselPotentialSpace.ofSchwartz (cS f) : H 0 w 2)` equals the norm of
`jL w 2 f`. -/
private theorem norm_ofRealSchwartz_zero_eq (w : ℝ) (f : S) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz (cS f) : H 0 w 2)‖ = ‖jL w 2 f‖ := by
  rw [← toReal_enorm, enorm_ofRealSchwartz_zero, norm_weightedSchwartzToLp]

set_option maxHeartbeats 700000 in
/-- The velocity estimate before the spatial Leibniz sum in (3.26), for
the large weights of the local-existence proof. -/
theorem exists_norm_weakCollision_spatial_weightedL2_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let Y (a : S) := ‖(WeightedBesselPotentialSpace.ofSchwartz (cS a) : H 0 k 2)‖
    let Z (a : S) := ‖(WeightedBesselPotentialSpace.ofSchwartz (cS a) : H 0 (k + γ / 2) 2)‖
    let D (a : S) := ‖(WeightedBesselPotentialSpace.ofSchwartz (cS a) : H s (k + γ / 2) 2)‖
    let E (a : S) :=
      ‖(WeightedBesselPotentialSpace.ofSchwartz (cS a) : H s (k + γ / 2 + 2 * s) 2)‖
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f g h : S,
      ‖weakCollision K f g (cS (weightedSchwartzCLM k (weightedSchwartzCLM k h)))‖ ≤
        A * (Y f * (D g + E g) + Z f * Y g) * D h := by
  intro Y Z D E
  have hw' : 3 / 2 + (γ + 2 * s) < k := by
    linarith [le_max_right (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨B, hB, hb⟩ := exists_norm_weakCollision_spatial_weighted_second_le (k := k)
    hK hfwd hs₀ hs hγ hkin hw'
  obtain ⟨F, hF, hf⟩ := exists_enorm_spatial_velocity_commutator_weightedL2_le hK hfwd hk hkin
    hs₀ hs hγ hγ₁ hw
  refine ⟨F.toReal + B, by positivity, fun f g h => ?_⟩
  let h' := weightedSchwartzCLM k h
  let A := weakCollision K f g (weightedSchwartzCLM k h')
  let L := weakCollision K f (weightedSchwartzCLM k g) h'
  have he : A = (A - L) + L := by ring
  rw [norm_weakCollision_test_ofReal_eq, show weakCollision K f g
      (weightedSchwartzCLM k h') = A from rfl, he]
  have hf' := hf f g h
  have hA : ‖A - L‖ ≤ F.toReal * (Y f * D g + Z f * Y g) * D h := by
    have hn (w : ℝ) (a : S) : N[w,2,a] ≠ ⊤ := weightedSchwartz_eLpNorm_ne_top _ _ _
    have h₁ := ENNReal.mul_ne_top (hn k f) (enorm_ne_top (x :=
      (WeightedBesselPotentialSpace.ofSchwartz (cS g) : H s (k + γ / 2) 2)))
    have h₂ := ENNReal.mul_ne_top (hn (k + γ / 2) f) (hn k g)
    have hFin := ENNReal.mul_ne_top (ENNReal.mul_ne_top hF (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩))
      (enorm_ne_top (x := (WeightedBesselPotentialSpace.ofSchwartz (cS h) : H s (k + γ / 2) 2)))
    have h := ENNReal.toReal_mono hFin hf'
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add h₁ h₂,
      ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm, toReal_enorm, toReal_enorm] at h
    have hYeq (z : S) : (N[k,2,z]).toReal = Y z := by
      unfold Y
      rw [← enorm_ofRealSchwartz_zero k z, toReal_enorm]
    have hZeq : (N[k + γ / 2,2,f]).toReal = Z f := by
      unfold Z
      rw [← enorm_ofRealSchwartz_zero (k + γ / 2) f, toReal_enorm]
    simpa only [A, L, h', hYeq, hZeq, D] using h
  have hL : ‖L‖ ≤ B * Y f * E g * D h := by
    simpa only [L, h', Y, D, E, norm_weakCollision_test_ofReal_eq,
      WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ, norm_ofRealSchwartz_zero_eq] using hb f g h
  refine (norm_add_le _ _).trans ((add_le_add hA hL).trans ?_)
  have hY (a : S) : 0 ≤ Y a := norm_nonneg _
  have hD (a : S) : 0 ≤ D a := norm_nonneg _
  have hE (a : S) : 0 ≤ E a := norm_nonneg _
  have h₀ : Y f * D g + Z f * Y g ≤ Y f * (D g + E g) + Z f * Y g :=
    add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hE g)) (hY f)) le_rfl
  have h₁ : Y f * E g ≤ Y f * (D g + E g) + Z f * Y g := by
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (a := E g) (hD g)) (hY f)
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (hY g)))
  calc
    _ ≤ F.toReal * (Y f * (D g + E g) + Z f * Y g) * D h +
        B * (Y f * (D g + E g) + Z f * Y g) * D h := by
      rw [mul_assoc B (Y f)]
      exact add_le_add (by gcongr) (by gcongr)
    _ = _ := by ring


/-- The velocity bound used by the spatial Leibniz estimate. -/
theorem exists_norm_weakCollision_spatial_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k) :
    let Y (a : S) := ‖(WeightedBesselPotentialSpace.ofSchwartz (cS a) : H 0 k 2)‖
    let D (a : S) := ‖(WeightedBesselPotentialSpace.ofSchwartz (cS a) : H s (k + γ / 2) 2)‖
    let E (a : S) :=
      ‖(WeightedBesselPotentialSpace.ofSchwartz (cS a) : H s (k + γ / 2 + 2 * s) 2)‖
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f g h : S,
      ‖weakCollision K f g (cS (weightedSchwartzCLM k (weightedSchwartzCLM k h)))‖ ≤
        A * (Y f * (D g + E g) + D f * Y g) * D h := by
  intro Y D E
  obtain ⟨A, hA, h⟩ :=
    exists_norm_weakCollision_spatial_weightedL2_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨A, hA, fun f g v => (h f g v).trans ?_⟩
  gcongr
  have hle := WeightedBesselPotentialSpace.norm_inclusion_apply_le hs₀.le
    (WeightedBesselPotentialSpace.ofSchwartz (cS f) : H s (k + γ / 2) 2)
  rw [show WeightedBesselPotentialSpace.inclusion ℂ hs₀.le
      (WeightedBesselPotentialSpace.ofSchwartz (cS f) : H s (k + γ / 2) 2) =
      WeightedBesselPotentialSpace.ofSchwartz (cS f) from by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz]] at hle
  exact hle

set_option maxHeartbeats 600000 in
/-- Real multilinearity of the weighted cancellation-form pairing on the
velocity core used in the spatial Leibniz expansion. -/
theorem exists_weighted_schwartzCollision_trilinear {K : CollisionKernel 3} {s γ k : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hk : 0 ≤ k)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ T : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℂ, ∀ f g h : S,
      T f g h = weakCollision K f g (cS (weightedSchwartzCLM k (weightedSchwartzCLM k h))) := by
  obtain ⟨_, _, Q, _, hQ⟩ := exists_weakCollision_weighted_extension
    (m := k) (σ := 0) hK hfwd hs₀ hs hγ hk (by linarith) hs₀.le hkin
  let p := max (k - γ / 2) 0 + γ + 2 * s
  let L := (jH (s - 0) (γ / 2 - k)).comp
    ((weightedSchwartzCLM k).toLinearMap.comp (weightedSchwartzCLM k).toLinearMap)
  let T₁ (f g : S) := ((Q (weightedSchwartzToIntersection p 0 f)
    (jH (s + 0) (γ / 2 + 2 * s + k) g)).toLinearMap).comp L
  let T := LinearMap.mk₂ ℝ T₁
    (fun f f' g => by ext h; simp [T₁])
    (fun r f g => by ext h; simp [T₁])
    (fun f g g' => by ext h; simp [T₁])
    (fun r f g => by ext h; simp [T₁])
  refine ⟨T, fun f g h => ?_⟩
  exact hQ f g (weightedSchwartzCLM k (weightedSchwartzCLM k h))

/-- If `s ≤ t` and `u ≤ v`, then there exists `C : ℝ` such that `C` is nonnegative and for every
`f : S`, the norm of `jH s u f` is bounded above by `C * ‖jH t v f‖`. -/
private theorem exists_realSchwartz_order_weight_bound {s t u v : ℝ}
    (hs : s ≤ t) (hw : u ≤ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : S, ‖jH s u f‖ ≤ C * ‖jH t v f‖ := by
  let E : H t v 2 →L[ℂ] H s u 2 :=
    (WeightedBesselPotentialSpace.inclusionWeight ℂ hw).comp
      (WeightedBesselPotentialSpace.inclusion ℂ hs)
  refine ⟨‖E‖, norm_nonneg _, fun f => ?_⟩
  have hE : E (WeightedBesselPotentialSpace.ofSchwartz (cS f)) =
      WeightedBesselPotentialSpace.ofSchwartz (cS f) := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [E, ContinuousLinearMap.comp_apply,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
      WeightedBesselPotentialSpace.toDistribution_inclusion,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
    WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ, ← hE]
  exact E.le_opNorm _

/-- Proposition 2.2 on the viscous domain (7.10), with all of the
additional test weight paid for by that domain. This leaves a weighted
order-zero norm in the frozen slot of the projected time derivative. -/
theorem exists_norm_weakCollision_viscous_core_le {K : CollisionKernel 3}
    {s γ w r : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hkin : ∀ q ≥ 0, K.kin q = q ^ γ)
    (hr : 3 / 2 + γ + 2 * s < r) (hw : r ≤ w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ F f h : S,
      ‖weakCollision K F f (cS (weightedSchwartzCLM (2 * w) h))‖ ≤
        A * ‖jH 0 w F‖ * ‖jH 1 (w + r) f‖ * ‖jH 1 (w + r) h‖ := by
  let m := w - r + γ / 2
  let p := max (m - γ / 2) 0 + γ + 2 * s
  let u := γ / 2 + 2 * s + m
  let v := γ / 2 - m
  have hm : 0 ≤ m := by unfold m; linarith
  have hp : p = w - r + γ + 2 * s := by
    have he : m - γ / 2 = w - r := by dsimp [m]; ring
    unfold p
    rw [he, max_eq_left (sub_nonneg.mpr hw)]
  have hu : u ≤ w + r := by dsimp [u, m]; linarith
  have hv : v + 2 * w = w + r := by dsimp [v, m]; ring
  obtain ⟨B, hB, hi⟩ := norm_intersection_le_weighted_two
    (show 3 / 2 + p < w by rw [hp]; linarith) (by linarith : 0 ≤ w)
  have hExt := exists_weakCollision_weighted_extension (m := m) (σ := 0)
    hK hfwd hs₀ hs hγ hm (by linarith) hs₀.le hkin
  obtain ⟨C, hC, Q, hQ, he⟩ := hExt
  have hs₁ : s + 0 ≤ 1 := by linarith
  have hs₂ : s - 0 ≤ 1 := by linarith
  obtain ⟨E, hE, hEf⟩ := exists_realSchwartz_order_weight_bound hs₁ hu
  obtain ⟨D, hD, hDh⟩ := exists_realSchwartz_order_weight_bound
    (u := w + r) (v := w + r) hs₂ le_rfl
  refine ⟨C * B * E * D, by positivity, fun F f h => ?_⟩
  rw [← he F f (weightedSchwartzCLM (2 * w) h)]
  have hF : ‖weightedSchwartzToIntersection p 0 F‖ ≤ B * ‖jH 0 w F‖ :=
    (hi F).trans_eq (by rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
      norm_ofRealSchwartz_zero_eq w F])
  have hh : ‖jH (s - 0) v (weightedSchwartzCLM (2 * w) h)‖ ≤ D * ‖jH 1 (w + r) h‖ := by
    rw [norm_ofRealSchwartz_weight_shift, hv]
    exact hDh h
  calc
    _ ≤ C * ‖weightedSchwartzToIntersection p 0 F‖ * ‖jH (s + 0) u f‖ *
        ‖jH (s - 0) v (weightedSchwartzCLM (2 * w) h)‖ := hQ _ _ _
    _ ≤ C * (B * ‖jH 0 w F‖) * (E * ‖jH 1 (w + r) f‖) *
        (D * ‖jH 1 (w + r) h‖) := by gcongr; exact hEf f
    _ = _ := by ring


end KineticTheory.Boltzmann.AMSY
