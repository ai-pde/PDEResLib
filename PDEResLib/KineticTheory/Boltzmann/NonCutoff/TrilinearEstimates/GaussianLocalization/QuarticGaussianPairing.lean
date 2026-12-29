import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.QuarticGaussianEstimate
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.RegularizedInputEstimate

/-!
# Quartic Gaussian part of the perturbative pairing

The symmetrized estimate in AMUXY JFA (2012), Proposition 3.7.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- An ordered pair of velocities. -/
local notation "P" => (V × V)

/-- Local notation for `(P × sphere (0 : V) 1)`. -/
local notation "Z" => (P × sphere (0 : V) 1)

/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- Pointwise bound for the test difference with a quartic Gaussian difference. -/
private theorem regularized_quartic_test_pointwise {a b γ W : ℝ} (hW : 0 ≤ W)
    (hq : ∀ v u : V, (‖v - u‖ ^ γ / bracket ‖v - u‖ ^ γ) ^ 2 *
      ((M v ^ a - M u ^ a) ^ 4) ^ 2 ≤ W)
    (g : V → ℝ) (x : Z) :
    let q (p : P) := (M p.1 ^ a - M p.2 ^ a) ^ 4 * M p.2 ^ b
    let T (p : P) := M p.2 ^ b * g p.1
    let k (p : P) := ‖p.1 - p.2‖ ^ γ / bracket ‖p.1 - p.2‖ ^ γ
    let p := (collisionPair x).1
    let p' := (collisionPair x).2
    ENNReal.ofReal (k p ^ 2 * (q p * T p - q p' * T p') ^ 2 /
      (M p.2 ^ (2 * b) + M p'.2 ^ (2 * b))) ≤
      ENNReal.ofReal W * ENNReal.ofReal ((T p - T p') ^ 2) +
        ENNReal.ofReal (k p' ^ 2 * (q p - q p') ^ 2 * g p'.1 ^ 2) := by
  intro q T' k p p'
  let m (v : V) := M v ^ b
  let Q (p : P) := (M p.1 ^ a - M p.2 ^ a) ^ 4
  let T (_ : V → ℝ) (p : P) := T' p
  have hkin : k p' = k p := by
    unfold k p' p collisionPair
    dsimp only
    rw [norm_postVel_sub_postVelStar (norm_eq_of_mem_sphere x.2)]
  have hmpow (v : V) : M v ^ (2 * b) = m v ^ 2 := by
    unfold m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos _).le, mul_comm b]
    norm_num
  let S := m p.2 ^ 2 + m p'.2 ^ 2
  have hS : 0 < S := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (Real.rpow_pos_of_pos (stdMaxwellian_pos _) _)) (sq_nonneg _)
  let A := k p * Q p * (T g p - T g p')
  let E := k p * (q p - q p') * g p'.1
  have hEq : k p * (q p * T g p - q p' * T g p') = A * m p.2 + E * m p'.2 := by
    dsimp only [A, E, q, Q, T, T', m]
    ring
  have hD : A ^ 2 ≤ W * (T g p - T g p') ^ 2 := by
    dsimp only [A]
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (hq p.1 p.2) (sq_nonneg _)
  have hi : (A * m p.2 + E * m p'.2) ^ 2 / S ≤ A ^ 2 + E ^ 2 := by
    apply (div_le_iff₀ hS).mpr
    dsimp only [S]
    nlinarith only [sq_nonneg (A * m p'.2 - E * m p.2)]
  have hpt : k p ^ 2 * (q p * T g p - q p' * T g p') ^ 2 / S ≤
      W * (T g p - T g p') ^ 2 + k p' ^ 2 * (q p - q p') ^ 2 * g p'.1 ^ 2 := by
    rw [← mul_pow, hEq, hkin]
    have he : E ^ 2 = k p ^ 2 * (q p - q p') ^ 2 * g p'.1 ^ 2 := by
      dsimp only [E]
      ring
    rw [← he]
    exact hi.trans (add_le_add hD le_rfl)
  change ENNReal.ofReal (k p ^ 2 * (q p * T g p - q p' * T g p') ^ 2 /
    (M p.2 ^ (2 * b) + M p'.2 ^ (2 * b))) ≤
    ENNReal.ofReal W * ENNReal.ofReal ((T g p - T g p') ^ 2) +
      ENNReal.ofReal (k p' ^ 2 * (q p - q p') ^ 2 * g p'.1 ^ 2)
  simp only [hmpow]
  rw [← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hpt

/-- The squared test factor for the quartic terms, with the original
singular power transferred to the regularized collision measure. -/
theorem exists_lintegral_regularized_quartic_test_sq_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {a b : ℝ} (ha : 0 < a) (h : 0 < b) :
    let q (p : P) := (M p.1 ^ a - M p.2 ^ a) ^ 4 * M p.2 ^ b
    let T (g : V → ℝ) (p : P) := M p.2 ^ b * g p.1
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(V, ℝ),
      (∫⁻ x : Z, ENNReal.ofReal
        ((‖x.1.1 - x.1.2‖ ^ γ / bracket ‖x.1.1 - x.1.2‖ ^ γ) ^ 2 *
          (q (collisionPair x).1 * T g (collisionPair x).1 -
            q (collisionPair x).2 * T g (collisionPair x).2) ^ 2 /
          (M x.1.2 ^ (2 * b) + M (postVelStar x.1.1 x.1.2 x.2) ^ (2 * b)))
            ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * nonIsotropicEnergy K g := by
  intro q T
  let R := K.regularizedPower γ
  let m (v : V) := M v ^ b
  have hγs : -(3 : ℝ) < γ + 2 * s := by linarith
  obtain ⟨A, hA, A₁, hA₁, hAπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨B, hB, hweight⟩ :=
    exists_lintegral_weighted_sq_le_nonIsotropicEnergy hb (by decide) hs.le
      hA₁ hAπ hc hlo hk
  obtain ⟨D, hD, hdif⟩ :=
    hA.exists_lintegral_regularized_test_product_sub_sq_le hfwd (by decide) hs.le hs' hγs h
  obtain ⟨E, hE, herror⟩ :=
    hA.exists_lintegral_quartic_post_sub_sq_le hfwd (by decide) hs.le hs' hγ hγs ha h
  obtain ⟨J, hJ, henergy⟩ :=
    exists_collisionDifferenceEnergyWith_regularized_maxwellian_rpow_le_nonIsotropicEnergy
      K hs hs' hγ hb₀ hfwd hb hmass hk hasymp (ρ := 2 * b) (by positivity)
  obtain ⟨W, hW, hq⟩ := exists_kineticPower_div_regularized_mul_quartic_sq_le
    (d := 3) ha hγ
  refine ⟨ENNReal.ofReal W * (2 * J + D * B) + E * B, by finiteness, fun g ↦ ?_⟩
  let k (p : P) := ‖p.1 - p.2‖ ^ γ / bracket ‖p.1 - p.2‖ ^ γ
  let U (p : P × P) := ENNReal.ofReal ((T g p.1 - T g p.2) ^ 2)
  let V' (p : P × P) := ENNReal.ofReal ((k p.1) ^ 2 *
    (q p.2 - q p.1) ^ 2 * g p.1.1 ^ 2)
  have hkR : Measurable R.kin := by
    change Measurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  have hM : Continuous (M : V → ℝ) := continuous_maxwellian
  have hMa : Continuous (fun v : V ↦ M v ^ a) :=
    hM.rpow_const fun v ↦ Or.inl (stdMaxwellian_pos v).ne'
  have hm : Continuous m := hM.rpow_const fun v ↦ Or.inl (stdMaxwellian_pos v).ne'
  have hqM : Measurable q := by dsimp [q]; fun_prop
  have hTM : Measurable (T g) := by dsimp [T]; fun_prop
  have hkM : Measurable k := by
    unfold k
    simp only [bracket_rpow_eq]
    fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hV' : Measurable V' := by unfold V'; fun_prop
  let M₁ (x : Z) := U (collisionPair x)
  let M₂ (x : Z) := V' (collisionPair x).swap
  have hM₁ : Measurable M₁ := hU.comp continuous_collisionPair.measurable
  have hM₂ : Measurable M₂ :=
    hV'.comp (measurable_swap.comp continuous_collisionPair.measurable)
  have hswap : (∫⁻ x : Z, M₂ x ∂ R.collisionMeasure) =
      ∫⁻ x : Z, V' (collisionPair x) ∂ R.collisionMeasure := by
    change (∫⁻ x : Z, V' ((Prod.swap ∘ collisionPair) x) ∂ R.collisionMeasure) = _
    rw [← lintegral_map hV' (measurable_swap.comp continuous_collisionPair.measurable),
      ← map_collisionPair_eq R hkR hb, lintegral_map hV' continuous_collisionPair.measurable]
  let c₁ := ENNReal.ofReal W
  refine (lintegral_mono (g := fun x ↦ c₁ * M₁ x + M₂ x) fun x ↦ ?_).trans ?_
  · exact regularized_quartic_test_pointwise hW hq g x
  · rw [lintegral_add_left (hM₁.const_mul _), lintegral_const_mul _ hM₁,
      hswap, add_mul, mul_assoc c₁, mul_assoc E]
    apply add_le_add
    · refine mul_le_mul_right ((hdif g.continuous.measurable).trans ?_) _
      rw [add_mul, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul_right (henergy g) _)
        (mul_le_mul_right (hweight g g.continuous.measurable) _)
    · exact (herror g.continuous.measurable).trans
        (mul_le_mul_right (hweight g g.continuous.measurable) _)

/-- Exchanging the collision partners reduces the squared input difference to one Gaussian weight.
-/
private theorem lintegral_quartic_input_sq_exchange
    (R : CollisionKernel 3) (hkR : Measurable R.kin) (hb : Measurable R.ang)
    (b : ℝ) (f g : 𝓢(V, ℝ)) :
    let m (v : V) := M v ^ (2 * b)
    let P' := perturbationInputDifference f g
    let w (p : P × P) := Real.sqrt (m p.1.2 + m p.2.2)
    let F (x : Z) := ‖w (collisionPair x) * P' (collisionPair x)‖ₑ
    (∫⁻ x : Z, F x ^ (2 : ℝ) ∂ R.collisionMeasure) =
      2 * ∫⁻ x : Z, ENNReal.ofReal (m x.1.2 * P' (collisionPair x) ^ 2)
        ∂ R.collisionMeasure := by
  intro m P' w F
  have hM : Continuous (M : V → ℝ) := continuous_maxwellian
  have hm : Continuous m := hM.rpow_const fun v ↦ Or.inl (stdMaxwellian_pos v).ne'
  have hw_sq (p : P × P) : w p ^ 2 = m p.1.2 + m p.2.2 :=
    Real.sq_sqrt (le_of_lt (add_pos (Real.rpow_pos_of_pos (stdMaxwellian_pos _) _)
      (Real.rpow_pos_of_pos (stdMaxwellian_pos _) _)))
  have hsquare (z : ℝ) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (z ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  have hF₂ (x : Z) : F x ^ (2 : ℝ) = ENNReal.ofReal
      (m (collisionPair x).1.2 * P' (collisionPair x) ^ 2) +
    ENNReal.ofReal (m (collisionPair x).2.2 * P' (collisionPair x) ^ 2) := by
    unfold F
    have hm₀ (v : V) : 0 ≤ m v := Real.rpow_nonneg (stdMaxwellian_pos _).le _
    rw [hsquare, mul_pow, hw_sq, add_mul,
      ENNReal.ofReal_add (mul_nonneg (hm₀ _) (sq_nonneg _)) (mul_nonneg (hm₀ _) (sq_nonneg _))]
  let U (p : P × P) := ENNReal.ofReal (m p.1.2 * P' p ^ 2)
  have hP' : Measurable P' := by unfold P' perturbationInputDifference; fun_prop
  have hUM : Measurable U :=
    ((hm.measurable.comp (measurable_snd.comp measurable_fst)).mul
      (hP'.pow_const 2)).ennreal_ofReal
  have hswap : (∫⁻ x : Z, ENNReal.ofReal
      (m (collisionPair x).2.2 * P' (collisionPair x) ^ 2) ∂ R.collisionMeasure) =
        ∫⁻ x : Z, U (collisionPair x) ∂ R.collisionMeasure := by
    have h₁ : (fun x : Z ↦ ENNReal.ofReal
      (m (collisionPair x).2.2 * P' (collisionPair x) ^ 2)) =
        U ∘ Prod.swap ∘ collisionPair := by
      funext x
      dsimp only [Function.comp_apply, U, P', perturbationInputDifference, Prod.fst_swap,
        Prod.snd_swap]
      ring_nf
    rw [h₁]
    change (∫⁻ x : Z, U ((Prod.swap ∘ collisionPair) x) ∂ R.collisionMeasure) = _
    rw [← lintegral_map hUM (measurable_swap.comp continuous_collisionPair.measurable),
      ← map_collisionPair_eq R hkR hb, lintegral_map hUM continuous_collisionPair.measurable]
  simp_rw [hF₂]
  have hU' : Measurable (fun x : Z ↦
      ENNReal.ofReal (m (collisionPair x).1.2 * P' (collisionPair x) ^ 2)) :=
    hUM.comp continuous_collisionPair.measurable
  rw [lintegral_add_left hU', hswap, ← two_mul]
  rfl

/-- AMUXY JFA (2012), Proposition 3.7, for a single quartic
monomial in Lemma 3.6, with the extra output Gaussian included in the test. -/
theorem exists_lintegral_enorm_quartic_collision_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {a b : ℝ} (ha : 0 < a) (h : 0 < b) :
    let q (g : V → ℝ) (p : P) :=
      (M p.1 ^ a - M p.2 ^ a) ^ 4 * M p.2 ^ b * (M p.2 ^ b * g p.1)
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g u : 𝓢(V, ℝ),
      (∫⁻ x : Z, ‖perturbationInputDifference f g (collisionPair x) *
        (q u (collisionPair x).1 - q u (collisionPair x).2)‖ₑ ∂K.collisionMeasure) ≤
        D * (L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
          min (L 0 f * L β g) (L β f * L 0 g)) ^ (1 / 2 : ℝ) *
          (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ) := by
  intro q L β
  obtain ⟨A, hA, hinput⟩ :=
    exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_sq_le
      K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp (τ := 2 * b) (by positivity)
  obtain ⟨B, hB, htest⟩ :=
    exists_lintegral_regularized_quartic_test_sq_le K hs hs' hγ hb₀ hfwd hb hmass hk hasymp ha h
  have hAt : (2 * A) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top (by norm_num) hA)).ne
  have hBt : B ^ (1 / 2 : ℝ) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB).ne
  refine ⟨(2 * A) ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ), by finiteness, fun f g u ↦ ?_⟩
  let R := K.regularizedPower γ
  let k (r : ℝ) := r ^ γ / bracket r ^ γ
  let m (v : V) := M v ^ (2 * b)
  let P' (p : P × P) := perturbationInputDifference f g p
  let T (p : P × P) := q u p.1 - q u p.2
  have hM : Continuous (M : V → ℝ) := continuous_maxwellian
  have hm : Continuous m := hM.rpow_const fun v ↦ Or.inl (stdMaxwellian_pos v).ne'
  have hMa : Continuous (fun v : V ↦ M v ^ a) :=
    hM.rpow_const fun v ↦ Or.inl (stdMaxwellian_pos v).ne'
  have hMb : Continuous (fun v : V ↦ M v ^ b) :=
    hM.rpow_const fun v ↦ Or.inl (stdMaxwellian_pos v).ne'
  have hT : Measurable T := by dsimp [T, q]; fun_prop
  have hP' : Measurable P' := by unfold P' perturbationInputDifference; fun_prop
  have hk₀ : Measurable k := by
    unfold k
    simp only [bracket_rpow_eq]
    fun_prop
  have hkR : Measurable R.kin := by
    change Measurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  have hkin (r : ℝ) (hr : 0 ≤ r) : K.kin r = R.kin r * k r := by
    rw [hk r hr]
    change r ^ γ = (1 + r ^ 2) ^ (γ / 2) * k r
    have hbr : 0 < bracket r ^ γ := bracket_rpow_pos _ _
    unfold k
    rw [show (1 + r ^ 2) ^ (γ / 2) = bracket r ^ γ by
          rw [bracket_rpow_eq, Real.norm_eq_abs, sq_abs],
      mul_div_cancel₀ _ hbr.ne']
  have hkpos (r : ℝ) (hr : 0 ≤ r) : 0 ≤ k r :=
    div_nonneg (Real.rpow_nonneg hr _) (bracket_rpow_nonneg _ _)
  have hPT : Measurable (fun x : Z ↦ ‖P' (collisionPair x) * T (collisionPair x)‖ₑ) :=
    ((hP'.mul hT).comp continuous_collisionPair.measurable).eNorm
  rw [lintegral_collisionMeasure_eq_of_kinetic_mul hkm hkR hb rfl hk₀ hkin hPT]
  let w (p : P × P) := Real.sqrt (m p.1.2 + m p.2.2)
  have hw (p : P × P) : 0 < w p := Real.sqrt_pos_of_pos
    (add_pos (Real.rpow_pos_of_pos (stdMaxwellian_pos _) _)
      (Real.rpow_pos_of_pos (stdMaxwellian_pos _) _))
  have hw_sq (p : P × P) : w p ^ 2 = m p.1.2 + m p.2.2 :=
    Real.sq_sqrt (le_of_lt (add_pos (Real.rpow_pos_of_pos (stdMaxwellian_pos _) _)
      (Real.rpow_pos_of_pos (stdMaxwellian_pos _) _)))
  have hwM : Measurable w := by unfold w; fun_prop
  let F (x : Z) := ‖w (collisionPair x) * P' (collisionPair x)‖ₑ
  let G (x : Z) := ‖k ‖x.1.1 - x.1.2‖ * T (collisionPair x) / w (collisionPair x)‖ₑ
  have hcp : Measurable (collisionPair (d := 3)) := continuous_collisionPair.measurable
  have hF : Measurable F := ((hwM.mul hP').comp hcp).eNorm
  have hG : Measurable G :=
    (((hk₀.comp (by fun_prop)).mul (hT.comp hcp)).div (hwM.comp hcp)).eNorm
  have hFGeq (x : Z) :
      ENNReal.ofReal (k ‖x.1.1 - x.1.2‖) * ‖P' (collisionPair x) * T (collisionPair x)‖ₑ =
        F x * G x := by
    rw [← Real.norm_of_nonneg (hkpos _ (norm_nonneg _)), ofReal_norm]
    unfold F G
    rw [← eNorm_mul, ← eNorm_mul]
    congr 1
    field_simp [(hw _).ne']
  simp_rw [hFGeq]
  have hCS := Inequalities.lintegral_mul_mul_le (μ := R.collisionMeasure)
    (F := F) (G := G) (w := fun _ ↦ 1) aemeasurable_const hF.aemeasurable hG.aemeasurable
  simp only [one_mul] at hCS
  refine hCS.trans ?_
  have hsquare (z : ℝ) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (z ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  have hF' :
      (∫⁻ x : Z, F x ^ (2 : ℝ) ∂ R.collisionMeasure) ≤
        (2 * A) * (L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
          min (L 0 f * L β g) (L β f * L 0 g)) := by
    rw [lintegral_quartic_input_sq_exchange R hkR hb b f g, mul_assoc]
    exact mul_le_mul_right (hinput f g) _
  have hG' : (∫⁻ x : Z, G x ^ (2 : ℝ) ∂ R.collisionMeasure) ≤ B * nonIsotropicEnergy K u := by
    simp_rw [G, hsquare, div_pow, mul_pow, hw_sq]
    exact htest u
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hF' (by norm_num))
    (ENNReal.rpow_le_rpow hG' (by norm_num))).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ac_rfl

end KineticTheory.Boltzmann.NonCutoff
