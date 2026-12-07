import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorExtension

/-! # Weight commutators with a fixed Schwartz second input -/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The unit sphere centered at the origin of `V`. -/
local notation "Ω" => sphere (0 : V) 1
/-- Local notation for `(V × V) × Ω`. -/
local notation "Z" => (V × V) × Ω
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- There exists `C : ℝ` such that `C` is nonnegative and for every `v p : V`, the absolute value
of `G p - G v` is bounded above by `C * ‖p - v‖ * (bracket v ^ (-6 : ℝ) + bracket p ^ (-6 : ℝ))`.
-/
private theorem exists_schwartz_endpoint_difference_bound (G : S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v p : V,
      |G p - G v| ≤ C * ‖p - v‖ * (bracket v ^ (-6 : ℝ) + bracket p ^ (-6 : ℝ)) := by
  let H := weightedSchwartzCLM 6 G
  let L : 𝓢(V, V →L[ℝ] ℝ) := SchwartzMap.smulLeftCLM (V →L[ℝ] ℝ) (fun v : V => bracket v ^ (6 : ℝ))
    (SchwartzMap.fderivCLM ℝ V ℝ G)
  let A := SchwartzMap.seminorm ℝ 0 0 H
  let B := SchwartzMap.seminorm ℝ 0 0 L
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := apply_nonneg _ _
  have hb (v : V) : bracket v ^ (-6 : ℝ) * bracket v ^ (6 : ℝ) = 1 := by
    rw [← Real.rpow_add (bracket_pos v), show (-6 : ℝ) + 6 = 0 by norm_num, Real.rpow_zero]
  have hG (v : V) : ‖G v‖ ≤ A * bracket v ^ (-6 : ℝ) := by
    have h := SchwartzMap.norm_le_seminorm ℝ H v
    rw [weightedSchwartzCLM_apply, norm_mul,
      Real.norm_of_nonneg (bracket_rpow_nonneg _ _)] at h
    have hh := mul_le_mul_of_nonneg_left h (bracket_rpow_nonneg v (-6))
    rwa [← mul_assoc, hb v, one_mul, mul_comm] at hh
  have hL (v : V) : ‖fderiv ℝ G v‖ ≤ B * bracket v ^ (-6 : ℝ) := by
    have h := SchwartzMap.norm_le_seminorm ℝ L v
    have ht : (fun v : V => bracket v ^ (6 : ℝ)).HasTemperateGrowth := by
      simp_rw [bracket_rpow_eq]
      fun_prop
    change ‖L v‖ ≤ B at h
    have he : L v = (bracket v ^ (6 : ℝ)) • fderiv ℝ G v := by
      unfold L
      rw [SchwartzMap.smulLeftCLM_apply_apply ht, SchwartzMap.fderivCLM_apply]
    rw [he, norm_smul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)] at h
    have hh := mul_le_mul_of_nonneg_left h (bracket_rpow_nonneg v (-6))
    rwa [← mul_assoc, hb v, one_mul, mul_comm] at hh
  refine ⟨2 * A + 64 * B, by positivity, fun v p => ?_⟩
  let d := ‖p - v‖
  by_cases hd : d ≤ bracket v / 2
  · have hderiv (z : V) (hz : z ∈ segment ℝ v p) :
        ‖fderiv ℝ G z‖ ≤ 64 * B * bracket v ^ (-6 : ℝ) := by
      have hdist : ‖z - v‖ ≤ d := by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have he : a • v + b • p - v = b • (p - v) := by
          calc
            _ = a • v + b • p - (a • v + b • v) := by rw [← add_smul, hab, one_smul]
            _ = _ := by rw [smul_sub]; abel
        rw [he, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hbr : bracket v / 2 ≤ bracket z := by
        have h := bracket_le_add_norm_sub v z
        rw [norm_sub_rev] at h
        linarith
      have hr := Real.rpow_le_rpow_of_nonpos (div_pos (bracket_pos v) (by norm_num)) hbr
        (by norm_num : (-6 : ℝ) ≤ 0)
      refine (hL z).trans ((mul_le_mul_of_nonneg_left hr hB).trans_eq ?_)
      rw [Real.div_rpow (bracket_pos v).le (by norm_num : 0 ≤ (2 : ℝ)),
        show (2 : ℝ) ^ (-6 : ℝ) = 1 / 64 by norm_num]
      ring
    have he := (convex_segment v p).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => G.differentiable.differentiableAt (x := z)) hderiv
      (left_mem_segment ℝ v p) (right_mem_segment ℝ v p)
    rw [Real.norm_eq_abs] at he
    refine he.trans ?_
    calc
      _ = (64 * B) * d * bracket v ^ (-6 : ℝ) := by dsimp [d]; ring
      _ ≤ _ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (by linarith : 64 * B ≤ 2 * A + 64 * B) (norm_nonneg _))
          (le_add_of_nonneg_right (bracket_rpow_nonneg _ _)) (bracket_rpow_nonneg _ _)
          (by positivity)
  · have hd' : 1 ≤ 2 * d := by linarith [one_le_bracket v, lt_of_not_ge hd]
    have hN := (norm_sub_le (G p) (G v)).trans (add_le_add (hG p) (hG v))
    rw [Real.norm_eq_abs] at hN
    refine hN.trans ?_
    rw [← mul_add, add_comm (bracket p ^ (-6 : ℝ))]
    have he : A ≤ (2 * A + 64 * B) * ‖p - v‖ := by
      nlinarith [mul_nonneg hA (sub_nonneg.mpr hd'), mul_nonneg hB (norm_nonneg (p - v))]
    exact mul_le_mul_of_nonneg_right he
      (add_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _))

/-- `(fun v : V => bracket v ^ (-3 : ℝ))` belongs to $L^2$ with respect to `volume`. -/
private theorem bracket_neg_three_memLp : MemLp (fun v : V => bracket v ^ (-3 : ℝ)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (continuous_bracket_rpow _).aestronglyMeasurable).mpr
  have h := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume)
    (r := 6) (by norm_num [Vel, finrank_euclideanSpace_fin])
  refine h.congr (ae_of_all _ fun v => ?_)
  change (1 + ‖v‖ ^ 2) ^ (-6 / 2 : ℝ) = (bracket v ^ (-3 : ℝ)) ^ 2
  rw [bracket_rpow_eq, ← Real.rpow_natCast ((1 + ‖v‖ ^ 2) ^ (-3 / 2 : ℝ)) 2,
    ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖v‖ ^ 2)]
  norm_num

set_option maxHeartbeats 1800000 in
/-- With a fixed smooth rapidly decreasing second input, the strong odd
term only costs the (3+γ) moment of the first input. -/
theorem exists_lintegral_odd_commutator_fixed_schwartz_le {K : CollisionKernel 3}
    {s γ : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hs : s < 1)
    {a : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ t, |a t| ≤ 1) (u : S) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f h : V → ℝ}, Measurable f → Measurable h →
      (∫⁻ x, ‖oddCommutatorIntegrandOnFunctions a f u h x‖ₑ ∂K.collisionMeasure) ≤
        D * N[3 + γ,1,f] * eLpNorm h 2 volume := by
  let U := weightedSchwartzCLM (-2) u
  have hU (v : V) : U v = bracket v ^ (-2 : ℝ) * u v := weightedSchwartzCLM_apply _ _ _
  obtain ⟨C, hC, hc⟩ := exists_schwartz_endpoint_difference_bound U
  obtain ⟨A, hA, hP⟩ := exists_lintegral_angular_power_pairing_abs_le (γ := 0) (a := 2)
    hK hfwd le_rfl (by norm_num) (by linarith)
  let M := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-3 : ℝ)) * commutatorAngularMoment K 2
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (commutatorAngularMoment_ne_top hK hfwd (by norm_num) (by linarith))
  let d (v : V) := bracket v ^ (-3 : ℝ)
  have hdm : Measurable d := (continuous_bracket_rpow _).measurable
  have hdf : eLpNorm d 2 volume ≠ ⊤ := bracket_neg_three_memLp.eLpNorm_ne_top
  let D := ENNReal.ofReal (C * 2 ^ (γ + 2)) * ((A + M) * eLpNorm d 2 volume)
  refine ⟨D, by unfold D; finiteness, fun {f h} hf hh => ?_⟩
  let F (w : V) := bracket w ^ (3 + γ) * f w
  let G (v : V) := d v * h v
  have hF : Measurable F := (continuous_bracket_rpow _).measurable.mul hf
  have hG : Measurable G := hdm.mul hh
  have hCauchy : eLpNorm G 1 volume ≤ eLpNorm d 2 volume * eLpNorm h 2 volume := by
    simpa only [ENNReal.coe_one, one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm
      (p := 2) (q := 2) (r := 1) hdm.aestronglyMeasurable hh.aestronglyMeasurable (· * ·) 1
      (ae_of_all _ fun v => by rw [nnnorm_mul, one_mul])
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let θ (x : Z) := Real.arccos (t x)
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let I (y : V × (V × Ω)) := ENNReal.ofReal
    (K.ang (t ((y.2.1, y.1), y.2.2)) * θ ((y.2.1, y.1), y.2.2) ^ (2 : ℝ) *
      (|d y.2.1| * |h (postVel y.2.1 y.1 y.2.2)|))
  let J (y : V × (V × Ω)) := ENNReal.ofReal
    (K.ang (t ((y.2.1, y.1), y.2.2)) * θ ((y.2.1, y.1), y.2.2) ^ (2 : ℝ) *
      |G (postVel y.2.1 y.1 y.2.2)|)
  let W (w : V) := ENNReal.ofReal |F w|
  have hKm := hK.measurable_ang
  have hIm : Measurable I := by unfold I t θ; fun_prop
  have hJm : Measurable J := by unfold J t θ; fun_prop
  have hWm : Measurable W := by unfold W; fun_prop
  have hOld : Measurable (oddCommutatorIntegrandOnFunctions a f u h) := by
    have hu := u.continuous.measurable
    have hb : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
    unfold oddCommutatorIntegrandOnFunctions
    dsimp only
    fun_prop
  suffices hPt : ∀ (v w : V) (σ : Ω),
      ENNReal.ofReal (‖v - w‖ ^ γ * K.ang (t ((v, w), σ)) *
        |oddCommutatorIntegrandOnFunctions a f u h ((v, w), σ)|) ≤
        ENNReal.ofReal (C * 2 ^ (γ + 2)) * ((I (w, v, σ) + J (w, v, σ)) * W w) by
    rw [lintegral_enorm_collisionMeasure_eq hk hKm hkin hOld]
    let c := ENNReal.ofReal (C * 2 ^ (γ + 2))
    have hDom : _ ≤ (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Ω,
        c * ((I (w, v, σ) + J (w, v, σ)) * W w) ∂sphereMeasure 3) :=
      lintegral_mono fun v => lintegral_mono fun w => lintegral_mono (hPt v w)
    refine hDom.trans ?_
    have hI (w : V) : Measurable
        (fun v => ∫⁻ σ : Ω, I (w, v, σ) ∂sphereMeasure 3) :=
      (hIm.comp (measurable_const.prodMk measurable_id :
        Measurable (fun y : V × Ω => (w, y)))).lintegral_prod_right'
    have hJ (w : V) : Measurable
        (fun v => ∫⁻ σ : Ω, J (w, v, σ) ∂sphereMeasure 3) :=
      (hJm.comp (measurable_const.prodMk measurable_id :
        Measurable (fun y : V × Ω => (w, y)))).lintegral_prod_right'
    let H (v w : V) := ∫⁻ σ : Ω, c * ((I (w, v, σ) + J (w, v, σ)) * W w) ∂sphereMeasure 3
    have hHm : Measurable (Function.uncurry H) := by
      let recouple (x : (V × V) × Ω) : V × (V × Ω) := (x.1.2, x.1.1, x.2)
      have hR : Measurable recouple := by unfold recouple; fun_prop
      have hm := (((hIm.add hJm).comp hR).mul (hWm.comp (measurable_snd.comp measurable_fst)))
        |>.const_mul c
      exact hm.lintegral_prod_right'
    have hInner (w v : V) : H v w =
        c * (((∫⁻ σ : Ω, I (w, v, σ) ∂sphereMeasure 3) +
          ∫⁻ σ : Ω, J (w, v, σ) ∂sphereMeasure 3) * W w) := by
      have hi : Measurable (fun σ : Ω => I (w, v, σ)) := hIm.comp (by fun_prop)
      have hj : Measurable (fun σ : Ω => J (w, v, σ)) := hJm.comp (by fun_prop)
      have hm : Measurable (fun σ : Ω => I (w, v, σ) + J (w, v, σ)) := hi.add hj
      unfold H
      rw [lintegral_const_mul _ (hm.mul_const _), lintegral_mul_const _ hm, lintegral_add_left hi]
    let UI (w : V) := ∫⁻ v : V, ∫⁻ σ : Ω, I (w, v, σ) ∂sphereMeasure 3
    let UJ (w : V) := ∫⁻ v : V, ∫⁻ σ : Ω, J (w, v, σ) ∂sphereMeasure 3
    have hMid (w : V) : (∫⁻ v : V, H v w) = c * (UI w * W w + UJ w * W w) := by
      simp_rw [hInner w]
      have hm : Measurable (fun v : V => (∫⁻ σ : Ω, I (w, v, σ) ∂sphereMeasure 3) +
           ∫⁻ σ : Ω, J (w, v, σ) ∂sphereMeasure 3) := (hI w).add (hJ w)
      rw [lintegral_const_mul _ (hm.mul_const _), lintegral_mul_const _ hm,
        lintegral_add_left (hI w)]
      exact congrArg (c * ·) (add_mul (UI w) (UJ w) (W w))
    have hUI (T : V × (V × Ω) → ℝ≥0∞) (hT : Measurable T) :
        Measurable (fun w : V => ∫⁻ v : V, ∫⁻ σ : Ω, T (w, v, σ) ∂sphereMeasure 3) := by
      let wrap (z : (V × V) × Ω) : V × (V × Ω) := (z.1.1, z.1.2, z.2)
      have hwrap : Measurable wrap := by unfold wrap; fun_prop
      have hin := (hT.comp hwrap).lintegral_prod_right' (ν := sphereMeasure 3)
      exact hin.lintegral_prod_right' (ν := volume)
    have hUIm : Measurable UI := hUI I hIm
    have hUJm : Measurable UJ := hUI J hJm
    have hTonelli : (∫⁻ v : V, ∫⁻ w : V, H v w) =
        c * ((∫⁻ w : V, UI w * W w) + ∫⁻ w : V, UJ w * W w) := calc
      _ = ∫⁻ w : V, ∫⁻ v : V, H v w :=
        lintegral_lintegral_swap (μ := volume) (ν := volume) (f := H) hHm.aemeasurable
      _ = ∫⁻ w : V, c * (UI w * W w + UJ w * W w) := lintegral_congr hMid
      _ = _ := by
        have hm : Measurable (fun w => UI w * W w + UJ w * W w) :=
          (hUIm.mul hWm).add (hUJm.mul hWm)
        have hmI : Measurable (fun w => UI w * W w) := hUIm.mul hWm
        rw [lintegral_const_mul _ hm, lintegral_add_left hmI]
    change (∫⁻ v : V, ∫⁻ w : V, H v w) ≤ _
    rw [hTonelli]
    have hIn := hP hF hdm hh
    simp only [Real.rpow_zero, one_mul, zero_div] at hIn
    have hOut := lintegral_angular_power_gain_abs_le (a := 2) hKm hfwd hF hG
    change (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : Ω, I (w, v, σ) ∂sphereMeasure 3) * W w)
      ≤ A * eLpNorm d 2 volume * eLpNorm h 2 volume * eLpNorm F 1 volume at hIn
    change (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : Ω, J (w, v, σ) ∂sphereMeasure 3) * W w)
      ≤ M * eLpNorm G 1 volume * eLpNorm F 1 volume at hOut
    have hOut' := hOut.trans
      (mul_le_mul_left (mul_le_mul_right hCauchy M) (eLpNorm F 1 volume))
    refine (mul_le_mul_right (add_le_add hIn hOut') c).trans_eq ?_
    change _ = c * ((A + M) * eLpNorm d 2 volume) * eLpNorm F 1 volume * eLpNorm h 2 volume
    simp only [add_mul, mul_add, mul_left_comm, mul_comm]
  intro v w σ
  let z : Z := ((v, w), σ)
  have hθ : 0 ≤ θ z := Real.arccos_nonneg _
  by_cases hfor : 0 ≤ ⟪v - w, (σ : V)⟫
  · have hr : ‖p z - v‖ ≤ ‖v - w‖ * θ z := by
      change ‖postVel v w σ - v‖ ≤ _
      rw [norm_postVel_sub_eq_mul_sin_half _ _ _ (norm_eq_of_mem_sphere σ)]
      exact mul_le_mul_of_nonneg_left ((Real.sin_le (by linarith : 0 ≤ θ z / 2)).trans
        (by linarith)) (norm_nonneg _)
    have hv : ‖v - w‖ ≤ 2 * bracket v * bracket w := by
      exact (norm_sub_le_bracket_mul _ _).trans (by
        nlinarith [mul_nonneg (bracket_pos v).le (bracket_pos w).le])
    have hp : ‖v - w‖ ≤ 2 * bracket (p z) * bracket w := by
      have ht := half_norm_le_norm_postVel_zero (norm_eq_of_mem_sphere σ) hfor
      rw [← postVel_sub _ _ (σ : V)] at ht
      exact (show ‖v - w‖ ≤ 2 * ‖p z - w‖ by linarith).trans (by
        have h := mul_le_mul_of_nonneg_left (norm_sub_le_bracket_mul (p z) w)
          (by norm_num : (0 : ℝ) ≤ 2)
        simpa only [mul_assoc] using h)
    have hdiff := hc v (p z)
    rw [abs_sub_comm, hU, hU] at hdiff
    have hdot := (abs_real_inner_le_norm w (p z - v)).trans
      (mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _))
    have hodd : |oddCommutatorIntegrandOnFunctions a f u h z| ≤
        C * bracket w * (‖v - w‖ * θ z) ^ 2 *
          (bracket v ^ (-6 : ℝ) + bracket (p z) ^ (-6 : ℝ)) * |f w| * |h (p z)| := by
      unfold oddCommutatorIntegrandOnFunctions
      change |a (t z) * ⟪w, p z - v⟫ * f w *
        (bracket v ^ (-2 : ℝ) * u v - bracket (p z) ^ (-2 : ℝ) * u (p z)) * h (p z)| ≤ _
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h₁ := (mul_le_of_le_one_left (abs_nonneg _) (ha₁ (t z))).trans hdot
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right h₁ (abs_nonneg (f w))) hdiff
        (abs_nonneg _)
        (mul_nonneg (mul_nonneg (bracket_pos _).le (norm_nonneg _)) (abs_nonneg _)))
        (abs_nonneg (h (p z)))
      have hbv := bracket_rpow_nonneg v (-6)
      have hbp := bracket_rpow_nonneg (p z) (-6)
      have hbw := (bracket_pos w).le
      have hf₀ := abs_nonneg (f w)
      have hh₀ := abs_nonneg (h (p z))
      have hh := pow_le_pow_left₀ (norm_nonneg _) hr 2
      have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ C * bracket w *
        (bracket v ^ (-6 : ℝ) + bracket (p z) ^ (-6 : ℝ)) * |f w| * |h (p z)| from by
          positivity)
      refine h₂.trans ?_
      convert hm using 1 <;> ring
    have hkinetic (y : V) (hy : ‖v - w‖ ≤ 2 * bracket y * bracket w) :
        ‖v - w‖ ^ (γ + 2) * bracket y ^ (-6 : ℝ) ≤
          2 ^ (γ + 2) * bracket w ^ (γ + 2) * d y := by
      have h := Real.rpow_le_rpow (norm_nonneg _) hy (by linarith : 0 ≤ γ + 2)
      rw [Real.mul_rpow (mul_nonneg (by norm_num) (bracket_pos y).le) (bracket_pos w).le,
        Real.mul_rpow (by norm_num) (bracket_pos y).le] at h
      have he : bracket y ^ (γ + 2) * bracket y ^ (-6 : ℝ) ≤ d y := by
        rw [← Real.rpow_add (bracket_pos y)]
        exact bracket_rpow_mono (by linarith)
      calc
        _ ≤ ((2 : ℝ) ^ (γ + 2) * bracket y ^ (γ + 2) * bracket w ^ (γ + 2)) *
            bracket y ^ (-6 : ℝ) := mul_le_mul_of_nonneg_right h (bracket_rpow_nonneg _ _)
        _ = 2 ^ (γ + 2) * bracket w ^ (γ + 2) *
            (bracket y ^ (γ + 2) * bracket y ^ (-6 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (bracket_rpow_nonneg _ _))
    have hₖ := add_le_add (hkinetic v hv) (hkinetic (p z) hp)
    have hₖ' := mul_le_mul_of_nonneg_left hₖ
      (show 0 ≤ C * K.ang (t z) * θ z ^ 2 * bracket w * |f w| * |h (p z)| from by
        positivity [K.ang_nonneg (t z), bracket_pos w])
    have hₒ := mul_le_mul_of_nonneg_left hodd
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg (v - w)) γ) (K.ang_nonneg (t z)))
    have hrpow : ‖v - w‖ ^ (γ + 2) = ‖v - w‖ ^ γ * ‖v - w‖ ^ 2 := by
      rw [Real.rpow_add_of_nonneg (norm_nonneg _) hγ (by norm_num), Real.rpow_two]
    have hw : bracket w ^ (3 + γ) = bracket w ^ (γ + 2) * bracket w := by
      conv_rhs => rhs; rw [← Real.rpow_one (bracket w)]
      rw [← Real.rpow_add (bracket_pos w)]
      congr 1
      ring
    change _ ≤ ENNReal.ofReal (C * 2 ^ (γ + 2)) * ((I (w, v, σ) + J (w, v, σ)) * W w)
    dsimp only [I, J, W, G, F]
    change _ ≤ ENNReal.ofReal (C * 2 ^ (γ + 2)) *
      ((ENNReal.ofReal (K.ang (t z) * θ z ^ (2 : ℝ) * (|d v| * |h (p z)|)) +
        ENNReal.ofReal (K.ang (t z) * θ z ^ (2 : ℝ) * |d (p z) * h (p z)|)) *
        ENNReal.ofReal |bracket w ^ (3 + γ) * f w|)
    simp only [Real.rpow_two, abs_mul, abs_of_nonneg (bracket_rpow_nonneg w _),
      abs_of_nonneg (show 0 ≤ d v from bracket_rpow_nonneg v _),
      abs_of_nonneg (show 0 ≤ d (p z) from bracket_rpow_nonneg (p z) _)]
    have hpos (y : V) : 0 ≤ K.ang (t z) * θ z ^ 2 * (d y * |h (p z)|) :=
      mul_nonneg (mul_nonneg (K.ang_nonneg _) (sq_nonneg _))
        (mul_nonneg (bracket_rpow_nonneg y _) (abs_nonneg _))
    rw [← ENNReal.ofReal_add (hpos v) (hpos (p z)),
      ← ENNReal.ofReal_mul (add_nonneg (hpos v) (hpos (p z))),
      ← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))]
    apply ENNReal.ofReal_le_ofReal
    change ‖v - w‖ ^ γ * K.ang (t z) * _ ≤ _
    rw [hrpow] at hₖ'
    rw [hw]
    refine hₒ.trans ?_
    convert hₖ' using 1 <;> ring
  · have hzero := hfwd.ang_div_norm_eq_zero_of_inner_neg
      (norm_eq_of_mem_sphere σ) (lt_of_not_ge hfor)
    change ENNReal.ofReal (‖v - w‖ ^ γ * K.ang (t z) * _) ≤ _
    rw [show K.ang (t z) = 0 from hzero, mul_zero, zero_mul, ENNReal.ofReal_zero]
    exact bot_le

end KineticTheory.Boltzmann.AMSY
