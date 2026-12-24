import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.RegularizedNonIsotropicEnergy
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Density

/-!
# The Carleman plane weight for bounded velocity support
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal Topology Pointwise Convolution SchwartzMap ContDiff

noncomputable section

namespace KineticTheory.Boltzmann

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1

/-- The full-plane Gaussian weight is controlled by the projection of the
incoming velocity onto the transverse plane and the parallel Gaussian. -/
theorem exists_fullPlaneGaussian_weight_bounds {α β ρ : ℝ} (hα : -2 < α) (hρ : 0 < ρ) :
    let I (v : V) (e : S) := ∫⁻ y : (ℝ ∙ (e : V))ᗮ, ENNReal.ofReal
      (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))
    let W (v : V) (e : S) :=
      let P := (ℝ ∙ (e : V))ᗮ
      let u := P.starProjection v
      ENNReal.ofReal (bracket u ^ (α + β) * Real.exp (-(ρ * ‖v - u‖ ^ 2)))
    ∃ A B : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ B ≠ ⊤ ∧
      ∀ v e, A * W v e ≤ I v e ∧ I v e ≤ B * W v e := by
  intro I W
  obtain ⟨A, B, hA, hAt, hBt, h⟩ :=
    exists_lintegral_submodule_norm_rpow_mul_bracket_mul_gaussian_bounds
      (E := V) (m := 2) (α := α) (β := β) (by decide) (by simpa using hα) hρ
  refine ⟨A, B, hA, hAt, hBt, fun v e => ?_⟩
  let P := (ℝ ∙ (e : V))ᗮ
  let u := P.orthogonalProjectionOnto v
  let w : Pᗮ := ⟨v - (u : V), P.sub_starProjection_mem_orthogonal v⟩
  have he : (e : V) ≠ 0 := by
    intro he
    have h := norm_eq_of_mem_sphere e
    rw [he, norm_zero] at h
    norm_num at h
  have hP := (ℝ ∙ (e : V)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton he, finrank_euclideanSpace_fin] at hP
  have hP' : Module.finrank ℝ P = 2 := by change 1 + Module.finrank ℝ P = 3 at hP; omega
  have H := h P hP' u w
  have hI : (∫⁻ y : P, ENNReal.ofReal
      (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖(y : V) + ↑u + ↑w‖ ^ 2)))) = I v e := by
    apply lintegral_congr
    intro y
    have heq : (y : V) + ↑u + ↑w = v + (y : V) := by dsimp [w]; abel
    rw [heq]
  dsimp only at H
  rw [hI, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)] at H
  exact H

/-- If `0 ≤ R` and `‖u‖ ≤ R`, then `(1 + R ^ 2) ^ (-|p| / 2)` is bounded above by `bracket u ^ p`
and `bracket u ^ p` is bounded above by `(1 + R ^ 2) ^ (|p| / 2)`. -/
private theorem bracket_rpow_bounded_of_norm_le {R p : ℝ} {u : V} (_hR : 0 ≤ R)
    (hu : ‖u‖ ≤ R) :
    (1 + R ^ 2) ^ (-|p| / 2) ≤ bracket u ^ p ∧ bracket u ^ p ≤ (1 + R ^ 2) ^ (|p| / 2) := by
  have hnorm : (1 : ℝ) + ‖u‖ ^ 2 ≤ 1 + R ^ 2 := by
    gcongr
  constructor
  · refine le_trans ?_ (bracket_rpow_mono (neg_abs_le p))
    rw [bracket_rpow_eq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hnorm (by linarith [abs_nonneg p])
  · refine (bracket_rpow_mono (le_abs_self p)).trans ?_
    rw [bracket_rpow_eq]
    exact Real.rpow_le_rpow (by positivity) hnorm (by positivity)

/-- On a collision increment with at least one endpoint in the ball, the
full-plane weight is bounded above. For increments of length at most one
the same weight has a uniform positive lower bound. -/
theorem exists_fullPlaneGaussian_weight_bounds_on_increments
    {α β ρ R : ℝ} (hα : -2 < α) (hρ : 0 < ρ) (hR : 0 ≤ R) :
    let I (v : V) (e : S) := ∫⁻ y : (ℝ ∙ (e : V))ᗮ, ENNReal.ofReal
      (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))
    ∃ A B : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ B ≠ ⊤ ∧
      ∀ v : V, ∀ e : S, ∀ t : ℝ, 0 ≤ t →
        (‖v‖ ≤ R ∨ ‖v + t • (e : V)‖ ≤ R) →
        I v e ≤ B ∧ (t ≤ 1 → A ≤ I v e) := by
  intro I
  obtain ⟨A, B, hA, hAt, hBt, h⟩ := exists_fullPlaneGaussian_weight_bounds
    (β := β) hα hρ
  let L : ℝ := (1 + (R + 1) ^ 2) ^ (-|α + β| / 2) * Real.exp (-(ρ * (R + 1) ^ 2))
  let U : ℝ := (1 + R ^ 2) ^ (|α + β| / 2)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨A * ENNReal.ofReal L, B * ENNReal.ofReal U,
    ENNReal.mul_pos hA.ne' (ENNReal.ofReal_pos.mpr hL).ne',
    ENNReal.mul_ne_top hAt ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top hBt ENNReal.ofReal_ne_top, fun v e t ht hv => ?_⟩
  let P := (ℝ ∙ (e : V))ᗮ
  let u := P.starProjection v
  have hPu : ‖u‖ ≤ R := by
    rcases hv with h | h
    · exact (P.norm_starProjection_apply_le v).trans h
    · have hz : P.starProjection (t • (e : V)) = 0 := by
        rw [map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero]
      have h' := (P.norm_starProjection_apply_le (v + t • (e : V))).trans h
      rw [map_add, hz, add_zero] at h'
      exact h'
  have H := h v e
  dsimp only at H
  change A * ENNReal.ofReal (bracket u ^ (α + β) * Real.exp (-(ρ * ‖v - u‖ ^ 2))) ≤ I v e ∧
    I v e ≤ B * ENNReal.ofReal (bracket u ^ (α + β) * Real.exp (-(ρ * ‖v - u‖ ^ 2))) at H
  constructor
  · refine H.2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    refine (mul_le_of_le_one_right (bracket_rpow_nonneg _ _) (Real.exp_le_one_iff.mpr ?_)).trans
      (bracket_rpow_bounded_of_norm_le hR hPu).2
    exact neg_nonpos.mpr (mul_nonneg hρ.le (sq_nonneg _))
  · intro ht₁
    have hV : ‖v‖ ≤ R + 1 := by
      rcases hv with h | h
      · linarith
      · have hAdd := norm_sub_le (v + t • (e : V)) (t • (e : V))
        rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
          norm_eq_of_mem_sphere e, mul_one] at hAdd
        linarith
    have hW : ‖v - u‖ ≤ R + 1 := by
      rw [show v - u = Pᗮ.starProjection v from (P.starProjection_orthogonal_val v).symm]
      exact (Pᗮ.norm_starProjection_apply_le v).trans hV
    have hLo :
        L ≤ bracket u ^ (α + β) * Real.exp (-(ρ * ‖v - u‖ ^ 2)) := by
      unfold L
      apply mul_le_mul
        (bracket_rpow_bounded_of_norm_le (by linarith) (hPu.trans (by linarith))).1
        _ (Real.exp_nonneg _) (bracket_rpow_nonneg _ _)
      apply Real.exp_le_exp.mpr
      have hle : ‖v - u‖ ^ 2 ≤ (R + 1) ^ 2 := by gcongr
      exact neg_le_neg (mul_le_mul_of_nonneg_left hle hρ.le)
    exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal hLo) _).trans H.1

/-- For compactly supported inputs the full-plane model is squeezed
between the small-increment and full polar difference energies. -/
theorem exists_fullPlaneEnergy_compare_compact_support
    {α β ρ R s : ℝ} (hα : -2 < α) (hρ : 0 < ρ) (hR : 0 ≤ R) :
    let Q (A : Set ℝ) (g : V → ℝ) :=
      ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in A,
        ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2))
        ∂sphereMeasure 3
    ∃ C D : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ D ≠ ⊤ ∧ ∀ g : V → ℝ,
      (∀ v, R < ‖v‖ → g v = 0) →
        C * Q (Ioc 0 1) g ≤ fullPlaneEnergy α β s ρ g ∧
          fullPlaneEnergy α β s ρ g ≤ D * Q (Ioi 0) g := by
  intro Q
  obtain ⟨C, D, hC, hCt, hD, hbnd⟩ := exists_fullPlaneGaussian_weight_bounds_on_increments
    (β := β) hα hρ hR
  refine ⟨C, D, hC, hCt, hD, fun g hsupp => ?_⟩
  let I (v : V) (e : S) := ∫⁻ y : (ℝ ∙ (e : V))ᗮ, ENNReal.ofReal
    (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : V)‖ ^ 2)))
  let U (v : V) (e : S) (t : ℝ) :=
    ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)
  have hp (v : V) (e : S) (t : ℝ) (ht : 0 ≤ t) :
      I v e * U v e t ≤ D * U v e t ∧
        (t ≤ 1 → C * U v e t ≤ I v e * U v e t) := by
    by_cases hv : ‖v‖ ≤ R ∨ ‖v + t • (e : V)‖ ≤ R
    · exact ⟨mul_le_mul_left (hbnd v e t ht hv).1 _,
        fun ht' => mul_le_mul_left ((hbnd v e t ht hv).2 ht') _⟩
    · push Not at hv
      simp [U, hsupp _ hv.1, hsupp _ hv.2]
  constructor
  · change C * (∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioc 0 1, U v e t) ∂sphereMeasure 3) ≤
      ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi 0, I v e * U v e t) ∂sphereMeasure 3
    simp_rw [← lintegral_const_mul' C _ hCt]
    refine lintegral_mono fun v => lintegral_mono fun e => ?_
    refine (setLIntegral_mono' measurableSet_Ioc (fun t ht => (hp v e t ht.1.le).2 ht.2)).trans ?_
    exact lintegral_mono_set Ioc_subset_Ioi_self
  · change (∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi 0, I v e * U v e t) ∂sphereMeasure 3) ≤
      D * ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi 0, U v e t) ∂sphereMeasure 3
    simp_rw [← lintegral_const_mul' D _ hD]
    exact lintegral_mono fun v => lintegral_mono fun e =>
      setLIntegral_mono' measurableSet_Ioi (fun t ht => (hp v e t ht.le).1)

/-- The part of the polar difference energy with increments longer than
one is bounded by the ordinary squared L² norm. -/
theorem exists_lintegral_polar_difference_sq_tail_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      (∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (1 : ℝ),
        ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2))
        ∂sphereMeasure 3) ≤ C * ∫⁻ v : V, ENNReal.ofReal (g v ^ 2) := by
  let ν := volume.restrict (Ioi (1 : ℝ))
  let T (t : ℝ) := ENNReal.ofReal (t ^ (-1 - 2 * s))
  have hT : Measurable T := by
    unfold T
    fun_prop
  have hTfin : (∫⁻ t, T t ∂ν) ≠ ⊤ := by
    have hI := integrableOn_Ioi_rpow_of_lt (c := (1 : ℝ))
      (by linarith : -1 - 2 * s < -1) zero_lt_one
    refine ne_top_of_le_ne_top (hasFiniteIntegral_iff_enorm.mp hI.hasFiniteIntegral).ne ?_
    exact lintegral_ofReal_le_lintegral_enorm _
  refine ⟨(sphereMeasure 3 Set.univ) * (4 * ∫⁻ t, T t ∂ν),
    ENNReal.mul_ne_top (measure_lt_top _ _).ne (ENNReal.mul_ne_top (by norm_num) hTfin),
    fun {g} hg => ?_⟩
  let G (v : V) := ENNReal.ofReal (g v ^ 2)
  let U (v : V) (e : S) (t : ℝ) :=
    ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)
  have hG : Measurable G := (hg.pow_const 2).ennreal_ofReal
  have hU : Measurable (fun x : (V × S) × ℝ => U x.1.1 x.1.2 x.2) := by
    unfold U
    fun_prop
  change (∫⁻ v : V, ∫⁻ e : S, (∫⁻ t, U v e t ∂ν) ∂sphereMeasure 3) ≤ _
  rw [lintegral_lintegral_swap hU.lintegral_prod_right'.aemeasurable]
  have hswap (e : S) : (∫⁻ v : V, ∫⁻ t, U v e t ∂ν) =
      ∫⁻ t, ∫⁻ v : V, U v e t ∂volume ∂ν :=
    lintegral_lintegral_swap
      (hU.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
  simp_rw [hswap]
  have hpt (e : S) (t : ℝ) (ht : 1 < t) :
      (∫⁻ v : V, U v e t) ≤ 4 * T t * ∫⁻ v : V, G v := by
    have hle (v : V) : (g (v + t • (e : V)) - g v) ^ 2 ≤
        2 * (g (v + t • (e : V)) ^ 2 + g v ^ 2) := by
      nlinarith [sq_nonneg (g (v + t • (e : V)) + g v)]
    have hp (v : V) : U v e t ≤ (2 * T t) * (G (v + t • (e : V)) + G v) := by
      unfold U G T
      have ht₀ : 0 ≤ t := zero_le_one.trans ht.le
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht₀ _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      have he (a : ℝ) : ENNReal.ofReal (2 * a) = 2 * ENNReal.ofReal a := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hle v)) _).trans_eq ?_
      rw [he]
      ac_rfl
    refine (lintegral_mono hp).trans_eq ?_
    have hshift : Measurable (fun v : V => G (v + t • (e : V))) := hG.comp (by fun_prop)
    have hshiftInt : (∫⁻ v : V, G (v + t • (e : V))) = ∫⁻ v : V, G v :=
      (measurePreserving_add_right (volume : Measure V) (t • (e : V))).lintegral_comp hG
    rw [lintegral_const_mul _ (show Measurable (fun v : V => G (v + t • (e : V)) + G v)
          from hshift.add hG), lintegral_add_left hshift, hshiftInt, ← two_mul]
    rw [← mul_assoc, mul_right_comm (2 : ℝ≥0∞)]
    norm_num
  have hb (e : S) : (∫⁻ t, ∫⁻ v : V, U v e t ∂volume ∂ν) ≤
      (4 * (∫⁻ t, T t ∂ν)) * ∫⁻ v : V, G v := by
    refine (setLIntegral_mono' measurableSet_Ioi (hpt e)).trans_eq ?_
    rw [lintegral_mul_const _ (hT.const_mul _), lintegral_const_mul _ hT]
  refine (lintegral_mono hb).trans_eq ?_
  rw [lintegral_const, mul_comm _ (sphereMeasure 3 univ), ← mul_assoc]

/-- The full polar energy is the squared Gagliardo seminorm. -/
theorem fracDiffENorm_sq_eq_lintegral_polar_difference {s : ℝ}
    {g : V → ℝ} (hg : Measurable g) :
    fracDiffENorm volume univ 2 s g ^ (2 : ℝ) =
      ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)) ∂sphereMeasure 3 := by
  have h := fracDiffENorm_rpow_eq_lintegral (μ := (volume : Measure V)) (Ω := univ)
    (p := 2) (s := s) (by norm_num) (by norm_num)
    (show AEStronglyMeasurable g (volume.restrict univ) by
      rw [Measure.restrict_univ]; exact hg.aestronglyMeasurable)
  norm_num only [ENNReal.toReal_ofNat, Measure.restrict_univ, finrank_euclideanSpace_fin,
    Nat.cast_ofNat] at h
  rw [h]
  apply lintegral_congr
  intro v
  let F (w : V) := ‖g v - g w‖ₑ ^ (2 : ℝ) / ‖v - w‖ₑ ^ (3 + s * 2)
  have hF : Measurable F := by unfold F; fun_prop
  let G (z : V) := F (v + z)
  have hG : Measurable G := hF.comp (measurable_const.add measurable_id)
  change (∫⁻ w : V, F w) = _
  rw [← (measurePreserving_add_left (volume : Measure V) v).lintegral_comp hF]
  change (∫⁻ z : V, G z) = _
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi volume hG]
  apply lintegral_congr
  intro e
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have he : ‖(t • (e : V))‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht', norm_eq_of_mem_sphere e, mul_one]
  have hne : 0 < t ^ (3 + s * 2) := Real.rpow_pos_of_pos ht' _
  dsimp only [G, F]
  rw [show v - (v + t • (e : V)) = -(t • (e : V)) by abel, enorm_neg,
    ← ofReal_norm (t • (e : V)), he, ENNReal.ofReal_rpow_of_pos ht',
    ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs, ← ENNReal.ofReal_div_of_pos hne,
    ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace_fin]
  norm_num
  apply congrArg ENNReal.ofReal
  have hpow : t ^ (2 : ℕ) / t ^ (3 + s * 2) = t ^ (-1 - 2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub ht']
    congr 1
    norm_num
    ring
  calc
    t ^ (2 : ℕ) * ((g v - g (v + t • (e : V))) ^ 2 / t ^ (3 + s * 2)) =
        (t ^ (2 : ℕ) / t ^ (3 + s * 2)) * (g (v + t • (e : V)) - g v) ^ 2 := by ring
    _ = _ := by rw [hpow] <;> ring

/-- The first collision energy plus the weighted L² term is comparable
to the full-plane model plus that term, for measurable inputs. -/
theorem exists_collisionDifferenceEnergy_comparable_fullPlane
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let W (g : V → ℝ) := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)
    let F (g : V → ℝ) := fullPlaneEnergy (γ + 1 + 2 * s) 0 s (1 / 2) g
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g →
      collisionDifferenceEnergy K g + W g ≤ D * (F g + W g) ∧
        F g + W g ≤ D * (collisionDifferenceEnergy K g + W g) := by
  intro W F
  obtain ⟨ε, hε, c, C, hc, hC, hang⟩ :=
    exists_angular_power_bounds_of_tendsto K s b₀ hb₀ hasymp
  let G := K.angularRestrictLE ε
  let T := K.angularTruncation ε
  let m := collisionGaussian 3 (1 / 2)
  let L := Real.sqrt ((1 + Real.cos ε) / (1 - Real.cos ε))
  have hG : ∀ θ ∈ Ioc 0 ε, c * θ ^ (-2 - 2 * s) ≤ G.ang (Real.cos θ) ∧
      G.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s) := by
    intro θ hθ
    have hθπ : θ ≤ Real.pi := by linarith [hθ.2, hε.2, Real.pi_pos]
    simpa only [G, CollisionKernel.angularRestrictLE, Real.arccos_cos hθ.1.le hθπ,
      if_pos hθ.2] using hang θ hθ
  have hG₀ : ∀ θ ∈ Ioc ε Real.pi, G.ang (Real.cos θ) = 0 := by
    intro θ hθ
    simp only [G, CollisionKernel.angularRestrictLE,
      Real.arccos_cos (hε.1.trans hθ.1).le hθ.2, if_neg (not_le.mpr hθ.1)]
  obtain ⟨A, B, hA, hAt, hBt, hcone⟩ :=
    exists_collisionDifferenceEnergyWith_gaussian_comparable_cone G
      (ρ := 1 / 2) (α := γ) (β := 0) hs.le hε hc hC hk
      (K.measurable_angularRestrictLE_ang hb ε)
      (fun r hr => by simpa only [Real.rpow_zero, mul_one] using
        (show G.kin r = r ^ γ from hkin r hr)) hG hG₀
  obtain ⟨D, hD, hfull⟩ := conePlaneEnergy_le_and_fullPlaneEnergy_le
    (α := γ + 1 + 2 * s) (β := 0) hs (by norm_num : (0 : ℝ) < 1 / 2)
      (show 0 ≤ L from Real.sqrt_nonneg _) (by linarith) (by linarith)
  obtain ⟨C₀, hC₀⟩ := exists_hasAngularTailBound_zero_angularTruncation K hb
    (ε := ε) (by simpa only [Nat.reduceSub, pow_one] using hmass ε hε.1)
  have hT₀ : T.ang 1 = 0 := by
    simp [T, CollisionKernel.angularTruncation, angularTruncation, hε.1.not_gt]
  obtain ⟨M, hM, htail⟩ := exists_collisionDifferenceEnergyWith_gaussian_le_of_finiteAngularMass
    (by decide : 2 ≤ 3) hC₀ (hfwd.angularTruncation ε) hT₀ hk (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num; exact hγ) (β := 0) (fun r hr => by
      simpa only [Real.rpow_zero, mul_one] using (show T.kin r = r ^ γ from hkin r hr))
  have hInv : A⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hA.ne'
  let E := B + (M + 1) + (A⁻¹ + (D + 1))
  have hE : E ≠ ⊤ := by unfold E; finiteness
  refine ⟨E, hE, fun g hg => ?_⟩
  let Q := conePlaneEnergy (γ + 1 + 2 * s) 0 s (1 / 2) L g
  have hQ₀ : A * Q ≤ collisionDifferenceEnergyWith G m g := (hcone g hg).1
  have hQ₁ : collisionDifferenceEnergyWith G m g ≤ B * Q := (hcone g hg).2
  have hF := hfull g hg
  have hpow : γ + 1 + 2 * s + 0 - 1 = γ + 2 * s := by ring
  rw [hpow] at hF
  have hJ : collisionDifferenceEnergy K g =
      collisionDifferenceEnergyWith G m g + collisionDifferenceEnergyWith T m g := by
    rw [show collisionDifferenceEnergy K g = collisionDifferenceEnergyWith K m g by
      rw [show m = stdMaxwellian 3 from collisionGaussian_half 3,
        collisionDifferenceEnergyWith_stdMaxwellian]]
    exact collisionDifferenceEnergyWith_eq_add_angularRestrictLE_angularTruncation K hk hb ε m g
  have hT : collisionDifferenceEnergyWith T m g ≤ M * W g := by
    refine (htail g hg).trans (mul_le_mul_right (lintegral_mono fun v => ?_) _)
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (bracket_rpow_mono (by linarith)) (sq_nonneg _)
  have hGle : collisionDifferenceEnergyWith G m g ≤ collisionDifferenceEnergy K g := by
    rw [hJ]
    exact le_self_add
  have hQle : Q ≤ A⁻¹ * collisionDifferenceEnergy K g := by
    have hh := mul_le_mul_right (hQ₀.trans hGle) A⁻¹
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hA.ne' hAt, one_mul] at hh
  constructor
  · have hh : collisionDifferenceEnergy K g + W g ≤ B * F g + (M + 1) * W g := by
      rw [hJ, add_mul, one_mul, add_assoc]
      exact add_le_add (hQ₁.trans (mul_le_mul_right hF.1 _)) (add_le_add_left hT _)
    refine hh.trans ?_
    rw [mul_add]
    have hBE : B ≤ E := by unfold E; exact le_self_add.trans le_self_add
    have hME : M + 1 ≤ E := by unfold E; exact le_add_self.trans le_self_add
    exact add_le_add (mul_le_mul_left hBE _) (mul_le_mul_left hME _)
  · have hh : F g + W g ≤ A⁻¹ * collisionDifferenceEnergy K g + (D + 1) * W g := by
      rw [add_mul, one_mul, ← add_assoc]
      exact add_le_add_left (hF.2.trans (add_le_add_left hQle _)) _
    refine hh.trans ?_
    rw [mul_add]
    have hAE : A⁻¹ ≤ E := by unfold E; exact le_self_add.trans le_add_self
    have hDE : D + 1 ≤ E := by unfold E; exact le_add_self.trans le_add_self
    exact add_le_add (mul_le_mul_left hAE _) (mul_le_mul_left hDE _)

/-- On functions supported in a fixed ball, the non-isotropic energy is
equivalent to the squared fractional Sobolev norm. -/
theorem exists_nonIsotropicEnergy_comparable_fracDiff_of_support
    (K : CollisionKernel 3) {s γ b₀ R : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hR : 0 ≤ R) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hb : Measurable K.ang) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let H (g : V → ℝ) := fracDiffENorm volume univ 2 s g ^ (2 : ℝ) +
      ∫⁻ v : V, ENNReal.ofReal (g v ^ 2)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, Measurable g → (∀ v, R < ‖v‖ → g v = 0) →
      nonIsotropicEnergy K g ≤ C * H g ∧ H g ≤ C * nonIsotropicEnergy K g := by
  intro H
  obtain ⟨D, hD, hDg⟩ := exists_collisionDifferenceEnergy_comparable_fullPlane
    K hs hγ hb₀ hfwd hk hb (fun r hr => hkin r hr.le) hmass hasymp
  obtain ⟨C, hC, a, ha, haπ, b, hb', hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨A₀, hA₀, hlower⟩ :=
    exists_lintegral_weighted_sq_le_nonIsotropicEnergy hb (by decide) hs.le ha haπ hb' hlo hkin
  obtain ⟨B₀, hB₀, hupper⟩ :=
    hC.exists_lintegral_maxwellianDifferenceEnergy_le hfwd (by decide) hs.le hs'
      (by linarith : -(3 : ℝ) < γ + 2 * s) hkin
  obtain ⟨A, B, hA, hAt, hB, hplane⟩ := exists_fullPlaneEnergy_compare_compact_support
    (α := γ + 1 + 2 * s) (β := 0) (s := s) (ρ := 1 / 2)
    (by linarith) (by norm_num) hR
  obtain ⟨T, hT, htail⟩ := exists_lintegral_polar_difference_sq_tail_le hs
  let q : ℝ := (1 + R ^ 2) ^ (|γ + 2 * s| / 2)
  let V₀ := ENNReal.ofReal q
  have hAv : A⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hA.ne'
  let X := (1 + B₀) * D * (B + V₀)
  let Y := (A⁻¹ * D * (1 + A₀)) + (T + 1) * V₀ * A₀
  have hX : X ≠ ⊤ := by unfold X V₀; finiteness
  have hY : Y ≠ ⊤ := by unfold Y V₀; finiteness
  refine ⟨X + Y, ENNReal.add_ne_top.mpr ⟨hX, hY⟩, fun g hg hsupp => ?_⟩
  let U := ∫⁻ v : V, ENNReal.ofReal (g v ^ 2)
  let W := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)
  let P := fracDiffENorm volume univ 2 s g ^ (2 : ℝ)
  let F := fullPlaneEnergy (γ + 1 + 2 * s) 0 s (1 / 2) g
  let Q (a : Set ℝ) := ∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in a, ENNReal.ofReal
    (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)) ∂sphereMeasure 3
  have hPU : P = Q (Ioi 0) := fracDiffENorm_sq_eq_lintegral_polar_difference hg
  have hsplit : Q (Ioi 0) = Q (Ioc 0 1) + Q (Ioi 1) := by
    let I (v : V) (e : S) (t : ℝ) :=
      ENNReal.ofReal (t ^ (-1 - 2 * s) * (g (v + t • (e : V)) - g v) ^ 2)
    have hI : Measurable (fun p : (V × S) × ℝ => I p.1.1 p.1.2 p.2) := by
      unfold I
      fun_prop
    have hU : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    have hsep : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr fun t ht h =>
      (not_lt_of_ge ht.2) h
    have hsplit (v : V) (e : S) : (∫⁻ t in Ioi (0 : ℝ), I v e t) =
        (∫⁻ t in Ioc (0 : ℝ) 1, I v e t) + ∫⁻ t in Ioi (1 : ℝ), I v e t := by
      rw [← hU, lintegral_union measurableSet_Ioi hsep]
    have hA : Measurable (fun p : V × S => ∫⁻ t in Ioc (0 : ℝ) 1, I p.1 p.2 t) :=
      hI.lintegral_prod_right'
    change (∫⁻ v : V, ∫⁻ e : S, (∫⁻ t in Ioi (0 : ℝ), I v e t) ∂sphereMeasure 3) = _
    simp_rw [hsplit]
    have hInner (v : V) :
        (∫⁻ e : S, ((∫⁻ t in Ioc (0 : ℝ) 1, I v e t) + ∫⁻ t in Ioi (1 : ℝ), I v e t)
          ∂sphereMeasure 3) =
        (∫⁻ e : S, (∫⁻ t in Ioc (0 : ℝ) 1, I v e t) ∂sphereMeasure 3) +
          ∫⁻ e : S, (∫⁻ t in Ioi (1 : ℝ), I v e t) ∂sphereMeasure 3 :=
      lintegral_add_left (hA.comp (measurable_const.prodMk measurable_id)) _
    simp_rw [hInner]
    rw [lintegral_add_left hA.lintegral_prod_right']
  have hJU : collisionDifferenceEnergy K g + W ≤ (1 + A₀) * nonIsotropicEnergy K g := by
    rw [add_mul, one_mul]
    exact add_le_add (by rw [nonIsotropicEnergy_eq_add]; exact le_self_add) (hlower g hg)
  have hU : U ≤ V₀ * W := by
    unfold U W
    have hm : Measurable (fun v : V => ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) :=
      ((continuous_bracket_rpow _).measurable.mul (hg.pow_const 2)).ennreal_ofReal
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro v
    by_cases h : ‖v‖ ≤ R
    · have h₁ := (bracket_rpow_bounded_of_norm_le (p := γ + 2 * s) hR h).1
      have hq : 0 ≤ q := by unfold q; positivity
      have h' := mul_le_mul_of_nonneg_left h₁ hq
      unfold q at h'
      rw [← Real.rpow_add (by positivity), show |γ + 2 * s| / 2 + -|γ + 2 * s| / 2 = 0 by
        ring, Real.rpow_zero] at h'
      dsimp only [V₀]
      rw [← ENNReal.ofReal_mul hq]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) h'
    · simp [hsupp _ (lt_of_not_ge h)]
  have hW : W ≤ V₀ * U := by
    unfold W U
    rw [← lintegral_const_mul _ (hg.pow_const 2).ennreal_ofReal]
    apply lintegral_mono
    intro v
    by_cases hv : ‖v‖ ≤ R
    · have hq : 0 ≤ q := by unfold q; positivity
      dsimp only [V₀]
      rw [← ENNReal.ofReal_mul hq]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (bracket_rpow_bounded_of_norm_le hR hv).2 (sq_nonneg _))
    · simp [hsupp _ (lt_of_not_ge hv)]
  have hF : F ≤ B * P := by rw [hPU]; exact (hplane g hsupp).2
  have hP : P ≤ A⁻¹ * F + T * U := by
    have hh := mul_le_mul_right (hplane g hsupp).1 A⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel hA.ne' hAt, one_mul] at hh
    rw [hPU, hsplit]
    exact add_le_add hh (htail hg)
  constructor
  · have hJ : nonIsotropicEnergy K g ≤ (1 + B₀) * (collisionDifferenceEnergy K g + W) := by
      rw [nonIsotropicEnergy_eq_add, add_mul, one_mul]
      refine (add_le_add le_rfl (hupper g hg)).trans ?_
      rw [mul_add]
      exact add_le_add le_self_add le_add_self
    have hFW : F + W ≤ (B + V₀) * (P + U) := by
      rw [add_mul, mul_add, mul_add]
      exact (add_le_add hF hW).trans (add_le_add le_self_add le_add_self)
    have h := hJ.trans (mul_le_mul_right (hDg g hg).1 _)
    have h₂ : nonIsotropicEnergy K g ≤ X * H g := by
      rw [show X * H g = (1 + B₀) * (D * ((B + V₀) * (P + U))) by
        dsimp only [X, H]; simp only [mul_assoc]; rfl]
      exact h.trans (mul_le_mul_right (mul_le_mul_right hFW _) _)
    exact h₂.trans (mul_le_mul_left le_self_add _)
  · change P + U ≤ _
    have hEU : U ≤ V₀ * A₀ * nonIsotropicEnergy K g := by
      rw [mul_assoc]
      exact hU.trans (mul_le_mul_right (hlower g hg) _)
    have hEF : F ≤ D * (1 + A₀) * nonIsotropicEnergy K g := by
      rw [mul_assoc]
      exact le_self_add.trans ((hDg g hg).2.trans (mul_le_mul_right hJU _))
    calc
      _ ≤ A⁻¹ * F + (T + 1) * U := by
        rw [add_mul, one_mul, ← add_assoc]
        exact add_le_add_left hP _
      _ ≤ A⁻¹ * (D * (1 + A₀) * nonIsotropicEnergy K g) +
          (T + 1) * (V₀ * A₀ * nonIsotropicEnergy K g) :=
        add_le_add (mul_le_mul_right hEF _) (mul_le_mul_right hEU _)
      _ = Y * nonIsotropicEnergy K g := by
        simp only [Y, add_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_left le_add_self _

/-- A compactly supported finite-energy input can be mollified by
Schwartz functions in the collision energy and in ordinary L². -/
theorem exists_schwartz_approx_nonIsotropicEnergy_of_support
    (K : CollisionKernel 3) {s γ b₀ R : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hR : 0 ≤ R) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hb : Measurable K.ang) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {g : V → ℝ} (hg : Measurable g)
    (hsupp : ∀ v, R < ‖v‖ → g v = 0) (hE : nonIsotropicEnergy K g ≠ ⊤) :
    ∃ F : ℕ → 𝓢(V, ℝ),
      Tendsto (fun n => nonIsotropicEnergy K (fun v => F n v - g v)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun v => F n v - g v) 2 volume) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_nonIsotropicEnergy_comparable_fracDiff_of_support
    K (R := R + 1) hs hs' hγ hb₀ (by linarith) hfwd hk hb hkin hmass hasymp
  have hfin : fracDiffENorm volume univ 2 s g ^ (2 : ℝ) +
      (∫⁻ v : V, ENNReal.ofReal (g v ^ 2)) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hE)
      ((hbound g hg fun v hv => hsupp v (lt_of_lt_of_le (by linarith) hv.le)).2)
  have hfrac : fracDiffENorm volume univ 2 s g ≠ ⊤ := by
    have h := (ENNReal.add_ne_top.mp hfin).1
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact h rfl
  have hL2 (f : V → ℝ) (hf : Measurable f) : (∫⁻ v : V, ENNReal.ofReal (f v ^ 2)) = eLpNorm f 2 volume ^ 2 := by
    rw [← PDEResLib.eLpNormWithoutMeasurability_eq hf.aestronglyMeasurable, eLpNorm_two_sq]
    apply lintegral_congr
    intro v
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hmem : MemLp g 2 volume := by
    have h : (∫⁻ v : V, ENNReal.ofReal (g v ^ 2)) ≠ ⊤ := (ENNReal.add_ne_top.mp hfin).2
    rw [hL2 g hg, ENNReal.pow_ne_top_iff] at h
    exact (h.resolve_right (by norm_num)).lt_top
  let ρ (n : ℕ) := bumpOfRadius V (1 / ((n : ℝ) + 1))
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let u (n : ℕ) := ((ρ n).normed volume ⋆[L, volume] g)
  have hρ (n : ℕ) : (ρ n).rOut = 1 / ((n : ℝ) + 1) :=
    bumpOfRadius_rOut (by positivity)
  have hρ₁ (n : ℕ) : (ρ n).rOut ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hρlim : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := by
    simp_rw [hρ]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hgSupp : Function.support g ⊆ closedBall 0 R := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    by_contra! h
    exact hv (hsupp v h)
  have huSupp (n : ℕ) : Function.support (u n) ⊆ closedBall 0 (R + 1) := by
    unfold u
    refine (support_convolution_subset _).trans ?_
    intro z hz
    rcases hz with ⟨v, hv, w, hw, rfl⟩
    have hv₀ := mem_closedBall_zero_iff.mp (support_normed_subset_closedBall (μ := volume) (ρ n) hv)
    have hw₀ := mem_closedBall_zero_iff.mp (hgSupp hw)
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith [hv₀.trans (hρ₁ n)])
  have huSmooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      (hmem.locallyIntegrable (by norm_num))
  let F (n : ℕ) := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (R + 1)) (huSupp n)).toSchwartzMap (huSmooth n)
  have hF (n : ℕ) : (F n : V → ℝ) = u n := rfl
  have hL2lim : Tendsto (fun n => eLpNorm (u n - g) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub hρlim
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmem
  have hfrlim : Tendsto (fun n => fracDiffENorm volume univ 2 s (u n - g)) atTop (𝓝 0) :=
    tendsto_fracDiffENorm_normed_convolution_sub (s := s) hρlim
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmem hfrac
  refine ⟨F, ?_, ?_⟩
  · change Tendsto (fun n => nonIsotropicEnergy K (u n - g)) atTop (𝓝 0)
    have hsum := ENNReal.Tendsto.const_mul
      ((hfrlim.ennrpow_const 2).add (hL2lim.ennrpow_const 2)) (a := C) (Or.inr hC)
    norm_num only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), add_zero,
      mul_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
      (fun n => ?_)
    have hm : Measurable (u n - g) := (huSmooth n).continuous.measurable.sub hg
    have hsup (v : V) (hv : R + 1 < ‖v‖) : (u n - g) v = 0 := by
      have hz : u n v = 0 := Function.notMem_support.mp
        (fun hh => (not_le_of_gt hv) (mem_closedBall_zero_iff.mp (huSupp n hh)))
      rw [Pi.sub_apply, hz, hsupp v (by linarith), sub_self]
    simpa only [← hL2 _ hm, ENNReal.rpow_two] using (hbound _ hm hsup).1
  · change Tendsto (fun n => eLpNorm (u n - g) 2 volume) atTop (𝓝 0)
    exact hL2lim

end KineticTheory.Boltzmann
