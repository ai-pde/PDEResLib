import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscCutoff
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Proposition5.Prop5Truncation
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem1.Thm1Embedding

/-!
# Energy tools for the De Giorgi lemmas

Lemmas 6 and 8 are proved for affine images `u = aθ + c` (`a > 0`) of an `L²` solution `θ`, whose
"extension" is `U = aθ* + c` (not the Poisson extension of `u`, which is not in `L²`).

* `LocalEnergyExt Φ u U a b R` — inequality (9) with an explicit extension `U`;
  `LocalEnergy.affine` — (9) for `θ` gives (9) for `(aff a c θ, affExt a c θ)`.
* `le_of_ae_le_restrict` — **averaging in `t₁`**: `X ≤ 2 bot(t₁) + 2R` for a.e. `t₁ ∈ J` gives
  `X ≤ |J|⁻¹ 2∫_J bot + 2R`.
* Tonelli on the cylinders (`lintegral_time_space`, `lintegral_time_P`) and the bounds of the
  boundary and bulk terms of (9) by integrals over `Q_R`, `Q*_R`
  (`lintegral_bottom_le_cyl`, `lintegral_cutoff_le_cylStar`).
* `lintegral_poissonKernel_sq_le`, `abs_poissonExt_le_sqrt` — `‖P_z‖₂² ≤ c_N z^{−N}` and
  `|g*(x, z)| ≤ √(c_N z^{−N}) ‖g‖₂`;
* `lintegral_poissonExt_rpow_le` — `∫_{0<z<h} ∫_x |g*|^q ≤ h ∫ |g|^q` (bulk `L^q` bound);
* `lintegral_rpow_le_interp` — **interpolation** `∫ |f|^{2+2/N} ≤ (∫ f²)^{1/N} ‖f‖²_{2N/(N−1)}`;
* `exists_seq_poissonExt_tendsto_ae`, `ae_le_of_poissonExt_le` — a.e. boundary values of `θ*`:
  `θ* ≤ M` on `S × (0, h)` gives `θ ≤ M` a.e. on `S`.
-/

open MeasureTheory Filter Topology PDEResLib
open scoped ENNReal

open PDEResLib.Laplace (abs_poissonExtension_le eLpNorm_poissonExtension_le halfSpacePoissonConst
  halfSpacePoissonKernel halfSpacePoissonKernel_le halfSpacePoissonKernel_nonneg
  integrable_halfSpacePoissonKernel integral_halfSpacePoissonKernel isOpen_lt_snd poissonExtension
  tendsto_poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### Affine images and inequality (9) with an explicit extension -/

/-- `u = aθ + c`. -/
def aff (a c : ℝ) (θ : ℝ → E → ℝ) : ℝ → E → ℝ := fun t x => a * θ t x + c

/-- `U = aθ* + c`. -/
def affExt (a c : ℝ) (θ : ℝ → E → ℝ) : ℝ → P → ℝ := fun t p => a * poissonExtension (θ t) p + c

/-- Inequality (9) with constant `Φ` on `(a, b] × box R` for a boundary function `u` and an
explicit extension `U` (`LocalEnergy Φ θ a b R` is the case `U t = poissonExtension (θ t)`). -/
def LocalEnergyExt (Φ : ℝ) (u : ℝ → E → ℝ) (U : ℝ → P → ℝ) (a b R : ℝ) : Prop :=
  ∀ k : ℝ, ∀ η : P → ℝ, IsBoxCutoff R η →
    ∀ᵐ t₁ ∂(volume.restrict (Set.Ioo a b)), ∀ t₂ : ℝ, t₁ < t₂ → t₂ ≤ b →
    (∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq η (U t) k p)) +
      ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (u t₂ x - k) 0 ^ 2) ≤
    (∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (u t₁ x - k) 0 ^ 2)) +
      ENNReal.ofReal Φ *
        ((∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ x,
            ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (u t x - k) 0 ^ 2)) +
          ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (cutoffGradSq η (U t) k p))

theorem LocalEnergy.toExt {Φ a b R : ℝ} {θ : ℝ → E → ℝ} (h : LocalEnergy Φ θ a b R) :
    LocalEnergyExt Φ θ (fun t => poissonExtension (θ t)) a b R := h

/-- `fderiv (a F + c) = a • fderiv F` (`a ≠ 0`; both sides vanish where `F` is not
differentiable). -/
theorem fderiv_const_mul_add_const {a : ℝ} (ha : a ≠ 0) (c : ℝ) (F : P → ℝ) (p : P) :
    fderiv ℝ (fun q => a * F q + c) p = a • fderiv ℝ F p := by
  by_cases h : DifferentiableAt ℝ F p
  · rw [fderiv_add_const, fderiv_const_mul h]
  · rw [fderiv_zero_of_not_differentiableAt h, smul_zero]
    refine fderiv_zero_of_not_differentiableAt fun h' => h ?_
    have := (h'.sub_const c).const_mul a⁻¹
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp only [add_sub_cancel_right]; field_simp

theorem max_affine_sub {a : ℝ} (ha : 0 < a) (s c K : ℝ) :
    max (a * s + c - K) 0 = a * max (s - (K - c) / a) 0 := by
  rw [mul_max_of_nonneg _ _ ha.le, mul_zero]; congr 1; field_simp; ring

theorem lt_affine_iff {a : ℝ} (ha : 0 < a) (s c K : ℝ) : K < a * s + c ↔ (K - c) / a < s := by
  rw [div_lt_iff₀ ha]; constructor <;> intro h <;> linarith

theorem truncGradSq_affine {a : ℝ} (ha : 0 < a) (η F : P → ℝ) (c K : ℝ) (p : P) :
    truncGradSq η (fun q => a * F q + c) K p = a ^ 2 * truncGradSq η F ((K - c) / a) p := by
  simp only [truncGradSq, fderiv_const_mul_add_const ha.ne' c F p, max_affine_sub ha,
    lt_affine_iff ha]
  rw [show (a * max (F p - (K - c) / a) 0) • fderiv ℝ η p +
      (if (K - c) / a < F p then η p else 0) • a • fderiv ℝ F p =
      a • (max (F p - (K - c) / a) 0 • fderiv ℝ η p +
        (if (K - c) / a < F p then η p else 0) • fderiv ℝ F p) by
    rw [smul_add, mul_smul, smul_comm _ a]]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow]

theorem cutoffGradSq_affine {a : ℝ} (ha : 0 < a) (η F : P → ℝ) (c K : ℝ) (p : P) :
    cutoffGradSq η (fun q => a * F q + c) K p = a ^ 2 * cutoffGradSq η F ((K - c) / a) p := by
  simp only [cutoffGradSq, max_affine_sub ha]; ring

/-- **(9) for affine images**: `LocalEnergy Φ θ` gives (9) for `u = aθ + c`, `U = aθ* + c`. -/
theorem LocalEnergy.affine {Φ α β R : ℝ} {θ : ℝ → E → ℝ} (h : LocalEnergy Φ θ α β R) {a c : ℝ}
    (ha : 0 < a) : LocalEnergyExt Φ (aff a c θ) (affExt a c θ) α β R := by
  intro K η hη
  filter_upwards [h ((K - c) / a) η hη] with t₁ h1 t₂ h12 h2
  have key := h1 t₂ h12 h2
  set A : ℝ≥0∞ := ENNReal.ofReal (a ^ 2)
  have hA : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have e1 : ∀ t p, ENNReal.ofReal (truncGradSq η (affExt a c θ t) K p) =
      A * ENNReal.ofReal (truncGradSq η (poissonExtension (θ t)) ((K - c) / a) p) := fun t p => by
    rw [show affExt a c θ t = fun p => a * poissonExtension (θ t) p + c from rfl,
        truncGradSq_affine ha,
      ENNReal.ofReal_mul (sq_nonneg a)]
  have e2 : ∀ t x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (aff a c θ t x - K) 0 ^ 2) =
      A * ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ t x - (K - c) / a) 0 ^ 2) := fun t x => by
    rw [aff, max_affine_sub ha, ← ENNReal.ofReal_mul (sq_nonneg a)]; ring_nf
  have e3 : ∀ t x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (aff a c θ t x - K) 0 ^ 2) =
      A * ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ t x - (K - c) / a) 0 ^ 2) :=
    fun t x => by rw [aff, max_affine_sub ha, ← ENNReal.ofReal_mul (sq_nonneg a)]; ring_nf
  have e4 : ∀ t p, ENNReal.ofReal (cutoffGradSq η (affExt a c θ t) K p) =
      A * ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ t)) ((K - c) / a) p) := fun t p => by
    rw [show affExt a c θ t = fun p => a * poissonExtension (θ t) p + c from rfl,
        cutoffGradSq_affine ha,
      ENNReal.ofReal_mul (sq_nonneg a)]
  simp_rw [e1, e2, e3, e4]
  simp_rw [lintegral_const_mul' _ _ hA]
  set G := ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
    ENNReal.ofReal (truncGradSq η (poissonExtension (θ t)) ((K - c) / a) p)
  set B₂ := ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ t₂ x - (K - c) / a) 0 ^ 2)
  set B₁ := ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ t₁ x - (K - c) / a) 0 ^ 2)
  set C₁ := ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ x,
    ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ t x - (K - c) / a) 0 ^ 2)
  set C₂ := ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
    ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ t)) ((K - c) / a) p)
  calc A * G + A * B₂ = A * (G + B₂) := by ring
    _ ≤ A * (B₁ + ENNReal.ofReal Φ * (C₁ + C₂)) := by gcongr
    _ = A * B₁ + ENNReal.ofReal Φ * (A * C₁ + A * C₂) := by ring

/-! ### Averaging in `t₁` -/

/-- **Averaging**: if `X ≤ 2 bot(t₁) + 2R` for a.e. `t₁ ∈ J`, then
`X ≤ |J|⁻¹ (2 ∫_J bot) + 2R`. -/
theorem le_of_ae_le_restrict {X R : ℝ≥0∞} {J : Set ℝ} (hv : volume J ≠ 0) (hv' : volume J ≠ ⊤)
    {bot : ℝ → ℝ≥0∞} (h : ∀ᵐ t₁ ∂(volume.restrict J), X ≤ 2 * bot t₁ + 2 * R) :
    X ≤ (volume J)⁻¹ * (2 * ∫⁻ t₁ in J, bot t₁) + 2 * R := by
  have h1 : X * volume J ≤ (2 * ∫⁻ t₁ in J, bot t₁) + 2 * R * volume J := by
    calc X * volume J = ∫⁻ _ in J, X := (setLIntegral_const J X).symm
      _ ≤ ∫⁻ t₁ in J, (2 * bot t₁ + 2 * R) := lintegral_mono_ae h
      _ = (∫⁻ t₁ in J, 2 * bot t₁) + ∫⁻ _ in J, 2 * R := lintegral_add_right _ measurable_const
      _ = _ := by rw [lintegral_const_mul' _ _ (by simp), setLIntegral_const]
  calc X = X * volume J * (volume J)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hv hv', mul_one]
    _ ≤ ((2 * ∫⁻ t₁ in J, bot t₁) + 2 * R * volume J) * (volume J)⁻¹ := by gcongr
    _ = _ := by
        rw [add_mul, mul_assoc (2 * R), ENNReal.mul_inv_cancel hv hv', mul_one, mul_comm]

/-! ### Tonelli on the cylinders -/

/-- `∫⁻_{t ∈ J} ∫⁻_x f(t, x) = ∫⁻_{J × ℝᴺ} f`. -/
theorem lintegral_time_space {f : ℝ × E → ℝ≥0∞} (hf : Measurable f) (J : Set ℝ) :
    ∫⁻ t in J, ∫⁻ x, f (t, x) = ∫⁻ q in J ×ˢ Set.univ, f q := by
  have : (volume : Measure (ℝ × E)).restrict (J ×ˢ Set.univ) = (volume.restrict J).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [this, lintegral_prod _ hf.aemeasurable]

/-- `∫⁻_{t ∈ J} ∫⁻_{p ∈ S} f(t, p) = ∫⁻_{J × S} f`. -/
theorem lintegral_time_P {f : ℝ × P → ℝ≥0∞} (hf : Measurable f) (J : Set ℝ) (S : Set P) :
    ∫⁻ t in J, ∫⁻ p in S, f (t, p) = ∫⁻ q in J ×ˢ S, f q := by
  have : (volume : Measure (ℝ × P)).restrict (J ×ˢ S) =
      (volume.restrict J).prod (volume.restrict S) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [this, lintegral_prod _ hf.aemeasurable]

theorem measurable_aff {a c : ℝ} {θ : ℝ → E → ℝ} (hθ : Measurable (Function.uncurry θ)) :
    Measurable (Function.uncurry (aff a c θ)) :=
  (hθ.const_mul a).add_const c

theorem measurable_affExt {a c : ℝ} {θ : ℝ → E → ℝ} (hθ : Measurable (Function.uncurry θ)) :
    Measurable (Function.uncurry (affExt a c θ)) :=
  ((measurable_ext hθ).const_mul a).add_const c

/-- A cutoff bounded by `1` and supported in `S` is dominated by the indicator of `S`. -/
theorem lintegral_cutoff_sq_le {η : E → ℝ} {S : Set E} (hS : MeasurableSet S)
    (hη1 : ∀ x, |η x| ≤ 1) (hη0 : ∀ x, η x ≠ 0 → x ∈ S) (g : E → ℝ) :
    ∫⁻ x, ENNReal.ofReal (η x ^ 2 * g x ^ 2) ≤ ∫⁻ x in S, ENNReal.ofReal (g x ^ 2) := by
  rw [← lintegral_indicator hS]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    refine ENNReal.ofReal_le_ofReal ?_
    have : η x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hη1 x)
    nlinarith [sq_nonneg (g x)]
  · rw [Set.indicator_of_notMem hx]
    have : η x = 0 := by by_contra h; exact hx (hη0 x h)
    simp [this]

/-- **Boundary terms**: `∫_{t∈J} ∫_{x∈S} (u − K)₊² ≤ ∫∫_{Q_R} u₊²` for `K ≥ 0`, `J ⊆ (−R, 0]`,
`S ⊆ B_R`. -/
theorem lintegral_bottom_le_cyl {u : ℝ → E → ℝ} (hu : Measurable (Function.uncurry u)) {K R : ℝ}
    (hK : 0 ≤ K) {J : Set ℝ} (hJm : MeasurableSet J) (hJ : J ⊆ Set.Ioc (-R) 0) {S : Set E}
    (hSm : MeasurableSet S) (hS : S ⊆ BMO.cube 0 R) :
    ∫⁻ t in J, ∫⁻ x in S, ENNReal.ofReal (max (u t x - K) 0 ^ 2) ≤
      ∫⁻ q in cyl (N := N) R, ENNReal.ofReal (max (u q.1 q.2) 0 ^ 2) := by
  have hm : Measurable fun q : ℝ × E => S.indicator
      (fun x => ENNReal.ofReal (max (u q.1 x - K) 0 ^ 2)) q.2 := by
    refine Measurable.indicator ?_ (hSm.preimage measurable_snd)
    exact (((hu.sub_const K).max measurable_const).pow_const 2).ennreal_ofReal
  simp_rw [← lintegral_indicator hSm]
  rw [lintegral_time_space hm]
  calc ∫⁻ q in J ×ˢ Set.univ, S.indicator (fun x => ENNReal.ofReal (max (u q.1 x - K) 0 ^ 2)) q.2
      ≤ ∫⁻ q in J ×ˢ Set.univ, (J ×ˢ S).indicator
          (fun q : ℝ × E => ENNReal.ofReal (max (u q.1 q.2) 0 ^ 2)) q := by
        refine lintegral_mono_ae ((ae_restrict_mem (hJm.prod MeasurableSet.univ)).mono
          fun q hq => ?_)
        by_cases hqS : q.2 ∈ S
        · rw [Set.indicator_of_mem hqS, Set.indicator_of_mem (Set.mem_prod.2 ⟨hq.1, hqS⟩)]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)
          exact max_le_max (by linarith) le_rfl
        · rw [Set.indicator_of_notMem hqS]; exact bot_le
    _ ≤ ∫⁻ q, (J ×ˢ S).indicator (fun q : ℝ × E => ENNReal.ofReal (max (u q.1 q.2) 0 ^ 2)) q :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ q in J ×ˢ S, ENNReal.ofReal (max (u q.1 q.2) 0 ^ 2) := lintegral_indicator (hJm.prod hSm) _
    _ ≤ ∫⁻ q in cyl (N := N) R, ENNReal.ofReal (max (u q.1 q.2) 0 ^ 2) :=
        lintegral_mono_set (Set.prod_mono hJ hS)

/-- **Bulk terms**: `∫_{t∈J} ∫_{z>0} |∇η|² (U − K)₊² ≤ L² ∫∫_{Q*_R} U₊²` for a box cutoff `η` of
`box R` with `‖∇η‖ ≤ L`, `K ≥ 0`, `J ⊆ (−R, 0]`. -/
theorem lintegral_cutoff_le_cylStar {U : ℝ → P → ℝ} (hU : Measurable (Function.uncurry U))
    {η : P → ℝ} {R : ℝ} (hη : IsBoxCutoff R η) {L : ℝ} (hL : ∀ p, ‖fderiv ℝ η p‖ ≤ L) {K : ℝ}
    (hK : 0 ≤ K) {J : Set ℝ} (hJm : MeasurableSet J) (hJ : J ⊆ Set.Ioc (-R) 0) :
    ∫⁻ t in J, ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (U t) K p) ≤
      ENNReal.ofReal (L ^ 2) * ∫⁻ q in cylStar (N := N) R, ENNReal.ofReal (max (U q.1 q.2) 0 ^ 2) := by
  have hH : MeasurableSet (upperHalfSpace E) := (isOpen_lt_snd 0).measurableSet
  have hbox : MeasurableSet (box (N := N) R) := (isOpen_box R).measurableSet
  have hm : Measurable fun q : ℝ × P => ENNReal.ofReal (cutoffGradSq η (U q.1) K q.2) := by
    unfold cutoffGradSq
    exact ((((measurable_fderiv ℝ η).comp measurable_snd).norm.pow_const 2).mul
      (((hU.sub_const K).max measurable_const).pow_const 2)).ennreal_ofReal
  rw [lintegral_time_P hm]
  set S : Set (ℝ × P) := J ×ˢ (box R ∩ upperHalfSpace E)
  have hSm : MeasurableSet S := hJm.prod (hbox.inter hH)
  calc ∫⁻ q in J ×ˢ upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (U q.1) K q.2)
      ≤ ∫⁻ q in J ×ˢ upperHalfSpace E, S.indicator
          (fun q : ℝ × P => ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (max (U q.1 q.2) 0 ^ 2)) q := by
        refine lintegral_mono_ae ((ae_restrict_mem (hJm.prod hH)).mono fun q hq => ?_)
        by_cases hqb : q.2 ∈ box (N := N) R
        · rw [Set.indicator_of_mem (show q ∈ S from Set.mem_prod.2 ⟨hq.1, hqb, hq.2⟩),
            ← ENNReal.ofReal_mul (sq_nonneg L)]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold cutoffGradSq
          have h1 : ‖fderiv ℝ η q.2‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hL _) 2
          have h2 : max (U q.1 q.2 - K) 0 ^ 2 ≤ max (U q.1 q.2) 0 ^ 2 :=
            pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
          exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        · have : fderiv ℝ η q.2 = 0 := fderiv_of_notMem_tsupport ℝ fun h => hqb (hη.2.2 h)
          simp [cutoffGradSq, this]
    _ ≤ ∫⁻ q, S.indicator
          (fun q : ℝ × P => ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (max (U q.1 q.2) 0 ^ 2)) q :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (L ^ 2) * ∫⁻ q in S, ENNReal.ofReal (max (U q.1 q.2) 0 ^ 2) := by
        rw [lintegral_indicator hSm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (L ^ 2) * ∫⁻ q in cylStar (N := N) R, ENNReal.ofReal (max (U q.1 q.2) 0 ^ 2) := by
        gcongr
        exact Set.prod_mono hJ le_rfl

/-! ### The Poisson kernel in `L²` and the bulk `L^q` bound -/

theorem poissonKernel_le_kernelConst {z : ℝ} (hz : 0 < z) (x : E) :
    halfSpacePoissonKernel E z x ≤ halfSpacePoissonConst N / z ^ N := by
  have h := halfSpacePoissonKernel_le hz x
  rwa [finrank_euclideanSpace_fin] at h

theorem kernelConst_div_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ halfSpacePoissonConst N / z ^ N :=
  (halfSpacePoissonKernel_nonneg hz.le (0 : E)).trans (poissonKernel_le_kernelConst hz 0)

/-- `∫ P_z² ≤ c_N z^{−N}` (from `P_z ≤ c_N z^{−N}` and `∫ P_z = 1`). -/
theorem lintegral_poissonKernel_sq_le {z : ℝ} (hz : 0 < z) :
    ∫⁻ x, ENNReal.ofReal (halfSpacePoissonKernel E z x ^ 2) ≤
      ENNReal.ofReal (halfSpacePoissonConst N / z ^ N) := by
  set c := halfSpacePoissonConst N / z ^ N
  have hc : 0 ≤ c := kernelConst_div_nonneg hz
  calc ∫⁻ x, ENNReal.ofReal (halfSpacePoissonKernel E z x ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal c * ENNReal.ofReal (halfSpacePoissonKernel E z x) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hc]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := poissonKernel_le_kernelConst hz x
        have h2 := halfSpacePoissonKernel_nonneg hz.le x
        nlinarith
    _ = ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (halfSpacePoissonKernel E z x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal c := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_halfSpacePoissonKernel hz)
          (Eventually.of_forall fun x => halfSpacePoissonKernel_nonneg hz.le
              x), integral_halfSpacePoissonKernel hz,
          ENNReal.ofReal_one, mul_one]

/-- `‖f x‖ₑ ^ 2 = ofReal (f x ^ 2)` for real `f`. -/
theorem enorm_rpow_two_eq (t : ℝ) : ‖t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two, sq_abs]

/-- `eLpNorm f 2 = (∫ f²)^{1/2}`. -/
theorem eLpNorm_two_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top, eLpNorm'_eq_lintegral_enorm]
  simp only [ENNReal.toReal_ofNat, enorm_rpow_two_eq]

/-- **Pointwise bound on the extension**: `|g*(x, z)| ≤ √(c_N z^{−N}) √B` when `∫ g² ≤ B`. -/
theorem abs_poissonExt_le_sqrt {g : E → ℝ} (hg : MemLp g 2) {B : ℝ} (hB : 0 ≤ B)
    (hgB : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ≤ ENNReal.ofReal B) {z : ℝ} (hz : 0 < z) (x : E) :
    |poissonExtension g (pt x z)| ≤ √(halfSpacePoissonConst N / z ^ N) * √B := by
  have h := abs_poissonExtension_le hg hz x
  have hce : (2 : ℝ≥0∞).conjExponent = 2 := by
    rw [ENNReal.conjExponent, ← one_add_one_eq_two, ENNReal.add_sub_cancel_right ENNReal.one_ne_top,
      inv_one]
  rw [hce] at h
  refine h.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  have hc : 0 ≤ halfSpacePoissonConst N / z ^ N := kernelConst_div_nonneg hz
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), eLpNorm_two_eq, eLpNorm_two_eq,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hc (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg hB (by norm_num)]
  exact mul_le_mul (ENNReal.rpow_le_rpow (lintegral_poissonKernel_sq_le hz) (by norm_num))
    (ENNReal.rpow_le_rpow hgB (by norm_num)) bot_le bot_le

/-- `poissonExtension g` is measurable for measurable `g`. -/
theorem measurable_poissonExt_of_measurable {g : E → ℝ} (hg : Measurable g) :
    Measurable (poissonExtension g) := by
  have := measurable_ext (θ := fun _ : ℝ => g) (hg.comp measurable_snd)
  show Measurable fun p : P => ext (fun _ : ℝ => g) ((0 : ℝ), p)
  exact this.comp ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)

/-- **Bulk `L^q` bound**: `∫_{0<z<h} ∫_x |g*(x, z)|^q ≤ h ∫ |g|^q` (`q ≥ 1`). -/
theorem lintegral_poissonExt_rpow_le {g : E → ℝ} (hg : Measurable g) {q : ℝ} (hq : 1 ≤ q) {h : ℝ}
    (hh : 0 ≤ h) :
    ∫⁻ p in upperHalfSpace E, {p : P | (WithLp.ofLp p).2 < h}.indicator
        (fun p => ‖poissonExtension g p‖ₑ ^ q) p ≤ ENNReal.ofReal h * ∫⁻ x, ‖g x‖ₑ ^ q := by
  have hmeas : Measurable fun p : P => {p : P | (WithLp.ofLp p).2 < h}.indicator
      (fun p => ‖poissonExtension g p‖ₑ ^ q) p :=
    ((measurable_poissonExt_of_measurable hg).enorm.pow_const q).indicator
      (measurableSet_lt (by fun_prop) measurable_const)
  rw [show upperHalfSpace E = {p : P | 0 < (WithLp.ofLp p).2} from rfl,
      lintegral_upperHalfSpace hmeas.aemeasurable]
  haveI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩
  have hq0 : 0 < q := by linarith
  set I := ∫⁻ x, ‖g x‖ₑ ^ q
  -- the slice bound for `z > 0`
  have hslice : ∀ z, 0 < z → ∫⁻ x, ‖poissonExtension g (WithLp.toLp 2 (x, z))‖ₑ ^ q ≤ I := by
    intro z hz
    by_cases hI : I = ⊤
    · rw [hI]; exact le_top
    have hgq : MemLp g (ENNReal.ofReal q) := by
      refine ⟨hg.aestronglyMeasurable, ?_⟩
      rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top, eLpNorm'_eq_lintegral_enorm,
        ENNReal.toReal_ofReal hq0.le]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hI
    have := eLpNorm_poissonExtension_le hgq hz
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top, eLpNorm'_eq_lintegral_enorm,
      eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top, eLpNorm'_eq_lintegral_enorm,
      ENNReal.toReal_ofReal hq0.le] at this
    exact (ENNReal.rpow_le_rpow_iff (by positivity)).1 this
  calc ∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ x, {p : P | (WithLp.ofLp p).2 < h}.indicator
        (fun p => ‖poissonExtension g p‖ₑ ^ q) (WithLp.toLp 2 (x, z))
      ≤ ∫⁻ z in Set.Ioi (0 : ℝ), (Set.Iio h).indicator (fun _ => I) z := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => ?_)
        by_cases hzh : z < h
        · rw [Set.indicator_of_mem (show z ∈ Set.Iio h from hzh)]
          refine (lintegral_mono fun x => le_of_eq ?_).trans (hslice z hz)
          rw [Set.indicator_of_mem (show (WithLp.toLp 2 (x, z) : P) ∈ _ from hzh)]
        · have : ∀ x : E, {p : P | (WithLp.ofLp p).2 < h}.indicator
              (fun p => ‖poissonExtension g p‖ₑ ^ q) (WithLp.toLp 2 (x, z)) = 0 := fun x =>
            Set.indicator_of_notMem (show (WithLp.toLp 2 (x, z) : P) ∉ _ from hzh) _
          rw [lintegral_congr fun x => this x, lintegral_zero]; exact bot_le
    _ = I * volume (Set.Ioi (0 : ℝ) ∩ Set.Iio h) := by
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          setLIntegral_const, Set.inter_comm]
    _ ≤ ENNReal.ofReal h * I := by
        rw [mul_comm]
        gcongr
        rw [Set.Ioi_inter_Iio, Real.volume_Ioo, sub_zero]

/-! ### Interpolation `L^∞L² ∩ L²L^{2N/(N−1)} ⊂ L^{2+2/N}` -/

theorem traceExp_toReal (hN : 2 ≤ N) : (traceExp N).toReal = 2 * N / (N - 1) := by
  have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  show (ENNReal.ofReal (2 * N / (N - 1))).toReal = _
  exact ENNReal.toReal_ofReal (div_nonneg (by positivity) (by linarith))

theorem traceExp_ne_zero (hN : 2 ≤ N) : traceExp N ≠ 0 := by
  have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  show ENNReal.ofReal (2 * N / (N - 1)) ≠ 0
  exact (ENNReal.ofReal_pos.2 (div_pos (by positivity) (by linarith))).ne'

/-- **Interpolation**: `∫ |f|^{2+2/N} ≤ (∫ f²)^{1/N} ‖f‖²_{2N/(N−1)}` (Hölder with exponents
`N` and `N/(N−1)`). -/
theorem lintegral_rpow_le_interp (hN : 2 ≤ N) {f : E → ℝ} (hf : AEMeasurable f) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 + 2 / (N : ℝ)) ≤
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (N : ℝ)) * eLpNorm f (traceExp N) volume ^ 2 := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := by linarith
  set q' : ℝ := N / (N - 1)
  have hN1' : (N : ℝ) - 1 ≠ 0 := by linarith
  have hq' : (N : ℝ).HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hN1, ?_⟩
    simp only [q']; field_simp; ring
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hq' (f := fun x => ‖f x‖ₑ ^ (2 / (N : ℝ)))
    (g := fun x => ‖f x‖ₑ ^ (2 : ℝ)) (hf.enorm.pow_const _) (hf.enorm.pow_const _)
  have e1 : ∀ x, (fun x => ‖f x‖ₑ ^ (2 / (N : ℝ))) x * (fun x => ‖f x‖ₑ ^ (2 : ℝ)) x =
      ‖f x‖ₑ ^ (2 + 2 / (N : ℝ)) := fun x => by
    show ‖f x‖ₑ ^ (2 / (N : ℝ)) * ‖f x‖ₑ ^ (2 : ℝ) = _
    rw [add_comm]
    exact (ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) (2 / (N : ℝ)) 2 (by positivity)
      (by norm_num)).symm
  have e2 : ∀ x, (‖f x‖ₑ ^ (2 / (N : ℝ))) ^ (N : ℝ) = ‖f x‖ₑ ^ (2 : ℝ) := fun x => by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  have e3 : ∀ x, (‖f x‖ₑ ^ (2 : ℝ)) ^ q' = ‖f x‖ₑ ^ (traceExp N).toReal := fun x => by
    rw [← ENNReal.rpow_mul]; congr 1
    rw [traceExp_toReal hN]
    simp only [q']; field_simp
  simp only [Pi.mul_apply] at hH
  simp_rw [e1, e2, e3] at hH
  refine hH.trans (le_of_eq ?_)
  congr 1
  rw [eLpNorm_eq_eLpNorm' (traceExp_ne_zero hN) ENNReal.ofReal_ne_top,
    eLpNorm'_eq_lintegral_enorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  rw [traceExp_toReal hN]
  simp only [q']; push_cast; field_simp

/-! ### Almost-everywhere boundary values -/

/-- A sequence `zₙ → 0⁺` along which `θ*(·, zₙ) → θ` a.e. -/
theorem exists_seq_poissonExt_tendsto_ae {θ : E → ℝ} (hθ : MemLp θ 2) :
    ∃ zs : ℕ → ℝ, (∀ n, 0 < zs n) ∧ Tendsto zs atTop (𝓝 0) ∧
      ∀ᵐ x, Tendsto (fun n => poissonExtension θ (pt x (zs n))) atTop (𝓝 (θ x)) := by
  have hmeas : ∀ z, AEStronglyMeasurable (fun x => poissonExtension θ (pt x z)) volume :=
    fun z => (continuous_poissonExt_slice hθ z).aestronglyMeasurable
  obtain ⟨δs, hδs, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (f := fun z x => poissonExtension θ (pt x z)) hmeas hθ.1
    (tendsto_poissonExtension hθ ENNReal.ofNat_ne_top)).exists_seq_tendsto_ae'
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hδs.eventually self_mem_nhdsWithin)
  refine ⟨fun i => δs (i + i₀), fun i => hi₀ _ (by omega),
    ((tendsto_add_atTop_iff_nat i₀).2 hδs).mono_right nhdsWithin_le_nhds, ?_⟩
  filter_upwards [hae] with x hx
  exact (tendsto_add_atTop_iff_nat (f := fun i => poissonExtension θ (pt x (δs i))) i₀).2 hx

/-- **Boundary values**: if `θ* ≤ M` on `S × (0, h)`, then `θ ≤ M` a.e. on `S`. -/
theorem ae_le_of_poissonExt_le {θ : E → ℝ} (hθ : MemLp θ 2) {S : Set E} (hS : MeasurableSet S)
    {h M : ℝ} (hh : 0 < h) (hle : ∀ x ∈ S, ∀ z, 0 < z → z < h → poissonExtension θ (pt x z) ≤ M) :
    ∀ᵐ x ∂(volume.restrict S), θ x ≤ M := by
  obtain ⟨zs, hpos, hz0, hae⟩ := exists_seq_poissonExt_tendsto_ae hθ
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hS] with x hx hxS
  refine le_of_tendsto hx ?_
  filter_upwards [hz0.eventually (gt_mem_nhds hh)] with n hn
  exact hle x hxS _ (hpos n) hn

end CaffarelliVasseur2010
