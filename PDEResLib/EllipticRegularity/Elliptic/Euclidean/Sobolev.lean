import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Support
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.Norm
import PDEResLib.Toolkit.Calculus.Cutoffs.ConcentricBallCutoff

/-!
# The localized Sobolev inequality on Euclidean balls

For `1 ≤ p`, `v ∈ W^{1,p}(B_r(x₀))` (`ℝᵈ = EuclideanSpace ℝ (Fin d)`), `0 < ρ < r` and a level `k`,

  `‖(v − k)₊‖_{L^p(B_ρ)} ≤ S (|B_r ∩ {v > k}|/|B_r|)^{1/d}
      (r ‖|Dv|‖_{L^p(B_r ∩ {v > k})} + r/(r − ρ) ‖(v − k)₊‖_{L^p(B_r)})`

with `S = S(d, p)` (`exists_lintegral_max_sub_rpow_le_of_memWkp`), stated for any pair `(u, g)`
agreeing a.e. on
`B_r(x₀)` with `(v, |Dv|)`, `|Dv| = ‖weakFDeriv volume B_r v‖` the Euclidean length of the weak
gradient: this is the `sobolev` field of the Euclidean energy setting
(`Elliptic/Euclidean/Setting.lean`).

Proof: a cutoff `ζ` between `B_ρ` and `B_r` (`PDEResLib.exists_cutoff_ball`), the gradient bound for
`ζ (v − k)₊ ∈ W₀^{1,p}(B_r)` (`memWkpZero_cutoff_posPart_sub`), the Sobolev inequality on the
support `A = B_r ∩ {v > k}` (`exists_eLpNorm_le_of_norm_weakFDeriv_le`), and
`|B_r|^{1/d} = |B_1|^{1/d} r`.
-/

open MeasureTheory Metric TopologicalSpace PDEResLib
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ+}

/-! ### `L^p` norms of nonnegative functions -/

/-- `‖f‖_p^p = ∫ f^p` for `f ≥ 0`, `0 < p < ∞`. -/
theorem eLpNorm_ofReal_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 0 < p)
    {f : α → ℝ} (hfm : AEStronglyMeasurable f μ) (hf : ∀ x, 0 ≤ f x) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hfm,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal (hf x), ENNReal.ofReal_rpow_of_nonneg (hf x) hp.le]

/-- `‖f‖_p = (∫ f^p)^{1/p}` for `f ≥ 0`, `0 < p < ∞`. -/
theorem eLpNorm_eq_lintegral_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 0 < p) {f : α → ℝ} (hfm : AEStronglyMeasurable f μ) (hf : ∀ x, 0 ≤ f x) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ^ (1 / p) := by
  rw [← eLpNorm_ofReal_rpow hp hfm hf, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

/-! ### The Sobolev inequality for cutoffs -/

/-- **Sobolev inequality on the support, for a bound of the gradient** (`1 ≤ p < ∞`): there is
`S = S(d, p)` with `‖w‖_{L^p(Ω)} ≤ S |A|^{1/d} ‖h‖_{L^p(Ω)}` for all open `Ω` of finite measure,
`w ∈ W₀^{1,p}(Ω)` with `w = 0` off `A`, and `h` with `|Dw| ≤ √d |h|`. -/
theorem exists_eLpNorm_le_of_norm_weakFDeriv_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ S : ℝ, 0 < S ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
      volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ →
      ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, MemWkpZero volume Ω (ENNReal.ofReal p) 1 w →
      ∀ {A : Set (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ᵐ x ∂volume.restrict Ω, x ∉ A → w x = 0) →
      (∀ᵐ x ∂volume.restrict Ω, ‖weakFDeriv volume Ω w x‖ ≤ Real.sqrt (d : ℕ) * |h x|) →
      eLpNorm w (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal S * volume A ^ (1 / ((d : ℕ) : ℝ)) *
          eLpNorm h (ENNReal.ofReal p) (volume.restrict Ω) := by
  obtain ⟨S, hS⟩ := exists_eLpNorm_le_measure_rpow_mul_of_ae_eq_zero
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (Real.one_le_toNNReal.2 hp) (by simp)
  set s := Real.sqrt ((d : ℕ) : ℝ)
  refine ⟨S * s + 1, by positivity, fun {Ω} hΩ {w} hw {A h} hA hD ↦ ?_⟩
  have h1 := hS Ω hΩ w hw A hA
  have hm := (hw.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  rw [finrank_euclideanSpace_fin, ← eLpNorm_weakFDeriv] at h1
  refine (h1.trans (mul_le_mul' le_rfl
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := h) hm hD _))).trans ?_
  rw [← mul_assoc, mul_right_comm (S : ℝ≥0∞), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul S.coe_nonneg]
  refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
  linarith

/-- **Sobolev inequality on the support, for cutoffs** (`1 ≤ p < ∞`): there is `S = S(d, p)` with
`‖ζ v‖_{L^p(Ω)} ≤ S |A|^{1/d} ‖1_A G‖_{L^p(Ω)}` for all open `Ω` of finite measure,
`v ∈ W^{1,p}(Ω)`, `ζ ∈ C_c^∞(Ω)`, and `A`, `G` with `ζ v = 0` off `A` and `|∂ᵢ(ζ v)| ≤ 1_A G`. A
corollary of `PDEResLib.exists_eLpNorm_le_measure_rpow_mul_of_ae_eq_zero` for
`ζ v ∈ W₀^{1,p}(Ω)`, whose gradient has length at most `√d · 1_A G`. -/
theorem exists_eLpNorm_smoothMul_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ S : ℝ, 0 < S ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
      volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ →
      ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, MemWkp volume Ω (ENNReal.ofReal p) 1 v →
      ∀ {ζ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ω → ∀ {A : Set (EuclideanSpace ℝ (Fin d))} {G : EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ᵐ x ∂volume.restrict Ω, x ∉ A → ζ x * v x = 0) →
      (∀ i, ∀ᵐ x ∂volume.restrict Ω,
        |ζ x * weakFDeriv volume Ω v x (EuclideanSpace.single i 1) +
          fderiv ℝ ζ x (EuclideanSpace.single i 1) * v x| ≤ A.indicator G x) →
      eLpNorm (fun x ↦ ζ x * v x) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal S * volume A ^ (1 / ((d : ℕ) : ℝ)) *
          eLpNorm (A.indicator G) (ENNReal.ofReal p) (volume.restrict Ω) := by
  obtain ⟨S, hS, h⟩ := exists_eLpNorm_le_of_norm_weakFDeriv_le (d := d) hp
  refine ⟨S, hS, fun {Ω} hΩ {v} hv {ζ} hζ hζc hζΩ {A G} hvA hDG ↦ h hΩ
    (hv.memWkpZero_contDiffOn_smul (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top
      (hζ.of_le (by exact_mod_cast le_top)).contDiffOn hζc hζΩ) hvA ?_⟩
  have hD := (hv.hasWeakFDeriv_weakFDeriv le_rfl).contDiffOn_smul hζ.contDiffOn
  filter_upwards [hD.weakFDeriv_ae_eq, ae_all_iff.mpr hDG] with x hx hxG
  rw [hx]
  exact norm_le_sqrt_mul_of_forall_abs_apply_single_le _ fun i ↦
    (hxG i).trans (le_abs_self _)

/-! ### The localized Sobolev inequality -/

/-- `|B_r|^{1/d} = |B_1|^{1/d} r`. -/
theorem volume_ball_rpow (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume (ball x₀ r) ^ (1 / ((d : ℕ) : ℝ)) =
      ENNReal.ofReal r * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (1 / ((d : ℕ) : ℝ)) := by
  have hd : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast d.pos.ne'
  rw [Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hr.le, mul_one_div_cancel hd, Real.rpow_one]

/-- `|ℓ(eᵢ)| ≤ ‖ℓ‖` for a linear form `ℓ` on `ℝᵈ`. -/
theorem abs_apply_single_le_norm (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (i : Fin d) :
    |ℓ (EuclideanSpace.single i 1)| ≤ ‖ℓ‖ := by
  simpa using ℓ.le_opNorm (EuclideanSpace.single i (1 : ℝ))

/-- **The cutoff truncation**: for an open `Ω ⊆ ℝᵈ` of finite measure,
`f ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`) with `h = |Df|` a.e. on `Ω`, a cutoff `ζ ∈ C_c^∞(Ω)` with
`0 ≤ ζ ≤ 1`, `|∂ᵢζ| ≤ c`, and a level `k`: `ζ (f − k)₊ ∈ W₀^{1,p}(Ω)` with
`|D(ζ (f − k)₊)| ≤ √d (1_{f>k} h + c (f − k)₊)` a.e. on `Ω`. -/
theorem memWkpZero_cutoff_posPart_sub {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) {f h : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWkp volume Ω p 1 f)
    (hfh : (fun x ↦ ‖weakFDeriv volume Ω f x‖) =ᵐ[volume.restrict Ω] h)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζΩ : tsupport ζ ⊆ Ω) (hζ01 : ∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hζD : ∀ x i, |fderiv ℝ ζ x (EuclideanSpace.single i 1)| ≤ c) (k : ℝ) :
    MemWkpZero volume Ω p 1 (fun x ↦ ζ x * max (f x - k) 0) ∧
      ∀ᵐ x ∂volume.restrict Ω, ‖weakFDeriv volume Ω (fun x ↦ ζ x * max (f x - k) 0) x‖ ≤
        Real.sqrt (d : ℕ) * ({x | k < f x}.indicator h x + c * max (f x - k) 0) := by
  have hT := hf.posPart_sub_const_of_measure_ne_top hΩ k
  refine ⟨hT.memWkpZero_contDiffOn_smul hp hpt (hζ.of_le (by exact_mod_cast le_top)).contDiffOn
    hζc hζΩ, ?_⟩
  have hD := (hT.hasWeakFDeriv_weakFDeriv le_rfl).contDiffOn_smul hζ.contDiffOn
  filter_upwards [hD.weakFDeriv_ae_eq, hf.weakFDeriv_posPart_sub_const k, hfh] with x h1 h2 h3
  rw [show (fun x ↦ ζ x * max (f x - k) 0) = fun x ↦ ζ x • max (f x - k) 0 from rfl, h1]
  refine norm_le_sqrt_mul_of_forall_abs_apply_single_le _ fun i ↦ ?_
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, h2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hk : k < f x
    · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left hk, ← h3, abs_mul,
        abs_of_nonneg (hζ01 x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hζ01 x).2).trans (abs_apply_single_le_norm _ i)
    · simp [Set.indicator, hk]
  · rw [abs_mul, abs_of_nonneg (le_max_right (f x - k) 0)]
    exact mul_le_mul_of_nonneg_right (hζD x i) (le_max_right _ _)

/-- The Sobolev inequality for `ζ (u − k)₊` with a cutoff `ζ` between `B_ρ` and `B_r`:
`(∫_{B_ρ} (u − k)₊ᵖ)^{1/p} ≤ S |B_r ∩ {u > k}|^{1/d}
  ((∫_{B_r ∩ {u > k}} gᵖ)^{1/p} + C₀/(r − ρ) (∫_{B_r} (u − k)₊ᵖ)^{1/p})` for `g = |Du|`. -/
private theorem exists_lintegral_max_sub_rpow_le_measure_rpow_mul {p : ℝ} (hp : 1 ≤ p) :
    ∃ S C₀ : ℝ, 0 < S ∧ 0 ≤ C₀ ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
      (u g : EuclideanSpace ℝ (Fin d) → ℝ),
      MemWkp volume ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p) 1 u →
      (∀ᵐ y ∂volume.restrict (ball x₀ r), ‖weakFDeriv volume ⟨ball x₀ r, isOpen_ball⟩ u y‖ = g y) →
      ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
        (∫⁻ y in ball x₀ ρ, ENNReal.ofReal (max (u y - k) 0 ^ p)) ^ (1 / p) ≤
          ENNReal.ofReal S * volume (ball x₀ r ∩ {y | k < u y}) ^ (1 / ((d : ℕ) : ℝ)) *
            ((∫⁻ y in ball x₀ r ∩ {y | k < u y}, ENNReal.ofReal (g y ^ p)) ^ (1 / p) +
              ENNReal.ofReal (C₀ / (r - ρ)) *
                (∫⁻ y in ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ p)) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  obtain ⟨S₀, hS₀, hSob⟩ := exists_eLpNorm_le_of_norm_weakFDeriv_le (d := d) hp
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  refine ⟨S₀, C₀, hS₀, hC₀, fun x₀ r u g hu hug ρ hρ hρr k ↦ ?_⟩
  set Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ r, isOpen_ball⟩
  set B := ball x₀ r
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hδ : 0 < r - ρ := sub_pos.2 hρr
  have hum := hu.aestronglyMeasurable
  have hDm : AEStronglyMeasurable (fun y ↦ ‖weakFDeriv volume Ω u y‖) (volume.restrict B) :=
    (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable.norm
  obtain ⟨ζ, hζ, hζc, hζB, hζ1, hζ01, hζD⟩ := hcut x₀ hρ.le hρr
  set c := C₀ / (r - ρ)
  obtain ⟨hw, hDw⟩ := memWkpZero_cutoff_posPart_sub (Ω := Ω) hBt hp1 ENNReal.ofReal_ne_top
    (h := fun y ↦ ‖weakFDeriv volume Ω u y‖) hu (ae_of_all _ fun _ ↦ rfl) hζ hζc hζB hζ01 (c := c)
    (fun x i ↦ (abs_apply_single_le_norm _ i).trans (hζD x)) k
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (u y - k) 0
  set T := {y | k < u y}
  have hT : NullMeasurableSet T (volume.restrict B) :=
    nullMeasurableSet_lt aemeasurable_const hum.aemeasurable
  have hfm : AEStronglyMeasurable f (volume.restrict B) :=
    (hu.posPart_sub_const_of_measure_ne_top hBt k).aestronglyMeasurable
  have hI {W : Set (EuclideanSpace ℝ (Fin d))} (hW : W ⊆ B) :
      eLpNorm f (ENNReal.ofReal p) (volume.restrict W) =
        (∫⁻ y in W, ENNReal.ofReal (f y ^ p)) ^ (1 / p) :=
    eLpNorm_eq_lintegral_rpow hp0 (hfm.mono_measure (Measure.restrict_mono hW le_rfl))
      fun _ ↦ le_max_right _ _
  have hG : eLpNorm (T.indicator fun y ↦ ‖weakFDeriv volume Ω u y‖) (ENNReal.ofReal p)
      (volume.restrict B) = (∫⁻ y in B ∩ T, ENNReal.ofReal (g y ^ p)) ^ (1 / p) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hT, Measure.restrict_restrict₀ hT, Set.inter_comm,
      eLpNorm_eq_lintegral_rpow hp0 (hDm.mono_measure
        (Measure.restrict_mono Set.inter_subset_left le_rfl)) fun _ ↦ norm_nonneg _]
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
      (hug.mono fun y hy ↦ by simp only [hy]))
  have h1 : eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ ρ)) ≤
      eLpNorm (fun x ↦ ζ x * f x) (ENNReal.ofReal p) (volume.restrict B) := by
    refine (eLpNorm_congr_ae ?_).trans_le
      (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball hρr.le) le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [hζ1 y hy, one_mul]
  have h2 := hSob (Ω := Ω) hBt hw (A := B ∩ T)
    (h := (T.indicator fun y ↦ ‖weakFDeriv volume Ω u y‖) + c • f) (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx hxA
    rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun h ↦ hxA ⟨hx, h⟩)), mul_zero])
    (hDw.mono fun x hx ↦ hx.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))
  have h3 := eLpNorm_add_le (μ := volume.restrict B) (g := c • f)
    (f := T.indicator fun y ↦ ‖weakFDeriv volume Ω u y‖) hp1
  rw [hG, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity), hI subset_rfl] at h3
  rw [hI (ball_subset_ball hρr.le)] at h1
  exact h1.trans (h2.trans (mul_le_mul' le_rfl h3))

/-- **Localized Sobolev inequality on Euclidean balls** (`1 ≤ p`), for any pair `(u, g)` agreeing
a.e. on `B_r(x₀)` with `(v, |Dv|)`, `v ∈ W^{1,p}(B_r(x₀))`: for `0 < ρ < r` and every level `k`,
`(∫_{B_ρ} (u − k)₊ᵖ)^{1/p} ≤ S (|B_r ∩ {u > k}|/|B_r|)^{1/d}
  (r (∫_{B_r ∩ {u > k}} gᵖ)^{1/p} + r/(r − ρ) (∫_{B_r} (u − k)₊ᵖ)^{1/p})`. -/
theorem exists_lintegral_max_sub_rpow_le_of_memWkp {p : ℝ} (hp : 1 ≤ p) :
    ∃ S : ℝ, 0 < S ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      MemWkp volume ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p) 1 v →
      ∀ u g : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ᵐ y ∂volume.restrict (ball x₀ r), v y = u y) →
      (∀ᵐ y ∂volume.restrict (ball x₀ r), ‖weakFDeriv volume ⟨ball x₀ r, isOpen_ball⟩ v y‖ = g y) →
      ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
        (∫⁻ y in ball x₀ ρ, ENNReal.ofReal (max (u y - k) 0 ^ p)) ^ (1 / p) ≤
          ENNReal.ofReal S * (volume (ball x₀ r ∩ {y | k < u y}) /
              volume (ball x₀ r)) ^ (1 / ((d : ℕ) : ℝ)) *
            (ENNReal.ofReal r *
                (∫⁻ y in ball x₀ r ∩ {y | k < u y}, ENNReal.ofReal (g y ^ p)) ^ (1 / p) +
              ENNReal.ofReal (r / (r - ρ)) *
                (∫⁻ y in ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ p)) ^ (1 / p)) := by
  obtain ⟨S₀, C₀, hS₀, hC₀, hSob⟩ :=
    exists_lintegral_max_sub_rpow_le_measure_rpow_mul (d := d) hp
  set V₁ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (1 / ((d : ℕ) : ℝ))
  have hV₁ : V₁ = ENNReal.ofReal V₁.toReal := (ENNReal.ofReal_toReal
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)).symm
  refine ⟨S₀ * (V₁.toReal + 1) * (C₀ + 1), by positivity,
    fun x₀ r hr v hv u g hvu hvg ρ hρ hρr k ↦ ?_⟩
  have h1 := hSob x₀ r u g (hv.congr_ae hvu) (by
    filter_upwards [weakFDeriv_congr_ae (μ := volume) (Ω := ⟨ball x₀ r, isOpen_ball⟩) hvu, hvg]
      with y h1 h2
    rw [← h1, h2]) ρ hρ hρr k
  set A := ball x₀ r ∩ {y | k < u y}
  have hA : volume A ^ (1 / ((d : ℕ) : ℝ)) = (volume A / volume (ball x₀ r)) ^
      (1 / ((d : ℕ) : ℝ)) * (ENNReal.ofReal r * ENNReal.ofReal V₁.toReal) := by
    rw [← hV₁, ← volume_ball_rpow x₀ hr, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.div_mul_cancel (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne]
  rw [hA] at h1
  set N := (∫⁻ y in A, ENNReal.ofReal (g y ^ p)) ^ (1 / p)
  set F := (∫⁻ y in ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ p)) ^ (1 / p)
  set X := (volume A / volume (ball x₀ r)) ^ (1 / ((d : ℕ) : ℝ))
  have hδ : 0 < r - ρ := sub_pos.2 hρr
  have hrδ : 0 ≤ r / (r - ρ) := by positivity
  refine h1.trans ?_
  calc _ = ENNReal.ofReal (S₀ * V₁.toReal) * X *
          (ENNReal.ofReal r * N + ENNReal.ofReal (C₀ * (r / (r - ρ))) * F) := by
        rw [show C₀ * (r / (r - ρ)) = r * (C₀ / (r - ρ)) by ring, ENNReal.ofReal_mul hr.le,
          ENNReal.ofReal_mul hS₀.le]
        ring
    _ ≤ ENNReal.ofReal (S₀ * (V₁.toReal + 1)) * X * (ENNReal.ofReal ((C₀ + 1) * r) * N +
          ENNReal.ofReal ((C₀ + 1) * (r / (r - ρ))) * F) := by
        gcongr
        · linarith
        · exact le_mul_of_one_le_left hr.le (by linarith)
        · linarith
    _ = _ := by
        have hC : 0 ≤ C₀ + 1 := by positivity
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC, ENNReal.ofReal_mul' hC]
        ring

end EllipticRegularity
