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
(`Abstract/Elliptic/Energy/Euclidean.lean`).

Proof: a cutoff `ζ` between `B_ρ` and `B_r` (`PDEResLib.exists_cutoff_ball`), the Sobolev
inequality on the support `A = B_r ∩ {v > k}` for `ζ (v − k)₊ ∈ W₀^{1,p}(B_r)`
(`exists_eLpNorm_smoothMul_le`, the cutoff form of
`PDEResLib.exists_eLpNorm_le_measure_rpow_mul_of_ae_eq_zero`), and `|B_r|^{1/d} = |B_1|^{1/d} r`.
-/

open MeasureTheory Metric TopologicalSpace PDEResLib
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ+}

/-! ### `L^p` norms of nonnegative functions -/

/-- `‖f‖_p^p = ∫ f^p` for `f ≥ 0`, `0 < p < ∞`. -/
theorem eLpNorm_ofReal_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 0 < p)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    eLpNormWithoutMeasurability f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ := by
  rw [eLpNormWithoutMeasurability_eq_lintegral (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (hf x), ENNReal.ofReal_rpow_of_nonneg (hf x) hp.le]

/-- `‖f‖_p = (∫ f^p)^{1/p}` for `f ≥ 0`, `0 < p < ∞`. -/
theorem eLpNorm_eq_lintegral_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 0 < p) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    eLpNormWithoutMeasurability f (ENNReal.ofReal p) μ = (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ^ (1 / p) := by
  rw [← eLpNorm_ofReal_rpow hp hf, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

/-! ### The Sobolev inequality for cutoffs -/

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
      eLpNorm (fun x => ζ x * v x) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal S * volume A ^ (1 / ((d : ℕ) : ℝ)) *
          eLpNorm (A.indicator G) (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hp' : (1 : ℝ≥0) ≤ p.toNNReal := by
    simpa using Real.toNNReal_le_toNNReal hp
  obtain ⟨S, hS⟩ := exists_eLpNorm_le_measure_rpow_mul_of_ae_eq_zero
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hp' (by simp)
  set s := Real.sqrt ((d : ℕ) : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast d.pos)
  refine ⟨((S : ℝ) + 1) * s, by positivity,
    fun {Ω} hΩ {v} hv {ζ} hζ hζc hζΩ {A G} hvA hDG => ?_⟩
  have hw0 : MemWkpZero volume Ω (ENNReal.ofReal p) 1 fun x => ζ x * v x :=
    hv.memWkpZero_contDiffOn_smul (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top
      (hζ.of_le (by exact_mod_cast le_top)).contDiffOn hζc hζΩ
  have hD := (hv.hasWeakFDeriv_weakFDeriv le_rfl).contDiffOn_smul hζ.contDiffOn
  -- `|D(ζ v)| ≤ √d · 1_A G`
  have hgrad : ∀ᵐ x ∂volume.restrict Ω, ‖weakFDeriv volume Ω (fun x => ζ x * v x) x‖ ≤
      s * ‖A.indicator G x‖ := by
    filter_upwards [hD.weakFDeriv_ae_eq, ae_all_iff.mpr hDG] with x hx hxG
    rw [show (fun x => ζ x * v x) = fun x => ζ x • v x from rfl, hx]
    refine norm_le_sqrt_mul_of_forall_abs_apply_single_le _ fun i => ?_
    simpa [Real.norm_eq_abs] using (hxG i).trans (le_abs_self _)
  calc eLpNorm (fun x => ζ x * v x) (ENNReal.ofReal p) (volume.restrict Ω)
      ≤ S * volume A ^ (1 / ((d : ℕ) : ℝ)) *
          eLpNorm (weakFDeriv volume Ω fun x => ζ x * v x) (ENNReal.ofReal p)
            (volume.restrict Ω) := by
        have h := hS Ω hΩ _ hw0 A hvA
        have hm := (hw0.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
        have hDm := (hw0.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable
        rwa [finrank_euclideanSpace_fin, ← eLpNormWithoutMeasurability_eq hm, ← eLpNorm_weakFDeriv,
          eLpNormWithoutMeasurability_eq hDm] at h
    _ ≤ S * volume A ^ (1 / ((d : ℕ) : ℝ)) *
          (ENNReal.ofReal s * eLpNorm (A.indicator G) (ENNReal.ofReal p) (volume.restrict Ω)) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (hw0.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable hgrad _
    _ ≤ ENNReal.ofReal ((S + 1) * s) * volume A ^ (1 / ((d : ℕ) : ℝ)) *
          eLpNorm (A.indicator G) (ENNReal.ofReal p) (volume.restrict Ω) := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
        calc ENNReal.ofReal S * volume A ^ (1 / ((d : ℕ) : ℝ)) *
              (ENNReal.ofReal s * eLpNorm (A.indicator G) (ENNReal.ofReal p) (volume.restrict Ω))
            = ENNReal.ofReal S * ENNReal.ofReal s * volume A ^ (1 / ((d : ℕ) : ℝ)) *
              eLpNorm (A.indicator G) (ENNReal.ofReal p) (volume.restrict Ω) := by ring
          _ ≤ _ := by
              gcongr
              linarith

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
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  obtain ⟨S₀, hS₀, hSob⟩ := exists_eLpNorm_smoothMul_le (d := d) hp
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  set V₁ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁t : V₁ ≠ ⊤ := measure_ball_lt_top.ne
  set V₁' := (V₁ ^ (1 / ((d : ℕ) : ℝ))).toReal
  have hV₁' : V₁ ^ (1 / ((d : ℕ) : ℝ)) = ENNReal.ofReal V₁' :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hV₁t)).symm
  have hV₁'0 : 0 ≤ V₁' := ENNReal.toReal_nonneg
  refine ⟨S₀ * V₁' * (C₀ + 1) + 1, by positivity, ?_⟩
  intro x₀ r hr v₀ hv₀ u g hvu₀ hvg₀ ρ hρ hρr k
  set Bo : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ r, isOpen_ball⟩
  set B := ball x₀ r
  -- a measurable representative `v` of `v₀` on `B`
  obtain ⟨v, hvm, hv₀v⟩ : ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, Measurable v ∧
      v₀ =ᵐ[volume.restrict B] v :=
    ⟨_, hv₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hv₀.aestronglyMeasurable.ae_eq_mk⟩
  have hv : MemWkp volume Bo (ENNReal.ofReal p) 1 v := hv₀.congr_ae hv₀v
  have hvu : ∀ᵐ y ∂volume.restrict B, v y = u y := hv₀v.symm.trans hvu₀
  have hvg : ∀ᵐ y ∂volume.restrict B, ‖weakFDeriv volume Bo v y‖ = g y := by
    filter_upwards [weakFDeriv_congr_ae (μ := volume) (Ω := Bo) hv₀v, hvg₀] with y h1 h2
    rw [← h1, h2]
  clear hv₀ hvu₀ hvg₀ hv₀v
  have hBm : MeasurableSet B := measurableSet_ball
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hρB : ball x₀ ρ ⊆ B := ball_subset_ball hρr.le
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun y => max (v y - k) 0 with hf
  have hf0 : ∀ y, 0 ≤ f y := fun _ => le_max_right _ _
  have hfm : Measurable f := (hvm.sub_const k).max measurable_const
  obtain ⟨ζ, hζ, hζc, hζB, hζ1, hζ01, hζD⟩ := hcut x₀ hρ.le hρr
  have hT : MemWkp volume Bo (ENNReal.ofReal p) 1 f :=
    hv.posPart_sub_const_of_measure_ne_top hBt k
  have hTD := hv.weakFDeriv_posPart_sub_const k
  set A := B ∩ {y | k < v y} with hA_def
  have hA : MeasurableSet A := hBm.inter (measurableSet_lt measurable_const hvm)
  set c := C₀ / (r - ρ)
  have hc0 : 0 ≤ c := div_nonneg hC₀ (by linarith)
  set G : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ‖weakFDeriv volume Bo v y‖ + c * f y
  have hDvm : AEStronglyMeasurable (fun y => ‖weakFDeriv volume Bo v y‖) (volume.restrict B) :=
    (hv.memLp_weakFDeriv le_rfl).aestronglyMeasurable.norm
  -- the hypotheses of the Sobolev inequality on the support
  have hwA : ∀ᵐ x ∂volume.restrict B, x ∉ A → ζ x * f x = 0 := by
    filter_upwards [ae_restrict_mem hBm] with x hxB hxA
    have : v x ≤ k := not_lt.mp fun h' => hxA ⟨hxB, h'⟩
    simp only [f, max_eq_right (by linarith : v x - k ≤ 0), mul_zero]
  have hDG : ∀ i, ∀ᵐ x ∂volume.restrict B,
      |ζ x * weakFDeriv volume Bo f x (EuclideanSpace.single i 1) +
        fderiv ℝ ζ x (EuclideanSpace.single i 1) * f x| ≤ A.indicator G x := fun i => by
    filter_upwards [hTD, ae_restrict_mem hBm] with x hDx hxB
    rw [hDx]
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem (show x ∈ {x | k < v x} from hxA.2)]
      obtain ⟨h0, h1⟩ := hζ01 x
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg h0]
        exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (abs_apply_single_le_norm _ i)
      · rw [abs_mul, abs_of_nonneg (hf0 x)]
        exact mul_le_mul_of_nonneg_right ((abs_apply_single_le_norm _ i).trans (hζD x)) (hf0 x)
    · rw [Set.indicator_of_notMem hxA]
      have : ¬ k < v x := fun h' => hxA ⟨hxB, h'⟩
      rw [Set.indicator_of_notMem (show x ∉ {x | k < v x} from this)]
      simp [f, max_eq_right (by linarith : v x - k ≤ 0)]
  have hmain := hSob (Ω := Bo) (v := f) (ζ := ζ) (A := A) (G := G) hBt hT hζ hζc hζB hwA
    hDG
  -- (i) `‖(v − k)₊‖_{L^p(B_ρ)} ≤ ‖ζ (v − k)₊‖_{L^p(B_r)}`
  have h1 : eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ ρ)) ≤
      eLpNorm (fun x => ζ x * f x) (ENNReal.ofReal p) (volume.restrict B) := by
    have hres : (volume.restrict B).restrict (ball x₀ ρ) = volume.restrict (ball x₀ ρ) := by
      rw [Measure.restrict_restrict measurableSet_ball, Set.inter_eq_left.mpr hρB]
    rw [← hres]
    calc eLpNorm f (ENNReal.ofReal p) ((volume.restrict B).restrict (ball x₀ ρ))
        = eLpNorm (fun x => ζ x * f x) (ENNReal.ofReal p)
            ((volume.restrict B).restrict (ball x₀ ρ)) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          rw [hζ1 x hx, one_mul]
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  -- (ii) `‖1_A G‖_p ≤ ‖|Dv|‖_{L^p(A)} + c ‖(v − k)₊‖_{L^p(B_r)}`
  have hμA : (volume.restrict B).restrict A = volume.restrict A := by
    rw [Measure.restrict_restrict hA, Set.inter_eq_left.mpr Set.inter_subset_left]
  have hG' : eLpNorm (A.indicator G) (ENNReal.ofReal p) (volume.restrict B) ≤
      eLpNorm (fun y => ‖weakFDeriv volume Bo v y‖) (ENNReal.ofReal p) (volume.restrict A) +
        ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal p) (volume.restrict B) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet, hμA]
    have hcf : eLpNorm (fun y => c * f y) (ENNReal.ofReal p) (volume.restrict A) =
        ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal p) (volume.restrict A) := by
      rw [← Real.enorm_eq_ofReal hc0, ← eLpNorm_const_smul]; rfl
    refine (eLpNorm_add_le (f := fun y => ‖weakFDeriv volume Bo v y‖)
      (g := fun y => c * f y) (μ := volume.restrict A) hp1).trans (add_le_add le_rfl ?_)
    rw [hcf]
    exact mul_le_mul' le_rfl
      (eLpNorm_mono_measure f (Measure.restrict_mono Set.inter_subset_left le_rfl))
  -- (iii) `|A|^{1/d} = (|A|/|B_r|)^{1/d} |B_1|^{1/d} r`
  have hAd : volume A ^ (1 / ((d : ℕ) : ℝ)) =
      (volume A / volume B) ^ (1 / ((d : ℕ) : ℝ)) * (ENNReal.ofReal r * ENNReal.ofReal V₁') := by
    rw [← hV₁', ← volume_ball_rpow x₀ hr, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.div_mul_cancel hB0 hBt]
  -- assembling, in `L^p` norms
  set N := eLpNorm (fun y => ‖weakFDeriv volume Bo v y‖) (ENNReal.ofReal p) (volume.restrict A)
  have hmain' : eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ ρ)) ≤
      ENNReal.ofReal (S₀ * V₁' * (C₀ + 1) + 1) * (volume A / volume B) ^ (1 / ((d : ℕ) : ℝ)) *
        (ENNReal.ofReal r * N +
          ENNReal.ofReal (r / (r - ρ)) * eLpNorm f (ENNReal.ofReal p) (volume.restrict B)) := by
    calc eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ ρ))
        ≤ ENNReal.ofReal S₀ * volume A ^ (1 / ((d : ℕ) : ℝ)) *
            eLpNorm (A.indicator G) (ENNReal.ofReal p) (volume.restrict B) := h1.trans hmain
      _ ≤ ENNReal.ofReal S₀ * ((volume A / volume B) ^ (1 / ((d : ℕ) : ℝ)) *
            (ENNReal.ofReal r * ENNReal.ofReal V₁')) *
            (N + ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal p) (volume.restrict B)) := by
          rw [hAd]; gcongr
      _ = ENNReal.ofReal (S₀ * V₁') * (volume A / volume B) ^ (1 / ((d : ℕ) : ℝ)) *
            (ENNReal.ofReal r * N + ENNReal.ofReal (C₀ * (r / (r - ρ))) *
                eLpNorm f (ENNReal.ofReal p) (volume.restrict B)) := by
          have e : ENNReal.ofReal (C₀ * (r / (r - ρ))) = ENNReal.ofReal r * ENNReal.ofReal c := by
            rw [← ENNReal.ofReal_mul hr.le]; congr 1; simp only [c]; ring
          rw [e, ENNReal.ofReal_mul hS₀.le]; ring
      _ ≤ ENNReal.ofReal (S₀ * V₁') * (volume A / volume B) ^ (1 / ((d : ℕ) : ℝ)) *
            (ENNReal.ofReal (C₀ + 1) * (ENNReal.ofReal r * N + ENNReal.ofReal (r / (r - ρ)) *
              eLpNorm f (ENNReal.ofReal p) (volume.restrict B))) := by
          have hrρ : 0 ≤ r / (r - ρ) := div_nonneg hr.le (by linarith)
          gcongr _ * ?_
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          gcongr ENNReal.ofReal ?_ * _ + ENNReal.ofReal ?_ * _
          · exact le_mul_of_one_le_left hr.le (by linarith)
          · exact mul_le_mul_of_nonneg_right (by linarith) hrρ
      _ = ENNReal.ofReal (S₀ * V₁' * (C₀ + 1)) * (volume A / volume B) ^ (1 / ((d : ℕ) : ℝ)) *
            (ENNReal.ofReal r * N +
              ENNReal.ofReal (r / (r - ρ)) * eLpNorm f (ENNReal.ofReal p) (volume.restrict B)) := by
          rw [ENNReal.ofReal_mul (p := S₀ * V₁') (by positivity)]; ring
      _ ≤ _ := by
          gcongr
          linarith
  -- back to `(u, g)` and integrals
  have hvu' : ∀ {W : Set (EuclideanSpace ℝ (Fin d))}, W ⊆ B →
      ∀ᵐ y ∂volume.restrict W, v y = u y ∧ ‖weakFDeriv volume Bo v y‖ = g y :=
    fun hW => ae_restrict_of_ae_restrict_of_subset hW (hvu.and hvg)
  have hI : ∀ {W : Set (EuclideanSpace ℝ (Fin d))}, W ⊆ B →
      eLpNorm f (ENNReal.ofReal p) (volume.restrict W) =
        (∫⁻ y in W, ENNReal.ofReal (max (u y - k) 0 ^ p)) ^ (1 / p) := fun hW => by
    rw [← eLpNormWithoutMeasurability_eq hfm.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow hp0 hf0]
    congr 1
    refine lintegral_congr_ae ((hvu' hW).mono fun y hy => ?_)
    simp only [hf, hy.1]
  have hAeq : (A : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      (B ∩ {y | k < u y} : Set (EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [(ae_restrict_iff' hBm).1 hvu] with y hy
    change (y ∈ B ∧ k < v y) ↔ (y ∈ B ∧ k < u y)
    exact ⟨fun h => ⟨h.1, hy h.1 ▸ h.2⟩, fun h => ⟨h.1, (hy h.1).symm ▸ h.2⟩⟩
  have hGr : N = (∫⁻ y in B ∩ {y | k < u y}, ENNReal.ofReal (g y ^ p)) ^ (1 / p) := by
    change eLpNorm _ _ _ = _
    have hAB : volume.restrict A ≤ volume.restrict B := Measure.restrict_mono Set.inter_subset_left le_rfl
    have hm := hDvm.mono_measure hAB
    rw [← eLpNormWithoutMeasurability_eq hm,
      eLpNorm_eq_lintegral_rpow hp0 (fun _ => norm_nonneg _), Measure.restrict_congr_set hAeq]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hvg] with y hy
    rw [hy]
  rw [hI hρB, hI subset_rfl, hGr, measure_congr hAeq] at hmain'
  exact hmain'

end EllipticRegularity
