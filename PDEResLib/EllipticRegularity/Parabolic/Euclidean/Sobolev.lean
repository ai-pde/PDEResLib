import PDEResLib.EllipticRegularity.Elliptic.Euclidean.Sobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Parabolic
import PDEResLib.Toolkit.FunctionalInequalities.Elementary

/-!
# The parabolic localized Sobolev inequality on Euclidean cylinders

For `Q = I × B_r`, `I = (t − θr², t]` (`θ > 0`), `B_r = B_r(x₀) ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)`, a
pair `(u, g)` of measurable functions whose time slices `u(s)` are in `W^{1,2}(B_r)` with
`g(s) = |Du(s)|` a.e. (`|Du(s)| = ‖weakFDeriv volume B_r (u(s))‖`), `0 < ρ < r` and a level `k`,

  `∫∫_{(t−θρ², t] × B_ρ} (u − k)₊² ≤ S (|A|/|Q|)^{2/(d+2)} (r² ∫∫_A g²
      + θr² ess sup_{s ∈ I} ∫_{B_r} (u(s) − k)₊² + r²/(r − ρ)² ∫∫_Q (u − k)₊²)`,

where `A = Q ∩ {u > k}`, with `S = S(d)` independent of `θ`
(`exists_parabolic_lintegral_max_sub_sq_le_of_memWkp`).

Proof (Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II): with a spatial cutoff `ζ` between `B_ρ` and
`B_r`, the slices of `w = ζ (u − k)₊` lie in `W₀^{1,2}(B_r)` with
`|Dw| ≤ √d (1_{u>k} g + c (u − k)₊)`,
`c = C₀/(r − ρ)` (`memWkpZero_cutoff_posPart_sub`). Hölder on `A` gives
`∫∫ (u − k)₊² ≤ |A|^{2/(d+2)} ‖w‖²_{L^{2(d+2)/d}(Q)}`; the multiplicative parabolic embedding
`‖w‖_{2(d+2)/d} ≤ C e^{2/(d+2)} ‖G‖₂^{d/(d+2)}`, `e = ess sup ‖w(s)‖₂`
(`PDEResLib.exists_eLpNorm_le_parabolic_mul`), the scaling
`|Q|^{2/(d+2)} = (θr²)^{2/(d+2)} (r²)^{d/(d+2)} |B_1|^{2/(d+2)}` and Young's inequality
`a^{2/(d+2)} b^{d/(d+2)} ≤ a + b` give the bound with `θr² e² + r² ‖G‖₂²`.
-/

open MeasureTheory Metric TopologicalSpace PDEResLib Set
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ+}



/-! ### Elementary estimates -/

/-- `‖f‖₂² = ∫ f²`. -/
theorem eLpNorm_two_rpow_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [ENNReal.rpow_two, eLpNorm_two_sq hf]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **Hölder on the support**: `∫_A w² ≤ |A|^{2/(d+2)} ‖w‖²_{L^{2(d+2)/d}(A)}`. -/
theorem setLIntegral_sq_le_measure_rpow_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (d : ℕ+) {w : α → ℝ} (hw : Measurable w) (A : Set α) :
    ∫⁻ x in A, ENNReal.ofReal (w x ^ 2) ∂μ ≤
      μ A ^ (2 / ((d : ℝ) + 2)) *
        eLpNorm w (ENNReal.ofReal (2 * ((d : ℝ) + 2) / d)) (μ.restrict A) ^ (2 : ℝ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  set q : ℝ := 2 * ((d : ℝ) + 2) / d
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [q]; rw [le_div_iff₀ hd]; linarith
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2q (μ := μ.restrict A)
    hw.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity)]
    at hH
  rw [← eLpNorm_two_rpow_two hw.aestronglyMeasurable]
  calc eLpNorm w 2 (μ.restrict A) ^ (2 : ℝ)
      ≤ (eLpNorm w (ENNReal.ofReal q) (μ.restrict A) * μ A ^ (1 / 2 - 1 / q)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hH zero_le_two
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, mul_comm]
        congr 2
        simp only [q]; field_simp; ring

/-- `|(t − θr², t] × B_r(x₀)|^{2/(d+2)} = (θr²)^{2/(d+2)} (r²)^{d/(d+2)} |B_1|^{2/(d+2)}`. -/
theorem volume_cyl_rpow (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (θ : ℝ) (hr : 0 < r) :
    volume (Ioc (t - θ * r ^ 2) t ×ˢ ball x₀ r) ^ (2 / ((d : ℝ) + 2)) =
      ENNReal.ofReal (θ * r ^ 2) ^ (2 / ((d : ℝ) + 2)) *
        ENNReal.ofReal (r ^ 2) ^ ((d : ℝ) / ((d : ℝ) + 2)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (2 / ((d : ℝ) + 2)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel,
    Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
  congr 2
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
  congr 2
  push_cast
  field_simp

/-! ### The parabolic localized Sobolev inequality -/

/-- **Young's inequality with the scaling of a cylinder**: if
`N ≤ C e^{2/(d+2)} γ^{d/(d+2)}`, then
`|Q|^{2/(d+2)} N² ≤ |B_1|^{2/(d+2)} C² (θr² e² + r² γ²)` for `Q = (t − θr², t] × B_r(x₀)`. -/
private theorem volume_cyl_rpow_mul_rpow_le (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) {r θ C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) {N e γ : ℝ≥0∞} (hN : N ≤ ENNReal.ofReal C *
      e ^ (2 / ((d : ℝ) + 2)) * γ ^ ((d : ℝ) / ((d : ℝ) + 2))) :
    volume (Ioc (t - θ * r ^ 2) t ×ˢ ball x₀ r) ^ (2 / ((d : ℝ) + 2)) * N ^ (2 : ℝ) ≤
      ENNReal.ofReal ((volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^
        (2 / ((d : ℝ) + 2))).toReal * C ^ 2) *
      (ENNReal.ofReal (θ * r ^ 2) * e ^ (2 : ℝ) + ENNReal.ofReal (r ^ 2) * γ ^ (2 : ℝ)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hα : 2 / ((d : ℝ) + 2) = 1 - (d : ℝ) / ((d : ℝ) + 2) := by field_simp; ring
  have hα0 : 0 < 2 / ((d : ℝ) + 2) := by positivity
  have hβ0 : 0 < (d : ℝ) / ((d : ℝ) + 2) := by positivity
  rw [volume_cyl_rpow t x₀ θ hr, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
    (ENNReal.rpow_ne_top_of_nonneg hα0.le measure_ball_lt_top.ne), ENNReal.ofReal_pow hC]
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hN zero_le_two)).trans ((Eq.trans_le ?_
    (mul_le_mul' le_rfl (rpow_mul_rpow_le_add _ _ hβ0.le (by linarith)))))
  rw [← hα, ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.mul_rpow_of_nonneg _ _ hβ0.le,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm (2 / _), mul_comm (_ / _) (2 : ℝ), ENNReal.rpow_two]
  ring

/-- `(√n (a + c b))² ≤ 2n (1 + C₀²) (a² + δ⁻² b²)` for `c = C₀ / δ`. -/
private theorem sqrt_mul_add_sq_le (n : ℕ) (a b C₀ δ : ℝ) :
    (Real.sqrt n * (a + C₀ / δ * b)) ^ 2 ≤
      2 * n * (1 + C₀ ^ 2) * (a ^ 2 + (δ ^ 2)⁻¹ * b ^ 2) := by
  have h : 0 ≤ 2 * (n : ℝ) * ((δ ^ 2)⁻¹ * b ^ 2 + C₀ ^ 2 * a ^ 2) := by positivity
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc _ ≤ (n : ℝ) * (2 * (a ^ 2 + (C₀ / δ * b) ^ 2)) :=
        mul_le_mul_of_nonneg_left add_sq_le (Nat.cast_nonneg _)
    _ = 2 * n * (a ^ 2 + C₀ ^ 2 * ((δ ^ 2)⁻¹ * b ^ 2)) := by
        rw [mul_pow, div_pow, div_eq_mul_inv]
        ring
    _ ≤ _ := by linarith

/-- **The truncated function with a cutoff**: for a pair `(u, g)` whose slices on `I` are in
`W^{1,2}(B_r(x₀))` with `g(s) = |Du(s)|`, there is a function `w ≥ 0` with `w = (u − k)₊` on
`I × B_ρ(x₀)` and `w = 0` where `u ≤ k`, which satisfies the multiplicative parabolic embedding with
`e² ≤ ess sup ∫ (u − k)₊²` and `γ² ≤ K (∫∫_{u>k} g² + (r − ρ)⁻² ∫∫ (u − k)₊²)`. -/
private theorem exists_cutoff_posPart (d : ℕ+) :
    ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ ∀ (I : Set ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
      (u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), Measurable u → Measurable g →
      (∀ᵐ s ∂(volume.restrict I),
        MemWkp volume ⟨ball x₀ r, isOpen_ball⟩ 2 1 (fun x ↦ u (s, x)) ∧
        (fun x ↦ ‖weakFDeriv volume ⟨ball x₀ r, isOpen_ball⟩ (fun x ↦ u (s, x)) x‖)
          =ᵐ[volume.restrict (ball x₀ r)] (fun x ↦ g (s, x))) →
      ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ, ∃ w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable w ∧
        (∀ y, 0 ≤ w y) ∧ (∀ y, y.2 ∈ ball x₀ ρ → w y = max (u y - k) 0) ∧
        (∀ y, u y ≤ k → w y = 0) ∧ ∃ e γ : ℝ≥0∞,
          e ^ (2 : ℝ) ≤ essSup (fun s ↦ ∫⁻ x in ball x₀ r,
            ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2)) (volume.restrict I) ∧
          γ ^ (2 : ℝ) ≤ ENNReal.ofReal K *
              ((∫⁻ y in I ×ˢ ball x₀ r ∩ {y | k < u y}, ENNReal.ofReal (g y ^ 2)) +
            ENNReal.ofReal (((r - ρ) ^ 2)⁻¹) *
              ∫⁻ y in I ×ˢ ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ 2)) ∧
          eLpNorm w (ENNReal.ofReal (2 * ((d : ℝ) + 2) / d)) (volume.restrict (I ×ˢ ball x₀ r)) ≤
            ENNReal.ofReal C * e ^ (2 / ((d : ℝ) + 2)) * γ ^ ((d : ℝ) / ((d : ℝ) + 2)) := by
  obtain ⟨C, hEmb⟩ := exists_eLpNorm_le_parabolic_mul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (by simp)
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 d.pos
  refine ⟨C, 2 * d * (1 + C₀ ^ 2), C.coe_nonneg, by nlinarith [sq_nonneg C₀],
    fun I x₀ r u g hu hg hslice ρ hρ hρr k ↦ ?_⟩
  set Bo : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ r, isOpen_ball⟩
  set S := {y : ℝ × EuclideanSpace ℝ (Fin d) | k < u y}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hu
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (u y - k) 0
  have hf0 (y) : 0 ≤ f y := le_max_right _ _
  have hfm : Measurable f := (hu.sub_const k).max measurable_const
  obtain ⟨ζ, hζ, hζc, hζB, hζ1, hζ01, hζD⟩ := hcut x₀ hρ.le hρr
  have hδ : 0 < r - ρ := sub_pos.2 hρr
  set c := C₀ / (r - ρ) with hc
  set w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ζ y.2 * f y
  have hwm : Measurable w := (hζ.continuous.measurable.comp measurable_snd).mul hfm
  have hw0 (y) : 0 ≤ w y := mul_nonneg (hζ01 _).1 (hf0 y)
  set G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    Real.sqrt (d : ℕ) * (S.indicator g y + c * f y)
  have hGm : Measurable G :=
    measurable_const.mul ((hg.indicator hS).add (measurable_const.mul hfm))
  -- the slices of `w` are in `W₀^{1,2}(B_r)`
  have hslice' : ∀ᵐ s ∂(volume.restrict I), MemWkpZero volume Bo 2 1 (fun x ↦ w (s, x)) ∧
      ∀ᵐ x ∂volume.restrict Bo, ‖weakFDeriv volume Bo (fun x ↦ w (s, x)) x‖ ≤ G (s, x) := by
    filter_upwards [hslice] with s ⟨hv, hvg⟩
    exact memWkpZero_cutoff_posPart_sub measure_ball_lt_top.ne one_le_two ENNReal.ofNat_ne_top
      hv hvg hζ hζc hζB hζ01 (c := c) (fun x i ↦ (abs_apply_single_le_norm _ i).trans (hζD x)) k
  refine ⟨w, hwm, hw0, fun y hy ↦ by simp only [w, hζ1 _ hy, one_mul, f], fun y hy ↦ by
    simp only [w, f, max_eq_right (sub_nonpos.mpr hy), mul_zero],
    essSup (fun s ↦ eLpNorm (fun x ↦ w (s, x)) 2 (volume.restrict (ball x₀ r)))
      (volume.restrict I), eLpNorm G 2 (volume.restrict (I ×ˢ ball x₀ r)), ?_, ?_, ?_⟩
  · rw [← ENNReal.le_rpow_inv_iff two_pos]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_le_essSup (f := fun s ↦ ∫⁻ x in ball x₀ r,
      ENNReal.ofReal (f (s, x) ^ 2)) (μ := volume.restrict I)] with s hs
    have hm : Measurable fun x ↦ w (s, x) := hwm.comp (measurable_const.prodMk measurable_id)
    rw [ENNReal.le_rpow_inv_iff two_pos, eLpNorm_two_rpow_two hm.aestronglyMeasurable]
    exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hw0 _)
      (mul_le_of_le_one_left (hf0 _) (hζ01 _).2) 2)).trans hs
  · have hpt (y) : ENNReal.ofReal (G y ^ 2) ≤ ENNReal.ofReal (2 * d * (1 + C₀ ^ 2)) *
        (S.indicator (fun y ↦ ENNReal.ofReal (g y ^ 2)) y +
          ENNReal.ofReal (((r - ρ) ^ 2)⁻¹) * ENNReal.ofReal (f y ^ 2)) := by
      rw [show S.indicator (fun y ↦ ENNReal.ofReal (g y ^ 2)) y =
          ENNReal.ofReal (S.indicator g y ^ 2) by by_cases hy : y ∈ S <;> simp [hy],
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (sqrt_mul_add_sq_le d _ _ C₀ _)
    rw [eLpNorm_two_rpow_two hGm.aestronglyMeasurable]
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left ((hg.pow_const 2).ennreal_ofReal.indicator hS),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hS,
      Measure.restrict_restrict hS, inter_comm]
  · have h := hEmb (volume.restrict I) Bo w G hwm.aestronglyMeasurable hGm.aemeasurable hslice'
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_coe_nnreal] at h

/-- **Parabolic localized Sobolev inequality on Euclidean cylinders of height `θ r²`**: for
measurable `(u, g)` whose time slices on `I = (t − θr², t]` are a.e. in `W^{1,2}(B_r(x₀))` with
`g(s) = |Du(s)|` a.e. on `B_r(x₀)`, `0 < ρ < r` and a level `k`, with `Q = I × B_r(x₀)` and
`A = Q ∩ {u > k}`,
`∫∫_{(t−θρ², t] × B_ρ} (u−k)₊² ≤ S (|A|/|Q|)^{2/(d+2)} (r² ∫∫_A g²
  + θr² ess sup_{s ∈ I} ∫_{B_r} (u(s)−k)₊² + r²/(r−ρ)² ∫∫_Q (u−k)₊²)`,
with `S = S(d)` independent of `θ`. -/
theorem exists_parabolic_lintegral_max_sub_sq_le_of_memWkp (d : ℕ+) :
    ∃ S : ℝ, 0 < S ∧ ∀ (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (r θ : ℝ), 0 < r → 0 < θ →
      ∀ u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable u → Measurable g →
      (∀ᵐ s ∂(volume.restrict (Ioc (t - θ * r ^ 2) t)),
        MemWkp volume ⟨ball x₀ r, isOpen_ball⟩ 2 1 (fun x ↦ u (s, x)) ∧
        (fun x ↦ ‖weakFDeriv volume ⟨ball x₀ r, isOpen_ball⟩ (fun x ↦ u (s, x)) x‖)
          =ᵐ[volume.restrict (ball x₀ r)] (fun x ↦ g (s, x))) →
      ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
        ∫⁻ y in Ioc (t - θ * ρ ^ 2) t ×ˢ ball x₀ ρ, ENNReal.ofReal (max (u y - k) 0 ^ 2) ≤
          ENNReal.ofReal S *
            (volume (Ioc (t - θ * r ^ 2) t ×ˢ ball x₀ r ∩ {y | k < u y}) /
              volume (Ioc (t - θ * r ^ 2) t ×ˢ ball x₀ r)) ^ (2 / ((d : ℝ) + 2)) *
            (ENNReal.ofReal (r ^ 2) *
                (∫⁻ y in Ioc (t - θ * r ^ 2) t ×ˢ ball x₀ r ∩ {y | k < u y},
                  ENNReal.ofReal (g y ^ 2)) +
              ENNReal.ofReal (θ * r ^ 2) * essSup (fun s ↦ ∫⁻ x in ball x₀ r,
                  ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2))
                  (volume.restrict (Ioc (t - θ * r ^ 2) t)) +
              ENNReal.ofReal (r ^ 2 / (r - ρ) ^ 2) *
                ∫⁻ y in Ioc (t - θ * r ^ 2) t ×ˢ ball x₀ r,
                  ENNReal.ofReal (max (u y - k) 0 ^ 2)) := by
  obtain ⟨C, K, hC, hK, hcut⟩ := exists_cutoff_posPart d
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  set α : ℝ := 2 / ((d : ℝ) + 2)
  have hα0 : 0 < α := by positivity
  set V₁ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ α
  have hV₁ : V₁ = ENNReal.ofReal V₁.toReal := (ENNReal.ofReal_toReal
    (ENNReal.rpow_ne_top_of_nonneg hα0.le measure_ball_lt_top.ne)).symm
  refine ⟨V₁.toReal * C ^ 2 * K + 1, by positivity, ?_⟩
  intro t x₀ r θ hr hθ u g hu hg hslice ρ hρ hρr k
  obtain ⟨w, hwm, -, hw1, hw0, e, γ, he, hγ, hN⟩ :=
    hcut (Ioc (t - θ * r ^ 2) t) x₀ r u g hu hg hslice ρ hρ hρr k
  set Q := Ioc (t - θ * r ^ 2) t ×ˢ ball x₀ r
  set S := {y : ℝ × EuclideanSpace ℝ (Fin d) | k < u y}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hu
  set N := eLpNorm w (ENNReal.ofReal (2 * ((d : ℝ) + 2) / d))
    ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q)
  set M := essSup (fun s ↦ ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2))
    (volume.restrict (Ioc (t - θ * r ^ 2) t))
  set Ĝ := ∫⁻ y in Q ∩ S, ENNReal.ofReal (g y ^ 2)
  set F := ∫⁻ y in Q, ENNReal.ofReal (max (u y - k) 0 ^ 2)
  -- Hölder: `∫∫_{Q_ρ} (u − k)₊² ≤ |A|^α N²`
  have h1 : ∫⁻ y in Ioc (t - θ * ρ ^ 2) t ×ˢ ball x₀ ρ, ENNReal.ofReal (max (u y - k) 0 ^ 2) ≤
      volume (Q ∩ S) ^ α * N ^ (2 : ℝ) := by
    have hQρ : Ioc (t - θ * ρ ^ 2) t ×ˢ ball x₀ ρ ⊆ Q :=
      prod_mono (Ioc_subset_Ioc_left (by gcongr)) (ball_subset_ball hρr.le)
    calc _ = ∫⁻ y in Ioc (t - θ * ρ ^ 2) t ×ˢ ball x₀ ρ, ENNReal.ofReal (w y ^ 2) :=
          setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_ball)
            fun y hy ↦ by simp only [hw1 y hy.2]
      _ ≤ ∫⁻ y in Q, ENNReal.ofReal (w y ^ 2) := lintegral_mono_set hQρ
      _ = ∫⁻ y in Q ∩ S, ENNReal.ofReal (w y ^ 2) := by
          rw [inter_comm, ← Measure.restrict_restrict hS, ← lintegral_indicator hS,
            indicator_eq_self.2 fun y hy ↦ by_contra fun h ↦ hy (by
              simp [hw0 y (not_lt.1 h)])]
      _ ≤ _ := (setLIntegral_sq_le_measure_rpow_mul d hwm _).trans (by
          gcongr
          exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
  have hA : volume (Q ∩ S) ^ α = (volume (Q ∩ S) / volume Q) ^ α * volume Q ^ α := by
    have hQ : volume Q = ENNReal.ofReal (θ * r ^ 2) * volume (ball x₀ r) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.div_mul_cancel]
    · exact hQ ▸ mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
        (measure_ball_pos volume x₀ hr).ne'
    · exact hQ ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  set X := (volume (Q ∩ S) / volume Q) ^ α
  have hY := volume_cyl_rpow_mul_rpow_le (θ := θ) t x₀ hr hC hN
  have hK' : 1 ≤ ENNReal.ofReal K := ENNReal.one_le_ofReal.2 hK
  calc _ ≤ X * (volume Q ^ α * N ^ (2 : ℝ)) := h1.trans_eq (by rw [hA, mul_assoc])
    _ ≤ X * (ENNReal.ofReal (V₁.toReal * C ^ 2) * (ENNReal.ofReal K * (ENNReal.ofReal (θ * r ^ 2)
          * M) + ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal K *
            (Ĝ + ENNReal.ofReal (((r - ρ) ^ 2)⁻¹) * F)))) :=
        mul_le_mul' le_rfl (hY.trans (mul_le_mul' le_rfl (add_le_add
          ((mul_le_mul' le_rfl he).trans (le_mul_of_one_le_left' hK')) (mul_le_mul' le_rfl hγ))))
    _ = ENNReal.ofReal (V₁.toReal * C ^ 2 * K) * X *
          (ENNReal.ofReal (r ^ 2) * Ĝ + ENNReal.ofReal (θ * r ^ 2) * M +
            ENNReal.ofReal (r ^ 2 / (r - ρ) ^ 2) * F) := by
        rw [ENNReal.ofReal_mul (q := K) (by positivity), div_eq_mul_inv,
          ENNReal.ofReal_mul (sq_nonneg r)]
        ring
    _ ≤ _ := by
        gcongr
        linarith

/-- **Higher integrability on Euclidean cylinders**: for measurable `(u, g)` whose time slices on
`(t − r², t]` are a.e. in `W^{1,2}(B_r(x₀))` with `g(s) = |Du(s)|`, and `0 < ρ < r`,
`∫∫_{Q_ρ} (u−k)₊^{2(d+2)/d} ≤ S (ess sup_s ∫_{B_r} (u(s)−k)₊²)^{2/d}
  (∫∫_{Q_r ∩ {u>k}} g² + (r−ρ)⁻² ∫∫_{Q_r} (u−k)₊²)`. -/
theorem exists_parabolic_lintegral_rpow_le_of_memWkp (d : ℕ+) :
    ∃ S : ℝ, 0 < S ∧ ∀ (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∀ u g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable u → Measurable g →
      (∀ᵐ s ∂(volume.restrict (Ioc (t - r ^ 2) t)),
        MemWkp volume ⟨ball x₀ r, isOpen_ball⟩ 2 1 (fun x ↦ u (s, x)) ∧
        (fun x ↦ ‖weakFDeriv volume ⟨ball x₀ r, isOpen_ball⟩ (fun x ↦ u (s, x)) x‖)
          =ᵐ[volume.restrict (ball x₀ r)] (fun x ↦ g (s, x))) →
      ∀ ρ, 0 < ρ → ρ < r → ∀ k : ℝ,
        ∫⁻ y in Ioc (t - ρ ^ 2) t ×ˢ ball x₀ ρ,
            ENNReal.ofReal (max (u y - k) 0) ^ (2 * ((d : ℝ) + 2) / d) ≤
          ENNReal.ofReal S * essSup (fun s ↦ ∫⁻ x in ball x₀ r,
              ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2)) (volume.restrict (Ioc (t - r ^ 2) t)) ^
                (2 / (d : ℝ)) *
            ((∫⁻ y in Ioc (t - r ^ 2) t ×ˢ ball x₀ r ∩ {y | k < u y}, ENNReal.ofReal (g y ^ 2)) +
              ENNReal.ofReal ((r - ρ) ^ (-2 : ℝ)) *
                ∫⁻ y in Ioc (t - r ^ 2) t ×ˢ ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ 2)) := by
  obtain ⟨C, K, hC, hK, hcut⟩ := exists_cutoff_posPart d
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  set p : ℝ := 2 * ((d : ℝ) + 2) / d with hp
  have hp0 : 0 < p := by positivity
  refine ⟨C ^ p * K + 1, by positivity, ?_⟩
  intro t x₀ r hr u g hu hg hslice ρ hρ hρr k
  obtain ⟨w, hwm, hw0, hw1, -, e, γ, he, hγ, hN⟩ := hcut _ x₀ r u g hu hg hslice ρ hρ hρr k
  have hsub : Ioc (t - ρ ^ 2) t ×ˢ ball x₀ ρ ⊆ Ioc (t - r ^ 2) t ×ˢ ball x₀ r :=
    prod_mono (Ioc_subset_Ioc_left (by gcongr)) (ball_subset_ball hρr.le)
  rw [Real.rpow_neg (sub_pos.2 hρr).le, Real.rpow_two]
  calc _ = ∫⁻ y in Ioc (t - ρ ^ 2) t ×ˢ ball x₀ ρ, ENNReal.ofReal (w y ^ p) :=
        setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_ball) fun y hy ↦ by
          simp only [← hw1 y hy.2, ENNReal.ofReal_rpow_of_nonneg (hw0 y) hp0.le]
    _ ≤ (ENNReal.ofReal C * e ^ (2 / ((d : ℝ) + 2)) * γ ^ ((d : ℝ) / ((d : ℝ) + 2))) ^ p := by
        refine (lintegral_mono_set hsub).trans ?_
        rw [← eLpNorm_ofReal_rpow hp0 hwm.aestronglyMeasurable hw0]
        gcongr
    _ = ENNReal.ofReal (C ^ p) * (e ^ (2 : ℝ)) ^ (2 / (d : ℝ)) * γ ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_nonneg hC hp0.le, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show 2 / ((d : ℝ) + 2) * p = 2 * (2 / d) by rw [hp]; field_simp,
          show (d : ℝ) / ((d : ℝ) + 2) * p = 2 by rw [hp]; field_simp]
    _ ≤ _ := by
        refine (mul_le_mul' (mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow he (by positivity))) hγ).trans ?_
        rw [← mul_assoc, mul_right_comm _ _ (ENNReal.ofReal K),
          ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        linarith

end EllipticRegularity
