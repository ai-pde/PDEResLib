import PDEResLib.EllipticRegularity.Elliptic.Energy.Euclidean.Sobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Parabolic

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

/-! ### Slices of `ζ (u − k)₊` -/

/-- **The cutoff truncation on a slice**: for an open `Ω ⊆ ℝᵈ` of finite measure,
`f ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`) with `h = |Df|` a.e. on `Ω`, a cutoff `ζ ∈ C_c^∞(Ω)` with
`0 ≤ ζ ≤ 1`, `|∂ᵢζ| ≤ c`, and a level `k`: `ζ (f − k)₊ ∈ W₀^{1,p}(Ω)` with
`|D(ζ (f − k)₊)| ≤ √d (1_{f>k} h + c (f − k)₊)` a.e. on `Ω`. -/
theorem memWkpZero_cutoff_posPart_sub {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) {f h : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWkp volume Ω p 1 f)
    (hfh : (fun x ↦ ‖weakFDeriv volume Ω f x‖) =ᵐ[volume.restrict Ω] h)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζΩ : tsupport ζ ⊆ Ω) (hζ01 : ∀ x, ζ x ∈ Icc (0 : ℝ) 1) {c : ℝ}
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
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  rw [h2]
  obtain ⟨h0, h1'⟩ := hζ01 x
  have hm : 0 ≤ max (f x - k) 0 := le_max_right _ _
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hk : k < f x
    · rw [indicator_of_mem (show x ∈ {x | k < f x} from hk),
        indicator_of_mem (show x ∈ {x | k < f x} from hk), ← h3, abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1').trans (abs_apply_single_le_norm _ i)
    · rw [indicator_of_notMem (show x ∉ {x | k < f x} from hk),
        indicator_of_notMem (show x ∉ {x | k < f x} from hk)]
      simp
  · rw [abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_right (hζD x i) hm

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

/-- Hölder's inequality on the set where `u > k` (step in the proof of
`exists_parabolic_lintegral_max_sub_sq_le_of_memWkp`). -/
private theorem exists_parabolic_lintegral_max_sub_sq_le_of_memWkp_h1 {d : ℕ+} {α : ℝ}
    (hα_def : α = 2 / ((d : ℝ) + 2)) (t : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} {r θ : ℝ} (hθ : 0 < θ)
    (u : ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ)) → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (k : ℝ)
    {I : Set ℝ} (hI_def : I = Ioc (t - θ * r ^ 2) t) {B : Set (EuclideanSpace ℝ (Fin (↑d : ℕ)))}
    (hB_def : B = ball x₀ r) {Q : Set (ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ)))} (hQ_def : Q = I ×ˢ B)
    {S : Set (ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ)))}
    (hS_def : S = {y : ℝ × EuclideanSpace ℝ (Fin d) | k < u y}) (hS : MeasurableSet S)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_def : f = fun y ↦ max (u y - k) 0)
    {ζ : EuclideanSpace ℝ (Fin (↑d : ℕ)) → ℝ} (hζ1 : ∀ x ∈ ball x₀ ρ, ζ x = 1)
    {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hw_def : w = fun y ↦ ζ y.2 * f y) (hwm : Measurable w)
    (hw0 : ∀ y, w y = S.indicator w y) {N : ℝ≥0∞}
    (hN_def : N = eLpNorm w (ENNReal.ofReal (2 * ((d : ℝ) + 2) / d)) ((volume : Measure (ℝ ×
    EuclideanSpace ℝ (Fin d))).restrict Q)) : ∫⁻ y in Ioc (t - θ * ρ ^ 2) t ×ˢ ball x₀ ρ,
    ENNReal.ofReal (max (u y - k) 0 ^ 2) ≤ volume (Q ∩ S) ^ α * N ^ (2 : ℝ) := by
  subst hN_def hw_def hf_def hS_def hQ_def hB_def hI_def hα_def
  set α : ℝ := 2 / ((d : ℝ) + 2) with hα_def
  set I : Set ℝ := Ioc (t - θ * r ^ 2) t with hI_def
  set B : Set (EuclideanSpace ℝ (Fin (↑d : ℕ))) := ball x₀ r with hB_def
  set Q : Set (ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ))) := I ×ˢ B with hQ_def
  set S : Set (ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ))) := {y : ℝ × EuclideanSpace ℝ (Fin d) | k < u y}
      with hS_def
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (u y - k) 0 with hf_def
  set w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ζ y.2 * f y with hw_def
  set N : ℝ≥0∞ := eLpNorm w (ENNReal.ofReal (2 * ((d : ℝ) + 2) / d)) ((volume : Measure (ℝ ×
      EuclideanSpace ℝ (Fin d))).restrict Q) with hN_def
  have hQρ : Ioc (t - θ * ρ ^ 2) t ×ˢ ball x₀ ρ ⊆ Q :=
    prod_mono (Ioc_subset_Ioc_left (by
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρr.le 2) hθ.le]))
      (ball_subset_ball hρr.le)
  calc _ = ∫⁻ y in Ioc (t - θ * ρ ^ 2) t ×ˢ ball x₀ ρ, ENNReal.ofReal (w y ^ 2) :=
        setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_ball)
          fun y hy ↦ by simp only [w, hζ1 _ hy.2, one_mul, f]
    _ ≤ ∫⁻ y in Q, ENNReal.ofReal (w y ^ 2) := lintegral_mono_set hQρ
    _ = ∫⁻ y in Q ∩ S, ENNReal.ofReal (w y ^ 2) := by
        rw [inter_comm, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ S
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy, hw0 y, indicator_of_notMem hy]; simp
    _ ≤ volume (Q ∩ S) ^ α * eLpNorm w (ENNReal.ofReal (2 * ((d : ℝ) + 2) / d))
          (volume.restrict (Q ∩ S)) ^ (2 : ℝ) := setLIntegral_sq_le_measure_rpow_mul d hwm _
    _ ≤ _ := by
        gcongr
        exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)

/-- The square of `e` is at most `M` (step in the proof of
`exists_parabolic_lintegral_max_sub_sq_le_of_memWkp`). -/
private theorem exists_parabolic_lintegral_max_sub_sq_le_of_memWkp_he {d : ℕ+} (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (r θ : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ)) → ℝ) (k : ℝ)
    {I : Set ℝ} (hI_def : I = Ioc (t - θ * r ^ 2) t) {B : Set (EuclideanSpace ℝ (Fin (↑d : ℕ)))}
    (hB_def : B = ball x₀ r) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_def : f = fun y ↦ max (u y - k) 0) (ζ : EuclideanSpace ℝ (Fin (↑d : ℕ)) → ℝ)
    {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hw_def : w = fun y ↦ ζ y.2 * f y) (hwm : Measurable w)
    (hwf : ∀ y, w y ^ 2 ≤ f y ^ 2) {e : ℝ≥0∞}
    (he_def : e = essSup (fun s ↦ eLpNorm (fun x ↦ w (s, x)) 2 (volume.restrict B)) (volume.restrict
    I)) {M : ℝ≥0∞}
    (hM_def : M = essSup (fun s ↦ ∫⁻ x in B, ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2))
    (volume.restrict I)) : e ^ (2 : ℝ) ≤ M := by
  subst hM_def he_def hw_def hf_def hB_def hI_def
  set I : Set ℝ := Ioc (t - θ * r ^ 2) t with hI_def
  set B : Set (EuclideanSpace ℝ (Fin (↑d : ℕ))) := ball x₀ r with hB_def
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (u y - k) 0 with hf_def
  set w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ζ y.2 * f y with hw_def
  set e : ℝ≥0∞ := essSup (fun s ↦ eLpNorm (fun x ↦ w (s, x)) 2 (volume.restrict B)) (volume.restrict
      I) with he_def
  set M : ℝ≥0∞ := essSup (fun s ↦ ∫⁻ x in B, ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2))
      (volume.restrict I) with hM_def
  have hle : e ≤ M ^ (1 / 2 : ℝ) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_le_essSup (f := fun s ↦ ∫⁻ x in B,
      ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2)) (μ := volume.restrict I)] with s hs
    have h2 : eLpNorm (fun x ↦ w (s, x)) 2 (volume.restrict B) ^ (2 : ℝ) ≤ M := by
      have hm : AEStronglyMeasurable (fun x ↦ w (s, x)) (volume.restrict B) :=
        (hwm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [eLpNorm_two_rpow_two hm]
      exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hwf (s, x))).trans hs
    calc eLpNorm (fun x ↦ w (s, x)) 2 (volume.restrict B)
        = (eLpNorm (fun x ↦ w (s, x)) 2 (volume.restrict B) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ M ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h2 (by norm_num)
  calc e ^ (2 : ℝ) ≤ (M ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle zero_le_two
    _ = M := by rw [← ENNReal.rpow_mul]; norm_num

/-- The square of `γ` is bounded by the integrals `Ĝ` and `F` (step in the proof of
`exists_parabolic_lintegral_max_sub_sq_le_of_memWkp`). -/
private theorem exists_parabolic_lintegral_max_sub_sq_le_of_memWkp_hγ {d : ℕ+} (C₀ : ℝ)
    (hd : (0 : ℝ) ≤ d) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (r θ : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ)) → ℝ) {g : ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ)) → ℝ}
    (hg : Measurable g) (ρ k : ℝ) {I : Set ℝ} (hI_def : I = Ioc (t - θ * r ^ 2) t)
    {B : Set (EuclideanSpace ℝ (Fin (↑d : ℕ)))} (hB_def : B = ball x₀ r)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ)))} (hQ_def : Q = I ×ˢ B)
    {S : Set (ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ)))}
    (hS_def : S = {y : ℝ × EuclideanSpace ℝ (Fin d) | k < u y}) (hS : MeasurableSet S)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_def : f = fun y ↦ max (u y - k) 0) {c : ℝ}
    (hc_def : c = C₀ / (r - ρ)) {G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_def : G = fun y ↦ Real.sqrt (d : ℕ) * (S.indicator g y + c * f y)) (hGm : Measurable G)
    {γ : ℝ≥0∞}
    (hγ_def : γ = eLpNorm G 2 ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q))
    {Ĝ : ℝ≥0∞} (hĜ_def : Ĝ = ∫⁻ y in Q ∩ S, ENNReal.ofReal (g y ^ 2)) {F : ℝ≥0∞}
    (hF_def : F = ∫⁻ y in Q, ENNReal.ofReal (max (u y - k) 0 ^ 2)) :
    γ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * d) * Ĝ + ENNReal.ofReal (2 * d * c ^ 2) * F := by
  subst hF_def hĜ_def hγ_def hG_def hc_def hf_def hS_def hQ_def hB_def hI_def
  set I : Set ℝ := Ioc (t - θ * r ^ 2) t with hI_def
  set B : Set (EuclideanSpace ℝ (Fin (↑d : ℕ))) := ball x₀ r with hB_def
  set Q : Set (ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ))) := I ×ˢ B with hQ_def
  set S : Set (ℝ × EuclideanSpace ℝ (Fin (↑d : ℕ))) := {y : ℝ × EuclideanSpace ℝ (Fin d) | k < u y}
      with hS_def
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (u y - k) 0 with hf_def
  set c : ℝ := C₀ / (r - ρ) with hc_def
  set G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ Real.sqrt (d : ℕ) * (S.indicator g y + c * f y)
      with hG_def
  set γ : ℝ≥0∞ := eLpNorm G 2 ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q) with
      hγ_def
  set Ĝ : ℝ≥0∞ := ∫⁻ y in Q ∩ S, ENNReal.ofReal (g y ^ 2) with hĜ_def
  set F : ℝ≥0∞ := ∫⁻ y in Q, ENNReal.ofReal (max (u y - k) 0 ^ 2) with hF_def
  have hpt : ∀ y, ENNReal.ofReal (G y ^ 2) ≤ ENNReal.ofReal (2 * d) *
      S.indicator (fun y ↦ ENNReal.ofReal (g y ^ 2)) y +
        ENNReal.ofReal (2 * d * c ^ 2) * ENNReal.ofReal (f y ^ 2) := fun y ↦ by
    have hind : S.indicator (fun y ↦ ENNReal.ofReal (g y ^ 2)) y =
        ENNReal.ofReal (S.indicator g y ^ 2) := by
      by_cases hy : y ∈ S <;> simp [hy]
    rw [hind, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [G, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ((d : ℕ) : ℝ) * (2 * (S.indicator g y ^ 2 + (c * f y) ^ 2)) :=
          mul_le_mul_of_nonneg_left add_sq_le hd
      _ = _ := by ring
  rw [show γ = eLpNorm G 2 (volume.restrict Q) from rfl,
    eLpNorm_two_rpow_two hGm.aestronglyMeasurable]
  calc ∫⁻ y in Q, ENNReal.ofReal (G y ^ 2)
      ≤ ∫⁻ y in Q, (ENNReal.ofReal (2 * d) * S.indicator (fun y ↦ ENNReal.ofReal (g y ^ 2)) y +
          ENNReal.ofReal (2 * d * c ^ 2) * ENNReal.ofReal (f y ^ 2)) := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_add_left ((((hg.pow_const 2).ennreal_ofReal).indicator hS).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hS,
        Measure.restrict_restrict hS, inter_comm]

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
  obtain ⟨C', hEmb⟩ := exists_eLpNorm_le_parabolic_mul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (by simp)
  set C : ℝ := (C' : ℝ)
  have hC : 0 ≤ C := C'.coe_nonneg
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  set α : ℝ := 2 / ((d : ℝ) + 2)
  set β : ℝ := (d : ℝ) / ((d : ℝ) + 2)
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by simp only [α]; rw [div_le_one (by positivity)]; linarith
  have hβ : β = 1 - α := by simp only [α, β]; field_simp; ring
  set V₁ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁t : V₁ ≠ ⊤ := measure_ball_lt_top.ne
  set V₁' := (V₁ ^ α).toReal
  have hV₁' : V₁ ^ α = ENNReal.ofReal V₁' :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hα0.le hV₁t)).symm
  have hV₁'0 : 0 ≤ V₁' := ENNReal.toReal_nonneg
  set K : ℝ := 1 + 2 * d + 2 * d * C₀ ^ 2
  have hK1 : 1 ≤ K := by simp only [K]; nlinarith [sq_nonneg C₀]
  refine ⟨V₁' * C ^ 2 * K + 1, by positivity, ?_⟩
  intro t x₀ r θ hr hθ u g hu hg hslice ρ hρ hρr k
  set I := Ioc (t - θ * r ^ 2) t
  set Bo : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ r, isOpen_ball⟩
  set B := ball x₀ r
  set Q := I ×ˢ B
  set S := {y : ℝ × EuclideanSpace ℝ (Fin d) | k < u y}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hu
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (u y - k) 0
  have hf0 : ∀ y, 0 ≤ f y := fun _ ↦ le_max_right _ _
  have hfm : Measurable f := (hu.sub_const k).max measurable_const
  obtain ⟨ζ, hζ, hζc, hζB, hζ1, hζ01, hζD⟩ := hcut x₀ hρ.le hρr
  set c := C₀ / (r - ρ)
  set w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ζ y.2 * f y
  have hwm : Measurable w := (hζ.continuous.measurable.comp measurable_snd).mul hfm
  have hw0 : ∀ y, w y = S.indicator w y := fun y ↦ by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have : u y ≤ k := not_lt.mp hy
      simp only [w, f, max_eq_right (sub_nonpos.mpr this), mul_zero]
  have hwf : ∀ y, w y ^ 2 ≤ f y ^ 2 := fun y ↦
    pow_le_pow_left₀ (mul_nonneg (hζ01 _).1 (hf0 y)) (mul_le_of_le_one_left (hf0 y) (hζ01 _).2) 2
  set G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    Real.sqrt (d : ℕ) * (S.indicator g y + c * f y)
  have hGm : Measurable G :=
    measurable_const.mul ((hg.indicator hS).add (measurable_const.mul hfm))
  -- the slices of `w` lie in `W₀^{1,2}(B_r)`
  have hslice' : ∀ᵐ s ∂(volume.restrict I), MemWkpZero volume Bo 2 1 (fun x ↦ w (s, x)) ∧
      ∀ᵐ x ∂volume.restrict Bo, ‖weakFDeriv volume Bo (fun x ↦ w (s, x)) x‖ ≤ G (s, x) := by
    filter_upwards [hslice] with s ⟨hv, hvg⟩
    exact memWkpZero_cutoff_posPart_sub measure_ball_lt_top.ne one_le_two ENNReal.ofNat_ne_top
      hv hvg hζ hζc hζB hζ01 (c := c) (fun x i ↦ (abs_apply_single_le_norm _ i).trans (hζD x)) k
  set N := eLpNorm w (ENNReal.ofReal (2 * ((d : ℝ) + 2) / d))
    ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q)
  set e := essSup (fun s ↦ eLpNorm (fun x ↦ w (s, x)) 2 (volume.restrict B)) (volume.restrict I)
  set γ := eLpNorm G 2 ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q)
  set M := essSup (fun s ↦ ∫⁻ x in B, ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2))
    (volume.restrict I)
  set Ĝ := ∫⁻ y in Q ∩ S, ENNReal.ofReal (g y ^ 2)
  set F := ∫⁻ y in Q, ENNReal.ofReal (max (u y - k) 0 ^ 2)
  -- (i) Hölder: `∫∫_{Q_ρ} (u − k)₊² ≤ |A|^α N²`
  have h1 : ∫⁻ y in Ioc (t - θ * ρ ^ 2) t ×ˢ ball x₀ ρ, ENNReal.ofReal (max (u y - k) 0 ^ 2) ≤
      volume (Q ∩ S) ^ α * N ^ (2 : ℝ) := exists_parabolic_lintegral_max_sub_sq_le_of_memWkp_h1 rfl
      t hθ u hρ hρr k rfl rfl rfl rfl hS rfl hζ1 rfl hwm hw0 rfl
  -- (ii) `e² ≤ M` (`0 ≤ ζ ≤ 1`)
  have he : e ^ (2 : ℝ) ≤ M := exists_parabolic_lintegral_max_sub_sq_le_of_memWkp_he t x₀ r θ u k
      rfl rfl rfl ζ rfl hwm hwf rfl rfl
  -- (iii) `γ² ≤ 2d ∫∫_A g² + 2d c² ∫∫_Q (u − k)₊²`
  have hγ : γ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * d) * Ĝ + ENNReal.ofReal (2 * d * c ^ 2) * F :=
      exists_parabolic_lintegral_max_sub_sq_le_of_memWkp_hγ C₀ hd.le t x₀ r θ u hg ρ k
        rfl rfl rfl rfl
      hS rfl rfl rfl hGm rfl rfl rfl
  -- (iv) `|Q|` and the ratio `X = |A|/|Q|`
  have hQ0 : volume Q ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (measure_ball_pos volume x₀ hr).ne'
  have hQt : volume Q ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_ball_lt_top.ne
  set X := (volume (Q ∩ S) / volume Q) ^ α
  have hA : volume (Q ∩ S) ^ α = X * volume Q ^ α := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.div_mul_cancel hQ0 hQt]
  have hQμ : (volume.restrict I).prod (volume.restrict (Bo : Set (EuclideanSpace ℝ (Fin d)))) =
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hN : N ≤ ENNReal.ofReal C * e ^ α * γ ^ β := by
    have h := hEmb (volume.restrict I) Bo w G hwm.aestronglyMeasurable hGm.aemeasurable hslice'
    rw [hQμ, finrank_euclideanSpace_fin, ← ENNReal.ofReal_coe_nnreal] at h
    exact h
  -- (v) Young: `|Q|^α N² ≤ C² |B_1|^α (θr² e² + r² γ²)`
  have hY : volume Q ^ α * N ^ (2 : ℝ) ≤ ENNReal.ofReal C ^ (2 : ℝ) * ENNReal.ofReal V₁' *
      (ENNReal.ofReal (θ * r ^ 2) * e ^ (2 : ℝ) + ENNReal.ofReal (r ^ 2) * γ ^ (2 : ℝ)) := by
    have hN2 : N ^ (2 : ℝ) ≤
        ENNReal.ofReal C ^ (2 : ℝ) * (e ^ (2 : ℝ)) ^ α * (γ ^ (2 : ℝ)) ^ β := by
      calc N ^ (2 : ℝ) ≤ (ENNReal.ofReal C * e ^ α * γ ^ β) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hN zero_le_two
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
              ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              mul_comm α, mul_comm β]
    calc volume Q ^ α * N ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (θ * r ^ 2) ^ α * ENNReal.ofReal (r ^ 2) ^ β * V₁ ^ α) *
            (ENNReal.ofReal C ^ (2 : ℝ) * (e ^ (2 : ℝ)) ^ α * (γ ^ (2 : ℝ)) ^ β) := by
          rw [volume_cyl_rpow t x₀ θ hr]; gcongr
      _ = ENNReal.ofReal C ^ (2 : ℝ) * ENNReal.ofReal V₁' *
            ((ENNReal.ofReal (θ * r ^ 2) * e ^ (2 : ℝ)) ^ α *
              (ENNReal.ofReal (r ^ 2) * γ ^ (2 : ℝ)) ^ (1 - α)) := by
          rw [← hβ, ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hV₁']
          ring
      _ ≤ _ := by
          gcongr
          calc _ ≤ (ENNReal.ofReal (θ * r ^ 2) * e ^ (2 : ℝ) +
                ENNReal.ofReal (r ^ 2) * γ ^ (2 : ℝ)) ^ α *
                (ENNReal.ofReal (θ * r ^ 2) * e ^ (2 : ℝ) +
                  ENNReal.ofReal (r ^ 2) * γ ^ (2 : ℝ)) ^ (1 - α) := by
                gcongr
                exacts [le_self_add, le_add_self]
            _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hα0.le (by linarith)]; simp
  -- (vi) assembling
  have hcoef : ENNReal.ofReal (V₁' * C ^ 2) = ENNReal.ofReal C ^ (2 : ℝ) * ENNReal.ofReal V₁' := by
    rw [ENNReal.ofReal_mul hV₁'0, ENNReal.ofReal_pow hC, ENNReal.rpow_two, mul_comm]
  have h2d : ENNReal.ofReal (2 * d * r ^ 2) = ENNReal.ofReal (2 * d) * ENNReal.ofReal (r ^ 2) :=
    ENNReal.ofReal_mul (by positivity)
  have h2dc : ENNReal.ofReal (2 * d * c ^ 2 * r ^ 2) =
      ENNReal.ofReal (2 * d * c ^ 2) * ENNReal.ofReal (r ^ 2) := ENNReal.ofReal_mul (by positivity)
  have hKr : ∀ a b : ℝ, 0 ≤ b → a ≤ K →
      ENNReal.ofReal (a * b) ≤ ENNReal.ofReal K * ENNReal.ofReal b := fun a b hb ha ↦ by
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha hb)
  have hK2d : 2 * (d : ℝ) ≤ K := by simp only [K]; nlinarith [sq_nonneg C₀]
  have hK2dC : 2 * (d : ℝ) * C₀ ^ 2 ≤ K := by simp only [K]; linarith
  calc _ ≤ volume (Q ∩ S) ^ α * N ^ (2 : ℝ) := h1
    _ = X * (volume Q ^ α * N ^ (2 : ℝ)) := by rw [hA, mul_assoc]
    _ ≤ X * (ENNReal.ofReal C ^ (2 : ℝ) * ENNReal.ofReal V₁' * (ENNReal.ofReal (θ * r ^ 2) * M +
          ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (2 * d) * Ĝ +
            ENNReal.ofReal (2 * d * c ^ 2) * F))) := by
        refine mul_le_mul_right (hY.trans ?_) X
        gcongr
    _ = X * ENNReal.ofReal (V₁' * C ^ 2) * (ENNReal.ofReal (1 * (θ * r ^ 2)) * M +
          ENNReal.ofReal (2 * d * r ^ 2) * Ĝ + ENNReal.ofReal (2 * d * c ^ 2 * r ^ 2) * F) := by
        rw [hcoef, h2d, h2dc, one_mul]; ring
    _ ≤ X * ENNReal.ofReal (V₁' * C ^ 2) * (ENNReal.ofReal K * ENNReal.ofReal (θ * r ^ 2) * M +
          ENNReal.ofReal K * ENNReal.ofReal (r ^ 2) * Ĝ +
          ENNReal.ofReal K * ENNReal.ofReal (r ^ 2 / (r - ρ) ^ 2) * F) := by
        gcongr
        · exact hKr _ _ (by positivity) hK1
        · exact hKr _ _ (by positivity) hK2d
        · rw [show 2 * (d : ℝ) * c ^ 2 * r ^ 2 = 2 * d * C₀ ^ 2 * (r ^ 2 / (r - ρ) ^ 2) by
            simp only [c, div_pow]; ring]
          exact hKr _ _ (by positivity) hK2dC
    _ = ENNReal.ofReal (V₁' * C ^ 2) * ENNReal.ofReal K * X *
          (ENNReal.ofReal (r ^ 2) * Ĝ + ENNReal.ofReal (θ * r ^ 2) * M +
            ENNReal.ofReal (r ^ 2 / (r - ρ) ^ 2) * F) := by ring
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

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
  obtain ⟨C', hEmb⟩ := exists_eLpNorm_le_parabolic_mul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (by simp)
  set C : ℝ := (C' : ℝ)
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  set p : ℝ := 2 * ((d : ℝ) + 2) / d with hp
  have hp0 : 0 < p := by positivity
  set K : ℝ := 2 * d + 2 * d * C₀ ^ 2
  refine ⟨C ^ p * K + 1, by positivity, ?_⟩
  intro t x₀ r hr u g hu hg hslice ρ hρ hρr k
  have e1 (s : ℝ) : t - 1 * s ^ 2 = t - s ^ 2 := by rw [one_mul]
  set I := Ioc (t - r ^ 2) t with hI
  set Bo : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ r, isOpen_ball⟩
  set B := ball x₀ r
  set Q := I ×ˢ B
  set S := {y : ℝ × EuclideanSpace ℝ (Fin d) | k < u y}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hu
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (u y - k) 0
  have hf0 : ∀ y, 0 ≤ f y := fun _ ↦ le_max_right _ _
  have hfm : Measurable f := (hu.sub_const k).max measurable_const
  obtain ⟨ζ, hζ, hζc, hζB, hζ1, hζ01, hζD⟩ := hcut x₀ hρ.le hρr
  set c := C₀ / (r - ρ)
  set w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ζ y.2 * f y
  have hwm : Measurable w := (hζ.continuous.measurable.comp measurable_snd).mul hfm
  have hw0 (y) : 0 ≤ w y := mul_nonneg (hζ01 _).1 (hf0 y)
  have hwf : ∀ y, w y ^ 2 ≤ f y ^ 2 := fun y ↦
    pow_le_pow_left₀ (hw0 y) (mul_le_of_le_one_left (hf0 y) (hζ01 _).2) 2
  set G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    Real.sqrt (d : ℕ) * (S.indicator g y + c * f y)
  have hGm : Measurable G :=
    measurable_const.mul ((hg.indicator hS).add (measurable_const.mul hfm))
  have hslice' : ∀ᵐ s ∂(volume.restrict I), MemWkpZero volume Bo 2 1 (fun x ↦ w (s, x)) ∧
      ∀ᵐ x ∂volume.restrict Bo, ‖weakFDeriv volume Bo (fun x ↦ w (s, x)) x‖ ≤ G (s, x) := by
    filter_upwards [hslice] with s ⟨hv, hvg⟩
    exact memWkpZero_cutoff_posPart_sub measure_ball_lt_top.ne one_le_two ENNReal.ofNat_ne_top
      hv hvg hζ hζc hζB hζ01 (c := c) (fun x i ↦ (abs_apply_single_le_norm _ i).trans (hζD x)) k
  set e := essSup (fun s ↦ eLpNorm (fun x ↦ w (s, x)) 2 (volume.restrict B)) (volume.restrict I)
  set γ := eLpNorm G 2 ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q)
  set M := essSup (fun s ↦ ∫⁻ x in B, ENNReal.ofReal (max (u (s, x) - k) 0 ^ 2))
    (volume.restrict I)
  set Ĝ := ∫⁻ y in Q ∩ S, ENNReal.ofReal (g y ^ 2)
  set F := ∫⁻ y in Q, ENNReal.ofReal (max (u y - k) 0 ^ 2)
  have he : e ^ (2 : ℝ) ≤ M := exists_parabolic_lintegral_max_sub_sq_le_of_memWkp_he t x₀ r 1 u k
    (by rw [e1]) rfl rfl ζ rfl hwm hwf rfl rfl
  have hγ : γ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * d) * Ĝ + ENNReal.ofReal (2 * d * c ^ 2) * F :=
    exists_parabolic_lintegral_max_sub_sq_le_of_memWkp_hγ C₀ hd.le t x₀ r 1 u hg ρ k
      (by rw [e1]) rfl rfl rfl hS rfl rfl rfl hGm rfl rfl rfl
  have hQμ : (volume.restrict I).prod (volume.restrict (Bo : Set (EuclideanSpace ℝ (Fin d)))) =
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hN : eLpNorm w (ENNReal.ofReal p)
      ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q) ≤
        ENNReal.ofReal C * e ^ (2 / ((d : ℝ) + 2)) * γ ^ ((d : ℝ) / ((d : ℝ) + 2)) := by
    have h := hEmb (volume.restrict I) Bo w G hwm.aestronglyMeasurable hGm.aemeasurable hslice'
    rw [hQμ, finrank_euclideanSpace_fin, ← ENNReal.ofReal_coe_nnreal] at h
    exact h
  have hNp : eLpNorm w (ENNReal.ofReal p)
      ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict Q) ^ p =
        ∫⁻ y in Q, ENNReal.ofReal (w y) ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hwm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    refine lintegral_congr fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal (hw0 y)]
  have hsub : Ioc (t - ρ ^ 2) t ×ˢ ball x₀ ρ ⊆ Q :=
    prod_mono (Ioc_subset_Ioc_left (by linarith [pow_le_pow_left₀ hρ.le hρr.le 2]))
      (ball_subset_ball hρr.le)
  have h2d : ENNReal.ofReal (2 * d) ≤ ENNReal.ofReal K :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  have h2c : ENNReal.ofReal (2 * d * c ^ 2) ≤
      ENNReal.ofReal K * ENNReal.ofReal ((r - ρ) ^ (-2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hδ : 0 < r - ρ := sub_pos.2 hρr
    rw [Real.rpow_neg hδ.le, Real.rpow_two, div_pow, ← mul_div_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [K]
    linarith
  calc ∫⁻ y in Ioc (t - ρ ^ 2) t ×ˢ ball x₀ ρ, ENNReal.ofReal (max (u y - k) 0) ^ p
      = ∫⁻ y in Ioc (t - ρ ^ 2) t ×ˢ ball x₀ ρ, ENNReal.ofReal (w y) ^ p :=
        setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_ball)
          fun y hy ↦ by simp only [w, hζ1 _ hy.2, one_mul, f]
    _ ≤ ∫⁻ y in Q, ENNReal.ofReal (w y) ^ p := lintegral_mono_set hsub
    _ ≤ (ENNReal.ofReal C * e ^ (2 / ((d : ℝ) + 2)) * γ ^ ((d : ℝ) / ((d : ℝ) + 2))) ^ p := by
        rw [← hNp]
        exact ENNReal.rpow_le_rpow hN hp0.le
    _ = ENNReal.ofReal (C ^ p) * (e ^ (2 : ℝ)) ^ (2 / (d : ℝ)) * γ ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_nonneg C'.coe_nonneg hp0.le, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show 2 / ((d : ℝ) + 2) * p = 2 * (2 / d) by rw [hp]; field_simp,
          show (d : ℝ) / ((d : ℝ) + 2) * p = 2 by rw [hp]; field_simp]
    _ ≤ ENNReal.ofReal (C ^ p) * M ^ (2 / (d : ℝ)) *
          (ENNReal.ofReal K * Ĝ + ENNReal.ofReal K * ENNReal.ofReal ((r - ρ) ^ (-2 : ℝ)) * F) := by
        gcongr
        exact hγ.trans (by gcongr)
    _ = ENNReal.ofReal (C ^ p * K) * M ^ (2 / (d : ℝ)) *
          (Ĝ + ENNReal.ofReal ((r - ρ) ^ (-2 : ℝ)) * F) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ _ := by
        gcongr
        linarith

end EllipticRegularity
