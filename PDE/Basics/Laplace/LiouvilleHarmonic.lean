import PDE.Basics.Laplace.LaplaceMeanValue
import PDE.Basics.Laplace.FundamentalSolutionND

/-!
# Liouville-Type Theorems for Harmonic Functions

* **Solid mean value property in `ℝ³`** (`solid_mean_value_3D`): for `u` harmonic on `ℝ³`,
  `u(x) = (1/|B(x,r)|) ∫_{B(x,r)} u` — integrate the spherical mean value property
  (`laplace_mean_value_property_3D`) over the radii.
* **Boundedness from `L¹` bounds on unit balls** (`bounded_of_integral_ball_le`):
  `∫_{B(x,1)} |u| ≤ C` for all `x` gives `|u(x)| ≤ C/|B₁|`.
* **Liouville** (`liouville_bounded_3D`): a bounded harmonic function on `ℝ³` is constant
  (`u(x) − u(y)` is the difference of two ball averages, bounded by `M |B(x,r) Δ B(y,r)|/|B_r| → 0`).
* **Radial harmonic functions** in `ℝⁿ` (`laplacian_radial_general`, `radial_harmonic_const`):
  `Δ(φ(|x|)) = φ'' + (n−1)φ'/r` for `r > 0`; a `C²` radial harmonic function on `ℝⁿ` (`n ≥ 2`) is
  constant (`r^{n−1} φ' = K` and continuity at `0` force `K = 0`).
-/

open Real Set MeasureTheory Metric Filter InnerProductSpace
open scoped Topology

namespace Laplace

/-- **Solid mean value property** in `ℝ³`: for `u ∈ C²` harmonic on `ℝ³` and `r > 0`,
`u(x) = (1/|B(x,r)|) ∫_{B(x,r)} u`. -/
theorem solid_mean_value_3D {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hharm : IsHarmonic u univ)
    (x : E) {r : ℝ} (hr : 0 < r) :
    u x = (1 / (volume (ball x r)).toReal) * ∫ y in ball x r, u y := by
  -- Step 1: Translate ball integral from ball x r to ball 0 r
  have hmp : MeasurePreserving ((x + ·) : E → E) volume volume :=
    measurePreserving_add_left volume x
  have hemb : MeasurableEmbedding ((x + ·) : E → E) :=
    (Homeomorph.addLeft x).measurableEmbedding
  have h_preimage : ((x + ·) : E → E) ⁻¹' ball x r = ball (0 : E) r := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  have h_trans : ∫ y in ball x r, u y = ∫ z in ball (0 : E) r, u (x + z) := by
    rw [← hmp.setIntegral_preimage_emb hemb u (ball x r), h_preimage]
  -- Step 2: Apply polar integration (ball 0 r)
  have hcont_ux : Continuous (fun z : E => u (x + z)) :=
    hu.continuous.comp (continuous_const.add continuous_id)
  have h_int : IntegrableOn (fun z => u (x + z)) (ball (0 : E) r) :=
    (hcont_ux.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) r)).mono_set
      ball_subset_closedBall
  -- Step 3: Sphere integral translation: ∫_{S(0,ρ)} u(x+z) dσ = ∫_{S(x,ρ)} u dσ
  have h_sphere_trans : ∀ ρ : ℝ, 0 < ρ →
      ∫ z in sphere (0 : E) ρ, u (x + z) ∂surfaceArea =
      ∫ y in sphere x ρ, u y ∂surfaceArea := by
    intro ρ _hρ
    have hmp_surf : MeasurePreserving ((· + x) : E → E) surfaceArea surfaceArea := by
      constructor
      · exact (continuous_add_const x).measurable
      · unfold surfaceArea
        have h := (isometry_add_right x).map_euclideanHausdorffMeasure (d := 2)
        rw [Set.range_eq_univ.mpr (fun y => ⟨y - x, sub_add_cancel y x⟩),
            Measure.restrict_univ] at h
        exact h
    have hemb_surf : MeasurableEmbedding ((· + x) : E → E) :=
      (Homeomorph.addRight x).measurableEmbedding
    have h_pre : ((· + x) : E → E) ⁻¹' sphere x ρ = sphere (0 : E) ρ := by
      ext z
      simp only [Set.mem_preimage, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_right, sub_zero]
    rw [show (fun z => u (x + z)) = (fun z => u (z + x)) from funext (fun z => by rw [add_comm])]
    rw [← hmp_surf.setIntegral_preimage_emb hemb_surf u (sphere x ρ), h_pre]
  -- Step 4: Spherical MVP: ∫_{S(x,ρ)} u dσ = 4πρ² u(x)
  have h_sph_mvp : ∀ ρ : ℝ, 0 < ρ →
      ∫ y in sphere x ρ, u y ∂surfaceArea = 4 * π * ρ ^ 2 * u x := by
    intro ρ hρ
    have hmvp := laplace_mean_value_property_3D u univ x ρ isOpen_univ hρ
      (by simp : Metric.closedBall x ρ ⊆ univ) hu.contDiffOn hharm
    have hcoeff_ne : (4 : ℝ) * π * ρ ^ 2 ≠ 0 := by positivity
    field_simp at hmvp
    linarith
  -- Step 5: Combine sphere results and compute radial integral
  -- From steps 3,4: ∫_{S(0,ρ)} u(x+z) dσ = 4πρ² u(x) for ρ > 0
  have h_sphere_eq : ∀ ρ : ℝ, ρ ∈ Set.Ioo 0 r →
      ∫ z in sphere (0 : E) ρ, u (x + z) ∂surfaceArea = 4 * π * ρ ^ 2 * u x := by
    intro ρ hρ
    rw [h_sphere_trans ρ hρ.1, h_sph_mvp ρ hρ.1]
  -- Goal: u x = (1/vol) * ∫ ρ in Ioo 0 r, ∫_{S(0,ρ)} u(x+z) dσ
  rw [h_trans, integral_ball_polar r _ h_int]
  -- Rewrite sphere integrals using h_sphere_eq
  have h_radial_eq : ∫ ρ in Set.Ioo 0 r, ∫ z in sphere (0 : E) ρ, u (x + z) ∂surfaceArea =
      ∫ ρ in Set.Ioo 0 r, 4 * π * ρ ^ 2 * u x := by
    exact setIntegral_congr_fun measurableSet_Ioo h_sphere_eq
  rw [h_radial_eq]
  -- Factor out u x from the integral
  rw [show (fun ρ => 4 * π * ρ ^ 2 * u x) = (fun ρ => u x * (4 * π * ρ ^ 2)) from
    funext (fun ρ => by ring)]
  simp only [integral_const_mul]
  -- Now goal is: u x = (1 / vol) * (u x * ∫ ρ in Ioo 0 r, 4πρ²)
  -- Volume formula
  have h_vol : (volume (ball x r)).toReal = 4 / 3 * π * r ^ 3 := by
    rw [volume_ball_E]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 4/3 * π),
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
  have h_vol_pos : (0 : ℝ) < (volume (ball x r)).toReal := by rw [h_vol]; positivity
  -- Compute ∫ ρ in Ioo 0 r, ρ² = r³/3 using interval integral
  have h_radial_val : ∫ ρ in Set.Ioo 0 r, ρ ^ 2 = r ^ 3 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo,
        show ∫ ρ in Set.Ioc (0 : ℝ) r, ρ ^ 2 = ∫ ρ in (0 : ℝ)..r, ρ ^ 2 from
          (intervalIntegral.integral_of_le hr.le).symm,
        show (fun ρ : ℝ => ρ ^ 2) = (fun ρ : ℝ => ρ ^ (2 : ℕ)) from by
          ext; norm_cast,
        integral_pow, show (0 : ℝ) ^ (2 + 1) = 0 from by norm_num]
    ring
  rw [h_vol, h_radial_val]
  field_simp

/-- **Boundedness** from uniform `L¹` bounds on unit balls: if `∫_{B(x,1)} |u| ≤ C` for all `x` and
`u` is `C²` harmonic on `ℝ³`, then `|u(x)| ≤ C / |B(0,1)|` for all `x`. -/
theorem bounded_of_integral_ball_le {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hharm : IsHarmonic u univ)
    {C : ℝ} (hC : ∀ x : E, ∫ y in ball x 1, |u y| ≤ C) (x : E) :
    |u x| ≤ C / (volume (ball (0 : E) 1)).toReal := by
  -- Volume equality: vol(B(x,1)) = vol(B(0,1))
  have h_vol_eq : (volume (ball x 1)).toReal = (volume (ball (0 : E) 1)).toReal := by
    congr 1; rw [volume_ball_E, volume_ball_E]
  have h_vol_pos : (0 : ℝ) < (volume (ball (0 : E) 1)).toReal := by
    rw [volume_ball_E]; simp [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 4/3 * π)]; positivity
  -- By solid MVP with r=1
  have hmvp := solid_mean_value_3D hu hharm x one_pos
  -- |u(x)| = |(1/vol) * ∫ u| ≤ (1/vol) * ∫ |u| ≤ C/vol
  rw [hmvp]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (volume (ball x 1)).toReal)]
  rw [h_vol_eq]
  rw [show C / (volume (ball (0 : E) 1)).toReal =
    1 / (volume (ball (0 : E) 1)).toReal * C from by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ 1 / (volume (ball (0 : E) 1)).toReal)
  calc |∫ y in ball x 1, u y|
      = ‖∫ y in ball x 1, u y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in ball x 1, ‖u y‖ := norm_integral_le_integral_norm _
    _ = ∫ y in ball x 1, |u y| := by simp_rw [Real.norm_eq_abs]
    _ ≤ C := hC x

/-- **Liouville's theorem** in `ℝ³`: a bounded `C²` harmonic function on `ℝ³` is constant. -/
theorem liouville_bounded_3D {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hharm : IsHarmonic u univ)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M) : ∀ x y, u x = u y := by
  intro x y
  by_contra hne
  have hne' : u x - u y ≠ 0 := sub_ne_zero.mpr hne
  have habs_pos : 0 < |u x - u y| := abs_pos.mpr hne'
  set d := dist x y with hd_def
  have hd_nn : 0 ≤ d := dist_nonneg
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM x)
  -- Volume formula: V(r) = (4/3)πr³ for r > 0
  have hV : ∀ (a : E) (r : ℝ), 0 < r →
      (volume (ball a r)).toReal = 4 / 3 * π * r ^ 3 := by
    intro a r hr; rw [volume_ball_E]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 4 / 3 * π),
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
  -- Key bound: for R > 0, R³ * |u(x)-u(y)| ≤ 2M * ((R+d)³ - R³)
  -- Strategy: B(y,R) ⊆ B(x,R+d), use setIntegral_sdiff + MVP + norm bound
  have hkey : ∀ R : ℝ, 0 < R →
      R ^ 3 * |u x - u y| ≤ 2 * M * ((R + d) ^ 3 - R ^ 3) := by
    intro R hR
    have hRd : 0 < R + d := by linarith
    have hpi_pos : (0 : ℝ) < 4 / 3 * π := by positivity
    -- Ball inclusion: B(y,R) ⊆ B(x,R+d) by triangle inequality
    have hinc : ball y R ⊆ ball x (R + d) := ball_subset_ball' (by rw [dist_comm])
    -- Integrability of u on B(x,R+d)
    have hint : IntegrableOn u (ball x (R + d)) :=
      (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x (R + d))).mono_set
        ball_subset_closedBall
    -- MVP: ∫_{B(a,r)} u = V(r) * u(a)
    have hmvp_int : ∀ (a : E) (r : ℝ), 0 < r →
        ∫ z in ball a r, u z = 4 / 3 * π * r ^ 3 * u a := by
      intro a r hr
      have h1 := solid_mean_value_3D hu hharm a hr
      have h2 := hV a r hr
      have hv_ne : (4 / 3 * π * r ^ 3 : ℝ) ≠ 0 := ne_of_gt (by positivity)
      rw [h2, one_div] at h1
      rw [h1, mul_inv_cancel_left₀ hv_ne]
    -- Set integral sdiff: ∫_{B(x,R+d)\B(y,R)} u = ∫_{B(x,R+d)} u - ∫_{B(y,R)} u
    have h_sdiff : ∫ z in ball x (R + d) \ ball y R, u z =
        4 / 3 * π * (R + d) ^ 3 * u x - 4 / 3 * π * R ^ 3 * u y := by
      have := setIntegral_sdiff (t := ball y R) isOpen_ball.measurableSet hint hinc
      rw [hmvp_int x (R + d) hRd, hmvp_int y R hR] at this; exact this
    -- Norm bound: |∫_{S} u| ≤ M * vol(S)
    have h_meas_lt : volume (ball x (R + d) \ ball y R) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top
    -- Volume of set diff via measure_sdiff
    have h_vol_le : volume (ball y R) ≤ volume (ball x (R + d)) := measure_mono hinc
    have h_meas_eq : volume (ball x (R + d) \ ball y R) =
        volume (ball x (R + d)) - volume (ball y R) :=
      measure_sdiff hinc isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne
    have h_vol_sdiff_real : (volume (ball x (R + d) \ ball y R)).toReal =
        4 / 3 * π * ((R + d) ^ 3 - R ^ 3) := by
      rw [h_meas_eq, ENNReal.toReal_sub_of_le h_vol_le measure_ball_lt_top.ne,
        hV x (R + d) hRd, hV y R hR]; ring
    -- The integral bound: |4/3π(R+d)³u(x) - 4/3πR³u(y)| ≤ M * 4/3π((R+d)³-R³)
    have h_bound : |4 / 3 * π * (R + d) ^ 3 * u x - 4 / 3 * π * R ^ 3 * u y| ≤
        M * (4 / 3 * π * ((R + d) ^ 3 - R ^ 3)) := by
      rw [← h_sdiff]
      have h_norm : ‖∫ z in ball x (R + d) \ ball y R, u z‖ ≤
          M * volume.real (ball x (R + d) \ ball y R) := by
        apply norm_setIntegral_le_of_norm_le_const h_meas_lt
        intro z _
        rw [Real.norm_eq_abs]
        exact hM z
      rw [Real.norm_eq_abs, show volume.real (ball x (R + d) \ ball y R) =
        (volume (ball x (R + d) \ ball y R)).toReal from rfl, h_vol_sdiff_real] at h_norm
      exact h_norm
    -- Derive R³|u(x)-u(y)| ≤ 2M((R+d)³-R³) using triangle inequality
    -- Algebra: 4/3πR³(u(x)-u(y)) = LHS_integral - 4/3π((R+d)³-R³)u(x)
    -- where LHS_integral = 4/3π(R+d)³u(x) - 4/3πR³u(y)
    have h_Rd_ge : (R + d) ^ 3 - R ^ 3 ≥ 0 := by
      have : (R + d) ^ 3 - R ^ 3 = 3 * R ^ 2 * d + 3 * R * d ^ 2 + d ^ 3 := by ring
      rw [this]; positivity
    -- |4/3π((R+d)³-R³)u(x)| ≤ 4/3π((R+d)³-R³)M
    have h_ux_bound : |4 / 3 * π * ((R + d) ^ 3 - R ^ 3) * u x| ≤
        4 / 3 * π * ((R + d) ^ 3 - R ^ 3) * M := by
      rw [abs_mul, abs_of_nonneg (by nlinarith)]
      exact mul_le_mul_of_nonneg_left (hM x) (by nlinarith)
    -- 4/3πR³(u(x)-u(y)) = (4/3π(R+d)³u(x)-4/3πR³u(y)) - 4/3π((R+d)³-R³)u(x)
    -- |a - b| ≤ |a| + |b|: |4/3πR³(u(x)-u(y))| ≤ |...integral...| + |...u(x) term...|
    have h_abs_bound : 4 / 3 * π * R ^ 3 * |u x - u y| ≤
        2 * M * (4 / 3 * π * ((R + d) ^ 3 - R ^ 3)) := by
      -- Key: 4/3πR³(ux-uy) = (integral_sdiff) - 4/3π((R+d)³-R³)ux
      have h_eq : 4 / 3 * π * R ^ 3 * (u x - u y) =
          (4 / 3 * π * (R + d) ^ 3 * u x - 4 / 3 * π * R ^ 3 * u y) -
          4 / 3 * π * ((R + d) ^ 3 - R ^ 3) * u x := by ring
      -- Convert V*|a| to |V*a| via abs_mul
      have h_abs_eq : 4 / 3 * π * R ^ 3 * |u x - u y| =
          |4 / 3 * π * R ^ 3 * (u x - u y)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / 3 * π * R ^ 3)]
      rw [h_abs_eq, h_eq, abs_le]
      obtain ⟨h_lo, h_hi⟩ := abs_le.mp h_bound
      obtain ⟨h_ux_lo, h_ux_hi⟩ := abs_le.mp h_ux_bound
      exact ⟨by linarith, by linarith⟩
    -- Cancel 4/3π > 0: R³|u(x)-u(y)| ≤ 2M((R+d)³-R³)
    have h_factored : (4 / 3 * π) * (R ^ 3 * |u x - u y|) ≤
        (4 / 3 * π) * (2 * M * ((R + d) ^ 3 - R ^ 3)) := by nlinarith
    exact le_of_mul_le_mul_left h_factored hpi_pos
  -- Choose R to derive contradiction
  set δ := |u x - u y| with hδ_def
  have hδ_pos : 0 < δ := habs_pos
  have hd_pos : 0 < d := by
    rw [hd_def]; exact dist_pos.mpr (fun heq => hne (by rw [heq]))
  -- δ = |u(x)-u(y)| ≤ |u(x)| + |u(y)| ≤ 2M
  have hδ_le_2M : δ ≤ 2 * M := by
    calc δ = |u x - u y| := hδ_def
      _ = |u x + (-(u y))| := by rw [sub_eq_add_neg]
      _ ≤ |u x| + |-(u y)| := abs_add_le _ _
      _ = |u x| + |u y| := by rw [abs_neg]
      _ ≤ M + M := by linarith [hM x, hM y]
      _ = 2 * M := by ring
  have hM_pos : 0 < M := by linarith
  have hMd_pos : 0 < M * d := mul_pos hM_pos hd_pos
  -- Take R = (14Md+1)/δ + 1
  set R := (14 * M * d + 1) / δ + 1 with hR_def
  have hR_pos : 0 < R := by positivity
  have h := hkey R hR_pos
  -- R*δ > 14Md
  have hRδ : R * δ > 14 * M * d := by
    have h1 : R > (14 * M * d + 1) / δ := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hδ_pos
    rw [div_mul_cancel₀ _ hδ_pos.ne'] at h2; linarith
  -- R ≥ d (from R > 14Md/δ ≥ 14Md/(2M) = 7d)
  have hR_ge_d : R ≥ d := by
    have h1 : (14 * M * d + 1) / (2 * M) ≤ (14 * M * d + 1) / δ :=
      div_le_div_of_nonneg_left (by linarith) hδ_pos hδ_le_2M
    have h2 : 7 * d ≤ (14 * M * d + 1) / (2 * M) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * M)]; nlinarith
    linarith
  -- Expand (R+d)³-R³ = 3R²d + 3Rd² + d³ in h
  have h_expand : (R + d) ^ 3 - R ^ 3 = 3 * R ^ 2 * d + 3 * R * d ^ 2 + d ^ 3 := by ring
  rw [h_expand] at h
  -- From hRδ and R ≥ 0: R³δ > 14MdR²
  have h_lower : 14 * M * d * R ^ 2 < R ^ 3 * δ := by
    have := mul_lt_mul_of_pos_left hRδ (show 0 < R ^ 2 by positivity)
    linarith [show R ^ 2 * (R * δ) = R ^ 3 * δ from by ring,
              show R ^ 2 * (14 * M * d) = 14 * M * d * R ^ 2 from by ring]
  -- Combined: 14MdR² < 2M(3R²d + 3Rd² + d³), so 8MdR² < 6MRd² + 2Md³
  have h8 : 8 * M * d * R ^ 2 < 6 * M * R * d ^ 2 + 2 * M * d ^ 3 := by nlinarith
  -- Cancel M*d > 0: 8R² < 6Rd + 2d²
  have h_cancel : 8 * R ^ 2 < 6 * R * d + 2 * d ^ 2 := by
    have : M * d * (8 * R ^ 2) < M * d * (6 * R * d + 2 * d ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left this hMd_pos.le
  -- But d ≤ R gives 6Rd + 2d² ≤ 6R² + 2R² = 8R², contradiction
  linarith [show 6 * R * d + 2 * d ^ 2 ≤ 8 * R ^ 2 from by nlinarith [hR_ge_d]]

/-- **Radial Laplacian in `ℝⁿ`**: for `φ ∈ C²` and `x ≠ 0`,
`Δ(φ ∘ ‖·‖)(x) = φ''(‖x‖) + (n − 1) φ'(‖x‖) / ‖x‖` (`Heat.laplacian` on `Heat.E n`). -/
theorem laplacian_radial_general {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {x : Heat.E n}
    (hx : x ≠ 0) :
    Heat.laplacian (fun y => φ ‖y‖) x =
      deriv (deriv φ) ‖x‖ + ((n : ℝ) - 1) * deriv φ ‖x‖ / ‖x‖ := by
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  -- Extract differentiability from C² hypothesis
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'_cd : ContDiff ℝ 1 (deriv φ) := by
    have h := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ by exact_mod_cast hφ)
    exact h.2.2
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ'_cd.differentiable (by norm_num)
  -- Radial coefficient g(r) = φ'(r) / r
  set g : ℝ → ℝ := fun r => deriv φ r / r
  -- Gradient of φ ∘ ‖·‖ equals g(‖·‖) • · near x
  have hgrad_eq : gradient (fun y => φ ‖y‖) =ᶠ[𝓝 x]
      fun y : Heat.E n => g ‖y‖ • y := by
    filter_upwards [IsOpen.mem_nhds isOpen_ne hx] with y hy
    exact (hasGradientAt_comp_norm hy (hφ_diff.differentiableAt.hasDerivAt)).gradient
  -- Derivative of g at ‖x‖ via quotient rule
  have hd_φ' : HasDerivAt (deriv φ) (deriv (deriv φ) ‖x‖) ‖x‖ :=
    hφ'_diff.differentiableAt.hasDerivAt
  have hg_deriv : HasDerivAt g
      ((deriv (deriv φ) ‖x‖ * ‖x‖ - deriv φ ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hd_φ'.div (hasDerivAt_id ‖x‖) hr.ne'
  -- Fréchet derivative of the radial vector field
  have hF := hasFDerivAt_radial_field hx hg_deriv
  -- Compute the laplacian as trace
  unfold Heat.laplacian Heat.div_field
  rw [Filter.EventuallyEq.fderiv_eq hgrad_eq, hF.fderiv, trace_radial_field_deriv]
  -- Arithmetic: g(r)*n + (g'(r)/r)*r² = φ''(r) + (n-1)*φ'(r)/r
  show g ‖x‖ * ↑n + _ = _
  simp only [show g ‖x‖ = deriv φ ‖x‖ / ‖x‖ from rfl, mul_one]
  field_simp
  ring

/-- **Local radial Laplacian**: for `φ ∈ C²((0,∞))` and `x ≠ 0`,
`Δ(φ ∘ ‖·‖)(x) = φ''(‖x‖) + (n − 1) φ'(‖x‖) / ‖x‖`. Unlike `laplacian_radial_general`, this
only requires `ContDiffOn ℝ 2 φ (Set.Ioi 0)` rather than global `ContDiff ℝ 2 φ`. -/
theorem laplacian_radial_of_contDiffOn {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    {x : Heat.E n} (hx : x ≠ 0) :
    Heat.laplacian (fun y => φ ‖y‖) x =
      deriv (deriv φ) ‖x‖ + ((n : ℝ) - 1) * deriv φ ‖x‖ / ‖x‖ := by
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  -- Extract local differentiability from ContDiffOn on the open set Ioi 0
  have hφ_diff : ∀ y : Heat.E n, y ≠ 0 → DifferentiableAt ℝ φ ‖y‖ := fun y hy =>
    (hφ.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hy))).differentiableAt (by norm_num)
  have hφ'_at : ContDiffAt ℝ 1 (deriv φ) ‖x‖ :=
    (hφ.contDiffAt (Ioi_mem_nhds hr)).derivWithin (by norm_num)
  have hφ'_diff_at : DifferentiableAt ℝ (deriv φ) ‖x‖ := hφ'_at.differentiableAt (by norm_num)
  -- Radial coefficient g(r) = φ'(r) / r
  set g : ℝ → ℝ := fun r => deriv φ r / r
  -- Gradient of φ ∘ ‖·‖ equals g(‖·‖) • · near x
  have hgrad_eq : gradient (fun y => φ ‖y‖) =ᶠ[𝓝 x]
      fun y : Heat.E n => g ‖y‖ • y := by
    filter_upwards [IsOpen.mem_nhds isOpen_ne hx] with y hy
    exact (hasGradientAt_comp_norm hy (hφ_diff y hy).hasDerivAt).gradient
  -- Derivative of g at ‖x‖ via quotient rule
  have hd_φ' : HasDerivAt (deriv φ) (deriv (deriv φ) ‖x‖) ‖x‖ := hφ'_diff_at.hasDerivAt
  have hg_deriv : HasDerivAt g
      ((deriv (deriv φ) ‖x‖ * ‖x‖ - deriv φ ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hd_φ'.div (hasDerivAt_id ‖x‖) hr.ne'
  -- Fréchet derivative of the radial vector field
  have hF := hasFDerivAt_radial_field hx hg_deriv
  -- Compute the laplacian as trace
  unfold Heat.laplacian Heat.div_field
  rw [Filter.EventuallyEq.fderiv_eq hgrad_eq, hF.fderiv, trace_radial_field_deriv]
  show g ‖x‖ * ↑n + _ = _
  simp only [show g ‖x‖ = deriv φ ‖x‖ / ‖x‖ from rfl, mul_one]
  field_simp
  ring

set_option maxHeartbeats 400000 in
/-- **Radial harmonic functions are constant** (`n ≥ 2`): if `u(x) = φ(‖x‖)` is `C²` on `ℝⁿ` and
harmonic, then `u` is constant. -/
theorem radial_harmonic_const {n : ℕ} (hn : 2 ≤ n) {u : Heat.E n → ℝ} (hu : ContDiff ℝ 2 u)
    {φ : ℝ → ℝ} (hrad : ∀ x, u x = φ ‖x‖) (hharm : ∀ x, Heat.laplacian u x = 0) :
    ∀ x y, u x = u y := by
  -- Unit vector e₀ with ‖e₀‖ = 1
  have hn_pos : 0 < n := by omega
  have hn1_ne : n - 1 ≠ 0 := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  set e₀ : Heat.E n := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := by
    simp only [e₀, PiLp.norm_single, norm_one]
  have he₀_ne : e₀ ≠ 0 := by rw [← norm_ne_zero_iff]; simp [he₀]
  -- w(r) = u(r • e₀) is C² and u x = w ‖x‖
  set w : ℝ → ℝ := fun r => u (r • e₀)
  have hw : ContDiff ℝ 2 w :=
    hu.comp ((contDiff_id.smul contDiff_const : ContDiff ℝ ⊤ _).of_le le_top)
  have huw : ∀ x, u x = w ‖x‖ := fun x => by
    show u x = u (‖x‖ • e₀)
    rw [hrad x, hrad (‖x‖ • e₀)]
    congr 1
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
  -- ODE: w''(r) + (n-1)w'(r)/r = 0 for r > 0
  have hode : ∀ r : ℝ, 0 < r →
      deriv (deriv w) r + ((n : ℝ) - 1) * deriv w r / r = 0 := by
    intro r hr
    have hx : (r • e₀ : Heat.E n) ≠ 0 := by
      rw [ne_eq, smul_eq_zero, not_or]; exact ⟨hr.ne', he₀_ne⟩
    have h1 := hharm (r • e₀)
    rw [show u = fun y => w ‖y‖ from funext huw, laplacian_radial_general hw hx] at h1
    rwa [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.le] at h1
  -- Differentiability of w and deriv w
  have hw_diff : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hw'_cd : ContDiff ℝ 1 (deriv w) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) w by exact_mod_cast hw)).2.2
  have hw'_diff : Differentiable ℝ (deriv w) := hw'_cd.differentiable (by norm_num)
  have hw'_cont : Continuous (deriv w) := hw'_diff.continuous
  -- Key: deriv w = 0 on (0, ∞) via auxiliary function h(t) = t^(n-1) * deriv w t
  -- which is constant on (0, ∞) (h' = 0 by the ODE) and h(t) → 0 as t → 0+
  have h_cont : Continuous (fun t : ℝ => t ^ (n - 1) * deriv w t) :=
    (continuous_pow (n - 1)).mul hw'_cont
  -- h(t) → 0 as t → 0+ (since h is continuous and h(0) = 0)
  have h_lim : Tendsto (fun t => t ^ (n - 1) * deriv w t)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hmain : Tendsto (fun t : ℝ => t ^ (n - 1) * deriv w t) (nhds 0)
        (nhds ((fun t : ℝ => t ^ (n - 1) * deriv w t) 0)) := h_cont.continuousAt.tendsto
    simp only [zero_pow hn1_ne, zero_mul] at hmain
    exact hmain.mono_left nhdsWithin_le_nhds
  -- HasDerivAt for h at any t > 0 gives 0 (product rule + ODE)
  have h_deriv_zero_at : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => s ^ (n - 1) * deriv w s) 0 t := by
    intro t ht_pos
    have hprod := (hasDerivAt_pow (n - 1) t).mul (hw'_diff.differentiableAt.hasDerivAt)
    apply hprod.congr_deriv
    -- Show the product rule derivative = 0
    have h_ode_t : t * deriv (deriv w) t + ((n : ℝ) - 1) * deriv w t = 0 := by
      have := hode t ht_pos; field_simp at this ⊢; linarith
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (show 1 ≤ n by omega)
    have hn2 : n - 1 - 1 = n - 2 := by omega
    have hpow_succ : t ^ (n - 1) = t ^ (n - 2) * t := by
      rw [← pow_succ]; congr 1; omega
    rw [hn1_cast, hn2, hpow_succ]
    nlinarith [h_ode_t, pow_nonneg ht_pos.le (n - 2)]
  -- h is constant on [ε, r] for 0 < ε ≤ r (universally quantified)
  have h_const_interval : ∀ (r : ℝ), 0 < r → ∀ (ε : ℝ), 0 < ε → ε ≤ r →
      r ^ (n - 1) * deriv w r = ε ^ (n - 1) * deriv w ε := by
    intro r hr ε hε hεr
    exact constant_of_has_deriv_right_zero h_cont.continuousOn
      (fun t ht => (h_deriv_zero_at t (lt_of_lt_of_le hε ht.1)).hasDerivWithinAt)
      r ⟨hεr, le_rfl⟩
  have hderiv_zero : ∀ r : ℝ, 0 < r → deriv w r = 0 := by
    intro r hr
    suffices hsuff : r ^ (n - 1) * deriv w r = 0 from
      (mul_eq_zero.mp hsuff).resolve_left (pow_ne_zero _ hr.ne')
    -- h(ε) = h(r) for ε ∈ (0, r), and h(ε) → 0 as ε → 0+, so h(r) = 0
    have h_ev : (fun ε => ε ^ (n - 1) * deriv w ε) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun _ => r ^ (n - 1) * deriv w r) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hr)] with ε hε hεr
      exact (h_const_interval r hr ε hε hεr.le).symm
    exact tendsto_nhds_unique tendsto_const_nhds ((tendsto_congr' h_ev).mp h_lim)
  -- deriv w 0 = 0 by continuity (deriv w t = 0 for t > 0 and deriv w continuous)
  have hderiv_w_zero : deriv w 0 = 0 := by
    have h1 : ContinuousAt (deriv w) 0 := hw'_cont.continuousAt
    have h2 : Tendsto (deriv w) (nhdsWithin 0 (Ioi 0)) (nhds (deriv w 0)) :=
      h1.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : (deriv w) =ᶠ[nhdsWithin 0 (Ioi 0)] (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hderiv_zero t ht
    exact tendsto_nhds_unique ((tendsto_congr' h3).mp h2) tendsto_const_nhds
  -- w is constant on [0, ∞): w(c) = w(0) for all c ≥ 0
  have hw_const : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → w a = w b := by
    suffices ∀ c, 0 ≤ c → w c = w 0 by intro a b ha hb; rw [this a ha, this b hb]
    intro c hc
    exact constant_of_has_deriv_right_zero (hw_diff.continuous.continuousOn)
      (fun t ht => by
        have h0 : deriv w t = 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · exact hderiv_w_zero
          · exact hderiv_zero t ht_pos
        convert hw_diff.differentiableAt.hasDerivAt.hasDerivWithinAt (s := Ici t) using 1
        exact h0.symm)
      c ⟨hc, le_rfl⟩
  -- Conclude: u x = w ‖x‖ = w ‖y‖ = u y
  intro x y
  rw [huw x, huw y]
  exact hw_const ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y)

/-- **Local radial Laplacian on an open set of radii**: if `φ ∈ C²(S)` for an open `S ⊆ ℝ`
containing `‖x‖`, `x ≠ 0`, then `Δ(φ ∘ ‖·‖)(x) = φ''(‖x‖) + (n − 1) φ'(‖x‖) / ‖x‖`. This is the
version of `laplacian_radial_of_contDiffOn` needed on annuli, where `φ` is only known to be `C²`
on an interval of radii. -/
theorem laplacian_radial_of_contDiffOn_isOpen {n : ℕ} {φ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hφ : ContDiffOn ℝ 2 φ S) {x : Heat.E n} (hx : x ≠ 0) (hxS : ‖x‖ ∈ S) :
    Heat.laplacian (fun y => φ ‖y‖) x =
      deriv (deriv φ) ‖x‖ + ((n : ℝ) - 1) * deriv φ ‖x‖ / ‖x‖ := by
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  have hφ'_at : ContDiffAt ℝ 1 (deriv φ) ‖x‖ :=
    (hφ.contDiffAt (hS.mem_nhds hxS)).derivWithin (by norm_num)
  have hφ'_diff_at : DifferentiableAt ℝ (deriv φ) ‖x‖ := hφ'_at.differentiableAt (by norm_num)
  set g : ℝ → ℝ := fun r => deriv φ r / r
  have hgrad_eq : gradient (fun y => φ ‖y‖) =ᶠ[𝓝 x] fun y : Heat.E n => g ‖y‖ • y := by
    have hS' : {y : Heat.E n | ‖y‖ ∈ S} ∈ 𝓝 x := (hS.preimage continuous_norm).mem_nhds hxS
    filter_upwards [IsOpen.mem_nhds isOpen_ne hx, hS'] with y hy hyS
    have hd : DifferentiableAt ℝ φ ‖y‖ :=
      (hφ.contDiffAt (hS.mem_nhds hyS)).differentiableAt (by norm_num)
    exact (hasGradientAt_comp_norm hy hd.hasDerivAt).gradient
  have hd_φ' : HasDerivAt (deriv φ) (deriv (deriv φ) ‖x‖) ‖x‖ := hφ'_diff_at.hasDerivAt
  have hg_deriv : HasDerivAt g
      ((deriv (deriv φ) ‖x‖ * ‖x‖ - deriv φ ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hd_φ'.div (hasDerivAt_id ‖x‖) hr.ne'
  have hF := hasFDerivAt_radial_field hx hg_deriv
  unfold Heat.laplacian Heat.div_field
  rw [Filter.EventuallyEq.fderiv_eq hgrad_eq, hF.fderiv, trace_radial_field_deriv]
  show g ‖x‖ * ↑n + _ = _
  simp only [show g ‖x‖ = deriv φ ‖x‖ / ‖x‖ from rfl, mul_one]
  field_simp
  ring

end Laplace
