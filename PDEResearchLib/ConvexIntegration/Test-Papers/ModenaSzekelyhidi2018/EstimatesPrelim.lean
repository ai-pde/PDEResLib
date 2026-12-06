import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.DefectEquation
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies

/-!
# Preliminaries for the estimates

* `TimeCutoff.deriv_eq_zero`: `ψ' = 0` outside the time window `(σ/2, 1 − σ/2)`; hence outside the
  window the whole step is trivial, `R₁(t) = R₀(t)` (`Setup.R₁_eq_of_notMem`).
* `eLpNorm_one_eq`: `‖f‖_{L¹(𝕋)} = ∫_𝕋 |f|` for continuous real `f`, and the componentwise bound
  `eLpNorm_apply_le` for vector-valued functions.
* `Setup.exists_lower_bound_L1`: by uniform continuity of `R₀` on `[0,1] × 𝕋`, there is `m > 0`
  with `‖R₀(t)‖_{L¹} ≥ m` whenever `|R₀,ⱼ(t,x)| ≥ ε` somewhere (i.e. whenever the cutoff `χⱼ` is
  active) — this is what makes the fixed constant `M` of estimate (26a) possible.
-/

open MeasureTheory Set Torus Filter Topology
open scoped ContDiff ENNReal

namespace ConvexIntegration

/-! ### The time cutoff has vanishing derivative outside the window -/

namespace TimeCutoff

variable {σ : ℝ} (ψ : TimeCutoff σ)

theorem continuous_deriv : Continuous (deriv ψ.ψ) :=
  ψ.smooth.continuous_deriv (by exact_mod_cast le_top)

theorem deriv_eq_zero_of_lt {t : ℝ} (ht : t < σ / 2) : deriv ψ.ψ t = 0 := by
  have hev : ψ.ψ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact ψ.eq_zero s fun h => absurd h.1 (not_lt.2 hs.le)
  rw [hev.deriv_eq, deriv_const]

theorem deriv_eq_zero_of_gt {t : ℝ} (ht : 1 - σ / 2 < t) : deriv ψ.ψ t = 0 := by
  have hev : ψ.ψ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ψ.eq_zero s fun h => absurd h.2 (not_lt.2 hs.le)
  rw [hev.deriv_eq, deriv_const]

/-- `ψ' = 0` outside `(σ/2, 1 − σ/2)` (by continuity of `ψ'` at the endpoints). -/
theorem deriv_eq_zero {t : ℝ} (ht : t ∉ Ioo (σ / 2) (1 - σ / 2)) : deriv ψ.ψ t = 0 := by
  rcases lt_trichotomy t (σ / 2) with h1 | h1 | h1
  · exact ψ.deriv_eq_zero_of_lt h1
  · subst h1
    -- limit from the left
    have hlim : Tendsto (deriv ψ.ψ) (𝓝[<] (σ / 2)) (𝓝 (deriv ψ.ψ (σ / 2))) :=
      (ψ.continuous_deriv.tendsto _).mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (deriv ψ.ψ) (𝓝[<] (σ / 2)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ψ.deriv_eq_zero_of_lt hs).symm
    exact tendsto_nhds_unique hlim hzero
  · rcases lt_trichotomy t (1 - σ / 2) with h2 | h2 | h2
    · exact absurd ⟨h1, h2⟩ ht
    · subst h2
      have hlim : Tendsto (deriv ψ.ψ) (𝓝[>] (1 - σ / 2)) (𝓝 (deriv ψ.ψ (1 - σ / 2))) :=
        (ψ.continuous_deriv.tendsto _).mono_left nhdsWithin_le_nhds
      have hzero : Tendsto (deriv ψ.ψ) (𝓝[>] (1 - σ / 2)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ψ.deriv_eq_zero_of_gt hs).symm
      exact tendsto_nhds_unique hlim hzero
    · exact ψ.deriv_eq_zero_of_gt h2

end TimeCutoff

/-! ### `L¹` norms as integrals -/

namespace Torus

variable {ι : Type*} [Fintype ι]

end Torus

namespace ModenaSzekelyhidi.Setup

variable {n : ℕ} (S : Setup n)

/-! ### Outside the time window the step is trivial -/

theorem deriv_ψ_eq_zero {t : ℝ} (ht : t ∉ Ioo (S.σ / 2) (1 - S.σ / 2)) : deriv S.ψ.ψ t = 0 :=
  S.ψ.deriv_eq_zero ht

/-- `ϑ = ψ · G` with `G` smooth periodic. -/
theorem ϑ_eq_ψ_mul (t : ℝ) (x : Fin (n + 1) → ℝ) :
    S.ϑ t x = S.ψ.ψ t * (S.η * ∑ j, spow (1 / S.p) S.ε_pos (S.R₀ t x j) * S.Θlam j x) := by
  simp only [ϑ, cΘ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem G_smooth : IsSmoothPeriodic fun t x =>
    S.η * ∑ j, spow (1 / S.p) S.ε_pos (S.R₀ t x j) * S.Θlam j x := by
  refine IsSmoothPeriodic.const_smul S.η (IsSmoothPeriodic.sum Finset.univ fun j _ => ?_)
  refine IsSmoothPeriodic.mul ?_ (S.Θlam_smooth j)
  exact { contDiff := (contDiff_spow S.ε_pos (1 / S.p)).comp (S.R₀_apply_smooth j).contDiff
          periodic := fun t => ((S.R₀_apply_smooth j).periodic t).comp' _ }

theorem dt_ϑ_eq_zero {t : ℝ} (ht : t ∉ Ioo (S.σ / 2) (1 - S.σ / 2)) (x : Fin (n + 1) → ℝ) :
    dt S.ϑ t x = 0 := by
  have hψ : IsSmoothPeriodic fun t (_ : Fin (n + 1) → ℝ) => S.ψ.ψ t :=
    IsSmoothPeriodic.ofTime S.ψ.smooth
  have h := IsSmoothPeriodic.dt_mul hψ S.G_smooth t x
  have e : S.ϑ = fun t x => S.ψ.ψ t
      * (S.η * ∑ j, spow (1 / S.p) S.ε_pos (S.R₀ t x j) * S.Θlam j x) :=
    funext fun t => funext fun x => S.ϑ_eq_ψ_mul t x
  rw [e, h]
  have hψ0 : S.ψ.ψ t = 0 := S.ψ.eq_zero t ht
  have hdψ : dt (fun t (_ : Fin (n + 1) → ℝ) => S.ψ.ψ t) t x = 0 := by
    show deriv (fun s => S.ψ.ψ s) t = 0
    exact S.deriv_ψ_eq_zero ht
  rw [hψ0, hdψ]
  ring

theorem deriv_ϑc_eq_zero {t : ℝ} (ht : t ∉ Ioo (S.σ / 2) (1 - S.σ / 2)) : deriv S.ϑc t = 0 := by
  have h : deriv S.ϑc t = -∫ y, dt S.ϑ t y ∂(vol (Fin (n + 1))) :=
    (S.ϑ_smooth.hasDerivAt_integral t).neg.deriv
  rw [h]
  simp [S.dt_ϑ_eq_zero ht]

/-- Outside the window the new defect field is the old one. -/
theorem R₁_eq_of_notMem {t : ℝ} (ht : t ∉ Ioo (S.σ / 2) (1 - S.σ / 2)) : S.R₁ t = S.R₀ t := by
  have hψ0 : S.ψ.ψ t = 0 := S.ψ.eq_zero t ht
  funext x
  have hq : ∀ j, pd j (S.q j t) = fun _ => (0 : ℝ) := fun j => by
    have : S.q j t = fun _ => 0 := by funext y; simp [q, hψ0]
    rw [this]; exact pd_const 0 j
  have hquadr : S.Rquadr t x = 0 := by
    simp only [Rquadr, hq, bilinearAntidiv_zero_fun]
    simp
  have hχ : S.Rχ t x = 0 := by simp [Rχ, hψ0]
  have hψ : S.Rψ t x = -S.R₀ t x := by simp [Rψ, hψ0]
  have hlin : S.Rlinear t x = 0 := by
    have h0 : (fun y => dt S.ϑ t y + deriv S.ϑc t) = fun _ => (0 : ℝ) := by
      funext y; simp [S.dt_ϑ_eq_zero ht, S.deriv_ϑc_eq_zero ht]
    simp [Rlinear, h0, antidiv_zero_fun, S.ϑ_eq_zero hψ0, S.w_eq_zero hψ0]
  have hcorr : S.Rcorr t x = 0 := by
    simp [Rcorr, S.ϑ_eq_zero hψ0, S.ϑc_eq_zero hψ0, S.w_eq_zero hψ0, S.wc_eq_zero hψ0]
  simp [R₁, hquadr, hχ, hψ, hlin, hcorr]

/-! ### Uniform lower bound of `‖R₀(t)‖_{L¹}` where the cutoff is active -/

/-- Uniform continuity of `R₀` on `[0,1] × [−1,2]^d`. -/
theorem exists_modulus : ∀ ε' > 0, ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : Fin (n + 1) → ℝ,
    x ∈ Icc (-1 : Fin (n + 1) → ℝ) 2 → y ∈ Icc (-1 : Fin (n + 1) → ℝ) 2 → dist x y < r →
    ‖S.R₀ t x - S.R₀ t y‖ < ε' := by
  intro ε' hε'
  have hK : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (Icc (-1 : Fin (n + 1) → ℝ) 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous S.sol.R_smooth.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r, hr, hcont⟩ := huc ε' hε'
  refine ⟨r, hr, fun t ht x y hx hy hxy => ?_⟩
  have := hcont (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩ (by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hr hxy)
  simpa [Function.uncurry, dist_eq_norm] using this

/-- The box `∏ᵢ [aᵢ, aᵢ + r)` around `x₀ ∈ [0,1)^d`, inside the cube and inside the `r`-ball. -/
theorem exists_box_subset {x₀ : Fin (n + 1) → ℝ} (hx₀ : x₀ ∈ cube (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∃ a : Fin (n + 1) → ℝ, (Set.pi univ fun i => Ico (a i) (a i + r)) ⊆ cube (Fin (n + 1)) ∧
      ∀ y ∈ Set.pi univ fun i => Ico (a i) (a i + r), dist y x₀ ≤ r := by
  refine ⟨fun i => if x₀ i + r ≤ 1 then x₀ i else x₀ i - r, ?_, ?_⟩
  · intro y hy
    rw [mem_cube_iff]
    intro i
    have hyi := hy i (mem_univ i)
    have hx := mem_cube_iff.1 hx₀ i
    simp only at hyi
    split_ifs at hyi with h
    · exact ⟨by linarith [hyi.1, hx.1], by linarith [hyi.2]⟩
    · exact ⟨by linarith [hyi.1, hx.2], by linarith [hyi.2, hx.2]⟩
  · intro y hy
    rw [dist_pi_le_iff hr.le]
    intro i
    have hyi := hy i (mem_univ i)
    simp only at hyi
    rw [Real.dist_eq, abs_le]
    split_ifs at hyi with h
    · constructor <;> linarith [hyi.1, hyi.2]
    · constructor <;> linarith [hyi.1, hyi.2]

/-- **Lower bound**: there is `m > 0` such that `‖R₀(t)‖_{L¹} ≥ m` for every `t ∈ [0,1]` at
which `|R₀,ⱼ(t,x)| ≥ ε` for some `j, x`. -/
theorem exists_lower_bound_L1 : ∃ m > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (j : Fin (n + 1))
    (x : Fin (n + 1) → ℝ), S.ε ≤ |S.R₀ t x j| →
    m ≤ (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal := by
  obtain ⟨r₀, hr₀, hmod⟩ := S.exists_modulus (S.ε / 2) (by linarith [S.ε_pos])
  set r := min r₀ (1 / 4) with hrdef
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr1 : r ≤ 1 / 4 := min_le_right _ _
  have hr2 : r ≤ r₀ := min_le_left _ _
  refine ⟨S.ε / 2 * (r / 2) ^ (n + 1), mul_pos (half_pos S.ε_pos) (pow_pos (half_pos hr) _),
    fun t ht j x hx => ?_⟩
  -- move `x` into the cube by periodicity
  set x₀ := fract x with hx₀def
  have hx₀ : x₀ ∈ cube (Fin (n + 1)) := fract_mem_cube x
  have hx₀val : |S.R₀ t x₀ j| = |S.R₀ t x j| := by
    rw [hx₀def, (S.sol.R_smooth.periodic t).apply_fract x]
  -- the box around `x₀`
  obtain ⟨a, hbox, hball⟩ := exists_box_subset hx₀ (half_pos hr) (by linarith)
  set B := Set.pi univ fun i => Ico (a i) (a i + r / 2) with hBdef
  have hBmeas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hBvol : (vol (Fin (n + 1))) B = ENNReal.ofReal ((r / 2) ^ (n + 1)) := by
    rw [vol, Measure.restrict_apply hBmeas, inter_eq_left.2 hbox, hBdef]
    have : (Set.pi univ fun i : Fin (n + 1) => Ico (a i) (a i + r / 2))
        = Set.pi univ fun i => Ico (a i) ((fun i => a i + r / 2) i) := rfl
    rw [this, Real.volume_pi_Ico]
    simp [Finset.prod_const, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ r / 2)]
  -- on the box, `|R₀,ⱼ| ≥ ε/2`
  have hlow : ∀ y ∈ B, S.ε / 2 ≤ |S.R₀ t y j| := by
    intro y hy
    have hdist : dist y x₀ < r₀ := (hball y hy).trans_lt (by linarith)
    have hyI : y ∈ Icc (-1 : Fin (n + 1) → ℝ) 2 := by
      have := mem_cube_iff.1 (hbox hy)
      exact ⟨fun i => show (-1 : ℝ) ≤ _ by linarith [(this i).1],
        fun i => show _ ≤ (2 : ℝ) by linarith [(this i).2]⟩
    have hx₀I : x₀ ∈ Icc (-1 : Fin (n + 1) → ℝ) 2 := by
      have := mem_cube_iff.1 hx₀
      exact ⟨fun i => show (-1 : ℝ) ≤ _ by linarith [(this i).1],
        fun i => show _ ≤ (2 : ℝ) by linarith [(this i).2]⟩
    have h := hmod t ht y x₀ hyI hx₀I hdist
    have hj : |S.R₀ t y j - S.R₀ t x₀ j| < S.ε / 2 :=
      lt_of_le_of_lt (by simpa using norm_le_pi_norm (S.R₀ t y - S.R₀ t x₀) j) h
    have hx' : S.ε ≤ |S.R₀ t x₀ j| := by rw [hx₀val]; exact hx
    have := abs_sub_abs_le_abs_sub (S.R₀ t x₀ j) (S.R₀ t y j)
    rw [abs_sub_comm] at this
    linarith
  -- integrate
  have hcont : Continuous fun y => S.R₀ t y j :=
    continuous_coord (S.sol.R_smooth.continuous_slice t) j
  have hint : Integrable (fun y => |S.R₀ t y j|) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous hcont.abs
  have hBreal : (vol (Fin (n + 1))).real B = (r / 2) ^ (n + 1) := by
    rw [measureReal_def, hBvol, ENNReal.toReal_ofReal (by positivity)]
  have h1 : S.ε / 2 * (r / 2) ^ (n + 1) ≤ ∫ y, |S.R₀ t y j| ∂(vol (Fin (n + 1))) := by
    calc S.ε / 2 * (r / 2) ^ (n + 1) = (vol (Fin (n + 1))).real B • (S.ε / 2) := by
          rw [hBreal, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in B, |S.R₀ t y j| ∂(vol (Fin (n + 1))) :=
          setIntegral_ge_of_const_le hBmeas (by rw [hBvol]; exact ENNReal.ofReal_ne_top) hlow
            hint.integrableOn
      _ ≤ ∫ y, |S.R₀ t y j| ∂(vol (Fin (n + 1))) :=
          setIntegral_le_integral hint (Eventually.of_forall fun y => abs_nonneg _)
  have h2 : (eLpNorm (fun y => S.R₀ t y j) 1 (vol (Fin (n + 1)))).toReal
      = ∫ y, |S.R₀ t y j| ∂(vol (Fin (n + 1))) := by
    rw [Torus.eLpNorm_one_eq hcont, ENNReal.toReal_ofReal (integral_nonneg fun y => abs_nonneg _)]
  have h3 : (eLpNorm (fun y => S.R₀ t y j) 1 (vol (Fin (n + 1)))).toReal
      ≤ (eLpNorm (S.R₀ t) 1 (vol (Fin (n + 1)))).toReal :=
    ENNReal.toReal_mono ((S.sol.R_smooth.periodic t).eLpNorm_ne_top
      (S.sol.R_smooth.continuous_slice t) 1) (Torus.eLpNorm_apply_le _ j 1)
  linarith

end ModenaSzekelyhidi.Setup

end ConvexIntegration
