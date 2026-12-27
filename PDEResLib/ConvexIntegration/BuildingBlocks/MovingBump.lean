import PDEResLib.ConvexIntegration.BuildingBlocks.MikadoIntegrals
import PDEResLib.ConvexIntegration.BuildingBlocks.MikadoDerivatives
import PDEResLib.ConvexIntegration.Transport.SpaceTime
import PDEResLib.ConvexIntegration.Torus.LpTools

/-!
# Full-dimensional concentrated bumps moving in time (Section 4.1)

The space-time Mikado functions of Modena–Sattig are built from a bump concentrated in a small
cube of side `1/μ` of the torus, dilated by `λ` and translated in time along a coordinate axis.
We realize the bump as a product of the library's one-dimensional periodized concentrations
`pbump μ φ` (`BuildingBlocks/PeriodicBump.lean`), one factor per coordinate:

  `gbump φs μ λ c x = ∏ᵢ pbump μ (φsᵢ) (λ xᵢ − cᵢ)`.

Allowing a different profile `φsᵢ` in each slot lets us express all partial derivatives:
`∂ᵢ gbump φs = λ μ · gbump (φs with φsᵢ replaced by φsᵢ')` (`pd_gbump`).

Main results:
* smoothness and periodicity (`contDiff_gbump`, `isPeriodic_gbump`, `isSmoothPeriodic_gbump`);
* derivatives in space (`pd_gbump`, `iterate_pd_gbump`) and in time along a moving shift
  (`hasDerivAt_gbump_mshift`);
* exact `L^r` integrals by the product structure (`integral_abs_gbump_rpow`,
  `integral_gbump_mul_gbump`) and the bounds `‖gbump‖_{L^r} ≤ μ^{−d/r} K^d`
  (`eLpNorm_gbump_le`), `|gbump| ≤ K^d` (`abs_gbump_le`);
* **Lemma 4.1 / (4.7)**: the bumps of different directions, moving with the same speed along
  their own axis from the shifts `ζⱼ = (j/d) eⱼ`, have disjoint supports at every time when
  `μ > 2d` (`gbump_mul_gbump_eq_zero`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

/-- A smooth one-dimensional profile supported in `(0, 1)` (no mean or `L²` normalization). -/
structure IsBumpProfile (φ : ℝ → ℝ) : Prop where
  /-- `φ` is smooth. -/
  smooth : ContDiff ℝ ∞ φ
  /-- For every `s`, if `φ s` is nonzero, then `s` belongs to `Ioo (0 : ℝ) 1`. -/
  support : ∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1

namespace IsBumpProfile

variable {φ : ℝ → ℝ}

/-- If `φ` is a bump profile, then `_root_.deriv φ` is a bump profile. -/
theorem deriv (h : IsBumpProfile φ) : IsBumpProfile (_root_.deriv φ) := by
  refine ⟨?_, ?_⟩
  · have h' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) φ := by simpa using h.smooth
    exact h'.deriv'
  · intro s hs
    have hzero : ∀ y : ℝ, (y < 0 ∨ 1 < y) → _root_.deriv φ y = 0 := by
      intro y hy
      have hev : φ =ᶠ[𝓝 y] fun _ => 0 := by
        rcases hy with hy | hy
        · filter_upwards [Iio_mem_nhds hy] with z hz
          by_contra hne
          exact absurd (h.support z hne).1 (not_lt.2 (le_of_lt hz))
        · filter_upwards [Ioi_mem_nhds hy] with z hz
          by_contra hne
          exact absurd (h.support z hne).2 (not_lt.2 hz.le)
      rw [hev.deriv_eq]
      simp
    have hcont : Continuous (_root_.deriv φ) := h.smooth.continuous_deriv (by simp)
    have hclosed : IsClosed {y | _root_.deriv φ y = 0} := isClosed_eq hcont continuous_const
    constructor
    · by_contra hle
      push Not at hle
      have hmem : s ∈ closure (Iio (0 : ℝ)) := by rw [closure_Iio]; exact hle
      exact hs ((hclosed.closure_subset_iff.2 fun y hy => hzero y (Or.inl hy)) hmem)
    · by_contra hle
      push Not at hle
      have hmem : s ∈ closure (Ioi (1 : ℝ)) := by rw [closure_Ioi]; exact hle
      exact hs ((hclosed.closure_subset_iff.2 fun y hy => hzero y (Or.inr hy)) hmem)

/-- If `φ` is a bump profile, then `_root_.deriv^[k] φ` is a bump profile. -/
theorem iterate_deriv (h : IsBumpProfile φ) (k : ℕ) : IsBumpProfile (_root_.deriv^[k] φ) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv

/-- If `φ` is a bump profile, then `φ` is continuous. -/
theorem continuous (h : IsBumpProfile φ) : Continuous φ := h.smooth.continuous

/-- A bump profile is bounded. -/
theorem exists_bound (h : IsBumpProfile φ) : ∃ K, 0 ≤ K ∧ ∀ s, |φ s| ≤ K := by
  obtain ⟨C, hC⟩ := h.continuous.bounded_above_of_compact_support
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun s hs => Ioo_subset_Icc_self (h.support s hs))
  exact ⟨max C 0, le_max_right _ _, fun s => by
    have := hC s
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)⟩

end IsBumpProfile

/-- `P.φ` is a bump profile. -/
theorem Profile.isBumpProfile (P : Profile) : IsBumpProfile P.φ := ⟨P.smooth, P.support_subset⟩

variable {d : ℕ}

/-- The product bump `x ↦ ∏ᵢ pbump μ (φsᵢ) (λ xᵢ − cᵢ)`. -/
noncomputable def gbump (φs : Fin d → ℝ → ℝ) (μ lam : ℝ) (c : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, pbump μ (φs i) (lam * x i - c i)

/-- The shift of the `j`-th bump at time `t` for speed `κ`: `(κ t + j/d) eⱼ`. -/
noncomputable def mshift (κ t : ℝ) (j : Fin d) : Fin d → ℝ :=
  fun i => if i = j then κ * t + (j : ℝ) / d else 0

section helpers

variable {φ ψ : ℝ → ℝ} {μ : ℝ}

/-- Assume `φ` is a bump profile, `2 ≤ μ`, and the derivative of `g` at `t` is `g'`. Then the
derivative of `fun s => pbump μ φ (g s)` at `t` is `μ * pbump μ (deriv φ) (g t) * g'`. -/
private lemma hasDerivAt_pbump_comp (hφ : IsBumpProfile φ) (hμ : 2 ≤ μ) {g : ℝ → ℝ}
    {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => pbump μ φ (g s)) (μ * pbump μ (deriv φ) (g t) * g') t := by
  have hd : HasDerivAt (pbump μ φ) (deriv (pbump μ φ) (g t)) (g t) :=
    ((pbump.contDiff hφ.smooth hφ.support hμ).differentiable (by simp) _).hasDerivAt
  rw [pbump.deriv_eq hφ.smooth hφ.support hμ] at hd
  exact hd.comp t hg

/-- `gbump ψs μ lam c x` equals `pbump μ (ψs i) (lam * x i - c i) * ∏ k ∈ Finset.univ.erase i,
pbump μ (ψs k) (lam * x k - c k)`. -/
private lemma gbump_eq_mul_prod_erase (ψs : Fin d → ℝ → ℝ) (μ lam : ℝ) (c x : Fin d → ℝ)
    (i : Fin d) :
    gbump ψs μ lam c x = pbump μ (ψs i) (lam * x i - c i)
      * ∏ k ∈ Finset.univ.erase i, pbump μ (ψs k) (lam * x k - c k) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

/-- `gbump (Function.update φs i ψ) μ lam c x` equals `pbump μ ψ (lam * x i - c i) * ∏ k ∈
Finset.univ.erase i, pbump μ (φs k) (lam * x k - c k)`. -/
private lemma gbump_update (φs : Fin d → ℝ → ℝ) (ψ : ℝ → ℝ) (μ lam : ℝ) (c x : Fin d → ℝ)
    (i : Fin d) :
    gbump (Function.update φs i ψ) μ lam c x = pbump μ ψ (lam * x i - c i)
      * ∏ k ∈ Finset.univ.erase i, pbump μ (φs k) (lam * x k - c k) := by
  rw [gbump_eq_mul_prod_erase _ _ _ _ _ i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- `∫₀¹ h(λ t − c) dt = ∫₀¹ h` for continuous `1`-periodic `h` and `λ ∈ ℕ`, `λ ≠ 0`. -/
private lemma integral_Ico_comp_mul_sub {h : ℝ → ℝ} (hc : Continuous h)
    (hper : Function.Periodic h 1) {lam : ℕ} (hlam : lam ≠ 0) (c : ℝ) :
    ∫ t in Ico (0 : ℝ) 1, h (lam * t - c) = ∫ t in Ico (0 : ℝ) 1, h t := by
  rw [integral_Ico_eq_integral_Icc, integral_Ico_eq_integral_Icc,
    setIntegral_Icc_eq_intervalIntegral, setIntegral_Icc_eq_intervalIntegral]
  have hlam0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hlam
  rw [intervalIntegral.integral_comp_mul_sub h hlam0 c]
  have h1 := hper.intervalIntegral_add_zsmul_eq (lam : ℤ) (-c)
    (fun _ _ => hc.intervalIntegrable _ _)
  have h2 := hper.intervalIntegral_add_eq (-c) 0
  rw [show (lam : ℝ) * 0 - c = -c by ring,
    show (lam : ℝ) * 1 - c = -c + (lam : ℤ) • (1 : ℝ) by simp; ring, h1, h2, zero_add,
    smul_eq_mul, zsmul_eq_mul]
  push_cast
  field_simp

/-- `∫₀¹ F(μ t) dt = μ⁻¹ ∫ F` for `F` supported in `(0,1)`, `μ ≥ 1`. -/
private lemma integral_Ico_comp_mul {F : ℝ → ℝ} (hF : ∀ s, F s ≠ 0 → s ∈ Ioo (0 : ℝ) 1)
    (hμ : 1 ≤ μ) : ∫ t in Ico (0 : ℝ) 1, F (μ * t) = μ⁻¹ * ∫ s, F s := by
  have hμ0 : 0 < μ := by linarith
  rw [integral_Ico_eq_integral_Icc, setIntegral_Icc_eq_intervalIntegral,
    intervalIntegral.integral_comp_mul_left F hμ0.ne', mul_zero, mul_one, smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le hμ0.le]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
  by_contra h
  have h' := hF _ h
  exact hs ⟨h'.1, h'.2.le.trans hμ⟩

/-- Assume `φ` is a bump profile, `ψ` is a bump profile, `2 ≤ μ`, the uncurried form of `H` is
continuous, `∀ b, H 0 b = 0`, and `lam ≠ 0`. Then `∫ t in Ico (0 : ℝ) 1, H (pbump μ φ (lam * t -
c)) (pbump μ ψ (lam * t - c))` equals `μ⁻¹ * ∫ s, H (φ s) (ψ s)`. -/
private lemma integral_Ico_pbump2 (hφ : IsBumpProfile φ) (hψ : IsBumpProfile ψ) (hμ : 2 ≤ μ)
    {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) (hH0 : ∀ b, H 0 b = 0) {lam : ℕ}
    (hlam : lam ≠ 0) (c : ℝ) :
    ∫ t in Ico (0 : ℝ) 1, H (pbump μ φ (lam * t - c)) (pbump μ ψ (lam * t - c))
      = μ⁻¹ * ∫ s, H (φ s) (ψ s) := by
  have hcont : Continuous fun t => H (pbump μ φ t) (pbump μ ψ t) :=
    hH.comp ((pbump.continuous hφ.smooth hφ.support hμ).prodMk
      (pbump.continuous hψ.smooth hψ.support hμ))
  have hper : Function.Periodic (fun t => H (pbump μ φ t) (pbump μ ψ t)) 1 := fun t => by
    show H (pbump μ φ (t + 1)) (pbump μ ψ (t + 1)) = _
    rw [pbump.periodic, pbump.periodic]
  rw [integral_Ico_comp_mul_sub (h := fun t => H (pbump μ φ t) (pbump μ ψ t)) hcont hper hlam c]
  have : ∫ t in Ico (0 : ℝ) 1, H (pbump μ φ t) (pbump μ ψ t)
      = ∫ t in Ico (0 : ℝ) 1, H (φ (μ * t)) (ψ (μ * t)) :=
    setIntegral_congr_fun measurableSet_Ico fun t ht => by
      simp only [pbump.apply_of_mem_Ico ht]
  rw [this]
  refine integral_Ico_comp_mul (F := fun s => H (φ s) (ψ s)) (fun s hs => ?_) (by linarith)
  apply hφ.support s
  intro h0
  apply hs
  simp only [h0, hH0]

/-- Assume `Int.fract (a - (u + p)) < ε`, `Int.fract a < ε`, `Int.fract b < ε`, and `Int.fract (b
- (u + q)) < ε`. Then there exists `n : ℤ` such that the absolute value of `q - p - n` is strictly
less than `2 * ε`. -/
private lemma fract_four {a b u p q ε : ℝ} (h1 : Int.fract (a - (u + p)) < ε)
    (h2 : Int.fract a < ε) (h3 : Int.fract b < ε) (h4 : Int.fract (b - (u + q)) < ε) :
    ∃ n : ℤ, |q - p - n| < 2 * ε := by
  refine ⟨⌊a - (u + p)⌋ - ⌊a⌋ - ⌊b - (u + q)⌋ + ⌊b⌋, ?_⟩
  have g1 := Int.fract_nonneg (a - (u + p))
  have g2 := Int.fract_nonneg a
  have g3 := Int.fract_nonneg b
  have g4 := Int.fract_nonneg (b - (u + q))
  unfold Int.fract at h1 h2 h3 h4 g1 g2 g3 g4
  rw [abs_lt]
  push_cast
  constructor <;> linarith

/-- Two distinct shifts `i/d ≠ j/d` do not differ by less than `2/μ` modulo `1` when `μ > 2d`. -/
private lemma near_int_contra {i j : Fin d} (hij : i ≠ j) (hμ : 2 * (d : ℝ) < μ) (n : ℤ)
    (h : |((j : ℝ) - i) / d - n| < 2 * μ⁻¹) : False := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos i
  have hμ0 : 0 < μ := by linarith
  have hμinv : 2 * μ⁻¹ < 1 / d := by
    rw [lt_div_iff₀ hd]
    have : 2 * μ⁻¹ * d = (2 * d) / μ := by field_simp
    rw [this, div_lt_one hμ0]
    exact hμ
  set q : ℤ := (j : ℤ) - i - n * d with hq
  have hqd : ((j : ℝ) - i) / d - n = (q : ℝ) / d := by
    rw [hq]; push_cast; field_simp
  have hq0 : q ≠ 0 := by
    intro h0
    have h0' : (j : ℤ) - i = n * d := by linear_combination h0
    have hk : (j : ℤ) < d := by exact_mod_cast j.2
    have hj : (i : ℤ) < d := by exact_mod_cast i.2
    have hk0 : (0 : ℤ) ≤ j := by positivity
    have hj0 : (0 : ℤ) ≤ i := by positivity
    have hd' : (0 : ℤ) < d := by exact_mod_cast Fin.pos i
    rcases lt_trichotomy n 0 with hn' | hn' | hn'
    · nlinarith
    · rw [hn', zero_mul] at h0'
      exact hij (Fin.ext (by omega))
    · nlinarith
  have hqabs : (1 : ℝ) ≤ |(q : ℝ)| := by
    have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
    exact_mod_cast this
  rw [hqd, abs_div, abs_of_pos hd] at h
  have : (1 : ℝ) / d ≤ |(q : ℝ)| / d := by gcongr
  linarith

end helpers

section gbump

variable {φs φs' : Fin d → ℝ → ℝ} {μ : ℝ}

/-- If `∀ i, IsBumpProfile (φs i)` and `2 ≤ μ`, then `gbump φs μ lam c` is smooth. -/
theorem contDiff_gbump (hφ : ∀ i, IsBumpProfile (φs i)) (hμ : 2 ≤ μ) (lam : ℝ)
    (c : Fin d → ℝ) : ContDiff ℝ ∞ (gbump φs μ lam c) := by
  show ContDiff ℝ ∞ (fun x : Fin d → ℝ => ∏ i, pbump μ (φs i) (lam * x i - c i))
  exact contDiff_prod fun i _ => (pbump.contDiff (hφ i).smooth (hφ i).support hμ).comp
    ((contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) i)).sub contDiff_const)

/-- `gbump φs μ lam c` is periodic. -/
theorem isPeriodic_gbump (lam : ℕ) (c : Fin d → ℝ) : IsPeriodic (gbump φs μ lam c) := by
  intro m x
  unfold gbump
  refine Finset.prod_congr rfl fun i _ => ?_
  have := (pbump.periodic μ (φs i)).int_mul ((lam : ℤ) * m i) ((lam : ℝ) * x i - c i)
  simp only [Pi.add_apply, latticePt_apply]
  rw [← this]
  congr 1
  push_cast
  ring

/-- Joint smoothness in `(t, x)` for a smoothly moving shift. -/
theorem isSmoothPeriodic_gbump (hφ : ∀ i, IsBumpProfile (φs i)) (hμ : 2 ≤ μ) (lam : ℕ)
    {c : ℝ → Fin d → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsSmoothPeriodic fun t x => gbump φs μ lam (c t) x := by
  refine ⟨?_, fun t => isPeriodic_gbump lam (c t)⟩
  show ContDiff ℝ ∞
    (fun p : ℝ × (Fin d → ℝ) => ∏ i, pbump μ (φs i) ((lam : ℝ) * p.2 i - c p.1 i))
  exact contDiff_prod fun i _ => (pbump.contDiff (hφ i).smooth (hφ i).support hμ).comp
    ((contDiff_const.mul ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd)).sub
      ((contDiff_apply ℝ (fun _ => ℝ) i).comp (hc.comp contDiff_fst)))

/-- The map `fun t => mshift κ t j` is smooth. -/
theorem contDiff_mshift (κ : ℝ) (j : Fin d) : ContDiff ℝ ∞ fun t => mshift κ t j := by
  refine contDiff_pi.2 fun i => ?_
  unfold mshift
  split_ifs
  · exact (contDiff_const.mul contDiff_id).add contDiff_const
  · exact contDiff_const

/-- `∂ᵢ gbump φs = λ μ · gbump (φs with slot i differentiated)`. -/
theorem pd_gbump (hφ : ∀ i, IsBumpProfile (φs i)) (hμ : 2 ≤ μ) (lam : ℝ) (c : Fin d → ℝ)
    (i : Fin d) :
    pd i (gbump φs μ lam c)
      = fun x => lam * μ * gbump (Function.update φs i (deriv (φs i))) μ lam c x := by
  funext x
  have hg : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      DifferentiableAt ℝ (fun x : Fin d → ℝ => pbump μ (φs k) (lam * x k - c k)) x := fun k _ =>
    ((pbump.contDiff (hφ k).smooth (hφ k).support hμ).comp
      ((contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) k)).sub contDiff_const)).differentiable
      (by simp) x
  show fderiv ℝ (fun x => ∏ k, pbump μ (φs k) (lam * x k - c k)) x (Pi.single i 1) = _
  rw [fderiv_finsetProd hg]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hfd : ∀ k, fderiv ℝ (fun x : Fin d → ℝ => pbump μ (φs k) (lam * x k - c k)) x
      (Pi.single i 1) = if k = i then lam * μ * pbump μ (deriv (φs k)) (lam * x k - c k)
        else 0 := by
    intro k
    have hin : HasDerivAt (fun t => lam * t - c k) lam (x k) := by
      simpa using ((hasDerivAt_id (x k)).const_mul lam).sub_const (c k)
    have h1 := hasDerivAt_pbump_comp (hφ k) hμ hin
    have h2 : HasFDerivAt (fun x : Fin d → ℝ => x k)
        (ContinuousLinearMap.proj k : (Fin d → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply k x
    have := (h1.comp_hasFDerivAt x h2).fderiv
    rw [show (fun x : Fin d → ℝ => pbump μ (φs k) (lam * x k - c k))
      = (fun t => pbump μ (φs k) (lam * t - c k)) ∘ fun x => x k from rfl, this]
    by_cases hki : k = i
    · subst hki
      simp
      ring
    · simp [hki]
  simp_rw [hfd, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, if_true]
  rw [gbump_update]
  ring

/-- `∂ᵢ^k gbump φs = (λ μ)^k · gbump (φs with slot i differentiated k times)`. -/
theorem iterate_pd_gbump (hφ : ∀ i, IsBumpProfile (φs i)) (hμ : 2 ≤ μ) (lam : ℝ)
    (c : Fin d → ℝ) (i : Fin d) (k : ℕ) :
    (pd i)^[k] (gbump φs μ lam c)
      = fun x => (lam * μ) ^ k * gbump (Function.update φs i (deriv^[k] (φs i))) μ lam c x := by
  induction k with
  | zero =>
    funext x
    simp [Function.update_eq_self]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hφk : ∀ j, IsBumpProfile (Function.update φs i (deriv^[k] (φs i)) j) := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact (hφ j).iterate_deriv k
      · rw [Function.update_of_ne hj]
        exact hφ j
    have hdiff := (contDiff_gbump hφk hμ lam c).differentiable (by simp)
    have := pd_const_smul hdiff ((lam * μ) ^ k) i
    rw [show (fun x => (lam * μ) ^ k * gbump (Function.update φs i (deriv^[k] (φs i))) μ lam c x)
      = (lam * μ) ^ k • gbump (Function.update φs i (deriv^[k] (φs i))) μ lam c from rfl, this,
      pd_gbump hφk hμ lam c i]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Function.update_self, Function.update_idem,
      Function.iterate_succ_apply']
    ring

/-- Time derivative along the moving shift `mshift κ t j`. -/
theorem hasDerivAt_gbump_mshift (hφ : ∀ i, IsBumpProfile (φs i)) (hμ : 2 ≤ μ) (lam κ : ℝ)
    (j : Fin d) (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => gbump φs μ lam (mshift κ s j) x)
      (-(κ * μ) * gbump (Function.update φs j (deriv (φs j))) μ lam (mshift κ t j) x) t := by
  set C := ∏ k ∈ Finset.univ.erase j, pbump μ (φs k) (lam * x k) with hCdef
  have hC : ∀ s, ∏ k ∈ Finset.univ.erase j, pbump μ (φs k) (lam * x k - mshift κ s j k) = C :=
    fun s => Finset.prod_congr rfl fun k hk => by
      simp [mshift, Finset.ne_of_mem_erase hk]
  have hj : ∀ s, mshift κ s j j = κ * s + (j : ℝ) / d := fun s => by simp [mshift]
  have hfun : (fun s => gbump φs μ lam (mshift κ s j) x)
      = fun s => pbump μ (φs j) (lam * x j - (κ * s + (j : ℝ) / d)) * C := by
    funext s
    rw [gbump_eq_mul_prod_erase _ _ _ _ _ j, hC, hj]
  rw [hfun, gbump_update, hC, hj]
  have hin : HasDerivAt (fun s => lam * x j - (κ * s + (j : ℝ) / d)) (-κ) t := by
    simpa using (((hasDerivAt_id t).const_mul κ).add_const ((j : ℝ) / d)).const_sub (lam * x j)
  refine ((hasDerivAt_pbump_comp (hφ j) hμ hin).mul_const C).congr_deriv ?_
  ring

/-- `∫_𝕋 |gbump|^r = ∏ᵢ μ⁻¹ ∫_ℝ |φsᵢ|^r` (product structure; `λ ∈ ℕ`, any shift). -/
theorem integral_abs_gbump_rpow (hφ : ∀ i, IsBumpProfile (φs i)) (hμ : 2 ≤ μ) {lam : ℕ}
    (hlam : lam ≠ 0) (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x, |gbump φs μ lam c x| ^ r ∂(vol (Fin d)) = ∏ i, (μ⁻¹ * ∫ s, |φs i s| ^ r) := by
  have hprod : ∀ x : Fin d → ℝ, |gbump φs μ lam c x| ^ r
      = ∏ i, |pbump μ (φs i) ((lam : ℝ) * x i - c i)| ^ r := by
    intro x
    rw [gbump, Finset.abs_prod, Real.finsetProd_rpow _ _ fun i _ => abs_nonneg _]
  simp_rw [hprod]
  rw [integral_cube_prod (fun i t => |pbump μ (φs i) ((lam : ℝ) * t - c i)| ^ r)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact integral_Ico_pbump2 (hφ i) (hφ i) hμ (H := fun a _ => |a| ^ r)
    ((continuous_abs.comp continuous_fst).rpow_const fun _ => Or.inr hr.le)
    (fun _ => by simp [Real.zero_rpow hr.ne']) hlam (c i)

/-- `∫_𝕋 gbump φs · gbump φs' = ∏ᵢ μ⁻¹ ∫_ℝ φsᵢ φs'ᵢ` (same dilation and shift). -/
theorem integral_gbump_mul_gbump (hφ : ∀ i, IsBumpProfile (φs i))
    (hφ' : ∀ i, IsBumpProfile (φs' i)) (hμ : 2 ≤ μ) {lam : ℕ} (hlam : lam ≠ 0) (c : Fin d → ℝ) :
    ∫ x, gbump φs μ lam c x * gbump φs' μ lam c x ∂(vol (Fin d))
      = ∏ i, (μ⁻¹ * ∫ s, φs i s * φs' i s) := by
  have hprod : ∀ x : Fin d → ℝ, gbump φs μ lam c x * gbump φs' μ lam c x
      = ∏ i, (pbump μ (φs i) ((lam : ℝ) * x i - c i) * pbump μ (φs' i) ((lam : ℝ) * x i - c i)) := by
    intro x
    rw [gbump, gbump, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [integral_cube_prod (fun i t =>
    pbump μ (φs i) ((lam : ℝ) * t - c i) * pbump μ (φs' i) ((lam : ℝ) * t - c i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact integral_Ico_pbump2 (hφ i) (hφ' i) hμ (H := fun a b => a * b)
    (continuous_fst.mul continuous_snd) (fun _ => by simp) hlam (c i)

/-- If `∀ i s, |φs i s| ≤ K`, then the absolute value of `gbump φs μ lam c x` is bounded above by
`K ^ d`. -/
theorem abs_gbump_le {K : ℝ} (hK : ∀ i s, |φs i s| ≤ K) (lam : ℝ) (c : Fin d → ℝ)
    (x : Fin d → ℝ) : |gbump φs μ lam c x| ≤ K ^ d := by
  rw [gbump, Finset.abs_prod]
  calc ∏ i, |pbump μ (φs i) (lam * x i - c i)| ≤ ∏ _i : Fin d, K :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => by unfold pbump; exact hK i _)
    _ = K ^ d := by simp [Finset.prod_const]

/-- `‖gbump‖_{L^r} ≤ μ^{−d/r} K^d` when `|φsᵢ| ≤ K`. -/
theorem eLpNorm_gbump_le (hφ : ∀ i, IsBumpProfile (φs i)) (hμ : 2 ≤ μ) {lam : ℕ}
    (hlam : lam ≠ 0) (c : Fin d → ℝ) {r : ℝ} (hr : 1 ≤ r) {K : ℝ} (hK : ∀ i s, |φs i s| ≤ K) :
    eLpNorm (gbump φs μ lam c) (ENNReal.ofReal r) (vol (Fin d))
      ≤ ENNReal.ofReal (μ ^ (-((d : ℝ) / r)) * K ^ d) := by
  have hμ0 : 0 < μ := by linarith
  have hr0 : 0 < r := by linarith
  have hcont : Continuous (gbump φs μ lam c) := (contDiff_gbump hφ hμ lam c).continuous
  rw [eLpNorm_ofReal_eq hcont hr, integral_abs_gbump_rpow hφ hμ hlam c hr0]
  have hI : ∀ i, ∫ s, |φs i s| ^ r ≤ K ^ r := by
    intro i
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK i 0)
    have heq : ∫ s in Ioo (0 : ℝ) 1, |φs i s| ^ r = ∫ s, |φs i s| ^ r := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
      have : φs i s = 0 := by
        by_contra h
        exact hs ((hφ i).support s h)
      simp [this, Real.zero_rpow hr0.ne']
    rw [← heq]
    have := norm_setIntegral_le_of_norm_le_const (s := Ioo (0 : ℝ) 1) (μ := volume)
      (f := fun s => |φs i s| ^ r) (C := K ^ r) (by simp) (fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hK i s) hr0.le)
    simp only [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one,
      mul_one] at this
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
  have hfac0 : ∀ i, 0 ≤ μ⁻¹ * ∫ s, |φs i s| ^ r := fun i =>
    mul_nonneg (inv_nonneg.2 hμ0.le) (integral_nonneg fun s => Real.rpow_nonneg (abs_nonneg _) _)
  have hX : ∏ i, (μ⁻¹ * ∫ s, |φs i s| ^ r) ≤ (μ⁻¹ * K ^ r) ^ d := by
    calc ∏ i, (μ⁻¹ * ∫ s, |φs i s| ^ r) ≤ ∏ _i : Fin d, (μ⁻¹ * K ^ r) :=
          Finset.prod_le_prod₀ (fun i _ => hfac0 i)
            (fun i _ => mul_le_mul_of_nonneg_left (hI i) (inv_nonneg.2 hμ0.le))
      _ = (μ⁻¹ * K ^ r) ^ d := by simp [Finset.prod_const]
  have hX0 : 0 ≤ ∏ i, (μ⁻¹ * ∫ s, |φs i s| ^ r) := Finset.prod_nonneg fun i _ => hfac0 i
  calc ENNReal.ofReal (∏ i, (μ⁻¹ * ∫ s, |φs i s| ^ r)) ^ (1 / r)
      ≤ ENNReal.ofReal ((μ⁻¹ * K ^ r) ^ d) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hX) (by positivity)
    _ = ENNReal.ofReal (((μ⁻¹ * K ^ r) ^ d) ^ (1 / r)) :=
        ENNReal.ofReal_rpow_of_nonneg (hX0.trans hX) (by positivity)
    _ = ENNReal.ofReal (μ ^ (-((d : ℝ) / r)) * K ^ d) := by
        congr 1
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd
          simp
        · have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ⟨0, hd⟩ 0)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (inv_nonneg.2 hμ0.le)
            (Real.rpow_nonneg hK0 _)), Real.mul_rpow (inv_nonneg.2 hμ0.le) (Real.rpow_nonneg hK0 _),
            ← Real.rpow_mul hK0, Real.inv_rpow hμ0.le, ← Real.rpow_neg hμ0.le,
            ← Real.rpow_natCast K d]
          congr 1 <;> congr 1 <;> field_simp

/-- **Lemma 4.1 and (4.7)**: bumps of different directions moving along their own axes with the
same speed have disjoint supports at every time, for `μ > 2d`. -/
theorem gbump_mul_gbump_eq_zero (hφ : ∀ i, IsBumpProfile (φs i))
    (hφ' : ∀ i, IsBumpProfile (φs' i)) (hμ : 2 * (d : ℝ) < μ) (lam κ t : ℝ) {i j : Fin d}
    (hij : i ≠ j) (x : Fin d → ℝ) :
    gbump φs μ lam (mshift κ t i) x * gbump φs' μ lam (mshift κ t j) x = 0 := by
  have hμ0 : 0 < μ := by
    have : (0 : ℝ) ≤ 2 * d := by positivity
    linarith
  by_contra hne
  have hA := left_ne_zero_of_mul hne
  have hB := right_ne_zero_of_mul hne
  have f : ∀ ψs : Fin d → ℝ → ℝ, (∀ k, IsBumpProfile (ψs k)) → ∀ c : Fin d → ℝ,
      gbump ψs μ lam c x ≠ 0 → ∀ k, Int.fract (lam * x k - c k) < μ⁻¹ := fun ψs hψ c hc k =>
    pbump.fract_lt_of_ne_zero (hψ k).support hμ0 (Finset.prod_ne_zero_iff.1 hc k (Finset.mem_univ k))
  have e1 := f φs hφ _ hA i
  have e2 := f φs hφ _ hA j
  have e3 := f φs' hφ' _ hB i
  have e4 := f φs' hφ' _ hB j
  simp only [mshift, if_neg hij, if_neg hij.symm, sub_zero] at e1 e2 e3 e4
  obtain ⟨n, hn⟩ := fract_four e1 e3 e2 e4
  rw [← sub_div] at hn
  exact near_int_contra hij hμ n hn

end gbump

end ConvexIntegration
