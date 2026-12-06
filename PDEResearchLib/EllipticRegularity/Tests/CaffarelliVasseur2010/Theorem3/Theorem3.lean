import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Equation
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem1.Theorem1
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Theorem2
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem3.Thm3Cordoba
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem3.Thm3BMO
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem3.Thm3Local
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem3.Thm3Patch

/-!
# Caffarelli–Vasseur: Corollary 4 and Theorem 3 (the quasi-geostrophic equation)

* `cordobaCordoba` — **Córdoba–Córdoba's pointwise inequality**: for convex `C²` `φ` and `C²` `f`
  with bounded derivatives up to order two, `Λ(φ ∘ f) ≤ φ'(f) Λf`. Used in the proof of Corollary 4
  to derive the level-set energy inequalities for smooth solutions (`∂ₜθ_k + u·∇θ_k ≤ −Λθ_k`); for the
  weak solutions of Appendix C they come from the approximation instead.
* `corollary4` — for `u = A R θ` and `θ`, `−θ` satisfying the level-set energy inequalities:
  `|θ(T)| ≤ C* ‖θ(0)‖₂ / T^{N/2}` and `‖u(T)‖_{BMO} ≤ C* ‖θ(0)‖₂ / T^{N/2}` (Theorem 1 and Riesz
  transforms `L^∞ → BMO`).
* `theorem3` — **Hölder regularity for the quasi-geostrophic equation**: for antisymmetric `A`, `θ`
  satisfying the level-set energy inequalities and the localized truncated energy inequalities with
  drift `u` at every centre and scale (`θ` and `−θ`) is Hölder continuous on `[t₀, ∞) × ℝᴺ` for
  every `t₀ > 0` (Theorem 1, Riesz `L^∞ → BMO`, scaling, Theorem 2).

The paper's Theorem 3 assumes `θ` solves (2)–(3); its proof uses only the energy inequalities, which
is what we assume (the weak solutions of Appendix C satisfy them).
-/

open MeasureTheory

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Córdoba–Córdoba**: `Λ(φ ∘ f) ≤ φ'(f) Λf` for convex `C²` `φ`. -/
theorem cordobaCordoba {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hφ2 : ContDiff ℝ 2 φ)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ} (hf0 : ∀ x, |f x| ≤ B)
    (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (hf2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) (x : E) :
    fracLap (φ ∘ f) x ≤ deriv φ (f x) * fracLap f x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- `ℝ⁰` is a point: both sides vanish
    have h0 : ∀ g : EuclideanSpace ℝ (Fin 0) → ℝ, fracLap g x = 0 := fun g =>
      mul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun y => by
        simp [Subsingleton.elim y 0]))
    rw [h0, h0, mul_zero]
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hφd : Differentiable ℝ φ := hφ2.differentiable (by norm_num)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf0 x)
  -- `φ'` is `L`-Lipschitz on `[−B, B]`, the range of `f`
  obtain ⟨hφ'd, hφ''c⟩ :=
    contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := 1)).mp hφ2).2.2
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ''c.continuousOn (s := Set.Icc (-B) B))
  have hmem : ∀ z, f z ∈ Set.Icc (-B) B := fun z => abs_le.mp (hf0 z)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ (hmem x))
  have hLip : ∀ z, |deriv φ (f z) - deriv φ (f x)| ≤ L * |f z - f x| := fun z => by
    simpa only [Real.norm_eq_abs] using (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hφ'd s) hL (hmem x) (hmem z)
  -- the convexity remainder `r(z) = φ(f z) − φ(f x) − φ'(f x)(f z − f x)`
  have hr : ∀ z, 0 ≤ φ (f z) - φ (f x) - deriv φ (f x) * (f z - f x) ∧
      φ (f z) - φ (f x) - deriv φ (f x) * (f z - f x) ≤ L * (f z - f x) ^ 2 := fun z => by
    obtain ⟨h1, h2⟩ := thm3_convex_remainder hφ hφd (f x) (f z)
    refine ⟨h1, h2.trans ?_⟩
    calc (deriv φ (f z) - deriv φ (f x)) * (f z - f x)
        ≤ |deriv φ (f z) - deriv φ (f x)| * |f z - f x| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ L * |f z - f x| * |f z - f x| := by gcongr; exact hLip z
      _ = L * (f z - f x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hsq : ∀ y, (f (x + y) - f x) ^ 2 ≤ B ^ 2 * ‖y‖ ^ 2 ∧ (f (x + y) - f x) ^ 2 ≤ 4 * B ^ 2 ∧
      (f (x - y) - f x) ^ 2 ≤ B ^ 2 * ‖y‖ ^ 2 ∧ (f (x - y) - f x) ^ 2 ≤ 4 * B ^ 2 := fun y => by
    have h1 := thm3_abs_sub_le hfd hf1 (x + y) x
    have h2 := thm3_abs_sub_le hfd hf1 (x - y) x
    rw [add_sub_cancel_left] at h1
    rw [sub_sub_cancel_left, norm_neg] at h2
    have h3 : |f (x + y) - f x| ≤ 2 * B := by
      linarith [abs_sub (f (x + y)) (f x), hf0 (x + y), hf0 x]
    have h4 : |f (x - y) - f x| ≤ 2 * B := by
      linarith [abs_sub (f (x - y)) (f x), hf0 (x - y), hf0 x]
    have h5 := abs_nonneg (f (x + y) - f x)
    have h6 := abs_nonneg (f (x - y) - f x)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← sq_abs] <;> nlinarith [norm_nonneg y]
  set K : E → ℝ := fun y => ‖y‖ ^ (-((N : ℝ) + 1)) with hK
  have hK0 : ∀ y, 0 ≤ K y := fun y => Real.rpow_nonneg (norm_nonneg _) _
  set D : E → ℝ := fun y => 2 * f x - f (x + y) - f (x - y) with hD
  set R : E → ℝ := fun y => (φ (f (x + y)) - φ (f x) - deriv φ (f x) * (f (x + y) - f x)) +
    (φ (f (x - y)) - φ (f x) - deriv φ (f x) * (f (x - y) - f x)) with hR
  have hR0 : ∀ y, 0 ≤ R y := fun y => add_nonneg (hr _).1 (hr _).1
  have hcont : Continuous fun y => f (x + y) := hf.continuous.comp (continuous_const_add x)
  have hcont' : Continuous fun y => f (x - y) := hf.continuous.comp (continuous_sub_left x)
  -- both integrands are integrable
  have hDK : Integrable fun y => D y * K y := by
    refine thm3_integrable_mul_kernel hN (A := 4 * B)
      ((continuous_const.sub hcont).sub hcont').aestronglyMeasurable (fun y => ?_) (fun y => ?_)
    · have := thm3_abs_secondDiff_le hfd hB (thm3_fderiv_lipschitz hf hf2) x y
      nlinarith [norm_nonneg y]
    · have := hf0 x; have := hf0 (x + y); have := hf0 (x - y)
      simp only [hD, abs_le] at *; constructor <;> linarith
  have hRK : Integrable fun y => R y * K y := by
    refine thm3_integrable_mul_kernel hN (A := 8 * L * B ^ 2)
      (by fun_prop) (fun y => ?_) (fun y => ?_)
    all_goals
      obtain ⟨h1, h2, h3, h4⟩ := hsq y
      have := hr (x + y); have := hr (x - y)
      rw [abs_of_nonneg (hR0 y)]
      simp only [hR]
    · nlinarith [mul_le_mul_of_nonneg_left h1 hL0, mul_le_mul_of_nonneg_left h3 hL0,
        norm_nonneg y, sq_nonneg B]
    · nlinarith [mul_le_mul_of_nonneg_left h2 hL0, mul_le_mul_of_nonneg_left h4 hL0]
  -- `2φ(f x) − φ(f(x+y)) − φ(f(x−y)) = φ'(f x) D(y) − R(y)`, and `R ≥ 0`
  have hI : (∫ y, (2 * (φ ∘ f) x - (φ ∘ f) (x + y) - (φ ∘ f) (x - y)) * K y) =
      deriv φ (f x) * (∫ y, D y * K y) - ∫ y, R y * K y := by
    rw [← integral_const_mul, ← integral_sub (hDK.const_mul _) hRK]
    congr 1; funext y; simp only [Function.comp, hD, hR]; ring
  have hJ : 0 ≤ ∫ y, R y * K y := integral_nonneg fun y => mul_nonneg (hR0 y) (hK0 y)
  have hc : 0 ≤ lapConst N / 2 := div_nonneg (div_nonneg
    (Real.Gamma_pos_of_pos (by positivity)).le (Real.rpow_nonneg Real.pi_pos.le _)) two_pos.le
  calc fracLap (φ ∘ f) x = deriv φ (f x) * (lapConst N / 2 * ∫ y, D y * K y) -
        lapConst N / 2 * ∫ y, R y * K y := by rw [fracLap, hI]; ring
    _ ≤ deriv φ (f x) * fracLap f x := sub_le_self _ (mul_nonneg hc hJ)

variable (N) in
/-- **Corollary 4** (Caffarelli–Vasseur): decay of `θ` in `L^∞` and of `u` in BMO. -/
theorem corollary4 (hN : 0 < N) {c : ℝ} (hc : 0 < c) (A : Matrix (Fin N) (Fin N) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ → E → ℝ) (u : ℝ → E → E),
      Measurable (Function.uncurry θ) → IsQGVelocity A θ u →
      LevelSetEnergy c θ → LevelSetEnergy c (fun t x => -θ t x) →
      ∀ T : ℝ, 0 < T →
        (∀ᵐ x, ENNReal.ofReal |θ T x| ≤
          ENNReal.ofReal (C * T ^ (-((N : ℝ) / 2))) * eLpNorm (θ 0) 2 volume) ∧
        BMO.seminorm (u T) ≤ ENNReal.ofReal (C * T ^ (-((N : ℝ) / 2))) * eLpNorm (θ 0) 2 volume := by
  obtain ⟨C₁, hC₁, h1⟩ := theorem1 N hN hc
  obtain ⟨C₂, hC₂, h2⟩ := BMO.memBMO_riesz (n := N) hN
  -- `u = ∑ₖ Lₖ (R_k g)` with `Lₖ z = Re z • (A j k)_j`
  set Lk : Fin N → ℂ →L[ℝ] E := fun k =>
    Complex.reCLM.smulRight (WithLp.toLp 2 (fun j => A j k) : E) with hLk
  set S := ∑ k, ‖Lk k‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨C₁ * (1 + 2 * C₂ * S), by positivity, fun θ u hθm hu hLSE hLSE' T hT => ?_⟩
  have hTp : 0 < T ^ (-((N : ℝ) / 2)) := Real.rpow_pos_of_pos hT _
  have hθT := h1 θ hθm hLSE hLSE' T hT
  have hC : C₁ ≤ C₁ * (1 + 2 * C₂ * S) := le_mul_of_one_le_right hC₁.le (by
    have : 0 ≤ 2 * C₂ * S := by positivity
    linarith)
  refine ⟨?_, ?_⟩
  · filter_upwards [hθT] with x hx
    exact hx.trans (by gcongr)
  rcases eq_or_ne (eLpNorm (θ 0) 2 volume) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  set M := C₁ * T ^ (-((N : ℝ) / 2)) * (eLpNorm (θ 0) 2 volume).toReal with hM
  have hM0 : 0 ≤ M := by positivity
  have hθM : ∀ᵐ x, |θ T x| ≤ M := by
    filter_upwards [hθT] with x hx
    rwa [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff hM0] at hx
  obtain ⟨g, hg, hug⟩ := hu T
  have hgM : ∀ᵐ x, ‖(g : E → ℂ) x‖ ≤ M := by
    filter_upwards [hg, hθM] with x h h'
    rwa [h, Complex.norm_real, Real.norm_eq_abs]
  have hae : u T =ᵐ[volume] fun x => ∑ k, Lk k ((BMO.riesz k g : E → ℂ) x) := by
    filter_upwards [ae_all_iff.2 hug] with x hx
    refine PiLp.ext fun j => ?_
    simp [hx j, hLk, mul_comm]
  have hint : ∀ k (c : E) r, 0 < r → IntegrableOn (BMO.riesz k g : E → ℂ) (BMO.cube c r) :=
    fun k c r hr => (h2 k g M hgM).1.integrableOn c r hr (Set.subset_univ _)
  rw [BMO.seminorm_congr_ae hae]
  calc BMO.seminorm (fun x => ∑ k, Lk k ((BMO.riesz k g : E → ℂ) x))
      ≤ ∑ k, BMO.seminorm (fun x => Lk k ((BMO.riesz k g : E → ℂ) x)) :=
        thm3_seminorm_sum_le _ fun k _ c r hr => (Lk k).integrable_comp (hint k c r hr)
    _ ≤ ∑ k, 2 * ‖Lk k‖ₑ * ENNReal.ofReal (C₂ * M) := Finset.sum_le_sum fun k _ =>
        (thm3_seminorm_clm_comp_le (Lk k) (hint k)).trans (by gcongr; exact (h2 k g M hgM).2)
    _ = ENNReal.ofReal (2 * S * (C₂ * M)) := by
        rw [hS, Finset.mul_sum, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun k _ => by
          positivity)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * ‖Lk k‖),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_norm, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (C₁ * (1 + 2 * C₂ * S) * T ^ (-((N : ℝ) / 2)) *
          (eLpNorm (θ 0) 2 volume).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hM' : 2 * S * (C₂ * M) ≤ (1 + 2 * C₂ * S) * M := by nlinarith [mul_nonneg hS0 hC₂.le]
        calc 2 * S * (C₂ * M) ≤ (1 + 2 * C₂ * S) * M := hM'
          _ = _ := by rw [hM]; ring
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]

/-! **Proof of Theorem 3.** For `t ≥ t₀/2`, Corollary 4 bounds `|θ(t)|` and `‖u(t)‖_{BMO}`; the
level-set inequality at level `0` gives `‖θ(t)‖₂ ≤ ‖θ(0)‖₂`, hence (Riesz transforms on `L²`)
`∫_Q |u(t)| ≤ (∑ |Aⱼₖ|) |Q|^{1/2} ‖θ(0)‖₂` on cubes (`lintegral_velocity_le`), which bounds the means
of `u` that Theorem 2 needs. Theorem 2 after rescaling by `t₀/2` gives local Hölder
representatives at every point (`thm3_local`), patched into a global one (`PatchData.holder_global`).
The antisymmetry of `A` is not used: it is part of the solution concept (`div u = 0`), which here is
encoded in the energy inequalities `hLED`. -/

variable (N) in
/-- **Theorem 3** (Caffarelli–Vasseur): Hölder regularity for the quasi-geostrophic equation. -/
theorem theorem3 (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) (θ : ℝ → E → ℝ) (u : ℝ → E → E)
    (hθm : Measurable (Function.uncurry θ)) (hum : Measurable (Function.uncurry u))
    (hθ2 : ∀ t, MemLp (θ t) 2) (hu : IsQGVelocity A θ u)
    (hLSE : LevelSetEnergy c θ) (hLSE' : LevelSetEnergy c (fun t x => -θ t x))
    (hLED : ∀ (x₀ : E) (a b R : ℝ), 0 < a → a < b → 0 < R →
      LocalEnergyDrift (fun t x => θ t (x₀ + x)) (fun t x => u t (x₀ + x)) a b R ∧
      LocalEnergyDrift (fun t x => -θ t (x₀ + x)) (fun t x => u t (x₀ + x)) a b R)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∃ g : ℝ × E → ℝ,
      (∀ p ∈ Set.Ici t₀ ×ˢ (Set.univ : Set E), ∀ q ∈ Set.Ici t₀ ×ˢ (Set.univ : Set E),
        |g p - g q| ≤ C * dist p q ^ α) ∧
      ∀ t, t₀ ≤ t → θ t =ᵐ[volume] fun x => g (t, x) := by
  have ht1 : 0 < t₀ / 2 := by positivity
  obtain ⟨C₄, hC₄, h4⟩ := corollary4 N (by omega) hc A
  have h4' := h4 θ u hθm hu hLSE hLSE'
  set n0 := eLpNorm (θ 0) 2 volume with hn0
  have hn0t : n0 ≠ ⊤ := (hθ2 0).eLpNorm_ne_top
  set M₁ := C₄ * (t₀ / 2) ^ (-((N : ℝ) / 2)) * n0.toReal with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hdec : ∀ t, t₀ / 2 ≤ t → ENNReal.ofReal (C₄ * t ^ (-((N : ℝ) / 2))) * n0 ≤
      ENNReal.ofReal M₁ := fun t ht => by
    have hp : t ^ (-((N : ℝ) / 2)) ≤ (t₀ / 2) ^ (-((N : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos ht1 ht (by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith)
    calc ENNReal.ofReal (C₄ * t ^ (-((N : ℝ) / 2))) * n0
        ≤ ENNReal.ofReal (C₄ * (t₀ / 2) ^ (-((N : ℝ) / 2))) * n0 := by
          gcongr
      _ = ENNReal.ofReal M₁ := by
          rw [hM₁, ENNReal.ofReal_mul (show 0 ≤ C₄ * (t₀ / 2) ^ (-((N : ℝ) / 2)) by positivity),
            ENNReal.ofReal_toReal hn0t]
  have hθb : ∀ t, t₀ / 2 ≤ t → ∀ᵐ x, |θ t x| ≤ M₁ := fun t ht => by
    filter_upwards [(h4' t (by linarith)).1] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff hM₁0).1 (hx.trans (hdec t ht))
  have hub : ∀ t, t₀ / 2 ≤ t → BMO.seminorm (u t) ≤ ENNReal.ofReal M₁ := fun t ht =>
    (h4' t (by linarith)).2.trans (hdec t ht)
  -- `L¹` bounds for `u` on cubes
  set S : ℝ := ∑ j, ∑ k, ‖A j k‖ with hS
  set L : ℝ := S * ((2 * t₀) ^ N) ^ (1 / (2 : ℝ)) * n0.toReal with hL
  have hL0 : 0 ≤ L := by positivity
  have huL : ∀ t, t₀ / 2 ≤ t → ∀ (c : E) (ρ : ℝ), ρ ≤ t₀ →
      ∫⁻ x in BMO.cube c ρ, ‖u t x‖ₑ ≤ ENNReal.ofReal L := fun t ht c ρ hρ => by
    refine (lintegral_velocity_le hu t _).trans ?_
    have hS' : (∑ j, ∑ k, ‖A j k‖ₑ) = ENNReal.ofReal S := by
      rw [hS, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
      exact Finset.sum_congr rfl fun k _ => (ofReal_norm _).symm
    have hvol : volume (BMO.cube c ρ) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal (((2 * t₀) ^ N) ^ (1 / (2 : ℝ))) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← BMO.volume_cube c (show (0 : ℝ) ≤ t₀ by linarith)]
      exact ENNReal.rpow_le_rpow (measure_mono (BMO.cube_mono c hρ)) (by norm_num)
    have hθt : eLpNorm (θ t) 2 volume ≤ ENNReal.ofReal n0.toReal := by
      rw [ENNReal.ofReal_toReal hn0t]; exact eLpNorm_le_initial hθm hLSE hLSE' (by linarith)
    rw [hS', hL, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    gcongr
  -- local representatives and patching
  obtain ⟨α, C, hα, hC, hloc⟩ := thm3_local N hN ht₀ hM₁0 hM₁0 hL0
  have hl := hloc θ u hθm hum hθ2 hθb hub huL hLED
  have H : ∀ q : ℝ × E, ∃ G : ℝ × E → ℝ, t₀ ≤ q.1 →
      (∀ p ∈ patchCyl t₀ q, ∀ p' ∈ patchCyl t₀ q,
        |G p - G p'| ≤ C * M₁ * (dist p p' / (t₀ / 2)) ^ α) ∧
      ∀ t ∈ Set.Icc (q.1 - t₀ / 4) q.1, ∀ᵐ x ∂(volume.restrict (BMO.cube q.2 (t₀ / 4))),
        θ t x = G (t, x) := by
    intro q
    by_cases hq : t₀ ≤ q.1
    · obtain ⟨G, h1, h2⟩ := hl q.1 hq q.2
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hq⟩
  choose G hG using H
  have hP : PatchData θ t₀ M₁ C α G :=
    ⟨fun q hq => (hG q hq).1, fun q hq => (hG q hq).2, hθb⟩
  obtain ⟨C', hC', hhol, hae⟩ := hP.holder_global ht₀ hC.le hM₁0 hα
  exact ⟨α, C', hα, hC', fun p => G p p, hhol, hae⟩

end CaffarelliVasseur2010
