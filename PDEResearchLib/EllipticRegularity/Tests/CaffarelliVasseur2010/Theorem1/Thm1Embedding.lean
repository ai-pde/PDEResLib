import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevInequality
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Basic

/-!
# Theorem 1, analytic input: the Gagliardo–Nirenberg inequality for `Ḣ^{1/2}`

For every `N ≥ 1` and `f ∈ L²(ℝᴺ)`,

  `∫ |f|^{2 + 2/N} ≤ C(N) ‖f‖₂^{2/N} [f]²_{Ḣ^{1/2}}`
         (`Thm1_lintegral_rpow_le_mul_halfEnergy`),

with `[f]²_{Ḣ^{1/2}} = halfEnergy f` (Gagliardo form). Integrated in time it is the parabolic
embedding `L^∞(L²) ∩ L²(Ḣ^{1/2}) ⊂ L^{2(N+1)/N}` used in §2 of the paper (`Thm1_parabolic`).

## Proof

One argument for every `N ≥ 1` (the paper's route `Ḣ^{1/2} ⊂ L^{2N/(N−1)}` fails for `N = 1`).
Write `[f]_s = PDEResLib.fracDiffENorm volume univ 2 s f` for the Gagliardo seminorm, so that
`halfEnergy f = [f]²_{1/2}` (`Thm1_halfEnergy_eq`). With `s₀ = N / (2(N+1)) < 1/2`, the fractional
Sobolev inequality (`PDEResLib.eLpNorm_le_fracSobolevConst_mul_fracDiffENorm`, `p = 2`) has
exponent `p*_{s₀} = 2 + 2/N`, and

  `[f]²_{s₀} ≤ r^{1−2s₀} [f]²_{1/2} + K r^{−2s₀} ‖f‖₂²`  for all `r > 0`

(split the double integral at `|x − y| = r`, `PDEResLib.fracDiffENorm_rpow_le_interp_addHaar`).
Optimizing in `r` (`Thm1_le_of_forall_split`) gives
`[f]²_{s₀} ≲ [f]_{1/2}^{2N/(N+1)} ‖f‖₂^{2/(N+1)}`, and the power `(N+1)/N` of this is exactly
`‖f‖₂^{2/N} [f]²_{1/2}`.
-/

open MeasureTheory Filter Topology PDEResLib
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

/-! ### An elementary optimization -/

/-- **Optimizing a split**: if `X ≤ r^α a + r^{−(1−α)} b` for every `r > 0`, with `α < 1`,
`a < ∞` and `0 < b < ∞`, then `X ≤ 2 a^{1−α} b^α` (take `r = b / a`, or `r → ∞` if `a = 0`). -/
theorem Thm1_le_of_forall_split {α : ℝ} (hα1 : α < 1) {X a b : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb0 : b ≠ 0) (hb : b ≠ ⊤)
    (h : ∀ r : ℝ, 0 < r → X ≤ ENNReal.ofReal r ^ α * a + ENNReal.ofReal r ^ (-(1 - α)) * b) :
    X ≤ 2 * a ^ (1 - α) * b ^ α := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 - α))) * b) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α))) (Or.inr hb)
    refine (ge_of_tendsto ht ((eventually_gt_atTop 0).mono fun r hr => ?_)).trans zero_le
    simpa [ENNReal.ofReal_rpow_of_pos hr] using h r hr
  -- `a, b ∈ (0, ∞)`: write them as `ofReal`s and take `r = b / a`
  have ha' : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have hb' : 0 < b.toReal := ENNReal.toReal_pos hb0 hb
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb] at h ⊢
  set a' := a.toReal
  set b' := b.toReal
  have hr := h (b' / a') (div_pos hb' ha')
  rw [ENNReal.ofReal_rpow_of_pos (div_pos hb' ha'), ENNReal.ofReal_rpow_of_pos (div_pos hb' ha'),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hr
  rw [ENNReal.ofReal_rpow_of_pos ha', ENNReal.ofReal_rpow_of_pos hb', ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine hr.trans_eq (congrArg ENNReal.ofReal ?_)
  have e1 : (b' / a') ^ α * a' = a' ^ (1 - α) * b' ^ α := by
    rw [Real.div_rpow hb'.le ha'.le, Real.rpow_sub ha', Real.rpow_one]; field_simp
  have e2 : (b' / a') ^ (-(1 - α)) * b' = a' ^ (1 - α) * b' ^ α := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hb'.le ha'.le,
      show α = 1 - (1 - α) by ring, Real.rpow_sub hb' 1 (1 - (1 - α)), Real.rpow_one]
    rw [show (1 : ℝ) - (1 - α) = α by ring]
    have : 0 < b' ^ α := Real.rpow_pos_of_pos hb' α
    have : 0 < a' ^ (1 - α) := Real.rpow_pos_of_pos ha' _
    have : b' ^ (1 - α) * b' ^ α = b' := by
      rw [← Real.rpow_add hb', show 1 - α + α = 1 by ring, Real.rpow_one]
    field_simp
  rw [e1, e2]; ring

/-! ### The Gagliardo–Nirenberg inequality on `ℝᴺ` -/

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `halfEnergy f` is the squared Gagliardo seminorm `[f]²_{W^{1/2,2}(ℝᴺ)}`. -/
theorem Thm1_halfEnergy_eq {f : E → ℝ} (hf : AEStronglyMeasurable f volume) :
    halfEnergy f = fracDiffENorm volume Set.univ 2 (1 / 2) f ^ (2 : ℝ) := by
  have h := fracDiffENorm_rpow_eq_lintegral (μ := (volume : Measure E)) (Ω := Set.univ)
    (s := 1 / 2) two_ne_zero ENNReal.ofNat_ne_top (by rwa [Measure.restrict_univ])
  simp only [ENNReal.toReal_ofNat, Measure.restrict_univ, finrank_euclideanSpace_fin] at h
  rw [h, halfEnergy]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have h0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  rw [show (N : ℝ) + 1 / 2 * 2 = N + 1 by ring, Real.enorm_eq_ofReal_abs, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, ENNReal.ofReal_rpow_of_pos h0,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos h0 _), Real.rpow_two, sq_abs,
    Real.rpow_neg h0.le, div_eq_mul_inv]

/-- **Gagliardo–Nirenberg for `Ḣ^{1/2}(ℝᴺ)`**, `N ≥ 1`, in `enorm` form: for measurable
`u ∈ L²`, `∫ |u|^{2+2/N} ≤ C (∫ |u|²)^{1/N} halfEnergy u`, `C = C(N)`. -/
theorem Thm1_lintegral_enorm_rpow_le_mul_halfEnergy (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ,
    Measurable u → (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)) ≠ ⊤ →
    ∫⁻ x, ‖u x‖ₑ ^ (2 + 2 / (N : ℝ)) ≤
      ENNReal.ofReal C * (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / (N : ℝ)) * halfEnergy u := by
  have hd : (0 : ℝ) < N := by exact_mod_cast hN
  have hd1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hd.ne'
  -- the intermediate smoothness `s₀ = N / (2(N+1))`, with Sobolev exponent `2 + 2/N`
  set s₀ : ℝ := N / (2 * (N + 1))
  have hs0 : 0 < s₀ := by positivity
  have hs2 : s₀ * 2 = N / (N + 1) := by simp only [s₀]; field_simp
  have hs1 : s₀ < 1 / 2 := by
    have : N / (N + 1) < (1 : ℝ) := (div_lt_one (by positivity)).2 (by linarith)
    linarith
  have hsd : s₀ * 2 < N := by
    rw [hs2]; exact ((div_lt_one (by positivity)).2 (by linarith)).trans_le hd1
  set Q : ℝ := 2 + 2 / (N : ℝ)
  have hQ0 : 0 < Q := by positivity
  have hQ : (N : ℝ) * 2 / (N - s₀ * 2) = Q := by
    have h2 : (N : ℝ) - N / (N + 1) = N ^ 2 / (N + 1) := by field_simp; ring
    rw [hs2, h2]; simp only [Q]; field_simp
  set p : ℝ := Q / 2
  have hp : 0 ≤ p := by positivity
  have hp1 : (1 - (1 - 2 * s₀)) * p = 1 := by
    simp only [p, Q]; rw [show 1 - (1 - 2 * s₀) = s₀ * 2 by ring, hs2]; field_simp
  have hp2 : (1 - 2 * s₀) * p = 1 / (N : ℝ) := by
    simp only [p, Q]; rw [show 1 - 2 * s₀ = 1 - s₀ * 2 by ring, hs2]; field_simp; ring
  -- the constants of the interpolation and of the fractional Sobolev inequality
  set K : ℝ≥0∞ := 2 ^ (2 : ℝ) * (ENNReal.ofReal (N / (s₀ * 2)) * volume (Metric.ball (0 : E) 1))
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (by simp)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
  set KS : ℝ≥0∞ := (fracSobolevConst (volume : Measure E) s₀ 2 : ℝ≥0∞)
  set C' : ℝ≥0∞ := KS ^ Q * 2 ^ p * (K + 1) ^ (1 / (N : ℝ))
  have hC' : C' ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg hQ0.le ENNReal.coe_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofNat_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩)
  refine ⟨C'.toReal + 1, by positivity, fun u hu hA => ?_⟩
  have hCle : C' ≤ ENNReal.ofReal (C'.toReal + 1) :=
    (ENNReal.le_ofReal_iff_toReal_le hC' (by positivity)).2 (by linarith)
  set A := ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)
  have hAn : eLpNorm u 2 volume ^ (2 : ℝ) = A := by
    have h := eLpNorm_rpow_toReal_eq_lintegral (ν := volume) (f := u) two_ne_zero
      ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat] at h
    exact h
  -- degenerate cases: `u = 0` a.e., or `[u]_{1/2} = ∞`
  rcases eq_or_ne A 0 with hA0 | hA0
  · have h0 : ∀ᵐ x, u x = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (hu.enorm.pow_const _)).1 hA0] with x hx
      simpa using hx
    rw [lintegral_congr_ae (h0.mono fun x hx => by
      simp only [hx, enorm_zero]; exact ENNReal.zero_rpow_of_pos hQ0)]
    simp
  have huL : MemLp u 2 volume := by
    refine ⟨hu.aestronglyMeasurable, lt_top_iff_ne_top.2 fun h => hA ?_⟩
    rw [← hAn, h, ENNReal.top_rpow_of_pos two_pos]
  set a := halfEnergy u
  have ha : a = fracDiffENorm volume Set.univ 2 (1 / 2) u ^ (2 : ℝ) :=
    Thm1_halfEnergy_eq hu.aestronglyMeasurable
  rcases eq_or_ne a ⊤ with hat | hat
  · rw [hat, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hA).ne')]
    exact le_top
  -- main case: split at `|x − y| = r`, optimize in `r`, then the fractional Sobolev inequality
  have hsplit : ∀ r : ℝ, 0 < r → fracDiffENorm volume Set.univ 2 s₀ u ^ (2 : ℝ) ≤
      ENNReal.ofReal r ^ (1 - 2 * s₀) * a +
        ENNReal.ofReal r ^ (-(1 - (1 - 2 * s₀))) * ((K + 1) * A) := by
    intro r hr
    have h := fracDiffENorm_rpow_le_interp_addHaar (μ := (volume : Measure E))
      (Ω := Set.univ) (p := 2) (g := u) one_le_two ENNReal.ofNat_ne_top hs0 hs1.le hr
      (by rw [Measure.restrict_univ]; exact hu.aestronglyMeasurable)
    simp only [ENNReal.toReal_ofNat, Measure.restrict_univ, finrank_euclideanSpace_fin] at h
    refine h.trans ?_
    rw [← ha, hAn, show -(1 - (1 - 2 * s₀)) = -(s₀ * 2) by ring,
      ENNReal.ofReal_rpow_of_pos hr, show (1 / 2 - s₀) * 2 = 1 - 2 * s₀ by ring]
    refine add_le_add le_rfl ?_
    have e : ENNReal.ofReal (N * r ^ (-(s₀ * 2)) / (s₀ * 2)) =
        ENNReal.ofReal r ^ (-(s₀ * 2)) * ENNReal.ofReal (N / (s₀ * 2)) := by
      rw [ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    calc 2 ^ (2 : ℝ) * (ENNReal.ofReal (N * r ^ (-(s₀ * 2)) / (s₀ * 2)) *
          volume (Metric.ball (0 : E) 1)) * A
        = ENNReal.ofReal r ^ (-(s₀ * 2)) * (K * A) := by rw [e]; simp only [K]; ring
      _ ≤ _ := by gcongr; exact le_self_add
  have hopt : fracDiffENorm volume Set.univ 2 s₀ u ^ (2 : ℝ) ≤
      2 * a ^ (1 - (1 - 2 * s₀)) * ((K + 1) * A) ^ (1 - 2 * s₀) :=
    Thm1_le_of_forall_split (by linarith) hat (mul_ne_zero (by simp) hA0)
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩) hA) hsplit
  have hS := eLpNorm_le_fracSobolevConst_mul_fracDiffENorm (μ := (volume : Measure E))
    (p := 2) (s := s₀) one_le_two hs0 (by simpa [finrank_euclideanSpace_fin] using hsd) huL
  rw [coe_fracSobolevConjugate_eq_ofReal, finrank_euclideanSpace_fin, NNReal.coe_ofNat,
    hQ, ENNReal.coe_ofNat] at hS
  have hint : ∫⁻ x, ‖u x‖ₑ ^ Q = eLpNorm u (ENNReal.ofReal Q) volume ^ Q := by
    have h := eLpNorm_rpow_toReal_eq_lintegral (ν := volume) (f := u)
      (ENNReal.ofReal_ne_zero_iff.2 hQ0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hQ0.le] at h
    exact h.symm
  rw [hint]
  calc eLpNorm u (ENNReal.ofReal Q) volume ^ Q
      ≤ (KS * fracDiffENorm volume Set.univ 2 s₀ u) ^ Q := ENNReal.rpow_le_rpow hS hQ0.le
    _ = KS ^ Q * (fracDiffENorm volume Set.univ 2 s₀ u ^ (2 : ℝ)) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, ← ENNReal.rpow_mul,
          show (2 : ℝ) * p = Q by simp only [p]; ring]
    _ ≤ KS ^ Q * (2 * a ^ (1 - (1 - 2 * s₀)) * ((K + 1) * A) ^ (1 - 2 * s₀)) ^ p := by
        gcongr
    _ = C' * A ^ (1 / (N : ℝ)) * a := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.mul_rpow_of_nonneg _ _ hp,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hp1, hp2, ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg (K + 1) A (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
        simp only [C']
        ring
    _ ≤ _ := by gcongr

/-- **Gagliardo–Nirenberg for `Ḣ^{1/2}(ℝᴺ)`**, `N ≥ 1`: for measurable `f ∈ L²`,
`∫ |f|^{2+2/N} ≤ C (∫ f²)^{1/N} halfEnergy f`, `C = C(N)`. -/
theorem Thm1_lintegral_rpow_le_mul_halfEnergy (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧
    ∀ f : E → ℝ, Measurable f → (∫⁻ x, ENNReal.ofReal (f x ^ 2)) ≠ ⊤ →
      ∫⁻ x, ENNReal.ofReal (|f x| ^ (2 + 2 / (N : ℝ))) ≤
        ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal (f x ^ 2)) ^ (1 / (N : ℝ)) * halfEnergy f := by
  obtain ⟨C, hC, hgn⟩ := Thm1_lintegral_enorm_rpow_le_mul_halfEnergy hN
  refine ⟨C, hC, fun f hf hA => ?_⟩
  have hq : ∀ (q : ℝ) (t : ℝ), 0 ≤ q → ENNReal.ofReal (|t| ^ q) = ‖t‖ₑ ^ q := fun q t hq => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq]
  have h2 : ∀ t : ℝ, ENNReal.ofReal (t ^ 2) = ‖t‖ₑ ^ (2 : ℝ) := fun t => by
    rw [← hq 2 t zero_le_two, Real.rpow_two, sq_abs]
  simp only [h2] at hA ⊢
  simp only [hq _ _ (by positivity : (0 : ℝ) ≤ 2 + 2 / (N : ℝ))]
  exact hgn f hf hA

/-- **Parabolic embedding** `L^∞(L²) ∩ L²(Ḣ^{1/2}) ⊂ L^{2+2/N}`: if `∫ f(s)² ≤ A < ∞` for every
`s ∈ I`, then `∫_I ∫ |f|^{2+2/N} ≤ C A^{1/N} ∫_I halfEnergy f(s)`, `C = C(N)`. -/
theorem Thm1_parabolic (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℝ → E → ℝ) (I : Set ℝ), MeasurableSet I → ∀ A : ℝ≥0∞, A ≠ ⊤ →
      (∀ s ∈ I, Measurable (f s)) → (∀ s ∈ I, ∫⁻ x, ENNReal.ofReal (f s x ^ 2) ≤ A) →
      ∫⁻ s in I, ∫⁻ x, ENNReal.ofReal (|f s x| ^ (2 + 2 / (N : ℝ))) ≤
        ENNReal.ofReal C * A ^ (1 / (N : ℝ)) * ∫⁻ s in I, halfEnergy (f s) := by
  obtain ⟨C, hC, hgn⟩ := Thm1_lintegral_rpow_le_mul_halfEnergy hN
  refine ⟨C, hC, fun f I hI A hA hm hL2 => ?_⟩
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA))]
  refine setLIntegral_mono' hI fun s hs => (hgn (f s) (hm s hs)
    ((hL2 s hs).trans_lt hA.lt_top).ne).trans ?_
  gcongr
  exact hL2 s hs

end CaffarelliVasseur2010
