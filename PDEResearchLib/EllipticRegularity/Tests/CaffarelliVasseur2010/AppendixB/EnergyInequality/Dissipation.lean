import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.EnergyInequality.Mollifier

/-!
# Appendix B, energy bound: the dissipation term has a sign

For a test kernel `ρ` and `g ∈ L² ∩ L^∞` continuous, with `G = g ∗ ρ`:

* `integral_conv_fracLap_eq` — `g ∗ Λρ = ΛG` (Fubini in `(y, h)`);
* `integral_mul_fracLap_nonneg` — `∫ G ΛG ≥ 0` (Fubini in `(x, h)` and
  `∫ G(x)(2G(x) − G(x+h) − G(x−h)) dx ≥ 0`);
* `integral_conv_mul_conv_fracLap_nonneg` — `∫ (g ∗ ρ)(g ∗ Λρ) ≥ 0`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal Convolution

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Cauchy–Schwarz**: `∫ |f g| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem integral_abs_mul_le {f g : E → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, |f x * g x| ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure E)) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg)
  have e : ∀ {u : E → ℝ}, MemLp u 2 volume →
      (∫ a, ‖u a‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = (eLpNorm u 2 volume).toReal := by
    intro u hu
    rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  rw [e hf, e hg] at h
  simpa [abs_mul, Real.norm_eq_abs] using h

section Kernel

variable {ρ : EuclideanSpace ℝ (Fin N) → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ}

/-- The second difference `Δ_hρ(z) = 2ρ(z) − ρ(z + h) − ρ(z − h)`. -/
def sdiff (ρ : E → ℝ) (h z : E) : ℝ := 2 * ρ z - ρ (z + h) - ρ (z - h)

/-- The kernel `|h|^{−N−1}`. -/
def kern (h : E) : ℝ := ‖h‖ ^ (-((N : ℝ) + 1))

theorem kern_nonneg (h : E) : 0 ≤ kern h := Real.rpow_nonneg (norm_nonneg _) _

theorem measurable_kern : Measurable (kern (N := N)) := by unfold kern; fun_prop

/-- `Δ_hρ` is integrable. -/
theorem integrable_sdiff (hρi : Integrable ρ) (h : E) : Integrable (sdiff ρ h) :=
  ((hρi.const_mul 2).sub (hρi.comp_add_right h)).sub (hρi.comp_sub_right h)

/-- `(g ∗ Δ_hρ)(x) = 2G(x) − G(x + h) − G(x − h)` with `G = g ∗ ρ`. -/
theorem integral_mul_sdiff (hρi : Integrable ρ) (hgc : Continuous g) (hgB : ∀ y, |g y| ≤ B)
    (x h : E) :
    ∫ y, g y * sdiff ρ h (x - y) = 2 * (∫ y, g y * ρ (x - y)) - (∫ y, g y * ρ (x + h - y)) -
      ∫ y, g y * ρ (x - h - y) := by
  have hb : ∀ᵐ y ∂(volume : Measure E), ‖g y‖ ≤ B := ae_of_all _ fun y => hgB y
  have i0 : Integrable fun y => g y * ρ (x - y) :=
    (hρi.comp_sub_left x).bdd_mul hgc.aestronglyMeasurable hb
  have i1 : Integrable fun y => g y * ρ (x + h - y) :=
    (hρi.comp_sub_left (x + h)).bdd_mul hgc.aestronglyMeasurable hb
  have i2 : Integrable fun y => g y * ρ (x - h - y) :=
    (hρi.comp_sub_left (x - h)).bdd_mul hgc.aestronglyMeasurable hb
  have e : ∀ y, g y * sdiff ρ h (x - y) =
      2 * (g y * ρ (x - y)) - g y * ρ (x + h - y) - g y * ρ (x - h - y) := fun y => by
    simp only [sdiff, show x - y + h = x + h - y by abel, show x - y - h = x - h - y by abel]; ring
  simp_rw [e]
  rw [integral_sub (f := fun y => 2 * (g y * ρ (x - y)) - g y * ρ (x + h - y))
    (g := fun y => g y * ρ (x - h - y)) ((i0.const_mul 2).sub i1) i2,
    integral_sub (f := fun y => 2 * (g y * ρ (x - y))) (g := fun y => g y * ρ (x + h - y))
    (i0.const_mul 2) i1, integral_const_mul]

/-- **`g ∗ Λρ = Λ(g ∗ ρ)`** for `g` bounded continuous and `ρ ∈ C_c^∞`. -/
theorem integral_conv_fracLap_eq (hN : 1 ≤ N) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hgc : Continuous g) (hgB : ∀ y, |g y| ≤ B) (x : E) :
    ∫ y, g y * fracLap ρ (x - y) = fracLap (fun x => ∫ y, g y * ρ (x - y)) x := by
  obtain ⟨C, hC0, hC⟩ := exists_secondDiff_L1 hρ hρc
  have hρi := testFn_integrable hρ hρc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hgB 0)
  set f : E × E → ℝ := fun p => g p.2 * sdiff ρ p.1 (x - p.2) * kern p.1 with hf
  have hfm : Measurable f := by
    have := hρ.continuous; have := hgc.measurable
    simp only [hf, sdiff]; have := measurable_kern (N := N); fun_prop
  have hfi : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff hfm.aestronglyMeasurable).2 ⟨ae_of_all _ fun h => ?_, ?_⟩
    · show Integrable (fun y => g y * sdiff ρ h (x - y) * kern h) volume
      exact (((integrable_sdiff hρi h).comp_sub_left x).bdd_mul hgc.aestronglyMeasurable
        (ae_of_all _ fun y => hgB y)).mul_const _
    · refine Integrable.mono' ((thm3_integrable_mul_kernel hN (F := fun h => B * C *
        min (‖h‖ ^ 2) 1) (A := B * C) (by fun_prop) (fun h => ?_) (fun h => ?_)))
        (hfm.norm.stronglyMeasurable.integral_prod_right' (ν := volume)
          |>.aestronglyMeasurable) (ae_of_all _ fun h => ?_)
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        calc ∫ y, ‖f (h, y)‖ = (∫ y, |g y| * |sdiff ρ h (x - y)|) * kern h := by
              rw [← integral_mul_const]; congr 1; funext y
              simp only [hf, norm_mul, Real.norm_eq_abs, abs_of_nonneg (kern_nonneg h)]
          _ ≤ (B * ∫ z, |sdiff ρ h z|) * kern h := by
              refine mul_le_mul_of_nonneg_right ?_ (kern_nonneg h)
              rw [← integral_sub_left_eq_self (fun z => |sdiff ρ h z|) volume x,
                ← integral_const_mul]
              exact integral_mono (((integrable_sdiff hρi h).comp_sub_left x).abs.bdd_mul
                (continuous_abs.comp hgc).aestronglyMeasurable (ae_of_all _ fun y => by
                  rw [Real.norm_eq_abs, abs_abs]; exact hgB y))
                (((integrable_sdiff hρi h).comp_sub_left x).abs.const_mul B)
                fun y => mul_le_mul_of_nonneg_right (hgB y) (abs_nonneg _)
          _ ≤ B * C * min (‖h‖ ^ 2) 1 * ‖h‖ ^ (-((N : ℝ) + 1)) := by
              rw [mul_assoc B C]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC h) hB0)
                (kern_nonneg h)
  have hswap := integral_integral_swap (f := fun h y => f (h, y)) hfi
  simp only [hf] at hswap
  unfold fracLap
  have e1 : ∀ y, g y * (lapConst N / 2 * ∫ h, (2 * ρ (x - y) - ρ (x - y + h) - ρ (x - y - h)) *
      ‖h‖ ^ (-((N : ℝ) + 1))) = lapConst N / 2 * ∫ h, g y * sdiff ρ h (x - y) * kern h := by
    intro y; rw [mul_left_comm]; congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun h => ?_); simp only [sdiff, kern]; ring
  simp_rw [e1, integral_const_mul, ← hswap]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only
  rw [integral_mul_const, integral_mul_sdiff hρi hgc hgB x h]
  simp only [kern]


/-- `∫ G(x)(2G(x) − G(x + h) − G(x − h)) dx ≥ 0` for `G ∈ L²`. -/
theorem integral_mul_secondDiff_nonneg {G : E → ℝ} (hG : MemLp G 2 volume) (h : E) :
    0 ≤ ∫ x, G x * (2 * G x - G (x + h) - G (x - h)) := by
  have hsq : Integrable (fun x => G x ^ 2) := (memLp_two_iff_integrable_sq hG.1).1 hG
  have hsq1 : Integrable (fun x => G (x + h) ^ 2) := hsq.comp_add_right h
  have hsq2 : Integrable (fun x => G (x - h) ^ 2) := hsq.comp_sub_right h
  have hG1 : MemLp (fun x => G (x + h)) 2 volume :=
    hG.comp_measurePreserving (measurePreserving_add_right volume h)
  have hG2 : MemLp (fun x => G (x - h)) 2 volume :=
    hG.comp_measurePreserving (measurePreserving_sub_right volume h)
  have hi : Integrable (fun x => G x * (2 * G x - G (x + h) - G (x - h))) :=
    hG.integrable_mul (((hG.const_mul 2).sub hG1).sub hG2)
  have hlow : Integrable (fun x => G x ^ 2 - G (x + h) ^ 2 / 2 - G (x - h) ^ 2 / 2) :=
    (hsq.sub (hsq1.div_const 2)).sub (hsq2.div_const 2)
  have h0 : ∫ x, (G x ^ 2 - G (x + h) ^ 2 / 2 - G (x - h) ^ 2 / 2) = 0 := by
    rw [integral_sub (f := fun x => G x ^ 2 - G (x + h) ^ 2 / 2)
      (g := fun x => G (x - h) ^ 2 / 2) (hsq.sub (hsq1.div_const 2)) (hsq2.div_const 2),
      integral_sub (f := fun x => G x ^ 2) (g := fun x => G (x + h) ^ 2 / 2) hsq
      (hsq1.div_const 2), integral_div, integral_div,
      integral_add_right_eq_self (fun x => G x ^ 2) h,
      integral_sub_right_eq_self (fun x => G x ^ 2) h]
    ring
  rw [← h0]
  exact integral_mono hlow hi fun x => by
    nlinarith [sq_nonneg (G x - G (x + h)), sq_nonneg (G x - G (x - h))]

/-- `eLpNorm k 1 = ∫ |k|` for integrable `k`. -/
theorem eLpNorm_one_eq_ofReal {k : E → ℝ} (hk : Integrable k) :
    eLpNorm k 1 volume = ENNReal.ofReal (∫ z, |k z|) := by
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hk]
  simp only [Real.norm_eq_abs]

/-- **Positivity of `Λ`**: `∫ G ΛG ≥ 0` for `G = g ∗ ρ`, `g ∈ L² ∩ C_b`, `ρ ∈ C_c^∞`. -/
theorem integral_mul_fracLap_nonneg (hN : 1 ≤ N) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hgc : Continuous g) (hgB : ∀ y, |g y| ≤ B)
    (hg2 : MemLp g 2 volume) :
    0 ≤ ∫ x, (∫ y, g y * ρ (x - y)) * fracLap (fun x => ∫ y, g y * ρ (x - y)) x := by
  set G : E → ℝ := fun x => ∫ y, g y * ρ (x - y) with hGdef
  obtain ⟨C, hC0, hC⟩ := exists_secondDiff_L1 hρ hρc
  have hρi := testFn_integrable hρ hρc
  have hGc : Continuous G := by
    have e : g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ = G := by
      ext x; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hGdef]
    rw [← e]
    exact hρc.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hgc.locallyIntegrable
      hρ.continuous
  have hG2 : MemLp G 2 volume := (memLp_conv hg2 hρi).1
  set D : E → E → ℝ := fun h x => 2 * G x - G (x + h) - G (x - h) with hDdef
  have hDc : ∀ h x, D h x = ∫ y, g y * sdiff ρ h (x - y) := fun h x =>
    (integral_mul_sdiff hρi hgc hgB x h).symm
  have hD : ∀ h, MemLp (D h) 2 volume ∧ (eLpNorm (D h) 2 volume).toReal ≤
      (eLpNorm g 2 volume).toReal * (C * min (‖h‖ ^ 2) 1) := by
    intro h
    have hY := memLp_conv hg2 (integrable_sdiff hρi h)
    have hfun : D h = fun x => ∫ y, g y * sdiff ρ h (x - y) := funext (hDc h)
    rw [hfun]
    refine ⟨hY.1, ?_⟩
    rw [eLpNorm_one_eq_ofReal (integrable_sdiff hρi h)] at hY
    calc (eLpNorm (fun x => ∫ y, g y * sdiff ρ h (x - y)) 2 volume).toReal
        ≤ (eLpNorm g 2 volume * ENNReal.ofReal (∫ z, |sdiff ρ h z|)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hg2.2.ne ENNReal.ofReal_ne_top) hY.2
      _ ≤ _ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hC h) ENNReal.toReal_nonneg
  set f : E × E → ℝ := fun p => G p.2 * D p.1 p.2 * kern p.1 with hf
  have hfm : Measurable f := by
    have := hGc.measurable; simp only [hf, hDdef]; have := measurable_kern (N := N); fun_prop
  set a := (eLpNorm G 2 volume).toReal
  set b := (eLpNorm g 2 volume).toReal
  have hfi : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff hfm.aestronglyMeasurable).2 ⟨ae_of_all _ fun h => ?_, ?_⟩
    · show Integrable (fun x => G x * D h x * kern h) volume
      exact (hG2.integrable_mul (hD h).1).mul_const _
    · refine Integrable.mono' ((thm3_integrable_mul_kernel hN (F := fun h => a * (b * (C *
        min (‖h‖ ^ 2) 1))) (A := a * (b * C)) (by fun_prop) (fun h => ?_) (fun h => ?_)))
        (hfm.norm.stronglyMeasurable.integral_prod_right' (ν := volume)
          |>.aestronglyMeasurable) (ae_of_all _ fun h => ?_)
      · rw [abs_of_nonneg (by positivity)]
        calc a * (b * (C * min (‖h‖ ^ 2) 1)) = a * (b * C) * min (‖h‖ ^ 2) 1 := by ring
          _ ≤ a * (b * C) * ‖h‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      · rw [abs_of_nonneg (by positivity)]
        calc a * (b * (C * min (‖h‖ ^ 2) 1)) = a * (b * C) * min (‖h‖ ^ 2) 1 := by ring
          _ ≤ a * (b * C) := mul_le_of_le_one_right (by positivity) (min_le_right _ _)
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        calc ∫ x, ‖f (h, x)‖ = (∫ x, |G x * D h x|) * kern h := by
              rw [← integral_mul_const]; congr 1; funext x
              simp only [hf, norm_mul, Real.norm_eq_abs, abs_of_nonneg (kern_nonneg h), abs_mul]
          _ ≤ (a * (b * (C * min (‖h‖ ^ 2) 1))) * kern h := by
              refine mul_le_mul_of_nonneg_right ((integral_abs_mul_le hG2 (hD h).1).trans ?_)
                (kern_nonneg h)
              exact mul_le_mul_of_nonneg_left (hD h).2 ENNReal.toReal_nonneg
          _ = _ := rfl
  have hswap := integral_integral_swap (f := fun h x => f (h, x)) hfi
  simp only [hf] at hswap
  have e1 : ∀ x, G x * fracLap G x = lapConst N / 2 * ∫ h, G x * D h x * kern h := by
    intro x; unfold fracLap; rw [mul_left_comm]; congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun h => ?_); simp only [hDdef, kern]; ring
  show 0 ≤ ∫ x, G x * fracLap G x
  simp_rw [e1, integral_const_mul]
  rw [← hswap]
  refine mul_nonneg (by have := lapConst_pos N; positivity) (integral_nonneg fun h => ?_)
  show 0 ≤ ∫ x, G x * D h x * kern h
  rw [integral_mul_const]
  exact mul_nonneg (integral_mul_secondDiff_nonneg hG2 h) (kern_nonneg h)

/-- **The dissipation term has a sign**: `∫ (g ∗ ρ)(g ∗ Λρ) ≥ 0`. -/
theorem integral_conv_mul_conv_fracLap_nonneg (hN : 1 ≤ N) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hgc : Continuous g) (hgB : ∀ y, |g y| ≤ B)
    (hg2 : MemLp g 2 volume) :
    0 ≤ ∫ x, (∫ y, g y * ρ (x - y)) * ∫ y, g y * fracLap ρ (x - y) := by
  simp_rw [integral_conv_fracLap_eq hN hρ hρc hgc hgB]
  exact integral_mul_fracLap_nonneg hN hρ hρc hgc hgB hg2

end Kernel

end CaffarelliVasseur2010
