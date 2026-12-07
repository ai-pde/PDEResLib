import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Density

/-! # Fractional convergence for the sign test in (7.15) -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- A vanishing approximation error under the stated norm domination implies convergence to zero
in time $L^2$. -/
theorem tendsto_eLpNorm_zero_of_vanishing_error
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {a b : ℕ → X → ℝ} {c : X → ℝ} (hc : MemLp c 2 ν)
    (ha : ∀ n, AEStronglyMeasurable (a n) ν)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => a n x) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (b n) 2 ν) atTop (𝓝 0))
    (hbound : ∀ n, ∀ᵐ x ∂ν, |a n x| ≤ |c x| + |b n x|) :
    Tendsto (fun n => eLpNorm (a n) 2 ν) atTop (𝓝 0) := by
  let p (n : ℕ) (x : X) := min |a n x| |c x|
  let q (n : ℕ) (x : X) := |a n x| - p n x
  have hp (n : ℕ) : AEStronglyMeasurable (p n) ν :=
    (continuous_fst.min continuous_snd).comp_aestronglyMeasurable
      ((continuous_abs.comp_aestronglyMeasurable (ha n)).prodMk hc.norm.1)
  have hq (n : ℕ) : AEStronglyMeasurable (q n) ν :=
    (continuous_abs.comp_aestronglyMeasurable (ha n)).sub (hp n)
  have hpt : Tendsto (fun n => eLpNorm (p n) 2 ν) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated ENNReal.ofNat_ne_top hp hc.norm
      (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _)),
        Real.norm_eq_abs]
      exact min_le_right _ _
    · filter_upwards [ht] with x hx
      simpa only [p, abs_zero, min_eq_left (abs_nonneg (c x))] using
        hx.abs.min (tendsto_const_nhds (x := |c x|))
  have hq_le (n : ℕ) : eLpNorm (q n) 2 ν ≤ eLpNorm (b n) 2 ν := by
    apply eLpNorm_mono_ae
    filter_upwards [hbound n] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hpos : 0 ≤ q n x := sub_nonneg.mpr (min_le_left _ _)
    rw [abs_of_nonneg hpos]
    dsimp [q, p]
    rcases le_total |a n x| |c x| with h | h
    · rw [min_eq_left h, sub_self]
      exact abs_nonneg _
    · rw [min_eq_right h]
      exact sub_le_iff_le_add'.mpr hx
  have hqt : Tendsto (fun n => eLpNorm (q n) 2 ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le) hq_le
  have hsum : Tendsto (fun n => eLpNorm (p n) 2 ν + eLpNorm (q n) 2 ν) atTop (𝓝 0) := by
    simpa only [zero_add] using hpt.add hqt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) fun n => ?_
  have hn : eLpNorm (a n) 2 ν = eLpNorm (p n + q n) 2 ν := by
    apply eLpNorm_congr_norm_ae
    filter_upwards with x
    have h : (p n + q n) x = |a n x| := by simp only [Pi.add_apply, q]; ring
    rw [h, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  rw [hn]
  exact eLpNorm_add_le (hp n) (hq n) (by norm_num)

/-- The same almost-everywhere approximation converges in the order-zero
part of the velocity norm. -/
theorem tendsto_eLpNorm_comp_of_ae_approximation
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hp : ∀ n, LipschitzWith 1 (p n)) (hq : LipschitzWith 1 q)
    (hp₀ : ∀ n, p n 0 = 0) (hq₀ : q 0 = 0)
    (hpoint : ∀ᵐ v ∂ν, Tendsto (fun n => p n (f n v)) atTop (𝓝 (q (g v))))
    (hf : ∀ n, AEStronglyMeasurable (f n) ν) (hg : MemLp g 2 ν)
    (hfg : Tendsto (fun n => eLpNorm (f n - g) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun v => p n (f n v) - q (g v)) 2 ν) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_zero_of_vanishing_error (hg.const_mul 2) (fun n =>
    ((hp n).continuous.comp_aestronglyMeasurable (hf n)).sub
      (hq.continuous.comp_aestronglyMeasurable hg.1)) ?_ hfg ?_
  · filter_upwards [hpoint] with v hv
    simpa only [sub_self] using hv.sub (tendsto_const_nhds (x := q (g v)))
  · intro n
    filter_upwards with v
    have hp' := (hp n).norm_sub_le (f n v) 0
    have hq' := hq.norm_sub_le (g v) 0
    simp only [hp₀ n, hq₀, sub_zero, NNReal.coe_one, one_mul, Real.norm_eq_abs] at hp' hq'
    have hf' : |f n v| ≤ |f n v - g v| + |g v| := by
      simpa only [sub_add_cancel] using abs_add_le (f n v - g v) (g v)
    have h := (abs_sub _ _).trans (add_le_add (hp'.trans hf') hq')
    simp only [Pi.sub_apply, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [h]

/-- Lipschitz approximations to the signed negative part converge in the
fractional seminorm along an almost-everywhere convergent approximation. -/
theorem tendsto_fracDiffENorm_comp_of_ae_approximation
    {d : ℕ} {s : ℝ} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hp : ∀ n, LipschitzWith 1 (p n)) (hq : LipschitzWith 1 q)
    (hpoint : ∀ᵐ v : EuclideanSpace ℝ (Fin d) ∂volume,
      Tendsto (fun n => p n (f n v)) atTop (𝓝 (q (g v))))
    (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (hg : AEStronglyMeasurable g volume) (hgq : fracDiffENorm volume univ 2 s g ≠ ⊤)
    (hfg : Tendsto (fun n => fracDiffENorm volume univ 2 s (f n - g)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      fracDiffENorm volume univ 2 s (fun v => p n (f n v) - q (g v))) atTop (𝓝 0) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let ν := μ.prod μ
  let D := fracDiffQuot (E := EuclideanSpace ℝ (Fin d)) (G := ℝ) 2 s
  have hgD : MemLp (D g) 2 ν := by
    simpa only [Measure.restrict_univ] using
      memLp_fracDiffQuot (Ω := univ) (by simpa using hg) (by simpa using hgq.lt_top)
  have hν : ∀ᵐ z ∂ν, Tendsto (fun n => p n (f n z.1)) atTop (𝓝 (q (g z.1))) ∧
      Tendsto (fun n => p n (f n z.2)) atTop (𝓝 (q (g z.2))) := by
    exact (Measure.quasiMeasurePreserving_fst.ae hpoint).and
      (Measure.quasiMeasurePreserving_snd.ae hpoint)
  let a (n : ℕ) := D (fun v => p n (f n v) - q (g v))
  let b (n : ℕ) := D (f n - g)
  have ham (n : ℕ) : AEStronglyMeasurable (a n) ν :=
    (((hp n).continuous.comp_aestronglyMeasurable (hf n)).sub
      (hq.continuous.comp_aestronglyMeasurable hg)).fracDiffQuot 2 s
  have hat : ∀ᵐ z ∂ν, Tendsto (fun n => a n z) atTop (𝓝 0) := by
    filter_upwards [hν] with z hz
    have h₁ := hz.1.sub (tendsto_const_nhds (x := q (g z.1)))
    have h₂ := hz.2.sub (tendsto_const_nhds (x := q (g z.2)))
    simpa only [a, D, fracDiffQuot_apply, sub_self, smul_zero] using
      (h₁.sub h₂).const_smul (‖z.1 - z.2‖ ^ (-(s + Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) *
        (2 : ℝ≥0∞)⁻¹.toReal)))
  have hab (n : ℕ) : ∀ᵐ z ∂ν, |a n z| ≤ |2 * D g z| + |b n z| := by
    filter_upwards with z
    have hp' := (hp n).norm_sub_le (f n z.1) (f n z.2)
    have hq' := hq.norm_sub_le (g z.1) (g z.2)
    simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs] at hp' hq'
    rw [show a n = D (p n ∘ f n) - D (q ∘ g) from fracDiffQuot_sub _ _,
      Pi.sub_apply]
    have hpD : |D (p n ∘ f n) z| ≤ |D (f n) z| := by
      simp only [D, fracDiffQuot_apply, smul_eq_mul, abs_mul, Function.comp_apply]
      exact mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
    have hqD : |D (q ∘ g) z| ≤ |D g z| := by
      simp only [D, fracDiffQuot_apply, smul_eq_mul, abs_mul, Function.comp_apply]
      exact mul_le_mul_of_nonneg_left hq' (abs_nonneg _)
    have hn : |D (f n) z| ≤ |b n z| + |D g z| := by
      have he : D (f n) z = b n z + D g z := by
        rw [show b n = D (f n) - D g from fracDiffQuot_sub _ _, Pi.sub_apply]
        ring
      exact he ▸ abs_add_le (b n z) (D g z)
    have h := (abs_sub _ _).trans (add_le_add (hpD.trans hn) hqD)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [h]
  have hbt : Tendsto (fun n => eLpNorm (b n) 2 ν) atTop (𝓝 0) := by
    simpa only [b, D, ν, fracDiffENorm_univ] using hfg
  simpa only [a, D, ν, fracDiffENorm_univ] using
    tendsto_eLpNorm_zero_of_vanishing_error (hgD.const_mul 2) ham hat hbt hab

end KineticTheory.Boltzmann.AMSY
