import PDEResLib.EllipticRegularity.Parabolic.Viscosity.WeakHarnack

/-!
# The local maximum principle for parabolic viscosity subsolutions

Let `𝓜⁺(D²u) − ∂ₜu ≥ f` in the viscosity sense in the cylinder `(t₀ − r², t₀] × B_r(x₀)`. For every
`p > 0` and `z` in the cylinder `[t₀ − (r/2)², t₀] × B̄_{r/2}(x₀)`,

  `u(z) ≤ C ((⨍ (u⁺)ᵖ)^{1/p} + r^{d/(d+1)} ‖f‖_{L^{d+1}})`,

with the average over the whole cylinder and `C = C(d, λ, Λ, p)`.

## Main results

* `exists_le_of_isParabolicPucciSub`.

## Proof outline

Multiply `u⁺` by a power of the distance to the parabolic boundary and take a maximum point `z₀`.
In a small cylinder which ends at `z₀`, the function `κ u(z₀) − u` is a nonnegative supersolution
with a small value at `z₀`. By the weak Harnack inequality `u ≥ u(z₀)/2` on half of an earlier
cylinder, which bounds `u(z₀)` by the integral of `(u⁺)ᵖ`.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. 45 (1992), 27–76.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ} {u f : ℝ × (𝔼 d) → ℝ} {W : Set (ℝ × 𝔼 d)}

/-- A subsolution which is bounded above gives a nonnegative supersolution. -/
theorem IsParabolicPucciSub.isNonnegSuper (hu : IsParabolicPucciSub lam Lam f W u)
    (hf : ContinuousOn f W) {e m : ℝ}
    (hfe : eLpNorm f (d + 1 : ℕ) (volume.restrict W) ≤ ENNReal.ofReal e)
    (hm : ∀ z ∈ W, u z ≤ m) :
    IsNonnegSuper lam Lam W (fun z ↦ m - u z) (fun z ↦ -f z) e where
  super := by
    convert (isParabolicPucciSub_neg_iff.1 hu).affine one_pos m using 2 <;> ring
  continuousOn_rhs := hf.neg
  nonneg := fun z hz ↦ sub_nonneg.2 (hm z hz)
  norm_le := by
    rw [show (fun z ↦ -f z) = -f from rfl, eLpNorm_neg]
    exact hfe

/-- A supersolution which is bounded below gives a nonnegative supersolution. -/
theorem IsParabolicPucciSuper.isNonnegSuper (hu : IsParabolicPucciSuper lam Lam f W u)
    (hf : ContinuousOn f W) {e m : ℝ}
    (hfe : eLpNorm f (d + 1 : ℕ) (volume.restrict W) ≤ ENNReal.ofReal e)
    (hm : ∀ z ∈ W, m ≤ u z) :
    IsNonnegSuper lam Lam W (fun z ↦ u z - m) f e where
  super := by
    convert hu.affine one_pos (-m) using 2 <;> ring
  continuousOn_rhs := hf
  nonneg := fun z hz ↦ sub_nonneg.2 (hm z hz)
  norm_le := hfe

/-- **From the average of a small power to an integral bound.** If `0 ≤ w = κν − u` with `κ ≥ 1` and
the average of `w^ε` over `A` is at most `(ν/2)^ε / 2`, then `(ν/2)ᵖ |A| ≤ 2 ∫_A (u⁺)ᵖ`. -/
private theorem rpow_mul_volume_le {A : Set (ℝ × 𝔼 d)} (hA : MeasurableSet A)
    (hA0 : volume A ≠ 0) (hAt : volume A ≠ ∞) (hu : ContinuousOn u A) {κ ν ε p : ℝ} (hκ : 1 ≤ κ)
    (hν : 0 < ν) (hε : 0 < ε) (hp : 0 < p)
    (havg : ⨍⁻ q in A, ENNReal.ofReal ((κ * ν - u q) ^ ε) ∂volume ≤
      ENNReal.ofReal ((ν / 2) ^ ε / 2)) :
    ENNReal.ofReal ((ν / 2) ^ p) * volume A ≤
      2 * ∫⁻ q in A, ENNReal.ofReal (max (u q) 0 ^ p) := by
  set I := ∫⁻ q in A, ENNReal.ofReal (max (u q) 0 ^ p)
  have hν2 : 0 < ν / 2 := by positivity
  have hpt : ∀ q, ENNReal.ofReal ((ν / 2) ^ ε) ≤ ENNReal.ofReal ((κ * ν - u q) ^ ε) +
      ENNReal.ofReal ((ν / 2) ^ (ε - p)) * ENNReal.ofReal (max (u q) 0 ^ p) := fun q ↦ by
    rcases le_or_gt (ν / 2) (κ * ν - u q) with h | h
    · refine le_trans ?_ le_self_add
      gcongr
    · refine le_trans ?_ le_add_self
      have h1 : ν / 2 ≤ u q := by nlinarith
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (ν / 2) ^ ε = (ν / 2) ^ (ε - p) * (ν / 2) ^ p := by
            rw [← Real.rpow_add hν2, sub_add_cancel]
        _ ≤ _ := by
            gcongr
            exact h1.trans (le_max_left _ _)
  have hm : AEMeasurable (fun q ↦ ENNReal.ofReal (max (u q) 0 ^ p)) (volume.restrict A) := by
    refine ContinuousOn.aemeasurable ?_ hA
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((hu.sup continuousOn_const).rpow_const fun _ _ ↦ Or.inr hp.le)
  have h1 : ENNReal.ofReal ((ν / 2) ^ ε) * volume A ≤
      ENNReal.ofReal ((ν / 2) ^ ε / 2) * volume A + ENNReal.ofReal ((ν / 2) ^ (ε - p)) * I := by
    calc ENNReal.ofReal ((ν / 2) ^ ε) * volume A
        = ∫⁻ _ in A, ENNReal.ofReal ((ν / 2) ^ ε) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ q in A, (ENNReal.ofReal ((κ * ν - u q) ^ ε) +
            ENNReal.ofReal ((ν / 2) ^ (ε - p)) * ENNReal.ofReal (max (u q) 0 ^ p)) :=
          lintegral_mono fun q ↦ hpt q
      _ = (⨍⁻ q in A, ENNReal.ofReal ((κ * ν - u q) ^ ε) ∂volume) * volume A +
            ENNReal.ofReal ((ν / 2) ^ (ε - p)) * I := by
          rw [lintegral_add_right' _ (hm.const_mul _), lintegral_const_mul' _ _
            ENNReal.ofReal_ne_top, setLAverage_eq, ENNReal.div_mul_cancel hA0 hAt]
      _ ≤ _ := by gcongr
  rcases eq_or_ne I ∞ with hI | hI
  · rw [hI, ENNReal.mul_top (by norm_num)]
    exact le_top
  -- real numbers
  rw [← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_toReal hI] at h1 ⊢
  set v := (volume A).toReal
  set i := I.toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hi : 0 ≤ i := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (ν / 2) ^ ε = (ν / 2) ^ (ε - p) * (ν / 2) ^ p := by
    rw [← Real.rpow_add hν2, sub_add_cancel]
  have h3 : 0 < (ν / 2) ^ (ε - p) := by positivity
  rw [h2] at h1
  refine le_of_mul_le_mul_left (a := (ν / 2) ^ (ε - p)) ?_ h3
  linarith

/-- `(1 - θ/2)^{-γ} < 1 + η` for some `θ ∈ (0, 1]`. -/
private theorem exists_rpow_neg_lt_one_add (γ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, (1 - θ / 2) ^ (-γ) < 1 + η ∧ 0 < θ ∧ θ ≤ 1 := by
  have hcont : ContinuousAt (fun θ : ℝ ↦ (1 - θ / 2) ^ (-γ)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
  have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), (1 - θ / 2) ^ (-γ) < 1 + η :=
    hcont.eventually (gt_mem_nhds (by simpa using hη))
  obtain ⟨θ, h, hθ⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨θ, h, hθ.1, hθ.2⟩

/-- **The local maximum principle**, normalized form. -/
private theorem exists_le_of_isParabolicPucciSub_core (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {p : ℝ} (hp : 0 < p) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ ∀ u f : ℝ × (𝔼 d) → ℝ,
      IsParabolicPucciSub lam Lam f (Ioc (-1) 0 ×ˢ ball 0 1) u →
      ContinuousOn f (Ioc (-1) 0 ×ˢ ball 0 1) →
      eLpNorm f (d + 1 : ℕ) (volume.restrict (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : 𝔼 d) 1)) ≤
        ENNReal.ofReal η →
      ∫⁻ q in Ioc (-1 : ℝ) 0 ×ˢ ball (0 : 𝔼 d) 1, ENNReal.ofReal (max (u q) 0 ^ p) ≤ 1 →
      ∀ z ∈ Icc (-(1 / 4) : ℝ) 0 ×ˢ closedBall (0 : 𝔼 d) (1 / 2), u z ≤ T := by
  obtain ⟨ε, C, κ₀, hε, hC, hκ₀, hκ₀4, hweak⟩ := exists_setLAverage_rpow_le (d := d) hd hl hlL
  set γ : ℝ := (d + 2) / p with hγ
  have hγ0 : 0 < γ := by positivity
  set η : ℝ := (1 / 2) ^ (1 / ε) / (4 * C) with hη
  have hη0 : 0 < η := by positivity
  -- a small cylinder on which `u` is almost bounded by its value at the maximum point
  obtain ⟨θ, hθκ, hθ0, hθ1⟩ := exists_rpow_neg_lt_one_add γ hη0
  set κ : ℝ := (1 - θ / 2) ^ (-γ) with hκ
  have hθ2 : 0 < 1 - θ / 2 := by linarith
  have hκ1 : 1 ≤ κ :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ2 (by linarith) (by linarith)
  set ω : ℝ := (volume (ball (0 : 𝔼 d) 1)).toReal with hω
  have hω0 : 0 < ω := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set L : ℝ := 2 ^ p * (2 / (κ₀ * θ)) ^ (d + 2) * (1 / (2 * ω)) with hL
  have hL0 : 0 < L := by positivity
  set T₀ : ℝ := max 1 (L ^ (1 / p)) with hT₀
  refine ⟨T₀ * 4 ^ γ, η, by positivity, hη0, fun u f hu hf hfη hI z hz ↦ ?_⟩
  set W : Set (ℝ × 𝔼 d) := Ioc (-1) 0 ×ˢ ball 0 1 with hW
  set K : Set (ℝ × 𝔼 d) := Icc (-(3 / 4)) 0 ×ˢ closedBall 0 (3 / 4) with hK
  have hKW : K ⊆ W := fun q hq ↦
    ⟨⟨by linarith [hq.1.1], hq.1.2⟩, closedBall_subset_ball (by norm_num) hq.2⟩
  -- the distance to the parabolic boundary
  set δ : ℝ × (𝔼 d) → ℝ := fun q ↦ min (3 / 4 - ‖q.2‖) (3 / 4 + q.1) with hδ
  have hδc : Continuous δ := by fun_prop
  have hδ0 : ∀ q ∈ K, 0 ≤ δ q := fun q hq ↦
    le_min (by linarith [mem_closedBall_zero_iff.1 hq.2]) (by linarith [hq.1.1])
  have hgc : ContinuousOn (fun q ↦ max (u q) 0 * δ q ^ γ) K :=
    ((hu.1.mono hKW).sup continuousOn_const).mul
      (hδc.continuousOn.rpow_const fun _ _ ↦ Or.inr hγ0.le)
  have hzK : z ∈ K :=
    ⟨⟨by linarith [hz.1.1], hz.1.2⟩, closedBall_subset_closedBall (by norm_num) hz.2⟩
  obtain ⟨z₀, hz₀K, hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : 𝔼 d) (3 / 4))).exists_isMaxOn ⟨z, hzK⟩ hgc
  have hmax' : ∀ q ∈ K, max (u q) 0 * δ q ^ γ ≤ max (u z₀) 0 * δ z₀ ^ γ := fun q hq ↦ hmax hq
  -- the bound at the maximum point
  have hbound : max (u z₀) 0 * δ z₀ ^ γ ≤ T₀ := by
    by_contra hcon
    push Not at hcon
    have hT₀1 : 1 ≤ T₀ := le_max_left _ _
    have hν0 : 0 < u z₀ := by
      by_contra h
      push Not at h
      rw [max_eq_right h, zero_mul] at hcon
      linarith
    have hδz : 0 < δ z₀ := by
      refine (hδ0 z₀ hz₀K).lt_of_ne fun h ↦ ?_
      rw [← h, Real.zero_rpow hγ0.ne', mul_zero] at hcon
      linarith
    rw [max_eq_left hν0.le] at hcon hmax'
    set ν := u z₀ with hν
    have hδ1 : δ z₀ ≤ 3 / 4 := (min_le_left _ _).trans (by linarith [norm_nonneg z₀.2])
    have hν1 : 1 ≤ ν := by
      have : δ z₀ ^ γ ≤ 1 := Real.rpow_le_one hδz.le (by linarith) hγ0.le
      nlinarith
    set s : ℝ := θ * (δ z₀ / 2) with hs
    have hs0 : 0 < s := by positivity
    have hsδ : s ≤ δ z₀ / 2 := mul_le_of_le_one_left (by positivity) hθ1
    have hs1 : s ≤ 1 := by linarith
    have hs2 : s ^ 2 ≤ s := by nlinarith
    have hδ1' : δ z₀ ≤ 3 / 4 - ‖z₀.2‖ := min_le_left _ _
    have hδ2' : δ z₀ ≤ 3 / 4 + z₀.1 := min_le_right _ _
    set P : Set (ℝ × 𝔼 d) := Ioc (z₀.1 - s ^ 2) z₀.1 ×ˢ ball z₀.2 s with hP
    have hPδ : ∀ q ∈ P, δ z₀ - s ≤ δ q := fun q hq ↦ by
      have h1 := norm_le_norm_add_norm_sub' q.2 z₀.2
      have h2 := mem_ball.1 hq.2
      rw [dist_eq_norm] at h2
      refine le_min (by linarith) (by linarith [hq.1.1])
    have hPK : P ⊆ K := fun q hq ↦ by
      have h1 := hPδ q hq
      have h2 : δ q ≤ 3 / 4 - ‖q.2‖ := min_le_left _ _
      have h3 : δ q ≤ 3 / 4 + q.1 := min_le_right _ _
      exact ⟨⟨by linarith, hq.1.2.trans hz₀K.1.2⟩, mem_closedBall_zero_iff.2 (by linarith)⟩
    have hupper : ∀ q ∈ P, u q ≤ κ * ν := fun q hq ↦ by
      have h1 : δ z₀ * (1 - θ / 2) ≤ δ q := by
        refine le_trans (le_of_eq ?_) (hPδ q hq)
        rw [hs]
        ring
      have h2 := Real.rpow_le_rpow (by positivity) h1 hγ0.le
      rw [Real.mul_rpow hδz.le hθ2.le] at h2
      have h3 := (mul_le_mul_of_nonneg_left h2 (le_max_right (u q) 0)).trans (hmax' q (hPK hq))
      have h4 : 0 < δ z₀ ^ γ := by positivity
      have h5 : max (u q) 0 * (1 - θ / 2) ^ γ ≤ ν := by
        refine le_of_mul_le_mul_right ?_ h4
        linarith
      have h6 : 0 < (1 - θ / 2) ^ γ := by positivity
      calc u q ≤ max (u q) 0 := le_max_left _ _
        _ ≤ ν / (1 - θ / 2) ^ γ := (le_div_iff₀ h6).2 h5
        _ = κ * ν := by rw [hκ, Real.rpow_neg hθ2.le]; ring
    -- the weak Harnack inequality for `κν − u`
    have hw := IsParabolicPucciSub.isNonnegSuper (lam := lam) (Lam := Lam) (f := f)
      (hu.mono (hPK.trans hKW)) (hf.mono (hPK.trans hKW)) (e := η)
      ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hPK.trans hKW))).trans hfη) hupper
    have h1 := hweak _ _ η z₀ s hs0 hη0.le hw z₀
      ⟨⟨by linarith [sq_nonneg (κ₀ * s)], le_rfl⟩, mem_closedBall_self (by positivity)⟩
    set A : Set (ℝ × 𝔼 d) :=
      Ioc (z₀.1 - 13 * (κ₀ * s) ^ 2) (z₀.1 - 9 * (κ₀ * s) ^ 2) ×ˢ ball z₀.2 (κ₀ * s) with hA
    have hκs : 0 < κ₀ * s := by positivity
    have hAP : A ⊆ P := by
      have h2 : κ₀ * s ≤ 1 / 4 * s := by gcongr
      refine Set.prod_mono (Ioc_subset_Ioc ?_ ?_) (ball_subset_ball (by linarith))
      · nlinarith
      · linarith [sq_nonneg (κ₀ * s)]
    have hAv : volume A = ENNReal.ofReal (4 * ω * (κ₀ * s) ^ (d + 2)) := by
      have h2 : 0 ≤ z₀.1 - 9 * (κ₀ * s) ^ 2 - (z₀.1 - 13 * (κ₀ * s) ^ 2) := by
        linarith [sq_nonneg (κ₀ * s)]
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      rw [hA, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
        Measure.addHaar_ball volume _ hκs.le, finrank_euclideanSpace_fin,
        ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : 𝔼 d)) (r := 1)).ne,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h2]
      congr 1
      ring
    have h2 : (C * (κ * ν - ν + s ^ (d / (d + 1) : ℝ) * η)) ^ ε ≤ (ν / 2) ^ ε / 2 := by
      have h3 : s ^ (d / (d + 1) : ℝ) ≤ 1 := Real.rpow_le_one hs0.le hs1 (by positivity)
      have h4 : κ * ν - ν + s ^ (d / (d + 1) : ℝ) * η ≤ 2 * η * ν := by
        have h5 : (κ - 1) * ν ≤ η * ν := by
          gcongr
          linarith
        have h6 : s ^ (d / (d + 1) : ℝ) * η ≤ 1 * η := by gcongr
        have h7 : η * 1 ≤ η * ν := by gcongr
        linarith
      have h5 : 0 ≤ κ * ν - ν + s ^ (d / (d + 1) : ℝ) * η := by
        have : 0 ≤ (κ - 1) * ν := mul_nonneg (by linarith) hν0.le
        have : 0 ≤ s ^ (d / (d + 1) : ℝ) * η := by positivity
        linarith
      calc (C * (κ * ν - ν + s ^ (d / (d + 1) : ℝ) * η)) ^ ε
          ≤ (C * (2 * η * ν)) ^ ε := by gcongr
        _ = ((1 / 2) ^ (1 / ε) * (ν / 2)) ^ ε := by
            congr 1
            rw [hη]
            field_simp
            norm_num
        _ = (ν / 2) ^ ε / 2 := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
              one_div_mul_cancel hε.ne', Real.rpow_one]
            ring
    have h3 := rpow_mul_volume_le (measurableSet_Ioc.prod measurableSet_ball)
      (by rw [hAv]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (by rw [hAv]; exact ENNReal.ofReal_ne_top) (hu.1.mono (hAP.trans (hPK.trans hKW))) hκ1 hν0 hε
      hp (h1.trans (ENNReal.ofReal_le_ofReal h2))
    have h4 : (ν / 2) ^ p * (4 * ω * (κ₀ * s) ^ (d + 2)) ≤ 2 := by
      have h5 := h3.trans (mul_le_mul_right ((lintegral_mono_set (hAP.trans
        (hPK.trans hKW))).trans hI) 2)
      rw [mul_one, hAv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
        ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h5
      exact h5
    -- the contradiction
    have h5 : (ν * δ z₀ ^ γ) ^ p ≤ L := by
      rw [Real.mul_rpow hν0.le (by positivity), ← Real.rpow_mul hδz.le, hγ,
        div_mul_cancel₀ _ hp.ne']
      have h6 : δ z₀ ^ (d + 2 : ℝ) = (2 / (κ₀ * θ)) ^ (d + 2) * (κ₀ * s) ^ (d + 2) := by
        rw [← mul_pow, hs, show 2 / (κ₀ * θ) * (κ₀ * (θ * (δ z₀ / 2))) = δ z₀ by field_simp]
        exact_mod_cast Real.rpow_natCast (δ z₀) (d + 2)
      have h7 : ν ^ p = 2 ^ p * (ν / 2) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        ring
      rw [h6, h7, hL]
      have h8 : (ν / 2) ^ p * (κ₀ * s) ^ (d + 2) ≤ 1 / (2 * ω) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc 2 ^ p * (ν / 2) ^ p * ((2 / (κ₀ * θ)) ^ (d + 2) * (κ₀ * s) ^ (d + 2))
          = 2 ^ p * (2 / (κ₀ * θ)) ^ (d + 2) * ((ν / 2) ^ p * (κ₀ * s) ^ (d + 2)) := by ring
        _ ≤ _ := by gcongr
    have h6 := Real.rpow_le_rpow (by positivity) h5 (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one] at h6
    exact absurd hcon (not_lt.2 (h6.trans (le_max_right _ _)))
  -- conclusion
  have h1 : (1 / 4 : ℝ) ≤ δ z :=
    le_min (by linarith [mem_closedBall_zero_iff.1 hz.2]) (by linarith [hz.1.1])
  have h2 : (1 / 4 : ℝ) ^ γ ≤ δ z ^ γ := Real.rpow_le_rpow (by norm_num) h1 hγ0.le
  have h3 : (1 / 4 : ℝ) ^ γ * 4 ^ γ = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  calc u z ≤ max (u z) 0 * ((1 / 4 : ℝ) ^ γ * 4 ^ γ) := by
        rw [h3, mul_one]
        exact le_max_left _ _
    _ ≤ max (u z) 0 * δ z ^ γ * 4 ^ γ := by
        rw [← mul_assoc]
        gcongr
    _ ≤ T₀ * 4 ^ γ := by
        gcongr
        exact (hmax' z hzK).trans hbound

/-- **The local maximum principle** for subsolutions, for every exponent `p > 0`. The number `a` is
an upper bound for the average `(⨍ (u⁺)ᵖ)^{1/p}` over the cylinder. -/
theorem exists_le_of_isParabolicPucciSub (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ) (e a : ℝ) (z₀ : ℝ × 𝔼 d) (r : ℝ), 0 < r → 0 ≤ e →
      0 ≤ a → IsParabolicPucciSub lam Lam f (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r) u →
      ContinuousOn f (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r) →
      eLpNorm f (d + 1 : ℕ) (volume.restrict (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r)) ≤
        ENNReal.ofReal e →
      ⨍⁻ q in Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r, ENNReal.ofReal (max (u q) 0 ^ p) ∂volume ≤
        ENNReal.ofReal (a ^ p) →
      ∀ z ∈ Icc (z₀.1 - (r / 2) ^ 2) z₀.1 ×ˢ closedBall z₀.2 (r / 2),
        u z ≤ C * (a + r ^ (d / (d + 1) : ℝ) * e) := by
  obtain ⟨T, η, hT, hη, hcore⟩ := exists_le_of_isParabolicPucciSub_core (d := d) hd hl hlL hp
  set ω : ℝ≥0∞ := volume (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : 𝔼 d) 1) with hω
  have hω0 : ω ≠ 0 := by
    rw [hω, Measure.volume_eq_prod, Measure.prod_prod]
    exact mul_ne_zero (by simp) (measure_ball_pos _ _ one_pos).ne'
  have hωt : ω ≠ ∞ := by
    rw [hω, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  set β : ℝ := ω.toReal with hβ
  have hβ0 : 0 < β := ENNReal.toReal_pos hω0 hωt
  have hωβ : ω = ENNReal.ofReal β := (ENNReal.ofReal_toReal hωt).symm
  set B : ℝ := β ^ (1 / p) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨T * (B + 1 / η), by positivity,
    fun u f e a z₀ r hr he ha hu hf hfe hI z hz ↦ ?_⟩
  set γ : ℝ := d / (d + 1) with hγ
  have hrγ : 0 < r ^ γ := by positivity
  set F := parabolicMap z₀ r with hF
  have hr2 : 0 < r ^ 2 := by positivity
  have hpre : F ⁻¹' (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r) = Ioc (-1) 0 ×ˢ ball 0 1 := by
    ext ⟨s, y⟩
    rw [mem_preimage, mem_prod, mem_prod]
    refine and_congr ?_ ?_
    · simp only [hF, parabolicMap, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
    · simp only [hF, parabolicMap, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero,
        norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_iff_lt_one_right hr
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r)) :=
    hf.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_ball)
  have hFz : F ((z.1 - z₀.1) / r ^ 2, r⁻¹ • (z.2 - z₀.2)) = z := by
    simp only [hF, parabolicMap]
    ext1
    · simp only
      field_simp
      ring
    · simp [smul_smul, hr.ne']
  -- the bound for every number `τ` larger than the right-hand side
  have key : ∀ τ : ℝ, B * a + r ^ γ * e / η < τ → u z ≤ T * τ := by
    intro τ hτ
    have h0 : 0 ≤ B * a := by positivity
    have h0' : 0 ≤ r ^ γ * e / η := by positivity
    have hτ0 : 0 < τ := by linarith
    have hv : IsParabolicPucciSub lam Lam (fun q ↦ τ⁻¹ * (r ^ 2 * f (F q)))
        (Ioc (-1) 0 ×ˢ ball 0 1) (fun q ↦ τ⁻¹ * u (F q)) := by
      have h1 := (hu.comp_affine z₀ hr).affine (inv_pos.2 hτ0) 0
      rw [← hpre]
      simpa using h1
    have h1 := hcore _ _ hv (by
        rw [← hpre]
        exact continuousOn_const.mul (continuousOn_const.mul (hf.comp
          (contDiff_parabolicMap z₀ r (n := 0)).continuous.continuousOn fun _ hq ↦ hq))) (by
        change eLpNorm (τ⁻¹ • fun q ↦ r ^ 2 * f (parabolicMap z₀ r q)) _ _ ≤ _
        rw [← hpre, eLpNorm_const_smul, eLpNorm_comp_parabolicMap z₀ hr hfm,
          Real.eNorm_of_nonneg (by positivity)]
        calc ENNReal.ofReal τ⁻¹ * (ENNReal.ofReal (r ^ (d / (d + 1) : ℝ)) * _)
            ≤ ENNReal.ofReal τ⁻¹ * (ENNReal.ofReal (r ^ γ) * ENNReal.ofReal e) := by gcongr
          _ ≤ ENNReal.ofReal η := by
              rw [← ENNReal.ofReal_mul hrγ.le, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [inv_mul_le_iff₀ hτ0, ← div_le_iff₀ hη]
              linarith) (by
        have h2 := (setLAverage_comp_parabolicMap z₀ hr _ _).trans_le hI
        rw [← hF, hpre, setLAverage_eq, ENNReal.div_le_iff hω0 hωt, hωβ,
          ← ENNReal.ofReal_mul (by positivity)] at h2
        calc ∫⁻ q in Ioc (-1 : ℝ) 0 ×ˢ ball (0 : 𝔼 d) 1,
              ENNReal.ofReal (max (τ⁻¹ * u (F q)) 0 ^ p)
            = ∫⁻ q in Ioc (-1 : ℝ) 0 ×ˢ ball (0 : 𝔼 d) 1,
                ENNReal.ofReal (τ⁻¹ ^ p) * ENNReal.ofReal (max (u (F q)) 0 ^ p) := by
              refine lintegral_congr fun q ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity)
                (le_max_right _ _), mul_max_of_nonneg _ _ (inv_nonneg.2 hτ0.le), mul_zero]
          _ ≤ ENNReal.ofReal (τ⁻¹ ^ p) * ENNReal.ofReal (a ^ p * β) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              gcongr
          _ = ENNReal.ofReal ((τ⁻¹ * (B * a)) ^ p) := by
              rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) h0,
                Real.mul_rpow hB0.le ha, hB, ← Real.rpow_mul hβ0.le, one_div_mul_cancel hp.ne',
                Real.rpow_one, mul_comm β]
          _ ≤ 1 := by
              rw [ENNReal.ofReal_le_one]
              refine Real.rpow_le_one (by positivity) ?_ hp.le
              rw [inv_mul_le_one₀ hτ0]
              linarith) ((z.1 - z₀.1) / r ^ 2, r⁻¹ • (z.2 - z₀.2)) (by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [le_div_iff₀ hr2]
          linarith [hz.1.1]
        · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hz.1.2]) hr2.le
        · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
            inv_mul_le_iff₀ hr, ← dist_eq_norm]
          linarith [mem_closedBall.1 hz.2])
    rw [hFz, inv_mul_le_iff₀ hτ0] at h1
    linarith
  set τ₀ : ℝ := B * a + r ^ γ * e / η with hτ₀
  have h1 : u z ≤ T * τ₀ := by
    refine ge_of_tendsto (((continuous_const.mul continuous_id).tendsto τ₀).mono_left
      (nhdsWithin_le_nhds (s := Ioi τ₀))) (eventually_nhdsWithin_of_forall fun τ hτ ↦ key τ hτ)
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  have h2 : 0 ≤ 1 / η * a := by positivity
  have h3 : 0 ≤ B * (r ^ γ * e) := by positivity
  calc τ₀ = B * a + 1 / η * (r ^ γ * e) := by rw [hτ₀]; ring
    _ ≤ _ := by linarith

end EllipticRegularity.Parabolic
