import PDEResearchLib.EllipticRegularity.Abstract.Elliptic.Viscosity.ABP
import PDEResearchLib.EllipticRegularity.Abstract.Elliptic.Viscosity.Harnack
import PDEResearchLib.EllipticRegularity.Abstract.Harnack
import PDEResearchLib.EllipticRegularity.Abstract.Covering.Euclidean
import PDEResearchLib.EllipticRegularity.Abstract.Iteration
import Mathlib.MeasureTheory.Integral.Average

/-!
# Krylov–Safonov theory for the Pucci classes

For viscosity solutions in the Pucci classes `S̲(λ, Λ, f)` (`𝓜⁺(D²u) ≥ f`) and `S̄(λ, Λ, f)`
(`𝓜⁻(D²u) ≤ f`) in `B_1 ⊆ ℝᵈ`, with `f` continuous (Caffarelli–Cabré, Ch. 4):

* `exists_setLAverage_rpow_le_mul_add_of_isPucciSuper` — **weak Harnack / `L^ε` estimate** (Thm
  4.8(2)): for `u ≥ 0` in `S̄`,
  `(⨍_{B_{1/4}} u^ε)^{1/ε} ≤ C (u(x) + ‖f‖_{L^d(B_1)})` for every `x ∈ B_{1/4}`;
* `localMax_isPucciSub` — **local maximum principle** (Thm 4.8(1)): for `u ∈ S̲` and any `p > 0`,
  `u(x) ≤ C_p ((⨍_{B_1} (u⁺)^p)^{1/p} + ‖f‖_{L^d(B_1)})` for `x ∈ B_{1/2}`;
* `exists_apply_le_mul_apply_add_of_isPucci` — **Harnack inequality** (Thm 4.3): for `u ≥ 0` in
  `S̲ ∩ S̄`,
  `u(x) ≤ C (u(y) + ‖f‖_{L^d(B_1)})` for `x, y ∈ B_{1/2}`;
* `holder_isPucci` — **interior Hölder estimate** (Prop 4.10): for `u ∈ S̲ ∩ S̄` with `|u| ≤ M` in
  `B_1`, `|u(x) − u(y)| ≤ C |x − y|^α (M + ‖f‖_{L^d(B_1)})` for `x, y ∈ B_{1/2}`.

`C, α, ε` depend only on `d, λ, Λ` (and `p`). The proof: the basic measure estimate (barrier + ABP,
Lemma 4.5) gives the dyadic point estimate, and the abstract engine (`Abstract/Harnack.lean`:
covering, `L^ε` lemma, layer cake) does the rest. Statements are in `ℝ≥0∞` so that infinite
integrals or norms make them trivially true rather than false.

The steps are in the helper files: `Abstract/Elliptic/Viscosity/Scaling.lean` (affine changes of variables),
`Abstract/Elliptic/Viscosity/MeasureEstimate.lean` (barrier and Lemma 4.5), `Abstract/Elliptic/Viscosity/PointEstimate.lean` (dyadic
point estimate and the `L^ε` estimate), `Abstract/Elliptic/Viscosity/WeakHarnack.lean`, `Abstract/Elliptic/Viscosity/LocalMax.lean` and
`Abstract/Elliptic/Viscosity/Harnack.lean`. The Hölder estimate is proved here: Harnack for `sup u − u` and `u − inf u`
on `B_r(x)` gives the oscillation decay `osc_{B_{r/2}} ≤ η osc_{B_r} + K r` (`η < 1`), and
`exists_le_rpow_of_le_mul_add` (`Abstract/Iteration.lean`) iterates it.
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

/-- **Weak Harnack inequality** for nonnegative supersolutions. -/
theorem exists_setLAverage_rpow_le_mul_add_of_isPucciSuper (d : ℕ) (hd : 0 < d) {lam Lam : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ u f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPucciSuper lam Lam f (ball 0 1) u → ContinuousOn f (ball 0 1) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ u x) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4),
        (⨍⁻ y in ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4), ENNReal.ofReal (u y ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (u x) + eLpNorm f d (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
  exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_unit hd hl hlL

/-- **Local maximum principle** for subsolutions. -/
theorem localMax_isPucciSub (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPucciSub lam Lam f (ball 0 1) u → ContinuousOn f (ball 0 1) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          ((⨍⁻ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ENNReal.ofReal (max (u y) 0 ^ p) ∂volume) ^ (1 / p) +
            eLpNorm f d (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
  localMax_isPucciSub_unit hd hl hlL hp

/-- **Harnack inequality** for nonnegative solutions of the Pucci inequalities. -/
theorem exists_apply_le_mul_apply_add_of_isPucci (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) : ∃ C : ℝ, 0 < C ∧ ∀ u f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPucciSub lam Lam f (ball 0 1) u → IsPucciSuper lam Lam f (ball 0 1) u →
      ContinuousOn f (ball 0 1) → (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ u x) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (u y) + eLpNorm f d (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
  exists_apply_le_mul_apply_add_of_isPucci_unit hd hl hlL

/-- `sup S ≤ c + inf S` when `s − s' ≤ c` for all `s, s' ∈ S`. -/
theorem csSup_le_add_csInf {S : Set ℝ} (hne : S.Nonempty) {c : ℝ}
    (h : ∀ s ∈ S, ∀ s' ∈ S, s - s' ≤ c) : sSup S ≤ c + sInf S := by
  have : sSup S - c ≤ sInf S := le_csInf hne fun s' hs' => by
    have := csSup_le hne fun s hs => (show s ≤ c + s' by linarith [h s hs s' hs'])
    linarith
  linarith

/-- **Interior Hölder estimate** for solutions of the Pucci inequalities. -/
theorem holder_isPucci (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ u f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPucciSub lam Lam f (ball 0 1) u → IsPucciSuper lam Lam f (ball 0 1) u →
      ContinuousOn f (ball 0 1) → ∀ M : ℝ, (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ M) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ENNReal.ofReal |u x - u y| ≤ ENNReal.ofReal (C * dist x y ^ α) *
          (ENNReal.ofReal M + eLpNorm f d (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  obtain ⟨CH, hCH, hH⟩ := exists_apply_le_mul_apply_add_of_isPucci_ball hd hl hlL
  set C₁ := max CH 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  set η := (C₁ - 1) / (C₁ + 1) with hη
  have hη0 : 0 ≤ η := div_nonneg (by linarith) (by linarith)
  have hη1 : η < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨α, C₀, hα, hC₀, hiter⟩ := exists_le_rpow_of_le_mul_add (θ := 1 / 2) (by norm_num)
    (by norm_num) hη0 hη1 one_pos
  refine ⟨α, 2 * 4 ^ α * (C₀ + 1), hα, by positivity,
    fun u f hsub hsup hfc M hM x hx y hy => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hρ : 0 < dist x y := dist_pos.2 hxy
  set F := eLpNorm f d (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  rcases eq_top_or_lt_top F with hF | hF
  · rw [hF, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  set Fr := F.toReal with hFr
  have hFr' : F = ENNReal.ofReal Fr := (ENNReal.ofReal_toReal hF.ne).symm
  have hFr0 : 0 ≤ Fr := ENNReal.toReal_nonneg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (mem_ball_self one_pos))
  have hball : ∀ r, r ≤ 1 / 2 → ball x r ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := fun r hr z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add z x, mem_ball_zero_iff.1 hx]
  -- Harnack in real form on `B_r(x)`, `r ≤ 1/2`
  have hHr : ∀ (v g : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ), 0 < r → r ≤ 1 / 2 →
      IsPucciSub lam Lam g (ball x r) v → IsPucciSuper lam Lam g (ball x r) v →
      ContinuousOn g (ball x r) → (∀ z ∈ ball x r, 0 ≤ v z) →
      eLpNorm g d (volume.restrict (ball x r)) ≤ F →
      ∀ z ∈ ball x (r / 2), ∀ z' ∈ ball x (r / 2), v z ≤ C₁ * (v z' + r * Fr) := by
    intro v g r hr hr2 hs hS hgc hv0 hg z hz z' hz'
    have hv' := hv0 z' (ball_subset_ball (by linarith) hz')
    have key := hH v g x r hr hs hS hgc hv0 z hz z' hz'
    have hle : ENNReal.ofReal (v z) ≤ ENNReal.ofReal (C₁ * (v z' + r * Fr)) := by
      refine key.trans ?_
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add hv' (by positivity),
        ENNReal.ofReal_mul hr.le, ← hFr']
      gcongr
      exact le_max_left _ _
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  -- the oscillation `ω(r) = sup_{B_r(x)} u − inf_{B_r(x)} u`
  set ω : ℝ → ℝ := fun r => sSup (u '' ball x r) - sInf (u '' ball x r) with hω
  have hbdd : ∀ r, r ≤ 1 / 2 → BddAbove (u '' ball x r) ∧ BddBelow (u '' ball x r) := fun r hr =>
    ⟨⟨M, by rintro _ ⟨z, hz, rfl⟩; exact (le_abs_self _).trans (hM z (hball r hr hz))⟩,
      ⟨-M, by rintro _ ⟨z, hz, rfl⟩; exact neg_le_of_abs_le (hM z (hball r hr hz))⟩⟩
  have hne : ∀ r, 0 < r → (u '' ball x r).Nonempty := fun r hr => ⟨u x, x, mem_ball_self hr, rfl⟩
  have hω0 : ∀ r, 0 < r → r ≤ 1 / 2 → 0 ≤ ω r := fun r hr hr2 =>
    sub_nonneg.2 (csInf_le_csSup (hne r hr) (hbdd r hr2).2 (hbdd r hr2).1)
  have hωmono : MonotoneOn ω (Set.Ioc 0 (1 / 2)) := by
    intro r hr r' hr' hrr'
    have hsub : u '' ball x r ⊆ u '' ball x r' := Set.image_mono (ball_subset_ball hrr')
    exact sub_le_sub (csSup_le_csSup (hbdd r' hr'.2).1 (hne r hr.1) hsub)
      (csInf_le_csInf (hbdd r' hr'.2).2 (hne r hr.1) hsub)
  have hstep : ∀ r, 0 < r → r ≤ 1 / 2 →
      ω (1 / 2 * r) ≤ η * ω r + 2 * C₁ / (C₁ + 1) * Fr * r ^ (1 : ℝ) := by
    intro r hr hr2
    set b := sSup (u '' ball x r)
    set a := sInf (u '' ball x r)
    have hub : ∀ z ∈ ball x r, u z ≤ b := fun z hz => le_csSup (hbdd r hr2).1 ⟨z, hz, rfl⟩
    have hla : ∀ z ∈ ball x r, a ≤ u z := fun z hz => csInf_le (hbdd r hr2).2 ⟨z, hz, rfl⟩
    have hsub' := hsub.mono (hball r hr2)
    have hsup' := hsup.mono (hball r hr2)
    have hfc' := hfc.mono (hball r hr2)
    have hF' : eLpNorm (fun z => 1 * -f z) d (volume.restrict (ball x r)) ≤ F := by
      simp only [one_mul]
      rw [show (fun z => -f z) = -f from rfl, eLpNorm_neg]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hball r hr2))
    have hF'' : eLpNorm (fun z => 1 * f z) d (volume.restrict (ball x r)) ≤ F := by
      simp only [one_mul]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hball r hr2))
    -- Harnack for `b − u` and for `u − a`
    have h1 := hHr (fun z => 1 * -u z + b) (fun z => 1 * -f z) r hr hr2
      ((isPucciSuper_neg_iff.1 hsup').affine hl hlL zero_le_one b)
      ((isPucciSuper_neg_iff.2 (by simpa using hsub')).affine hl hlL zero_le_one b)
      (continuousOn_const.mul hfc'.neg) (fun z hz => by linarith [hub z hz]) hF'
    have h2 := hHr (fun z => 1 * u z + -a) (fun z => 1 * f z) r hr hr2
      (hsub'.affine hl hlL zero_le_one (-a)) (hsup'.affine hl hlL zero_le_one (-a))
      (continuousOn_const.mul hfc') (fun z hz => by linarith [hla z hz]) hF''
    have hpair : ∀ z ∈ ball x (r / 2), ∀ z' ∈ ball x (r / 2),
        u z - u z' ≤ η * (b - a) + 2 * C₁ / (C₁ + 1) * Fr * r := by
      intro z hz z' hz'
      have e1 := h1 z' hz' z hz
      have e2 := h2 z hz z' hz'
      simp only [one_mul] at e1 e2
      have hpos : 0 < C₁ + 1 := by linarith
      have key : (C₁ + 1) * (u z - u z') ≤ (C₁ + 1) * (η * (b - a) + 2 * C₁ / (C₁ + 1) * Fr * r) := by
        have : (C₁ + 1) * (η * (b - a) + 2 * C₁ / (C₁ + 1) * Fr * r) =
            (C₁ - 1) * (b - a) + 2 * C₁ * Fr * r := by rw [hη]; field_simp
        rw [this]
        nlinarith
      exact le_of_mul_le_mul_left key hpos
    rw [Real.rpow_one, show 1 / 2 * r = r / 2 by ring]
    have hmain : sSup (u '' ball x (r / 2)) ≤
        (η * (b - a) + 2 * C₁ / (C₁ + 1) * Fr * r) + sInf (u '' ball x (r / 2)) := by
      refine csSup_le_add_csInf (hne _ (by positivity)) ?_
      rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
      exact hpair z hz z' hz'
    show sSup (u '' ball x (r / 2)) - sInf (u '' ball x (r / 2)) ≤ η * (b - a) + _
    linarith
  have hit := hiter ω (1 / 2) (2 * C₁ / (C₁ + 1) * Fr) (by norm_num) (by positivity) hω0 hωmono hstep
  -- `ω(1/2) ≤ 2M`, and the `L^d` term
  have hω12 : ω (1 / 2) ≤ 2 * M := by
    have h1 : sSup (u '' ball x (1 / 2)) ≤ M :=
      csSup_le (hne _ (by norm_num)) fun _ ⟨z, hz, hzu⟩ =>
        hzu ▸ (le_abs_self _).trans (hM z (hball _ le_rfl hz))
    have h2 : -M ≤ sInf (u '' ball x (1 / 2)) :=
      le_csInf (hne _ (by norm_num)) fun _ ⟨z, hz, hzu⟩ =>
        hzu ▸ neg_le_of_abs_le (hM z (hball _ le_rfl hz))
    simp only [hω]
    linarith
  have hK : 2 * C₁ / (C₁ + 1) * Fr * (1 / 2) ^ (1 : ℝ) ≤ Fr := by
    rw [Real.rpow_one, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  set ρ := dist x y with hρdef
  have hfinal : |u x - u y| ≤ 2 * 4 ^ α * (C₀ + 1) * ρ ^ α * (M + Fr) := by
    have h4ρ : (4 : ℝ) ^ α * ρ ^ α = (4 * ρ) ^ α := (Real.mul_rpow (by norm_num) hρ.le).symm
    rcases le_or_gt ρ (1 / 4) with hρ4 | hρ4
    · have hyb : y ∈ ball x (2 * ρ) := by rw [mem_ball, dist_comm]; linarith
      have hxb : x ∈ ball x (2 * ρ) := mem_ball_self (by positivity)
      have hb := hbdd (2 * ρ) (by linarith)
      have h1 : |u x - u y| ≤ ω (2 * ρ) := abs_sub_le_iff.2
        ⟨sub_le_sub (le_csSup hb.1 ⟨x, hxb, rfl⟩) (csInf_le hb.2 ⟨y, hyb, rfl⟩),
          sub_le_sub (le_csSup hb.1 ⟨y, hyb, rfl⟩) (csInf_le hb.2 ⟨x, hxb, rfl⟩)⟩
      have h2 := hit (2 * ρ) (by positivity) (by linarith)
      rw [show 2 * ρ / (1 / 2) = 4 * ρ by ring, ← h4ρ] at h2
      have h3 : 0 ≤ (4 : ℝ) ^ α * ρ ^ α := by positivity
      calc |u x - u y| ≤ C₀ * (4 ^ α * ρ ^ α) * (ω (1 / 2) + 2 * C₁ / (C₁ + 1) * Fr *
            (1 / 2) ^ (1 : ℝ)) := h1.trans h2
        _ ≤ C₀ * (4 ^ α * ρ ^ α) * (2 * M + Fr) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg h3 hM0, mul_nonneg h3 hFr0, mul_nonneg hC₀.le h3]
    · have h1 : |u x - u y| ≤ 2 * M := by
        have := hM x (ball_subset_ball (by norm_num) hx)
        have := hM y (ball_subset_ball (by norm_num) hy)
        rw [abs_le] at *
        constructor <;> linarith
      have h2 : 1 ≤ (4 : ℝ) ^ α * ρ ^ α := by
        rw [h4ρ]; exact Real.one_le_rpow (by linarith) hα.le
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 ^ α * ρ ^ α) hM0,
        mul_nonneg (by positivity : (0 : ℝ) ≤ 4 ^ α * ρ ^ α) hFr0, mul_nonneg hC₀.le hM0]
  rw [hFr', ← ENNReal.ofReal_add hM0 hFr0, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hfinal.trans_eq (by ring))

end EllipticRegularity
