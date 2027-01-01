import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.Holder
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.LocalMaximum

/-!
# Interior regularity for the parabolic nonlocal equation
 Weak solutions of `∂ₜu + L_{K(t)} u = f` with bounded `f` are locally bounded and Hölder continuous
in space and time, with the distance `|x − x'| + |t − t'|^{1/(2s)}`
(`exists_holder_of_isParabolicNonlocalSol`). The bound is in terms of the essential supremum in time
of `R^{2s} ∫ |u(t, y)| max(R, |y − x₀|)^{−d−2s} dy`, which contains the average over `B_R(x₀)` and
the tail.

## References

* L. Caffarelli, C. H. Chan, A. Vasseur, *Regularity theory for parabolic nonlinear integral
  operators*, J. Amer. Math. Soc. 24 (2011).
* M. Felsinger, M. Kassmann, *Local regularity for parabolic nonlocal operators*, Comm. Partial
  Differential Equations 38 (2013).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal Interval

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Subsolutions for a bounded right-hand side** in the upper De Giorgi class: `u − N t` belongs
to the class. -/
theorem IsParabolicNonlocalSub.memPFDGPlus_sub_mul (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    {K : ℝ → E → E → ℝ} (hK : IsParabolicNonlocalKernel s lam Lam A K) {I : Set ℝ} {z : E}
    {R R₀ N : ℝ} (hR : R ≤ R₀) {u : ℝ → E → ℝ}
    (hu : IsParabolicNonlocalSub s I (ball z R) K (fun _ _ ↦ N) u) :
    MemPFDGPlus s (lam / 2) (lam / 2 * caccioppoliConst d s lam Lam A R₀) I (ball z R)
      fun t x ↦ u t x - N * t := by
  have h1 := (hu.neg.sub_primitive hs (P := fun t ↦ -N * t) (by fun_prop) fun a b _ _ ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring).neg
  have e1 : (fun (t : ℝ) (x : E) ↦ -(0 : ℝ → E → ℝ) t x) = 0 := by
    funext t x
    simp
  have e2 : (fun (t : ℝ) (x : E) ↦ -(-u t x - -N * t)) = fun t x ↦ u t x - N * t := by
    funext t x
    ring
  rw [e1, e2] at h1
  exact h1.memPFDGPlus hd hs hs1 hK hR

/-- **Weak solutions with bounded right-hand sides are in the parabolic De Giorgi class**. -/
theorem IsParabolicNonlocalSol.mem_pfdgClass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    {K : ℝ → E → E → ℝ} (hK : IsParabolicNonlocalKernel s lam Lam A K) {x₀ : E}
    {t₀ R R₀ N : ℝ} (hR : R ≤ R₀) (hN : 0 ≤ N) {f u : ℝ → E → ℝ}
    (hu : IsParabolicNonlocalSol s (Icc (t₀ - R ^ (2 * s)) t₀) (ball x₀ R) K f u)
    (hf : ∀ t ∈ Icc (t₀ - R ^ (2 * s)) t₀, ∀ᵐ x : E, x ∈ ball x₀ R → |f t x| ≤ N) :
    u ∈ pfdgClass s (lam / 2) (lam / 2 * caccioppoliConst d s lam Lam A R₀) N t₀ x₀ R :=
  ⟨hu.1.measurable,
    (hu.sub.of_le hN fun t ht ↦ (hf t ht).mono fun x hx hxR ↦
      (abs_le.1 (hx hxR)).2).memPFDGPlus_sub_mul hd hs hs1 hK hR,
    (hu.neg.sub.of_le hN fun t ht ↦ (hf t ht).mono fun x hx hxR ↦ by
      linarith [(abs_le.1 (hx hxR)).1]).memPFDGPlus_sub_mul hd hs hs1 hK hR⟩

/-- The total mass is monotone. -/
theorem totalMass_mono (hs : 0 < s) {v w : E → ℝ} (hv : IntegrableWeighted (2 * s) v)
    (hw : IntegrableWeighted (2 * s) w) (hvw : ∀ y, v y ≤ w y) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    totalMass s x₀ R v ≤ totalMass s x₀ R w :=
  integral_mono (hv.integrable_totalMass hs x₀ hR) (hw.integrable_totalMass hs x₀ hR) fun y ↦
    mul_le_mul_of_nonneg_right (max_le_max (hvw y) le_rfl) (by positivity)

/-- Weighted integrability of the absolute value. -/
theorem IntegrableWeighted.abs {σ : ℝ} {v : E → ℝ} (hv : IntegrableWeighted σ v) :
    IntegrableWeighted σ fun y ↦ |v y| :=
  hv.mono (continuous_abs.comp_aestronglyMeasurable hv.aestronglyMeasurable) fun y ↦
    (abs_abs (v y)).le

/-- The tail is the far mass of the absolute value, multiplied by `r^{2s}`. -/
theorem fractionalTail_eq_farMass (hs : 0 < s) {v : E → ℝ} (hv : IntegrableWeighted (2 * s) v)
    (z : E) {r : ℝ} (hr : 0 < r) :
    fractionalTail d s v z r = ENNReal.ofReal (r ^ (2 * s) * farMass s z r fun y ↦ |v y|) := by
  rw [fractionalTail, ENNReal.ofReal_mul (by positivity), farMass,
    ofReal_integral_eq_lintegral_ofReal (hv.abs.integrableOn_farMass hs z hr)
      (.of_forall fun y ↦ by positivity)]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  rw [max_eq_left (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]

/-- **Interior Hölder regularity** for weak solutions of `∂ₜu + L_{K(t)} u = f` with `|f| ≤ N`. If
`R^{2s} ∫ |u(t, y)| max(R, |y − x₀|)^{−d−2s} dy ≤ M` for almost every `t` and `N R^{2s} ≤ M`, then
`u` agrees on `[t₀ − κ R^{2s}, t₀] × B_{κR}(x₀)`, almost everywhere at every time, with a function
`v` which is bounded by `C M` and satisfies `|v(t, x) − v(t', x')| ≤ C ((|x − x'| + |t −
t'|^{1/(2s)})/R)^α M`. -/
theorem exists_holder_of_isParabolicNonlocalSol (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) (R₀ : ℝ) :
    ∃ κ α C : ℝ, 0 < κ ∧ 0 < α ∧ 0 < C ∧ ∀ (K : ℝ → E → E → ℝ) (x₀ : E) (t₀ R N M : ℝ) (Ω : Set E)
      (f u : ℝ → E → ℝ), IsParabolicNonlocalKernel s lam Lam A K → 0 < R → R ≤ R₀ →
      ball x₀ R ⊆ Ω → 0 ≤ N → N * R ^ (2 * s) ≤ M →
      IsParabolicNonlocalSol s (Icc (t₀ - R ^ (2 * s)) t₀) Ω K f u →
      (∀ t ∈ Icc (t₀ - R ^ (2 * s)) t₀, ∀ᵐ x : E, x ∈ Ω → |f t x| ≤ N) →
      (∀ᵐ t ∂volume.restrict (Icc (t₀ - R ^ (2 * s)) t₀),
        R ^ (2 * s) * totalMass s x₀ R (fun y ↦ |u t y|) ≤ M) →
      ∃ v : ℝ → E → ℝ, (∀ t ∈ Icc (t₀ - κ * R ^ (2 * s)) t₀,
          (∀ᵐ x ∂volume.restrict (ball x₀ (κ * R)), u t x = v t x) ∧
            ∀ x ∈ ball x₀ (κ * R), |v t x| ≤ C * M) ∧
        ∀ t ∈ Icc (t₀ - κ * R ^ (2 * s)) t₀, ∀ x ∈ ball x₀ (κ * R),
          ∀ t' ∈ Icc (t₀ - κ * R ^ (2 * s)) t₀, ∀ x' ∈ ball x₀ (κ * R),
            |v t x - v t' x'| ≤ C * ((dist x x' + |t - t'| ^ (1 / (2 * s))) / R) ^ α * M := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_le_integral_totalMass (d := d) hd hs hs1 hlam hA hLam R₀
  have hH := caccioppoliConst_nonneg (d := d) hs1 hlam hLam hA (le_max_right R₀ 0)
  obtain ⟨α, C₂, hα, hC₂, h2⟩ := exists_holder_of_mem_pfdgClass (d := d) hd hs hs1 (half_pos hlam)
    (mul_nonneg (half_pos hlam).le hH)
  -- the ratio of the radii
  obtain ⟨hκ0, hκ1, hκ2⟩ := mul_rpow_max_le hs one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_mul] at hκ0 hκ1 hκ2
  rw [Real.one_rpow, mul_one] at hκ2
  rw [mul_one] at hκ1
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = (1 / 2 : ℝ) ^ max 1 (1 / (2 * s)) / 2 := ⟨_, rfl⟩
  rw [← hκ₀] at hκ2
  have hκ₀0 : 0 < κ₀ := by rw [hκ₀]; positivity
  have hκ₀1 : κ₀ ≤ 1 / 4 := by rw [hκ₀]; linarith
  have hgap : 0 < κ₀ ^ (2 * s) - (κ₀ / 2) ^ (2 * s) :=
    sub_pos.2 (Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity))
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (κ₀ / 2) (κ₀ ^ (2 * s) - (κ₀ / 2) ^ (2 * s)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * C₁ + (2 / κ₀) ^ ((d : ℝ) + 2 * s) + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  refine ⟨κ, α, D + C₂ * κ₀⁻¹ ^ α * D, by rw [hκ]; exact lt_min (by positivity) hgap, hα,
    by positivity, fun K x₀ t₀ R N M Ω f u hK hR hRR hΩ hN hNM hu hf hM ↦ ?_⟩
  have hl : 0 < R ^ (2 * s) := by positivity
  have hM0 : 0 ≤ M := (mul_nonneg hN hl.le).trans hNM
  have hT₀ : t₀ - R ^ (2 * s) ≤ t₀ := sub_le_self _ hl.le
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = κ₀ * R := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρR : ρ ≤ R / 4 := by rw [hρ]; nlinarith
  have hρs : ρ ^ (2 * s) = κ₀ ^ (2 * s) * R ^ (2 * s) := by
    rw [hρ, Real.mul_rpow hκ₀0.le hR.le]
  have hρs2 : (ρ / 2) ^ (2 * s) = (κ₀ / 2) ^ (2 * s) * R ^ (2 * s) := by
    rw [hρ, mul_div_right_comm, Real.mul_rpow (by positivity) hR.le]
  have hρl : ρ ^ (2 * s) ≤ R ^ (2 * s) / 2 := by rw [hρs]; nlinarith
  -- the bound on the smaller cylinder
  have hmass : ∀ w : ℝ → E → ℝ, HasParabolicEnergy s (Icc (t₀ - R ^ (2 * s)) t₀) Ω w →
      (∀ t y, w t y ≤ |u t y|) → ∫ τ in (t₀ - R ^ (2 * s))..t₀, totalMass s x₀ R (w τ) ≤ M := by
    intro w hw hwu
    rw [intervalIntegral.integral_of_le hT₀, ← integral_Icc_eq_integral_Ioc]
    calc ∫ τ in Icc (t₀ - R ^ (2 * s)) t₀, totalMass s x₀ R (w τ)
        ≤ ∫ _ in Icc (t₀ - R ^ (2 * s)) t₀, M / R ^ (2 * s) := by
          refine integral_mono_ae (hw.integrableOn_totalMass hs Subset.rfl x₀ hR)
            (integrable_const _) ?_
          filter_upwards [hM, hw.ae_integrableWeighted Subset.rfl,
            hu.1.ae_integrableWeighted Subset.rfl] with τ h3 h4 h5
          rw [le_div_iff₀ hl, mul_comm]
          exact (mul_le_mul_of_nonneg_left (totalMass_mono hs h4 h5.abs (hwu τ) x₀ hR) hl.le).trans
            h3
      _ = M := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_sub_cancel,
            ENNReal.toReal_ofReal hl.le, mul_div_cancel₀ _ hl.ne']
  have hup : ∀ g w : ℝ → E → ℝ, IsParabolicNonlocalSol s (Icc (t₀ - R ^ (2 * s)) t₀) Ω K g w →
      (∀ t ∈ Icc (t₀ - R ^ (2 * s)) t₀, ∀ᵐ x : E, x ∈ Ω → |g t x| ≤ N) →
      (∀ t y, w t y ≤ |u t y|) → ∀ t ∈ Icc (t₀ - R ^ (2 * s) / 2) t₀,
        ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)), w t x ≤ D * M := by
    intro g w hw hg hwu t ht
    filter_upwards [h1 K x₀ t₀ R N Ω w hK hR hRR hΩ hN (hw.sub.of_le hN fun t ht ↦
      (hg t ht).mono fun x hx hxΩ ↦ (abs_le.1 (hx hxΩ)).2) t ht] with x hx
    refine hx.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (add_le_add (hmass w hw.1 hwu) hNM) hC₁.le
    have h4 : 0 ≤ (2 / κ₀) ^ ((d : ℝ) + 2 * s) * M := by positivity
    rw [hD]
    linarith
  have hI : Icc (t₀ - ρ ^ (2 * s)) t₀ ⊆ Icc (t₀ - R ^ (2 * s)) t₀ :=
    Icc_subset_Icc_left (by linarith)
  have hbd : ∀ t ∈ Icc (t₀ - ρ ^ (2 * s)) t₀, ∀ᵐ y ∂volume.restrict (ball x₀ ρ),
      |u t y| ≤ D * M := fun t ht ↦ by
    have ht' : t ∈ Icc (t₀ - R ^ (2 * s) / 2) t₀ := ⟨by linarith [ht.1], ht.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith))
      (hup f u hu hf (fun _ _ ↦ le_abs_self _) t ht'),
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith))
      (hup _ _ hu.neg (fun t ht ↦ (hf t ht).mono fun x hx hxΩ ↦ (abs_neg _).trans_le (hx hxΩ))
        (fun _ _ ↦ neg_le_abs _) t ht')] with y h3 h4
    exact abs_le.2 ⟨by linarith, h3⟩
  have htail : ∀ᵐ t ∂volume.restrict (Icc (t₀ - ρ ^ (2 * s)) t₀),
      fractionalTail d s (u t) x₀ ρ ≤ ENNReal.ofReal (D * M) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI hM,
      hu.1.ae_integrableWeighted hI] with t h3 h4
    rw [fractionalTail_eq_farMass hs h4 x₀ hρ0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := farMass_le_totalMass hs h4.abs hρ0 (by linarith : ρ ≤ R) (mem_ball_self hR (x := x₀))
    rw [show 2 * R / ρ = 2 / κ₀ by rw [hρ]; field_simp] at h5
    have h6 := totalMass_nonneg hR.le s x₀ fun y ↦ |u t y|
    calc ρ ^ (2 * s) * farMass s x₀ ρ (fun y ↦ |u t y|)
        ≤ R ^ (2 * s) * ((2 / κ₀) ^ ((d : ℝ) + 2 * s) * totalMass s x₀ R fun y ↦ |u t y|) := by
          have := farMass_nonneg s x₀ ρ fun y ↦ |u t y|
          gcongr
          linarith
      _ = (2 / κ₀) ^ ((d : ℝ) + 2 * s) * (R ^ (2 * s) * totalMass s x₀ R fun y ↦ |u t y|) := by ring
      _ ≤ (2 / κ₀) ^ ((d : ℝ) + 2 * s) * M := by gcongr
      _ ≤ D * M := by
          rw [hD]
          gcongr
          linarith
  have hsubρ : ball x₀ ρ ⊆ Ω := (ball_subset_ball (by linarith)).trans hΩ
  have hmem := IsParabolicNonlocalSol.mem_pfdgClass hd hs hs1 hK
    (by linarith [le_max_left R₀ 0] : ρ ≤ max R₀ 0) hN (hu.mono hI hsubρ) fun t ht ↦
      (hf t (hI ht)).mono fun x hx hxρ ↦ hx (hsubρ hxρ)
  obtain ⟨v, hv1, hv2⟩ := h2 t₀ x₀ ρ N (D * M) hρ0 hN
    (by
      have h3 : N * ρ ^ (2 * s) ≤ N * R ^ (2 * s) := by gcongr; linarith
      have h4 : 1 * M ≤ D * M := by
        gcongr
        rw [hD]
        linarith [(by positivity : 0 ≤ 2 * C₁ + (2 / κ₀) ^ ((d : ℝ) + 2 * s))]
      linarith) u hmem hbd htail
  have hJ : Icc (t₀ - κ * R ^ (2 * s)) t₀ ⊆ Icc (t₀ - ρ ^ (2 * s) + (ρ / 2) ^ (2 * s)) t₀ := by
    refine Icc_subset_Icc_left ?_
    have h3 : κ * R ^ (2 * s) ≤ (κ₀ ^ (2 * s) - (κ₀ / 2) ^ (2 * s)) * R ^ (2 * s) := by
      rw [hκ]
      gcongr
      exact min_le_right _ _
    rw [hρs, hρs2]
    linarith
  have hB : ball x₀ (κ * R) ⊆ ball x₀ (ρ / 2) := ball_subset_ball (by
    have h3 : κ * R ≤ κ₀ / 2 * R := by
      rw [hκ]
      gcongr
      exact min_le_left _ _
    rw [hρ]
    linarith)
  have hC' : 0 ≤ C₂ * κ₀⁻¹ ^ α * D := by positivity
  refine ⟨v, fun t ht ↦ ⟨ae_restrict_of_ae_restrict_of_subset hB (hv1 t (hJ ht)).1, fun x hx ↦
    ((hv1 t (hJ ht)).2 x (hB hx)).trans (by gcongr; linarith)⟩, fun t ht x hx t' ht' x' hx' ↦ ?_⟩
  have h3 := hv2 t (hJ ht) x (hB hx) t' (hJ ht') x' (hB hx')
  have h4 : 0 ≤ (dist x x' + |t - t'| ^ (1 / (2 * s))) / R := by positivity
  have e3 : (dist x x' + |t - t'| ^ (1 / (2 * s))) / ρ =
      κ₀⁻¹ * ((dist x x' + |t - t'| ^ (1 / (2 * s))) / R) := by
    rw [hρ]
    field_simp
  rw [e3, Real.mul_rpow (by positivity) h4] at h3
  calc |v t x - v t' x'| ≤ _ := h3
    _ = C₂ * κ₀⁻¹ ^ α * D * ((dist x x' + |t - t'| ^ (1 / (2 * s))) / R) ^ α * M := by ring
    _ ≤ _ := by
        gcongr
        linarith

end EllipticRegularity
