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
    ring).neg_of_zero
  have e2 : (fun (t : ℝ) (x : E) ↦ -(-u t x - -N * t)) = fun t x ↦ u t x - N * t := by
    funext t x
    ring
  exact (e2 ▸ h1).memPFDGPlus hd hs hs1 hK hR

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

/-- The integral in time of the total mass of `w ≤ |u|`, if the total mass of `|u|` is bounded at
almost every time. -/
private theorem HasParabolicEnergy.integral_totalMass_le (hs : 0 < s) {Ω : Set E}
    {u w : ℝ → E → ℝ} {t₀ R M : ℝ} {x₀ : E} (hR : 0 < R)
    (hw : HasParabolicEnergy s (Icc (t₀ - R ^ (2 * s)) t₀) Ω w)
    (hu : HasParabolicEnergy s (Icc (t₀ - R ^ (2 * s)) t₀) Ω u) (hwu : ∀ t y, w t y ≤ |u t y|)
    (hM : ∀ᵐ t ∂volume.restrict (Icc (t₀ - R ^ (2 * s)) t₀),
      R ^ (2 * s) * totalMass s x₀ R (fun y ↦ |u t y|) ≤ M) :
    ∫ τ in (t₀ - R ^ (2 * s))..t₀, totalMass s x₀ R (w τ) ≤ M := by
  have hl : 0 < R ^ (2 * s) := by positivity
  have hT₀ : t₀ - R ^ (2 * s) ≤ t₀ := sub_le_self _ hl.le
  calc _ ≤ ∫ _ in (t₀ - R ^ (2 * s))..t₀, M / R ^ (2 * s) := by
        refine intervalIntegral.integral_mono_ae_restrict hT₀
          (hw.intervalIntegrable_totalMass hs hT₀ Subset.rfl x₀ hR) intervalIntegrable_const ?_
        filter_upwards [hM, hw.ae_integrableWeighted Subset.rfl,
          hu.ae_integrableWeighted Subset.rfl] with τ h3 h4 h5
        rw [le_div_iff₀ hl, mul_comm]
        exact (mul_le_mul_of_nonneg_left (totalMass_mono hs h4 h5.abs (hwu τ) x₀ hR) hl.le).trans h3
    _ = M := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, mul_div_cancel₀ _ hl.ne']

/-- The tail with respect to a smaller ball in terms of the total mass. -/
private theorem fractionalTail_le_mul_totalMass (hs : 0 < s) {v : E → ℝ}
    (hv : IntegrableWeighted (2 * s) v) {x₀ : E} {κ R : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hR : 0 < R) : fractionalTail d s v x₀ (κ * R) ≤ ENNReal.ofReal
      ((2 / κ) ^ ((d : ℝ) + 2 * s) * (R ^ (2 * s) * totalMass s x₀ R fun y ↦ |v y|)) := by
  have hρR : κ * R ≤ R := mul_le_of_le_one_left hR.le hκ1
  rw [fractionalTail_eq_farMass hs hv x₀ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 := farMass_le_totalMass hs hv.abs (by positivity : 0 < κ * R) hρR
    (mem_ball_self hR (x := x₀))
  rw [mul_div_mul_right _ _ hR.ne'] at h5
  have h6 := farMass_nonneg s x₀ (κ * R) fun y ↦ |v y|
  calc _ ≤ R ^ (2 * s) * ((2 / κ) ^ ((d : ℝ) + 2 * s) * totalMass s x₀ R fun y ↦ |v y|) := by gcongr
    _ = _ := by ring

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
  obtain ⟨κ₀, hκ₀0, hκ₀1, hκ₀2⟩ := exists_mul_rpow_le_of_pos (by positivity : 0 < 2 * s) 1
    one_half_pos (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨κ, hκ0, hκ⟩ := exists_between (lt_min (half_pos hκ₀0)
    (sub_pos.2 (Real.rpow_lt_rpow (half_pos hκ₀0).le (half_lt_self hκ₀0) (by positivity :
      0 < 2 * s))))
  obtain ⟨hκ1, hκ2⟩ := lt_min_iff.1 hκ
  set D := 2 * C₁ + (2 / κ₀) ^ ((d : ℝ) + 2 * s) + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨κ, α, D + C₂ * κ₀⁻¹ ^ α * D, hκ0, hα, by positivity,
    fun K x₀ t₀ R N M Ω f u hK hR hRR hΩ hN hNM hu hf hM ↦ ?_⟩
  have hl : 0 < R ^ (2 * s) := by positivity
  have hM0 : 0 ≤ M := (mul_nonneg hN hl.le).trans hNM
  have hDM : 0 ≤ C₁ * M ∧ 0 ≤ (2 / κ₀) ^ ((d : ℝ) + 2 * s) * M := ⟨by positivity, by positivity⟩
  set ρ := κ₀ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R / 4 := by nlinarith
  have hρs : ρ ^ (2 * s) = κ₀ ^ (2 * s) * R ^ (2 * s) := Real.mul_rpow hκ₀0.le hR.le
  have hρl : ρ ^ (2 * s) ≤ R ^ (2 * s) / 2 := by nlinarith
  -- the bound on the smaller cylinder
  have hup : ∀ g w : ℝ → E → ℝ, IsParabolicNonlocalSol s (Icc (t₀ - R ^ (2 * s)) t₀) Ω K g w →
      (∀ t ∈ Icc (t₀ - R ^ (2 * s)) t₀, ∀ᵐ x : E, x ∈ Ω → |g t x| ≤ N) →
      (∀ t y, w t y ≤ |u t y|) → ∀ t ∈ Icc (t₀ - R ^ (2 * s) / 2) t₀,
        ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)), w t x ≤ D * M := by
    intro g w hw hg hwu t ht
    filter_upwards [h1 K x₀ t₀ R N Ω w hK hR hRR hΩ hN (hw.sub.of_le hN fun t ht ↦
      (hg t ht).mono fun x hx hxΩ ↦ (abs_le.1 (hx hxΩ)).2) t ht] with x hx
    linarith [mul_le_mul_of_nonneg_left
      (add_le_add (hw.1.integral_totalMass_le hs hR hu.1 hwu hM) hNM) hC₁.le, hDM.2]
  have hI := Icc_sub_rpow_subset hs hρ0.le (by linarith : ρ ≤ R) t₀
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
    refine (fractionalTail_le_mul_totalMass hs h4 hκ₀0 (by linarith) hR).trans
      (ENNReal.ofReal_le_ofReal ?_)
    linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2 / κ₀) ^ ((d : ℝ) + 2 * s)),
      hDM.1]
  have hsubρ : ball x₀ ρ ⊆ Ω := (ball_subset_ball (by linarith)).trans hΩ
  have hmem := IsParabolicNonlocalSol.mem_pfdgClass hd hs hs1 hK
    (by linarith [le_max_left R₀ 0] : ρ ≤ max R₀ 0) hN (hu.mono hI hsubρ) fun t ht ↦
      (hf t (hI ht)).mono fun x hx hxρ ↦ hx (hsubρ hxρ)
  obtain ⟨v, hv1, hv2⟩ := h2 t₀ x₀ ρ N (D * M) hρ0 hN
    (by linarith [mul_le_mul_of_nonneg_left hρl hN, hDM.1, hDM.2, mul_nonneg hN hl.le])
    u hmem hbd htail
  have hJ : Icc (t₀ - κ * R ^ (2 * s)) t₀ ⊆ Icc (t₀ - ρ ^ (2 * s) + (ρ / 2) ^ (2 * s)) t₀ := by
    refine Icc_subset_Icc_left ?_
    rw [hρs, hρ, mul_div_right_comm, Real.mul_rpow (by positivity) hR.le]
    linarith [mul_le_mul_of_nonneg_right hκ2.le hl.le]
  have hB : ball x₀ (κ * R) ⊆ ball x₀ (ρ / 2) :=
    ball_subset_ball (by linarith [mul_le_mul_of_nonneg_right hκ1.le hR.le])
  have hC' : 0 ≤ C₂ * κ₀⁻¹ ^ α * D := by positivity
  refine ⟨v, fun t ht ↦ ⟨ae_restrict_of_ae_restrict_of_subset hB (hv1 t (hJ ht)).1, fun x hx ↦
    ((hv1 t (hJ ht)).2 x (hB hx)).trans (by gcongr; linarith)⟩, fun t ht x hx t' ht' x' hx' ↦ ?_⟩
  refine (hv2 t (hJ ht) x (hB hx) t' (hJ ht') x' (hB hx')).trans ?_
  rw [hρ, ← div_div, div_right_comm, div_eq_inv_mul _ κ₀, Real.mul_rpow (by positivity)
    (by positivity)]
  have h3 : 0 ≤ D * ((dist x x' + |t - t'| ^ (1 / (2 * s))) / R) ^ α * M := by positivity
  linarith

end EllipticRegularity
