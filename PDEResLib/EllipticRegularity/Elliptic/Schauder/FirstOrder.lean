import PDEResLib.EllipticRegularity.Elliptic.Schauder.Decay
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Iteration
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Representative

/-!
# Interior `C^{1,α}` estimates in divergence form

Weak solutions of `−∇·(A ∇u) + b·∇u = f − ∇·F` with Hölder continuous `A` and `F`, bounded `b` and
`f ∈ L^q`, `α ≤ 1 − d/q`, are of class `C^{1,α}` in the interior.

## Main results

* `exists_improvesAffine_of_isWeakSolution`: the approximation of a weak solution by affine
  functions improves from scale to scale.
* `exists_affine_approx_of_isWeakSolution`: the approximation by affine functions at one point, with
  conditions on the coefficients only at this point.
* `exists_contDiffOn_of_isWeakSolution_of_holder`: the **interior `C^{1,α}` estimate**.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 8.11.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- If the coefficients are continuous at a point along a set of full measure, then the ellipticity
bounds hold at this point. -/
theorem IsEllipticCoeff.of_continuousWithinAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {A : E → E →L[ℝ] E} {lam Lam : ℝ} (hA : IsEllipticCoeff Ω lam Lam A) {S : Set E}
    (hS : ∀ᵐ x ∂volume.restrict (Ω : Set E), x ∈ S) {z : E} (hc : ContinuousWithinAt A S z)
    (hz : z ∈ Ω) :
    (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) ∧ ‖A z‖ ≤ Lam := by
  have h1 : ∀ᵐ x ∂(volume : Measure E), x ∈ (Ω : Set E) →
      ((∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) ∧ ‖A x‖ ≤ Lam) ∧ x ∈ S :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).1 ((hA.lower.and hA.upper).and hS)
  set T : Set E := {x | x ∈ (Ω : Set E) →
    ((∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) ∧ ‖A x‖ ≤ Lam) ∧ x ∈ S} with hT
  have h2 : z ∈ closure ((Ω : Set E) ∩ T) :=
    (Measure.dense_of_ae h1).open_subset_closure_inter Ω.isOpen hz
  have h3 : ContinuousWithinAt A ((Ω : Set E) ∩ T) z := hc.mono fun y hy ↦ (hy.2 hy.1).2
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · refine ContinuousWithinAt.closure_le h2 continuousWithinAt_const
      ((h3.clm_apply continuousWithinAt_const).inner continuousWithinAt_const) fun y hy ↦ ?_
    exact (hy.2 hy.1).1.1 ξ
  · exact ContinuousWithinAt.closure_le h2 h3.norm continuousWithinAt_const fun y hy ↦
      (hy.2 hy.1).1.2

/-- If the coefficients are continuous, then the ellipticity bounds hold at every point. -/
theorem IsEllipticCoeff.of_continuousOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E}
    {lam Lam : ℝ} (hA : IsEllipticCoeff Ω lam Lam A) (hc : ContinuousOn A Ω) {z : E} (hz : z ∈ Ω) :
    (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) ∧ ‖A z‖ ≤ Lam :=
  hA.of_continuousWithinAt (ae_restrict_mem Ω.isOpen.measurableSet) (hc z hz) hz

/-- The size `K_F R^{1+α} + R^{2−d/q} ‖f‖_{L^q(B_R(x))}` of the data in the `C^{1,α}` estimate. -/
def holderDataNorm (α KF : ℝ) (f : (𝔼 d) → ℝ) (q : ℝ≥0) (x : 𝔼 d) (R : ℝ) : ℝ :=
  KF * R ^ (1 + α) + R ^ (2 - (d : ℝ) / q) * (eLpNorm f q (volume.restrict (ball x R))).toReal

/-- The size of the data is nonnegative. -/
theorem holderDataNorm_nonneg {α KF : ℝ} (hKF : 0 ≤ KF) (f : (𝔼 d) → ℝ) (q : ℝ≥0) (x : 𝔼 d) {R : ℝ}
    (hR : 0 ≤ R) : 0 ≤ holderDataNorm α KF f q x R := by
  unfold holderDataNorm
  positivity

/-- For `α < 1` and small `θ`, the number `C θ²` is small with respect to `θ^{1+α}`. -/
theorem exists_mul_sq_le {α C θ₁ : ℝ} (hα1 : α < 1) (hC : 0 < C) (hθ₁ : 0 < θ₁) :
    ∃ θ, 0 < θ ∧ θ ≤ θ₁ ∧ C * θ ^ 2 ≤ θ ^ (1 + α) / 4 := by
  have h1α : 0 < 1 - α := by linarith
  set θ := min θ₁ ((1 / (4 * C)) ^ (1 / (1 - α))) with hθd
  have hθ : 0 < θ := lt_min hθ₁ (by positivity)
  refine ⟨θ, hθ, min_le_left _ _, ?_⟩
  set t := θ ^ (1 + α) with ht
  have h1 : θ ^ (1 - α) ≤ 1 / (4 * C) := by
    calc θ ^ (1 - α) ≤ ((1 / (4 * C)) ^ (1 / (1 - α))) ^ (1 - α) :=
          Real.rpow_le_rpow hθ.le (min_le_right _ _) h1α.le
      _ = 1 / (4 * C) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one]
  have h2 : θ ^ 2 = t * θ ^ (1 - α) := by
    rw [ht, ← Real.rpow_add hθ, ← Real.rpow_two]
    congr 1
    ring
  calc C * θ ^ 2 = C * t * θ ^ (1 - α) := by rw [h2]; ring
    _ ≤ C * t * (1 / (4 * C)) := by gcongr
    _ = t / 4 := by field_simp

/-- The size of the data of `u − ℓ` on the ball of radius `r = s R`, where `L = |∇ℓ|`. -/
theorem mul_data_le {α e s r R KA KF κ v B n L : ℝ} (hαe : α ≤ e) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hR : 0 < R) (hrs : r = s * R) (hv : 0 ≤ v) (hn : 0 ≤ n) (hL : 0 ≤ L)
    (h1 : KA * r ^ α ≤ κ * s ^ α) (h2 : B * r ≤ κ * s ^ α) :
    r * (KF * r ^ α + KA * r ^ α * L + (r ^ e * n + r * v * (L * B))) ≤
      s ^ (1 + α) * (KF * R ^ (1 + α) + R ^ (1 + e) * n + (1 + v) * κ * (R * L)) := by
  have hr : 0 < r := by rw [hrs]; positivity
  have hs1α : s ^ (1 + α) = s * s ^ α := by rw [Real.rpow_add hs0, Real.rpow_one]
  have hrα : r ^ α = s ^ α * R ^ α := by rw [hrs, Real.mul_rpow hs0.le hR.le]
  have a1 : r * (KF * r ^ α) = s ^ (1 + α) * (KF * R ^ (1 + α)) := by
    rw [hs1α, hrα, Real.rpow_add hR, Real.rpow_one, hrs]
    ring
  have a2 : r * (KA * r ^ α * L) ≤ s ^ (1 + α) * (κ * (R * L)) := by
    calc r * (KA * r ^ α * L) ≤ r * (κ * s ^ α * L) := by gcongr
      _ = _ := by rw [hs1α, hrs]; ring
  have a3 : r * (r ^ e * n) ≤ s ^ (1 + α) * (R ^ (1 + e) * n) := by
    have h3 : r * r ^ e = s ^ (1 + e) * R ^ (1 + e) := by
      rw [← Real.mul_rpow hs0.le hR.le, ← hrs, Real.rpow_add hr, Real.rpow_one]
    calc r * (r ^ e * n) = s ^ (1 + e) * (R ^ (1 + e) * n) := by
          rw [← mul_assoc, h3]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
  have a4 : r * (r * v * (L * B)) ≤ s ^ (1 + α) * (v * κ * (R * L)) := by
    calc r * (r * v * (L * B)) = r * v * L * (B * r) := by ring
      _ ≤ r * v * L * (κ * s ^ α) := by gcongr
      _ = _ := by rw [hs1α, hrs]; ring
  calc r * (KF * r ^ α + KA * r ^ α * L + (r ^ e * n + r * v * (L * B))) =
        r * (KF * r ^ α) + r * (KA * r ^ α * L) + (r * (r ^ e * n) + r * (r * v * (L * B))) := by
        ring
    _ ≤ s ^ (1 + α) * (KF * R ^ (1 + α)) + s ^ (1 + α) * (κ * (R * L)) +
        (s ^ (1 + α) * (R ^ (1 + e) * n) + s ^ (1 + α) * (v * κ * (R * L))) :=
      add_le_add (add_le_add a1.le a2) (add_le_add a3 a4)
    _ = _ := by ring

/-- A Hölder condition at the center of a ball bounds the oscillation on smaller balls. -/
theorem ae_norm_sub_le_of_holder_center {G : Type*} [NormedAddCommGroup G] {z : 𝔼 d} {g : (𝔼 d) → G}
    {K : ℝ≥0} {α r R : ℝ} (hα : 0 < α) (hrR : r ≤ R)
    (h : ∀ᵐ x ∂volume.restrict (ball z R), ‖g x - g z‖ ≤ K * dist x z ^ α) :
    ∀ᵐ x ∂volume.restrict (ball z r), ‖g x - g z‖ ≤ K * r ^ α := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) h,
    ae_restrict_mem measurableSet_ball] with x h1 hx
  exact h1.trans (by gcongr; exact (mem_ball.1 hx).le)

/-- A measurable function with bounded oscillation is in `L^p` of a ball. -/
theorem memLp_of_ae_norm_sub_le {G : Type*} [NormedAddCommGroup G] {z : 𝔼 d} {g : (𝔼 d) → G}
    {M r : ℝ} {p : ℝ≥0∞} (hg : AEStronglyMeasurable g (volume.restrict (ball z r)))
    (h : ∀ᵐ x ∂volume.restrict (ball z r), ‖g x - g z‖ ≤ M) :
    MemLp g p (volume.restrict (ball z r)) := by
  have : IsFiniteMeasure (volume.restrict (ball z r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine MemLp.of_bound hg (‖g z‖ + M) ?_
  filter_upwards [h] with x hx
  calc ‖g x‖ = ‖g z + (g x - g z)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by gcongr)

/-- **The approximation by affine functions improves.** Let `u` be a weak solution in `B_R(z)` with
Hölder continuous `A` and `F`. There are `θ ∈ (0, 1)` and `C` such that for every `ε > 0` the
improvement property holds on the balls of radius at most `σ R`, for a small `σ`. The conditions on
the oscillation of `A` and `F` are only used at the center `z`. -/
theorem exists_improvesAffine_of_isWeakSolution (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 1 < q) (hαq : α ≤ 1 - d / q) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ ∀ ε, 0 < ε → ∃ σ, 0 < σ ∧ σ ≤ 1 ∧
      ∀ (z : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ)
      (KA KF : ℝ≥0) (B : ℝ), 0 < R → IsWeakSolution ⟨ball z R, isOpen_ball⟩ A b f F u →
      IsEllipticCoeff ⟨ball z R, isOpen_ball⟩ lam Lam A →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖A x - A z‖ ≤ KA * dist x z ^ α) → KA * R ^ α ≤ κ →
      AEStronglyMeasurable b (volume.restrict (ball z R)) →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖b x‖ ≤ B) → 0 ≤ B → B * R ≤ κ →
      MemLp f q (volume.restrict (ball z R)) →
      AEStronglyMeasurable F (volume.restrict (ball z R)) →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖F x - F z‖ ≤ KF * dist x z ^ α) →
      ImprovesAffine 2 α θ ε (C * holderDataNorm α KF f q z R) (σ * R) z u := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  have hdq : (d : ℝ) < 2 * q := by
    have h1 : (d : ℝ) / q < 1 := by linarith
    rw [div_lt_one hq0] at h1
    linarith
  obtain ⟨C, θ₁, hC, hθ₁, hθ₁1, hdec⟩ := exists_affine_decay d hq hdq hlam Lam (2 * κ)
  -- the factor `θ`
  obtain ⟨θ, hθ, hθθ₁, hCθ⟩ := exists_mul_sq_le hα1 hC hθ₁
  have hθ1 : θ < 1 := hθθ₁.trans_lt hθ₁1
  set t := θ ^ (1 + α) with ht
  have ht0 : 0 < t := by positivity
  set D := (1 / θ) ^ (d : ℕ) with hD
  have hD0 : 0 < D := by positivity
  set v := volume.real (ball (0 : 𝔼 d) 1) ^ (1 / (q : ℝ)) with hv
  have hv0 : 0 ≤ v := by positivity
  refine ⟨θ, C * D, hθ, hθ1, by positivity, fun ε hε ↦ ?_⟩
  -- the factor `σ`
  set m := min 1 (min (t / 4 / (C * D * (2 * κ) + 1)) (ε / (C * D * (1 + v) * κ + 1))) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : C * D * (2 * κ) * m ≤ t / 4 := by
    have h1 : m ≤ t / 4 / (C * D * (2 * κ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 0 ≤ C * D * (2 * κ) := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hm2 : C * D * (1 + v) * κ * m ≤ ε := by
    have h1 : m ≤ ε / (C * D * (1 + v) * κ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 ≤ C * D * (1 + v) * κ := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set σ := m ^ (1 / α) with hσd
  have hσ : 0 < σ := by positivity
  have hσα : σ ^ α = m := by
    rw [hσd, ← Real.rpow_mul hm0.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hσ1 : σ ≤ 1 := Real.rpow_le_one hm0.le (min_le_left _ _) (by positivity)
  refine ⟨σ, hσ, hσ1, fun z R A b F f u KA KF B hR hu hA hAh hKA hb hB hB0 hBR hf hFmR hFh
    r c X l hr hrσ hX hX' ↦ ?_⟩
  set s := r / R with hs
  have hs0 : 0 < s := by positivity
  have hrs : r = s * R := by
    rw [hs]
    field_simp
  have hsσ : s ≤ σ := (div_le_iff₀ hR).2 hrσ
  have hs1 : s ≤ 1 := hsσ.trans hσ1
  have hrR : r ≤ R := hrs.trans_le (mul_le_of_le_one_left hR.le hs1)
  have hsα : s ^ α ≤ m := by
    rw [← hσα]
    exact Real.rpow_le_rpow hs0.le hsσ hα.le
  have hsm1 : m ≤ 1 := min_le_left _ _
  have hss : s ≤ s ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hα1.le
  have hrα : r ^ α = s ^ α * R ^ α := by rw [hrs, Real.mul_rpow hs0.le hR.le]
  have hsub : ball z r ⊆ ball z R := ball_subset_ball hrR
  have hΩ : (⟨ball z r, isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball z R, isOpen_ball⟩ := hsub
  have hms := Measure.restrict_mono hsub (le_refl (volume : Measure (𝔼 d)))
  have hzR : z ∈ ball z R := mem_ball_self hR
  obtain ⟨hlow, hup⟩ := hA.of_continuousWithinAt
    (S := {x | ‖A x - A z‖ ≤ KA * dist x z ^ α}) hAh
    (continuousWithinAt_of_norm_sub_le hα fun y hy ↦ hy) hzR
  have hrr : 0 ≤ r ^ α := by positivity
  have hAz := ae_norm_sub_le_of_holder_center hα hrR hAh
  have hFz := ae_norm_sub_le_of_holder_center hα hrR hFh
  have hfin : IsFiniteMeasure (volume.restrict (ball z r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hBr := ae_restrict_of_ae_restrict_of_subset hsub hB
  have hbr := hb.mono_measure hms
  have hfr := hf.mono_measure hms
  have hF2 : MemLp F 2 (volume.restrict (ball z r)) :=
    memLp_of_ae_norm_sub_le (hFmR.mono_measure hms) hFz
  have hfl : LocallyIntegrableOn f (ball z r) :=
    IntegrableOn.locallyIntegrableOn (hfr.integrable (by exact_mod_cast hq.le))
  set ξ := (InnerProductSpace.toDual ℝ (𝔼 d)).symm l with hξ
  have hξl : ‖ξ‖ = ‖l‖ := LinearIsometryEquiv.norm_map _ _
  -- the equation of `u - ℓ`
  have hw := (hu.mono hΩ).sub_affine (hA.mono hΩ) measure_ball_lt_top.ne isBounded_ball hbr hBr hfl
    hF2 c l z (F z - A z ξ)
  set Φ := KF * r ^ α + KA * r ^ α * ‖l‖ with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  have hFb : ∀ᵐ x ∂volume.restrict (ball z r), ‖F x - A x ξ - (F z - A z ξ)‖ ≤ Φ := by
    filter_upwards [hAz, hFz] with x hxA hxF
    have h1 : F x - A x ξ - (F z - A z ξ) = F x - F z - (A x - A z) ξ := by
      rw [sub_apply]
      abel
    rw [h1, hΦ, ← hξl]
    exact (norm_sub_le _ _).trans (add_le_add hxF ((A x - A z).le_of_opNorm_le hxA _))
  have hFm : AEStronglyMeasurable (fun x ↦ F x - A x ξ - (F z - A z ξ))
      (volume.restrict (ball z r)) :=
    (hF2.aestronglyMeasurable.sub ((hA.mono hΩ).aestronglyMeasurable.apply_continuousLinearMap
      ξ)).sub aestronglyMeasurable_const
  have hlb : ∀ᵐ x ∂volume.restrict (ball z r), ‖l (b x)‖ ≤ ‖l‖ * B := by
    filter_upwards [hBr] with x hx
    exact l.le_opNorm_of_le hx
  have hlbm : AEStronglyMeasurable (fun x ↦ l (b x)) (volume.restrict (ball z r)) :=
    l.continuous.comp_aestronglyMeasurable hbr
  have hlbq : MemLp (fun x ↦ l (b x)) q (volume.restrict (ball z r)) := .of_bound hlbm _ hlb
  set e : ℝ := 1 - (d : ℝ) / q with he
  set nf := (eLpNorm f q (volume.restrict (ball z R))).toReal with hnf
  have hnf0 : 0 ≤ nf := ENNReal.toReal_nonneg
  set δ := Φ + (r ^ e * nf + r * v * (‖l‖ * B)) with hδ
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq.le
  have hdata : eLpNorm (fun x ↦ F x - A x ξ - (F z - A z ξ)) 2 ((euclidean d).avgMeasure z r) +
      ENNReal.ofReal (r ^ e) * eLpNorm (fun x ↦ f x - l (b x)) q (volume.restrict (ball z r)) ≤
        ENNReal.ofReal δ := by
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hr
    rw [hδ, ENNReal.ofReal_add hΦ0 (by positivity)]
    refine add_le_add ?_ ?_
    · have h1 : AEStronglyMeasurable (fun x ↦ F x - A x ξ - (F z - A z ξ))
          ((euclidean d).avgMeasure z r) := hFm.smul_measure _
      simpa using eLpNorm_le_of_ae_bound (p := 2) h1
        ((CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) z hr).2 hFb)
    · have h1 : eLpNorm f q (volume.restrict (ball z r)) ≤ ENNReal.ofReal nf := by
        rw [hnf, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
        exact eLpNorm_mono_measure f hms
      have h2 : eLpNorm (fun x ↦ l (b x)) q (volume.restrict (ball z r)) ≤
          ENNReal.ofReal (r ^ ((d : ℝ) / q) * v) * ENNReal.ofReal (‖l‖ * B) := by
        refine (eLpNorm_le_of_ae_bound hlbm hlb).trans_eq ?_
        congr 1
        rw [Measure.restrict_apply_univ, volume_ball_eq z hr, ENNReal.coe_toReal,
          ENNReal.ofReal_rpow_of_pos (by
            have := volume_real_ball_pos (d := (d : ℕ))
            positivity), Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_natCast,
          ← Real.rpow_mul hr.le, hv, one_div, div_eq_mul_inv]
      have h3 : r ^ e * r ^ ((d : ℝ) / q) = r := by
        rw [← Real.rpow_add hr, he, sub_add_cancel, Real.rpow_one]
      refine (mul_le_mul_right ((eLpNorm_sub_le hq1).trans (add_le_add h1 h2)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hnf0 (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc r ^ e * (nf + r ^ ((d : ℝ) / q) * v * (‖l‖ * B)) =
            r ^ e * nf + r ^ e * r ^ ((d : ℝ) / q) * v * (‖l‖ * B) := by ring
        _ = _ := by rw [h3]
  have hsα0 : 0 ≤ s ^ α := by positivity
  have o1 : KA * r ^ α ≤ κ * s ^ α := by
    calc KA * r ^ α = KA * R ^ α * s ^ α := by rw [hrα]; ring
      _ ≤ _ := by gcongr
  have o2 : B * r ≤ κ * s ^ α := by
    calc B * r = B * R * s := by rw [hrs]; ring
      _ ≤ _ := by gcongr
  have o3 : KA * r ^ α + B * r ≤ 2 * κ * m := by
    calc KA * r ^ α + B * r ≤ 2 * κ * s ^ α := by linarith
      _ ≤ _ := by gcongr
  obtain ⟨c', l', hcl⟩ := hdec z r A (A z) b _ _ _ B (KA * r ^ α) X δ hr hw (hA.mono hΩ) hlow hup
    hAz (by positivity) hbr hBr hB0 (o3.trans (mul_le_of_le_one_right (by positivity) hsm1))
    (hfr.sub hlbq) (.of_bound hFm _ hFb) hX (by positivity) hX' hdata
  refine ⟨c + c', l + l', ?_⟩
  have h1 : (fun y ↦ u y - (c + c' + (l + l') (y - z))) =
      fun y ↦ u y - (c + l (y - z)) - (c' + l' (y - z)) := by
    ext y
    rw [add_apply]
    ring
  rw [h1]
  refine (hcl θ hθ hθθ₁).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the arithmetic
  set H := holderDataNorm α KF f q z R with hH
  have hH0 : 0 ≤ H := holderDataNorm_nonneg KF.coe_nonneg f q z hR.le
  set P := (r / (σ * R)) ^ (1 + α) with hP
  have hP0 : 0 ≤ P := by positivity
  have hsP : s ^ (1 + α) = P * (σ * m) := by
    have h2 : s = r / (σ * R) * σ := by
      rw [hs]
      field_simp
    rw [h2, Real.mul_rpow (by positivity) hσ.le, Real.rpow_add hσ, Real.rpow_one, hσα]
  have hrδ : r * δ ≤ s ^ (1 + α) * (H + (1 + v) * κ * (R * ‖l‖)) := by
    have h2 : 2 - (d : ℝ) / q = 1 + e := by rw [he]; ring
    rw [hH, holderDataNorm, h2]
    exact mul_data_le hαq hs0 hs1 hR hrs hv0 hnf0 (norm_nonneg l) o1 o2
  have b1 : C * D * ((KA * r ^ α + B * r) * X) ≤ t / 4 * X := by
    calc C * D * ((KA * r ^ α + B * r) * X) ≤ C * D * (2 * κ * m * X) := by gcongr
      _ = C * D * (2 * κ) * m * X := by ring
      _ ≤ _ := by gcongr
  have b2 : C * D * (r * δ) ≤ P * (ε * (σ * R * ‖l‖) + C * D * H) := by
    have h2 : σ * m ≤ 1 := (mul_le_mul hσ1 hsm1 hm0.le zero_le_one).trans_eq (one_mul 1)
    calc C * D * (r * δ) ≤ C * D * (P * (σ * m) * (H + (1 + v) * κ * (R * ‖l‖))) := by
          rw [← hsP]
          gcongr
      _ = P * (C * D * (1 + v) * κ * m * (σ * R * ‖l‖) + C * D * H * (σ * m)) := by ring
      _ ≤ P * (ε * (σ * R * ‖l‖) + C * D * H * 1) := by gcongr
      _ = _ := by rw [mul_one]
  calc C * (θ ^ 2 * X + (1 / θ) ^ (d : ℕ) * ((KA * r ^ α + B * r) * X + r * δ)) =
        C * θ ^ 2 * X + C * D * ((KA * r ^ α + B * r) * X) + C * D * (r * δ) := by rw [hD]; ring
    _ ≤ t / 4 * X + t / 4 * X + P * (ε * (σ * R * ‖l‖) + C * D * H) := by gcongr
    _ = _ := by ring

/-- **Approximation by affine functions at one point.** Let `u` be a weak solution in `B_R(z)`,
where `A` and `F` satisfy the Hölder condition at the center `z` almost everywhere. Then there is an
affine function which approximates `u` with the error
`C (X + K_F R^{1+α} + R^{2−d/q} ‖f‖_{L^q}) (r/(σR))^{1+α}` in the square mean over `B_r(z)` for all
`r ≤ σ R`, where `X` is the square mean of `u` over
`B_{σR}(z)`. -/
theorem exists_affine_approx_of_isWeakSolution (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 1 < q) (hαq : α ≤ 1 - d / q) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧
      ∀ (z : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ)
      (KA KF : ℝ≥0) (B X : ℝ), 0 < R → IsWeakSolution ⟨ball z R, isOpen_ball⟩ A b f F u →
      IsEllipticCoeff ⟨ball z R, isOpen_ball⟩ lam Lam A →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖A x - A z‖ ≤ KA * dist x z ^ α) → KA * R ^ α ≤ κ →
      AEStronglyMeasurable b (volume.restrict (ball z R)) →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖b x‖ ≤ B) → 0 ≤ B → B * R ≤ κ →
      MemLp f q (volume.restrict (ball z R)) →
      AEStronglyMeasurable F (volume.restrict (ball z R)) →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖F x - F z‖ ≤ KF * dist x z ^ α) → 0 ≤ X →
      eLpNorm u 2 ((euclidean d).avgMeasure z (σ * R)) ≤ ENNReal.ofReal X →
      ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ σ * R →
        eLpNorm (fun y ↦ u y - (c + l (y - z))) 2 ((euclidean d).avgMeasure z r) ≤
          ENNReal.ofReal (C * (X + holderDataNorm α KF f q z R) * (r / (σ * R)) ^ (1 + α)) := by
  obtain ⟨θ, C₁, hθ, hθ1, hC₁, himp⟩ := exists_improvesAffine_of_isWeakSolution d hα hα1 hq hαq
    hlam Lam (abs_nonneg κ)
  obtain ⟨ε₀, C₂, hε₀, hC₂, hiter⟩ := exists_affine_iteration (d : ℕ) one_le_two hα hθ hθ1
  obtain ⟨σ, hσ, hσ1, himp⟩ := himp ε₀ hε₀
  obtain ⟨C₃, hC₃, hcamp⟩ := (affineSpace (d : ℕ) one_le_two).existsUnique_approximation one_le_two
    (by positivity : (0 : ℝ) ≤ 1 + α) (by linarith : (1 : ℝ) < 1 + α)
  refine ⟨σ, C₃ * (C₂ * (1 + C₁)), hσ, hσ1, by positivity,
    fun z R A b F f u KA KF B X hR hu hA hAh hKA hb hB hB0 hBR hf hFm hFh hX hXu ↦ ?_⟩
  have hρ0 : 0 < σ * R := by positivity
  have h1 := himp z R A b F f u KA KF B hR hu hA hAh (hKA.trans (le_abs_self κ)) hb hB hB0
    (hBR.trans (le_abs_self κ)) hf hFm hFh
  set H := holderDataNorm α KF f q z R with hH
  have hH0 : 0 ≤ H := holderDataNorm_nonneg KF.coe_nonneg f q z hR.le
  have h2 := hiter z ε₀ _ _ X u hε₀.le le_rfl (by positivity) hρ0 hX h1 hXu
  obtain ⟨p, ⟨hp, hpu⟩, -⟩ := hcamp z (σ * R) (C₂ * ((1 + C₁) * (X + H))) u hρ0 (by positivity)
      fun r hr hrρ ↦ by
    obtain ⟨c, l, hcl⟩ := h2 r hr hrρ
    refine ⟨affineFun (d : ℕ) (c - l z, l), mem_affineSpace.2 ⟨_, rfl⟩, ?_⟩
    have h3 : u - affineFun (d : ℕ) (c - l z, l) = fun y ↦ u y - (c + l (y - z)) := by
      ext y
      simp only [Pi.sub_apply, affineFun_apply, map_sub]
      ring
    rw [h3]
    refine hcl.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₂.le) (by positivity)
    have : 0 ≤ H + C₁ * X := by positivity
    linarith
  obtain ⟨w, rfl⟩ := mem_affineSpace.1 hp
  refine ⟨w.1 + w.2 z, w.2, fun r hr hrρ ↦ ?_⟩
  have h3 : (fun y ↦ u y - (w.1 + w.2 z + w.2 (y - z))) = u - affineFun (d : ℕ) w := by
    ext y
    simp only [Pi.sub_apply, affineFun_apply, map_sub]
    ring
  rw [h3]
  refine (hpu r hr hrρ).trans_eq ?_
  congr 1
  ring

/-- **Interior `C^{1,α}` estimate.** Let `u` be a weak solution of `−∇·(A ∇u) + b·∇u = f − ∇·F` in
`B_R(x₀)`, where `A` is elliptic, `A` and `F` are Hölder continuous with the exponent `α ∈ (0, 1)`,
`b` is bounded, and `f ∈ L^q` with `α ≤ 1 − d/q`. Then `u` has a representative `v` of class `C^1`
in `B_{R/2}(x₀)`, and with `N = (⨍_{B_R} u²)^{1/2} + [F]_α R^{1+α} + R^{2−d/q} ‖f‖_{L^q}`,
`R |∇v| ≤ C N` and `R |∇v(x) − ∇v(y)| ≤ C N (|x − y|/R)^α` in `B_{R/2}(x₀)`. -/
theorem exists_contDiffOn_of_isWeakSolution_of_holder (d : ℕ+) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 1 < q) (hαq : (α : ℝ) ≤ 1 - d / q) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d)
      (f u : (𝔼 d) → ℝ) (KA KF : ℝ≥0) (B : ℝ), 0 < R →
      IsWeakSolution ⟨ball x₀ R, isOpen_ball⟩ A b f F u →
      IsEllipticCoeff ⟨ball x₀ R, isOpen_ball⟩ lam Lam A →
      HolderOnWith KA α A (ball x₀ R) → KA * R ^ (α : ℝ) ≤ κ →
      AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖b x‖ ≤ B) → 0 ≤ B → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → HolderOnWith KF α F (ball x₀ R) →
      ∃ v : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
        ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
        (∀ x ∈ ball x₀ (R / 2), R * ‖fderiv ℝ v x‖ ≤
          C * (√(⨍ y in ball x₀ R, u y ^ 2) + holderDataNorm α KF f q x₀ R)) ∧
        ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2), R * ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤
          C * (√(⨍ y in ball x₀ R, u y ^ 2) + holderDataNorm α KF f q x₀ R) *
            (dist x y / R) ^ (α : ℝ) := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  obtain ⟨σ, C₃, hσ, hσ1, hC₃, hpt⟩ := exists_affine_approx_of_isWeakSolution d hα' hα1' hq hαq
    hlam Lam κ
  obtain ⟨C₄, hC₄, hrep⟩ := exists_contDiffOn_of_affine_approx (d : ℕ) one_le_two hα'
  set D : ℝ := (2 / σ) ^ (d : ℕ) with hD
  have hD0 : 0 < D := by positivity
  set C₅ := C₃ * (D + 1) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  refine ⟨2 / σ * (C₄ * (D + C₅)) * (1 + (2 / σ) ^ (α : ℝ)), by positivity,
    fun x₀ R A b F f u KA KF B hR hu hA hAh hKA hb hB hB0 hBR hf hFh ↦ ?_⟩
  set a := √(⨍ y in ball x₀ R, u y ^ 2) with ha
  set H := holderDataNorm α KF f q x₀ R with hH
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hH0 : 0 ≤ H := holderDataNorm_nonneg KF.coe_nonneg f q x₀ hR.le
  set N := a + H with hN
  have hN0 : 0 ≤ N := by positivity
  set S := ball x₀ (R / 2) with hS
  have hR2 : 0 < R / 2 := by positivity
  have hSR : S ⊆ ball x₀ R := ball_subset_ball (by linarith)
  set ρ := σ * (R / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R := by
    calc σ * (R / 2) ≤ 1 * (R / 2) := by gcongr
      _ ≤ R := by linarith
  have hRρ : R = 2 / σ * ρ := by
    rw [hρ]
    field_simp
  have hsub : ∀ z ∈ S, ball z (R / 2) ⊆ ball x₀ R := fun z hz ↦ ball_subset_ball' (by
    linarith [mem_ball.1 hz])
  -- the average of `u`
  have hu2 : MemLp u 2 (volume.restrict (ball x₀ R)) := hu.1.memLp
  have havg : eLpNorm u 2 ((euclidean d).avgMeasure x₀ R) = ENNReal.ofReal a := by
    have hc : (volume (ball x₀ R))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (measure_ball_pos volume _ hR).ne'
    have h1 : MemLp u 2 ((euclidean d).avgMeasure x₀ R) := hu2.smul_measure hc
    rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top,
      L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq h1, ha, setAverage_eq]
    change ENNReal.ofReal √(∫ x, ‖u x‖ ^ 2 ∂((volume (ball x₀ R))⁻¹ • volume.restrict _)) = _
    rw [integral_smul_measure, ENNReal.toReal_inv]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hXz : ∀ z ∈ S, eLpNorm u 2 ((euclidean d).avgMeasure z ρ) ≤ ENNReal.ofReal (D * a) :=
    fun z hz ↦ by
      have h1 := CylinderGeometry.eLpNorm_avgMeasure_le_of_subset (G := euclidean d) one_le_two hρ0
        hρR ((ball_subset_ball (by rw [hρ]; exact mul_le_of_le_one_left hR2.le hσ1)).trans
          (hsub z hz)) u
      refine h1.trans ?_
      rw [havg, ENNReal.ofReal_mul hD0.le]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
      change (R / ρ) ^ ((d : ℕ) : ℝ) = D
      rw [Real.rpow_natCast, hD, hRρ, mul_div_cancel_right₀ _ hρ0.ne']
  -- the size of the data on the smaller balls
  have hHz : ∀ z ∈ S, holderDataNorm α KF f q z (R / 2) ≤ H := fun z hz ↦ by
    have h1 : (eLpNorm f q (volume.restrict (ball z (R / 2)))).toReal ≤
        (eLpNorm f q (volume.restrict (ball x₀ R))).toReal :=
      ENNReal.toReal_mono hf.eLpNorm_ne_top
        (eLpNorm_mono_measure f (Measure.restrict_mono (hsub z hz) le_rfl))
    rw [hH, holderDataNorm, holderDataNorm]
    gcongr
    · linarith
    · linarith
    · linarith
  -- approximation by affine functions at every point
  have happ : ∀ z ∈ S, ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ ρ →
      eLpNorm (fun y ↦ u y - (c + l (y - z))) 2 ((euclidean d).avgMeasure z r) ≤
        ENNReal.ofReal (C₅ * N * (r / ρ) ^ (1 + (α : ℝ))) := fun z hz ↦ by
    have hΩ : (⟨ball z (R / 2), isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball x₀ R, isOpen_ball⟩ := hsub z hz
    have hm := Measure.restrict_mono (hsub z hz) (le_refl (volume : Measure (𝔼 d)))
    have hRα : (R / 2) ^ (α : ℝ) ≤ R ^ (α : ℝ) :=
      Real.rpow_le_rpow hR2.le (by linarith) hα'.le
    obtain ⟨c, l, hcl⟩ := hpt z (R / 2) A b F f u KA KF B (D * a) hR2 (hu.mono hΩ) (hA.mono hΩ)
      ((ae_restrict_iff' measurableSet_ball).2 <| .of_forall fun x hx ↦ by
        rw [← dist_eq_norm]
        exact hAh.dist_le (hsub z hz hx) (hSR hz))
      ((mul_le_mul_of_nonneg_left hRα KA.coe_nonneg).trans hKA)
      (hb.mono_measure hm) (ae_restrict_of_ae_restrict_of_subset (hsub z hz) hB) hB0
      ((mul_le_mul_of_nonneg_left (by linarith) hB0).trans hBR) (hf.mono_measure hm)
      (((hFh.continuousOn hα).aestronglyMeasurable measurableSet_ball).mono_measure hm)
      ((ae_restrict_iff' measurableSet_ball).2 <| .of_forall fun x hx ↦ by
        rw [← dist_eq_norm]
        exact hFh.dist_le (hsub z hz hx) (hSR hz)) (by positivity) (hXz z hz)
    refine ⟨c, l, fun r hr hrρ ↦ (hcl r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hC₅, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₃.le
    calc D * a + holderDataNorm α KF f q z (R / 2) ≤ D * a + H := by gcongr; exact hHz z hz
      _ ≤ D * a + H + (D * H + a) := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [hN]; ring
  choose! c l hcl using happ
  have happrox : IsAffineApprox 2 α ρ (C₅ * N) S u c l := hcl
  obtain ⟨hc1, hfd, hb1, hb2⟩ := hrep S ρ (C₅ * N) (D * a) u c l isOpen_ball hρ0 (by positivity)
    (by positivity) happrox hXz
  have hsum : C₄ * (D * a + C₅ * N) ≤ C₄ * (D + C₅) * N := by
    have h5 : a ≤ N := by linarith
    calc C₄ * (D * a + C₅ * N) ≤ C₄ * (D * N + C₅ * N) := by gcongr
      _ = _ := by ring
  have hu1 : IntegrableOn u (ball x₀ R) := by
    have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact hu2.integrable one_le_two
  refine ⟨c, (ae_restrict_iff' measurableSet_ball).2
    (ae_eq_of_affine_approx one_le_two hα' hρ0 isOpen_ball hSR hu1 happrox), hc1, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · rw [hfd x hx]
    calc R * ‖l x‖ = 2 / σ * (ρ * ‖l x‖) := by rw [← mul_assoc, ← hRρ]
      _ ≤ 2 / σ * (C₄ * (D + C₅) * N) :=
          mul_le_mul_of_nonneg_left ((hb1 x hx).trans hsum) (by positivity)
      _ = 2 / σ * (C₄ * (D + C₅)) * 1 * N := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · rw [hfd x hx, hfd y hy]
    have h2 : (dist x y / ρ) ^ (α : ℝ) = (2 / σ) ^ (α : ℝ) * (dist x y / R) ^ (α : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [hRρ]
      field_simp
    calc R * ‖l x - l y‖ = 2 / σ * (ρ * ‖l x - l y‖) := by rw [← mul_assoc, ← hRρ]
      _ ≤ 2 / σ * (C₄ * (D + C₅) * N * (dist x y / ρ) ^ (α : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ((hb2 x hx y hy).trans ?_) (by positivity)
          gcongr
      _ = 2 / σ * (C₄ * (D + C₅)) * (2 / σ) ^ (α : ℝ) * N * (dist x y / R) ^ (α : ℝ) := by
          rw [h2]
          ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left zero_le_one

end EllipticRegularity
