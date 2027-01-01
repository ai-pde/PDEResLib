import PDEResLib.EllipticRegularity.Elliptic.Schauder.FirstOrder
import PDEResLib.EllipticRegularity.Elliptic.SobolevRegularity.GradientIntegrability

/-!
# Interior `W^{1,p}` estimates

Let `u` be a weak solution of `−∇·(A ∇u) + b·∇u = f − ∇·F`, where `A` is close to a constant matrix.
Then `∇u ∈ L^p` for `2 < p < ∞` if `F, f ∈ L^p`, with an estimate. For continuous coefficients the
assumption holds on small balls, so `∇u ∈ L^p_loc`.

## Main results

* `exists_eLpNorm_weakFDeriv_le_of_isWeakSolution`: the **interior `W^{1,p}` estimate**.
* `IsWeakSolution.memLp_weakFDeriv_of_continuousOn`: the regularity for continuous coefficients.

## References

* L. A. Caffarelli, I. Peral, *On `W^{1,p}` estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. 51 (1998).
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib CylinderGeometry

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The product `B R` is small for small radii `R > 0`. -/
theorem eventually_mul_lt_nhdsGT (B : ℝ) {ω : ℝ} (hω : 0 < ω) : ∀ᶠ R in 𝓝[>] (0 : ℝ), B * R < ω :=
  nhdsWithin_le_nhds ((continuous_const_mul B).tendsto' 0 0 (mul_zero B) |>.eventually_lt_const hω)

/-- On small balls with centre in `Ω` the values of a continuous function are close to the value at
the centre. -/
theorem eventually_ball_subset_norm_sub_lt {G : Type*} [NormedAddCommGroup G] {Ω : Opens (𝔼 d)}
    {A : (𝔼 d) → G} (hc : ContinuousOn A Ω) {x : 𝔼 d} (hx : x ∈ Ω) {ω : ℝ} (hω : 0 < ω) (M : ℝ) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ y ∈ ball x (M * R), y ∈ Ω ∧ ‖A y - A x‖ < ω := by
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ ‖A y - A x‖ < ω := (Ω.isOpen.eventually_mem hx).and (by
    simpa only [dist_eq_norm] using
      Metric.tendsto_nhds.1 (hc.continuousAt (Ω.isOpen.mem_nhds hx)) ω hω)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [eventually_mul_lt_nhdsGT M hε] with R hR y hy
  exact h2 y (ball_subset_ball hR.le hy)

/-- The contribution of a bounded drift with `B R ≤ ω`: `R |l(b)| ≤ ω |l|` if `|b| ≤ B`. -/
theorem ofReal_mul_enorm_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) {b : E} {B R ω : ℝ} (hR : 0 ≤ R) (hb : ‖b‖ ≤ B) (hBR : B * R ≤ ω) :
    ENNReal.ofReal R * ‖l b‖ₑ ≤ ENNReal.ofReal ω * ‖l‖ₑ := by
  have hB : 0 ≤ B := (norm_nonneg b).trans hb
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hR,
    ← ENNReal.ofReal_mul ((mul_nonneg hB hR).trans hBR)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc R * ‖l b‖ ≤ R * (‖l‖ * B) := by gcongr; exact l.le_opNorm_of_le hb
    _ = B * R * ‖l‖ := by ring
    _ ≤ _ := by gcongr

/-- **Interior `W^{1,p}` estimate**, `2 < p < ∞`. Let `u` be a weak solution of
`−∇·(A ∇u) + b·∇u = f − ∇·F` in `B_{2R}(x₀)`. If `|A − A₀| ≤ ω₀` for a constant matrix `A₀` and
`R |b| ≤ ω₀`, then
`(⨍_{B_R} |∇u|^p)^{1/p} ≤ C ((⨍_{B_{2R}} |∇u|²)^{1/2} + (⨍_{B_{2R}} |F|^p)^{1/p} +
R (⨍_{B_{2R}} |f|^p)^{1/p})`. -/
theorem exists_eLpNorm_weakFDeriv_le_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam : ℝ) {p : ℝ≥0} (hp : 2 < p) :
    ∃ ω₀ C : ℝ, 0 < ω₀ ∧ 0 < C ∧ ∀ (x₀ : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ) (B : ℝ), 0 < R →
      IsWeakSolution ⟨ball x₀ (2 * R), isOpen_ball⟩ A b f F u →
      IsEllipticCoeff ⟨ball x₀ (2 * R), isOpen_ball⟩ lam Lam A →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      (∀ᵐ x ∂volume.restrict (ball x₀ (2 * R)), ‖A x - A₀‖ ≤ ω₀) →
      AEStronglyMeasurable b (volume.restrict (ball x₀ (2 * R))) →
      (∀ᵐ x ∂volume.restrict (ball x₀ (2 * R)), ‖b x‖ ≤ B) → B * R ≤ ω₀ →
      MemLp f 2 (volume.restrict (ball x₀ (2 * R))) →
      MemLp F 2 (volume.restrict (ball x₀ (2 * R))) →
      eLpNorm (weakFDeriv volume ⟨ball x₀ (2 * R), isOpen_ball⟩ u) p
          ((euclidean d).avgMeasure x₀ R) ≤ ENNReal.ofReal C *
        (eLpNorm (weakFDeriv volume ⟨ball x₀ (2 * R), isOpen_ball⟩ u) 2
            ((euclidean d).avgMeasure x₀ (2 * R)) +
          eLpNorm F p ((euclidean d).avgMeasure x₀ (2 * R)) +
          ENNReal.ofReal R * eLpNorm f p ((euclidean d).avgMeasure x₀ (2 * R))) := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  have hs1 : (1 : ℝ) < p / 2 := by linarith
  obtain ⟨δ, C₀, hδ, hmain⟩ := exists_lintegral_gradient_rpow_le d hlam Lam hs1
  obtain ⟨K, hK, hnorm⟩ := exists_eLpNorm_le_of_lintegral_rpow_le_data (euclidean d) hp C₀
  obtain ⟨ω₀, hω0, hωδ⟩ := exists_mul_ofReal_sq_eq (c := 4) (by norm_num) hδ one_pos
  rw [one_mul, ENNReal.coe_ofNat] at hωδ
  refine ⟨ω₀, K, hω0, hK, fun x₀ R A A₀ b F f u B hR hu hA hlow hup hω hb hB hBR hf hF ↦ ?_⟩
  set Ω : Opens (𝔼 d) := ⟨ball x₀ (2 * R), isOpen_ball⟩ with hΩ
  have hA₀ : IsEllipticCoeff Ω lam Lam fun _ ↦ A₀ :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup⟩
  have hfr := hu.freeze hA hA₀ hb hB hf hF
  set Du := weakFDeriv volume Ω u with hDu
  have mDu : MemLp Du 2 (volume.restrict (ball x₀ (2 * R))) := hu.1.memLp_weakFDeriv le_rfl
  have mF := hF.aestronglyMeasurable
  have mf := hf.aestronglyMeasurable
  have h1 := hmain (ι := Unit) A₀ hlow hup x₀ R
    (fun _ x ↦ F x + (A₀ - A x) (weakGrad Ω u x)) (fun _ x ↦ f x - Du x (b x)) (fun _ ↦ u)
    (fun x ↦ 2 * ‖F x‖ₑ ^ 2 + 2 * (ENNReal.ofReal R * ‖f x‖ₑ) ^ 2) hR
    (fun _ ↦ hfr) (fun _ ↦ hf.sub (memLp_drift hb hB hu.1))
    (fun _ ↦ hF.add (((hA₀.memLp_flux hu.1).sub (hA.memLp_flux hu.1)).ae_eq
      (ae_of_all _ fun x ↦ by simp)))
    (((mF.eNorm.pow_const 2).const_mul 2).add (((mf.eNorm.const_mul _).pow_const 2).const_mul 2)) ?_
  · simp only [Finset.univ_unique, Finset.sum_singleton] at h1
    exact hnorm x₀ R R Du F f hR hR.le mDu.aestronglyMeasurable mF mf h1
  · filter_upwards [hω, hB] with x hx1 hx2
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [← hωδ]
    refine enorm_sq_add_le_of_perturbation ?_ ?_
    · rw [add_sub_cancel_left, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hω0.le]
      refine ENNReal.ofReal_le_ofReal (((A₀ - A x).le_of_opNorm_le (c := ω₀) ?_ _).trans_eq ?_)
      · rwa [norm_sub_rev]
      · rw [norm_weakGrad]
    · rw [sub_sub_cancel_left, eNorm_neg]
      exact ofReal_mul_enorm_apply_le (Du x) hR.le hx2 hBR

/-- **`W^{1,p}` regularity for continuous coefficients**, `2 < p < ∞`. If `u` is a weak solution of
`−∇·(A ∇u) + b·∇u = f − ∇·F` in `Ω` with a continuous elliptic matrix `A`, a bounded drift, and
`f, F ∈ L^p(Ω)`, then `∇u ∈ L^p(K)` for every compact subset `K` of `Ω`. -/
theorem IsWeakSolution.memLp_weakFDeriv_of_continuousOn {Ω : Opens (𝔼 d)} {lam Lam B : ℝ}
    {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b F : (𝔼 d) → 𝔼 d} {f u : (𝔼 d) → ℝ} {p : ℝ≥0} (hp : 2 < p)
    (hu : IsWeakSolution Ω A b f F u) (hA : IsEllipticCoeff Ω lam Lam A) (hc : ContinuousOn A Ω)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set (𝔼 d)), ‖b x‖ ≤ B) (hf : MemLp f p (volume.restrict Ω))
    (hF : MemLp F p (volume.restrict Ω)) {K : Set (𝔼 d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    MemLp (weakFDeriv volume Ω u) p (volume.restrict K) := by
  obtain ⟨ω₀, C, hω₀, hC, hmain⟩ :=
    exists_eLpNorm_weakFDeriv_le_of_isWeakSolution d hA.lam_pos Lam hp
  refine memLp_restrict_of_isCompact hK fun x hx ↦ ?_
  obtain ⟨hlow, hup⟩ := hA.of_continuousOn hc (hKΩ hx)
  obtain ⟨R, hRΩ, hBR, hR0⟩ := ((eventually_ball_subset_norm_sub_lt hc (hKΩ hx) hω₀ 2).and
    ((eventually_mul_lt_nhdsGT B hω₀).and self_mem_nhdsWithin)).exists
  have hR0 : 0 < R := hR0
  have hsub : ball x (2 * R) ⊆ Ω := fun y hy ↦ (hRΩ y hy).1
  have hle : (⟨ball x (2 * R), isOpen_ball⟩ : Opens (𝔼 d)) ≤ Ω := hsub
  have hfin : IsFiniteMeasure (volume.restrict (ball x (2 * R))) :=
    ⟨by simp [measure_ball_lt_top]⟩
  have hres : volume.restrict (ball x (2 * R)) ≤ volume.restrict (Ω : Set (𝔼 d)) :=
    Measure.restrict_mono hsub le_rfl
  have hp2 : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  have hu' := hu.mono hle
  have key := hmain x R A (A x) b F f u B hR0 hu' (hA.mono hle) hlow hup
    ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy ↦ (hRΩ y hy).2.le))
    (hb.mono_measure hres) (ae_mono hres hB) hBR.le ((hf.mono_measure hres).mono_exponent hp2)
    ((hF.mono_measure hres).mono_exponent hp2)
  have h2R : 0 < 2 * R := by positivity
  have hB' : ball x R ⊆ ball x (2 * R) := ball_subset_ball (by linarith)
  have hfin {G : Type} [NormedAddCommGroup G] {g : (𝔼 d) → G} {q : ℝ≥0∞}
      (hg : MemLp g q (volume.restrict (ball x (2 * R)))) :
      eLpNorm g q ((euclidean d).avgMeasure x (2 * R)) ≠ ∞ :=
    ((memLp_avgMeasure_iff (G := euclidean d) h2R).2 hg).eLpNorm_ne_top
  have h1 := hfin (hu'.1.memLp_weakFDeriv le_rfl)
  have h2 := hfin (hF.mono_measure hres)
  have h3 := hfin (hf.mono_measure hres)
  exact ⟨ball x R, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hR0),
    memLp_restrict_of_eLpNorm_avgMeasure_lt_top (G := euclidean d) (two_pos.trans hp).ne' hR0
      (key.trans_lt (by finiteness))
      (ae_restrict_of_ae_restrict_of_subset hB' (weakFDeriv_ae_eq_of_le hu.1 hle))⟩

end EllipticRegularity
