import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Oscillation.OscMeasurable
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixA.AppendixA

/-!
# De Giorgi's isoperimetric inequality on the boxes `B*_r` of the extension

Appendix A (`appendixA`) is stated for `W^{1,2}` functions on bounded convex open subsets of a
finite-dimensional normed space. Lemma 8 applies it to the slices `(x, z) ↦ U(t, x, z)` of the
extension on the box `B*_r = (−r, r)ᴺ × (0, r) ⊆ ℝᴺ × ℝ`, where `U` is smooth: a function `C¹` on
the open box, bounded on it, with `∫ |∇u|² < ∞`, is in `W^{1,2}` of the box with weak differential
the classical one (`memWkp_of_contDiffOn`, `weakFDeriv_ae_eq_fderiv`). The box is convex, with
Euclidean diameter at most `√(N+1) · 2 max(r, h)` (`openBox_dist_le`).

Combined (`dg_box`): for `ω` measurable, `C¹` on the open box, bounded on the box, with
`∫_{B*_r} |∇ω|² < ∞`,

  `|{ω ≤ 0} ∩ B*_r| · |{ω ≥ 1} ∩ B*_r|
    ≤ C_N r^{N+2} (∫_{B*_r} |∇ω|²)^{1/2} |{0 < ω < 1} ∩ B*_r|^{1/2}`.
-/

open MeasureTheory Filter Topology Module PDEResLib
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### The box -/

/-- The open box `(−r, r)ᴺ × (0, h)` is convex. -/
theorem convex_openBox (r h : ℝ) : Convex ℝ (openBox N r h) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  rw [mem_cube_zero_iff] at hp1 hq1
  refine ⟨mem_cube_zero_iff.2 fun i => ?_, ?_, ?_⟩
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * (WithLp.ofLp p).1 i + b * (WithLp.ofLp q).1 i|
        ≤ a * |(WithLp.ofLp p).1 i| + b * |(WithLp.ofLp q).1 i| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * r + b * r := by
          rcases ha.eq_or_lt with rfl | ha'
          · simp only [zero_add, zero_mul] at hab ⊢
            subst hab; simpa using hq1 i
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hp1 i) ha')
              (mul_le_mul_of_nonneg_left (hq1 i).le hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hq2
    · nlinarith
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hq3
    · nlinarith

/-- The Euclidean diameter of the open box is at most `√(N+1) · 2 max(r, h)`. -/
theorem openBox_dist_le {r h : ℝ} :
    ∀ p ∈ openBox N r h, ∀ q ∈ openBox N r h, dist p q ≤ √(N + 1 : ℝ) * (2 * max r h) := by
  intro p ⟨hp1, hp2, hp3⟩ q ⟨hq1, hq2, hq3⟩
  rw [mem_cube_zero_iff] at hp1 hq1
  set M := 2 * max r h
  have hM : 0 ≤ M := by
    have : 0 < h := hp2.trans hp3
    have := le_max_right r h
    linarith
  have hcoord : ∀ i, |(WithLp.ofLp p).1 i - (WithLp.ofLp q).1 i| ≤ M := fun i => by
    have a := abs_lt.1 (hp1 i)
    have b := abs_lt.1 (hq1 i)
    have := le_max_left r h
    rw [abs_le]; constructor <;> simp only [M] <;> linarith
  have hlast : |(WithLp.ofLp p).2 - (WithLp.ofLp q).2| ≤ M := by
    have := le_max_right r h
    rw [abs_le]; constructor <;> simp only [M] <;> linarith
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hM,
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs]
  have hsq : ∀ x : ℝ, |x| ≤ M → x ^ 2 ≤ M ^ 2 := fun x hx => by
    nlinarith [abs_nonneg x, sq_abs x]
  calc ∑ i, ((p.fst - q.fst) i) ^ 2 + (p.snd - q.snd) ^ 2
      ≤ ∑ _i : Fin N, M ^ 2 + M ^ 2 :=
        add_le_add (Finset.sum_le_sum fun i _ => hsq _ (by simpa using hcoord i))
          (hsq _ (by simpa using hlast))
    _ = (N + 1 : ℝ) * M ^ 2 := by simp; ring

theorem enorm_rpow_two_eq' {F : Type*} [NormedAddCommGroup F] (x : F) :
    ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

/-- **De Giorgi's isoperimetric inequality on `B = (−r, r)ᴺ × (0, h)`**: for `ω` measurable,
`C¹` on the open box, bounded on it, with `G = ∫_B |∇ω|² < ∞`,
`|{ω ≤ 0}| |{ω ≥ 1}| ≤ C_N (2 max(r,h))^{N+2} G^{1/2} |{0 < ω < 1}|^{1/2}` (sets in `B`). It is
`appendixA` on the convex box, `ω ∈ W^{1,2}(B)` with weak differential `Dω`. -/
theorem dg_box (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ (r h : ℝ), ∀ ω : P → ℝ, Measurable ω →
    ContDiffOn ℝ 1 ω (openBox N r h) → ∀ M : ℝ, (∀ p ∈ openBox N r h, |ω p| ≤ M) →
    (∫⁻ p in openBox N r h, ENNReal.ofReal (‖fderiv ℝ ω p‖ ^ 2)) < ⊤ →
    volume {p | p ∈ openBox N r h ∧ ω p ≤ 0} * volume {p | p ∈ openBox N r h ∧ 1 ≤ ω p} ≤
      ENNReal.ofReal (C * (2 * max r h) ^ (N + 2)) *
        (∫⁻ p in openBox N r h, ENNReal.ofReal (‖fderiv ℝ ω p‖ ^ 2)) ^ (1 / 2 : ℝ) *
        volume {p | p ∈ openBox N r h ∧ 0 < ω p ∧ ω p < 1} ^ (1 / 2 : ℝ) := by
  have hfin : finrank ℝ P = N + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_self]
  obtain ⟨CA, hCA, hA⟩ := appendixA (volume : Measure P) (by omega)
  set κ : ℝ := √(N + 1 : ℝ)
  refine ⟨CA * κ ^ (N + 2), by positivity, fun r h ω hωm hω M hM hgrad => ?_⟩
  set Ω : TopologicalSpace.Opens P := ⟨openBox N r h, isOpen_openBox r h⟩
  have hΩm : MeasurableSet (openBox N r h) := (isOpen_openBox r h).measurableSet
  rcases (openBox N r h).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · simp [h0]
  have hM2 : 0 ≤ 2 * max r h := by
    have : 0 < h := hp₀.2.1.trans hp₀.2.2
    have := le_max_right r h
    linarith
  have hdiam := openBox_dist_le (N := N) (r := r) (h := h)
  have hfinite : volume (openBox N r h) < ⊤ :=
    (Metric.isBounded_iff.2 ⟨_, hdiam⟩).measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict (openBox N r h)) :=
    isFiniteMeasure_restrict.2 hfinite.ne
  set G := ∫⁻ p in openBox N r h, ENNReal.ofReal (‖fderiv ℝ ω p‖ ^ 2)
  -- `ω ∈ W^{1,2}(B)` with weak differential `Dω`
  have hcont : ∀ j : ℕ, j ≤ 1 → ContinuousOn (iteratedFDeriv ℝ j ω) (openBox N r h) :=
    fun j hj => ContinuousOn.continuousOn_iteratedFDeriv hω (isOpen_openBox r h)
      (by exact_mod_cast hj)
  have hmem : MemWkp volume Ω 2 1 ω := by
    refine memWkp_of_contDiffOn (by exact_mod_cast hω) fun j hj => ?_
    have hmeas := (hcont j hj).aestronglyMeasurable (μ := volume) hΩm
    interval_cases j
    · refine MemLp.of_bound hmeas M ((ae_restrict_iff' hΩm).2 (ae_of_all _ fun p hp => ?_))
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hM p hp
    · refine ⟨hmeas, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (lt_of_le_of_lt ?_ hgrad))
      refine le_of_eq (lintegral_congr fun p => ?_)
      rw [ENNReal.toReal_ofNat, ← ofReal_norm, norm_iteratedFDeriv_one,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  have hgn : eLpNorm (weakFDeriv volume Ω ω) 2 (volume.restrict (Ω : Set P)) = G ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae (weakFDeriv_ae_eq_fderiv (μ := volume) (Ω := Ω) hω),
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun p => ?_
    rw [enorm_rpow_two_eq']
  have hA' := hA Ω (convex_openBox r h) _ hdiam ω hmem
  rw [hgn, hfin] at hA'
  refine hA'.trans_eq ?_
  rw [mul_pow, ← mul_assoc]
  rfl

end CaffarelliVasseur2010
