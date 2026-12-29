import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Regularity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.Holder

/-!
# Hölder continuity of weak solutions

A weak solution of `−∇·(A ∇u) + b·∇u = 0` with bounded measurable coefficients is a.e. equal to a
locally Hölder continuous function.

## Main results

* `exists_holderOnWith_of_oscillation_decay`: a function whose oscillation on balls of radius `r`
  decays like `r^α` has a Hölder continuous representative.
* `exists_holder_representative_of_isWeakSolution`: the **De Giorgi–Nash theorem** on a ball, with a
  scale-invariant estimate.
* `exists_locally_holder_representative_of_isWeakSolution`: a representative that is Hölder
  continuous near every point of `Ω`, with an exponent depending only on the dimension and on the
  ellipticity constants.

## Implementation notes

The oscillation decay holds for a.e. pair of points: it is used on countably many balls, with
centers in a dense set and rational radii.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Hölder representative from oscillation decay**: if `|u| ≤ M` a.e. on an open set `U` and, for
every `z ∈ U` and `r ≤ s`, `u` is a.e. within `K r^α` of a constant on `B_r(z)`, then `u` is a.e.
equal on `U` to a function which is Hölder continuous on `U`. -/
theorem exists_holderOnWith_of_oscillation_decay {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    {M K α s : ℝ} (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hα : 0 < α) (hs : 0 < s)
    (hM : ∀ᵐ y ∂μ.restrict U, |u y| ≤ M)
    (h : ∀ z ∈ U, ∀ r, 0 < r → r ≤ s →
      ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (ball z r), |u y - c| ≤ K * r ^ α) :
    ∃ v : E → ℝ, u =ᵐ[μ.restrict U] v ∧ ∀ x ∈ U, ∀ y ∈ U,
      |v x - v y| ≤ 2 * (K + M / s ^ α) * 3 ^ α * dist x y ^ α := by
  -- one constant for each ball of a countable family
  have hex (n : ℕ) (q : ℚ) : ∃ c : ℝ, denseSeq E n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ s →
      ∀ᵐ y ∂μ.restrict (ball (denseSeq E n) q), |u y - c| ≤ K * (q : ℝ) ^ α := by
    by_cases hc : denseSeq E n ∈ U ∧ 0 < (q : ℝ) ∧ (q : ℝ) ≤ s
    · obtain ⟨c, hc'⟩ := h _ hc.1 q hc.2.1 hc.2.2
      exact ⟨c, fun _ _ _ ↦ hc'⟩
    · exact ⟨0, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hc⟩
  choose c hc using hex
  have hall : ∀ᵐ y ∂μ, ∀ (n : ℕ) (q : ℚ), denseSeq E n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ s →
      y ∈ ball (denseSeq E n) q → |u y - c n q| ≤ K * (q : ℝ) ^ α := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun q ↦ ?_
    by_cases hq : denseSeq E n ∈ U ∧ 0 < (q : ℝ) ∧ (q : ℝ) ≤ s
    · filter_upwards [(ae_restrict_iff' measurableSet_ball).1 (hc n q hq.1 hq.2.1 hq.2.2)] with
        y hy _ _ _ using hy
    · exact ae_of_all _ fun y h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hq
  -- the Hölder bound between two good points
  set H : ℝ := 2 * (K + M / s ^ α) * 3 ^ α
  have hH : 0 ≤ H := by positivity
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hpair {x y : E} (hxU : x ∈ U) (hxM : |u x| ≤ M) (hyM : |u y| ≤ M)
      (hx : ∀ (n : ℕ) (q : ℚ), denseSeq E n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ s →
        x ∈ ball (denseSeq E n) q → |u x - c n q| ≤ K * (q : ℝ) ^ α)
      (hy : ∀ (n : ℕ) (q : ℚ), denseSeq E n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ s →
        y ∈ ball (denseSeq E n) q → |u y - c n q| ≤ K * (q : ℝ) ^ α) :
      |u x - u y| ≤ H * dist x y ^ α := by
    rcases eq_or_ne x y with rfl | hxy
    · rw [sub_self, abs_zero]
      positivity
    have hδ : 0 < dist x y := dist_pos.2 hxy
    have hH' : H * dist x y ^ α = 2 * (K + M / s ^ α) * (3 * dist x y) ^ α := by
      rw [Real.mul_rpow (by norm_num) hδ.le, ← mul_assoc]
    rw [hH']
    rcases le_or_gt (3 * dist x y) s with hds | hds
    · obtain ⟨n, hzU, hzx⟩ := (denseRange_denseSeq E).exists_mem_open
        (hU.inter (isOpen_ball (x := x) (ε := dist x y))) ⟨x, hxU, mem_ball_self hδ⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : 2 * dist x y < 3 * dist x y)
      have hq0 : 0 < (q : ℝ) := by linarith
      have hzx' : dist x (denseSeq E n) < dist x y := by
        rw [dist_comm]
        exact hzx
      have h1 := hx n q hzU hq0 (hq2.le.trans hds) (mem_ball.2 (by linarith))
      have h2 := hy n q hzU hq0 (hq2.le.trans hds)
        (mem_ball.2 (by linarith [dist_triangle_left y (denseSeq E n) x]))
      have h3 : (q : ℝ) ^ α ≤ (3 * dist x y) ^ α := Real.rpow_le_rpow hq0.le hq2.le hα.le
      have h4 : |u x - u y| ≤ |u x - c n q| + |u y - c n q| := by
        simpa only [Real.dist_eq] using dist_triangle_right (u x) (u y) (c n q)
      have h5 := mul_le_mul_of_nonneg_left h3 hK0
      have h6 : 0 ≤ M / s ^ α * (3 * dist x y) ^ α := by positivity
      linarith
    · have h1 : |u x - u y| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
      have h2 : s ^ α ≤ (3 * dist x y) ^ α := Real.rpow_le_rpow hs.le hds.le hα.le
      have h3 : M ≤ M / s ^ α * (3 * dist x y) ^ α := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsα]
        exact mul_le_mul_of_nonneg_left h2 hM0
      have h4 : 0 ≤ K * (3 * dist x y) ^ α := by positivity
      linarith
  -- pass to a representative
  set ν := μ.restrict U
  have hgood : ∀ᵐ x ∂ν, x ∈ U ∧ |u x| ≤ M ∧ ∀ (n : ℕ) (q : ℚ), denseSeq E n ∈ U → 0 < (q : ℝ) →
      (q : ℝ) ≤ s → x ∈ ball (denseSeq E n) q → |u x - c n q| ≤ K * (q : ℝ) ^ α := by
    filter_upwards [ae_restrict_mem hU.measurableSet, hM, ae_restrict_of_ae hall] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hprod : ∀ᵐ z ∂ν.prod ν, edist (u z.1) (u z.2) ≤
      (H.toNNReal : ℝ≥0∞) * edist z.1 z.2 ^ ((α.toNNReal : ℝ≥0) : ℝ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood,
      Measure.quasiMeasurePreserving_snd.ae hgood] with z h1 h2
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le, ← ENNReal.ofReal.eq_1 H,
      ← ENNReal.ofReal_mul hH, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hpair h1.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2)
  have hα' : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  obtain ⟨S, -, hS, hSh⟩ := exists_holderOnWith_of_ae_prod hα' hprod
  obtain ⟨v, hv, hvh⟩ := exists_holderOnWith_closure_eqOn hα' hSh
  refine ⟨v, hS.mono fun x hx ↦ (hv hx).symm, fun x hx y hy ↦ ?_⟩
  have hcl : U ⊆ closure S := by
    intro x hx
    refine mem_closure_iff.2 fun O hO hxO ↦ ?_
    by_contra hne
    have h0 : μ (O ∩ U) = 0 := by
      have h1 : ν O = 0 := measure_mono_null
        (show O ⊆ {y | ¬y ∈ S} from fun y hy hyS ↦ hne ⟨y, hy, hyS⟩) (ae_iff.1 hS)
      rwa [Measure.restrict_apply hO.measurableSet] at h1
    exact ((hO.inter hU).measure_pos μ ⟨x, hxO, hx⟩).ne' h0
  have := hvh.dist_le (hcl hx) (hcl hy)
  rwa [Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ hH, Real.dist_eq] at this

/-- **The De Giorgi–Nash theorem**: if `−∇·(A ∇u) + b·∇u = 0` in `Ω` and `B_R(x₀) ⊆ Ω`, then `u` is
a.e. equal on `B_{R/4}(x₀)` to a function `v` with
`|v(x) − v(y)| ≤ C (|x − y|/R)^α (⨍_{B_R} |u|²)^{1/2}`. The constants depend only on the dimension,
the ellipticity constants and a bound `κ` of `B R`. -/
theorem exists_holder_representative_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
        ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, u =ᵐ[volume.restrict (ball x₀ (R / 4))] v ∧
          ∀ x ∈ ball x₀ (R / 4), ∀ y ∈ ball x₀ (R / 4), |v x - v y| ≤ C * (dist x y / R) ^ α *
            ((⨍⁻ y' in ball x₀ R,
              ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_ae_abs_le_of_isWeakSolution d hlam Lam κ
  obtain ⟨α, C₂, hα, hC₂, hosc⟩ := exists_oscillation_decay_of_isWeakSolution d hlam Lam κ
  refine ⟨α, 2 * (C₂ * 4 ^ α + 8 ^ α) * 3 ^ α * C₁, hα, by positivity,
    fun Ω A b u B h hA hb hB hB0 x₀ R hR hΩ hκ ↦ ?_⟩
  set N := ((⨍⁻ y' in ball x₀ R,
    ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hM := hbd Ω A b u B h hA hb hB hB0 x₀ R hR hΩ hκ
  obtain ⟨v, hv, hvh⟩ := exists_holderOnWith_of_oscillation_decay (μ := volume) (u := u)
    (M := C₁ * N) (K := C₂ * (4 / R) ^ α * (C₁ * N)) (s := R / 8)
    (isOpen_ball (x := x₀) (ε := R / 4)) (by positivity) (by positivity) hα (by positivity)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hM)
    fun z hz r hr hrs ↦ by
      have hz' : dist z x₀ < R / 4 := hz
      obtain ⟨c, hc⟩ := hosc Ω A b u B h hA hb hB hB0 z (R / 4) (by positivity)
        ((ball_subset_ball' (by linarith)).trans hΩ)
        ((mul_le_mul_of_nonneg_left (by linarith) hB0).trans hκ) (C₁ * N)
        (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) hM) r hr
        (by linarith)
      refine ⟨c, hc.mono fun y hy ↦ hy.trans_eq ?_⟩
      rw [show r / (R / 4) = 4 / R * r by field_simp, Real.mul_rpow (by positivity) hr.le]
      ring
  refine ⟨v, hv, fun x hx y hy ↦ (hvh x hx y hy).trans_eq ?_⟩
  rw [Real.div_rpow (by norm_num) hR.le, Real.div_rpow hR.le (by norm_num),
    Real.div_rpow dist_nonneg hR.le]
  have hRα : R ^ α ≠ 0 := (Real.rpow_pos_of_pos hR α).ne'
  field_simp

/-- **Local Hölder continuity of weak solutions**: a weak solution of `−∇·(A ∇u) + b·∇u = 0` in `Ω`
with bounded measurable coefficients is a.e. equal to a function which is Hölder continuous near
every point of `Ω`. The exponent depends only on the dimension and the ellipticity constants. -/
theorem exists_locally_holder_representative_of_isWeakSolution (d : ℕ+) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ α : ℝ≥0, 0 < α ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) →
        ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
          u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] v ∧
          ∀ x ∈ Ω, ∃ C : ℝ≥0, ∃ r > 0, HolderOnWith C α v (ball x r) := by
  obtain ⟨α, C, hα, hC, hrep⟩ := exists_holder_representative_of_isWeakSolution d hlam Lam 1
  refine ⟨α.toNNReal, Real.toNNReal_pos.2 hα, fun Ω A b u B h hA hb hB ↦ ?_⟩
  -- a representative near each point
  have hloc (x : EuclideanSpace ℝ (Fin d)) : ∃ (r : ℝ) (K : ℝ≥0)
      (w : EuclideanSpace ℝ (Fin d) → ℝ), x ∈ Ω → 0 < r ∧ ball x r ⊆ Ω ∧
        u =ᵐ[volume.restrict (ball x r)] w ∧ HolderOnWith K α.toNNReal w (ball x r) := by
    by_cases hx : x ∈ Ω
    swap
    · exact ⟨0, 0, 0, fun h ↦ absurd h hx⟩
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    have hB1 : 0 < max B 0 + 1 := by positivity
    set R := min ε (1 / (max B 0 + 1))
    have hR : 0 < R := lt_min hε (by positivity)
    have hκ : max B 0 * R ≤ 1 := by
      have h1 : R * (max B 0 + 1) ≤ 1 := (le_div_iff₀ hB1).1 (min_le_right _ _)
      linarith
    obtain ⟨w, hw, hwh⟩ := hrep Ω A b u (max B 0) h hA hb
      (hB.mono fun y hy ↦ hy.trans (le_max_left _ _)) (le_max_right _ _) x R hR
      ((ball_subset_ball (min_le_left _ _)).trans hεΩ) hκ
    set N := ((⨍⁻ y' in ball x R,
      ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal
    have hN : 0 ≤ N := ENNReal.toReal_nonneg
    refine ⟨R / 4, (C / R ^ α * N).toNNReal, w, fun _ ↦ ⟨by positivity,
      (ball_subset_ball (by linarith [min_le_left ε (1 / (max B 0 + 1))])).trans hεΩ, hw,
      fun y hy z hz ↦ ?_⟩⟩
    have hK : 0 ≤ C / R ^ α * N := by positivity
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le, ← ENNReal.ofReal.eq_1 (C / R ^ α * N),
      ← ENNReal.ofReal_mul hK, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ((hwh y hy z hz).trans_eq ?_)
    rw [Real.div_rpow dist_nonneg hR.le]
    ring
  choose r K w hw using hloc
  have hα' : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  -- the local representatives agree
  have hglue {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ ball x (r x)) :
      w y y = w x y := by
    obtain ⟨-, hxΩ, hxw, hxh⟩ := hw x hx
    obtain ⟨hy0, -, hyw, hyh⟩ := hw y (hxΩ hy)
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (U := ball y (r y) ∩ ball x (r x)) ?_
      (isOpen_ball.inter isOpen_ball) ((hyh.continuousOn hα').mono inter_subset_left)
      ((hxh.continuousOn hα').mono inter_subset_right) ⟨mem_ball_self hy0, hy⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hyw,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hxw] with z h1 h2
    exact h1.symm.trans h2
  refine ⟨fun y ↦ w y y, ?_, fun x hx ↦ ⟨K x, r x, (hw x hx).1, fun y hy z hz ↦ ?_⟩⟩
  · rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun x hx ↦ ?_
    have hxΩ : x ∈ Ω := by_contra fun hn ↦ hx fun h' ↦ absurd h' hn
    obtain ⟨hr, -, hxw, -⟩ := hw x hxΩ
    refine ⟨{y | ¬(y ∈ Ω → u y = w y y)} ∩ ball x (r x),
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)), ?_⟩
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 ((ae_restrict_iff'
      measurableSet_ball).1 hxw))
    exact fun hP ↦ hy.1 fun _ ↦ (hP hy.2).trans (hglue hxΩ hy.2).symm
  · change edist (w y y) (w z z) ≤ _
    rw [hglue hx hy, hglue hx hz]
    exact (hw x hx).2.2.2 y hy z hz

end EllipticRegularity
