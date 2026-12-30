import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Regularity
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.FundamentalSolution.Representative

/-!
# The Harnack inequality on the whole space

For nonnegative solutions of `∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ` the parabolic Harnack
inequality along a chain of cylinders gives
`u(t₀, x₀) ≤ C exp(K |x₁ − x₀|² / (t₁ − t₀)) u(t₁, x₁)`
for all points `x₀`, `x₁` and all times `t₀ < t₁` with `t₁ − t₀ ≤ t₀ − T₀`.

## Main results

* `exists_harnack_whole_space`: **the Harnack inequality on the whole space** for the continuous
  representative.

## Implementation notes

The chain follows the segment from `(t₀, x₀)` to `(t₁, x₁)`, with `N` steps, where `N` is
comparable to `1 + |x₁ − x₀|² / (t₁ − t₀)`.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
* D. G. Aronson, *Bounds for the fundamental solution of a parabolic equation*, Bulletin of the
  American Mathematical Society 73 (1967), 890–896.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- An upper bound on a set extends to the points of the closure where the function is
continuous. -/
private theorem le_of_mem_closure {X : Type*} [TopologicalSpace X] {f : X → ℝ} {U : Set X} {p : X}
    {a : ℝ} (hf : ContinuousAt f p) (hp : p ∈ closure U) (h : ∀ y ∈ U, f y ≤ a) : f p ≤ a := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hp
  exact le_of_tendsto (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono h)

/-- One step of the chain: the Harnack inequality for the continuous representative. -/
private theorem exists_harnack_step (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ContinuousOn w (Ioo T₀ T₁ ×ˢ univ) → u =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ univ)] w →
      (∀ z ∈ Ioo T₀ T₁ ×ˢ univ, 0 ≤ w z) →
      ∀ (t ϱ : ℝ) (x x' : EuclideanSpace ℝ (Fin d)), 0 < ϱ → T₀ ≤ t - 64 * ϱ ^ 2 →
        t + 60 * ϱ ^ 2 < T₁ → ‖x' - x‖ < ϱ → w (t, x) ≤ C * w (t + 60 * ϱ ^ 2, x') := by
  obtain ⟨C, hC, hH⟩ := exists_harnack_of_isWeakSolution d hlam Lam 0
  refine ⟨max C 1, le_max_right _ _,
    fun T₀ T₁ A u w Du hu hA hw huw hw0 t ϱ x x' hϱ h0 h1 hx ↦ ?_⟩
  have hϱ2 : 0 < ϱ ^ 2 := pow_pos hϱ 2
  have hO : IsOpen (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Ioo.prod isOpen_univ
  have hu0 : ∀ᵐ y ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))),
      0 ≤ u y := by
    filter_upwards [huw, ae_restrict_mem hO.measurableSet] with y h2 h3
    rw [h2]
    exact hw0 y h3
  have key := hH T₀ T₁ ⊤ A 0 u Du 0 hu hA hu0 (t, x) ϱ hϱ h0 h1.le (subset_univ _) (by simp)
  set U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo (t - (ϱ / 2) ^ 2) t ×ˢ ball x (ϱ / 2) with hU
  set V : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Ioo (t + 40 * ϱ ^ 2) (t + 60 * ϱ ^ 2) ×ˢ ball x ϱ with hV
  have hUO : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hVO : IsOpen V := isOpen_Ioo.prod isOpen_ball
  have hUs : U ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo (by nlinarith) (by linarith)) (subset_univ _)
  have hVs : V ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo (by linarith) h1.le) (subset_univ _)
  have h2 : ∀ᵐ y ∂volume.restrict U, ∀ᵐ v ∂volume.restrict V, u y ≤ C * u v := by
    refine (key.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) le_rfl))).mono fun y hy ↦ ?_
    exact hy.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) le_rfl))
  have huU := huw.filter_mono (ae_mono (Measure.restrict_mono hUs le_rfl))
  have huV := huw.filter_mono (ae_mono (Measure.restrict_mono hVs le_rfl))
  have h3 : ∀ᵐ y ∂volume.restrict U, ∀ v ∈ V, w y ≤ C * w v := by
    filter_upwards [h2, huU] with y hy hy'
    refine fun v hv ↦ le_of_ae_le_of_continuousOn (μ := volume) hVO
      (continuousOn_const (c := w y)) ((hw.mono hVs).const_smul C) ?_ hv
    filter_upwards [hy, huV] with v h4 h5
    rwa [hy', h5] at h4
  have h4 (v) (hv : v ∈ V) (y) (hy : y ∈ U) : w y ≤ C * w v :=
    le_of_ae_le_of_continuousOn (μ := volume) hUO (hw.mono hUs)
      (continuousOn_const (c := C * w v)) (h3.mono fun y h ↦ h v hv) hy
  have hz1 : (t, x) ∈ Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) :=
    ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hz2 : (t + 60 * ϱ ^ 2, x') ∈ Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) :=
    ⟨⟨by linarith, h1⟩, mem_univ _⟩
  have hc1 : (t, x) ∈ closure U := by
    rw [hU, closure_prod_eq, closure_Ioo (by nlinarith [sq_nonneg ϱ])]
    exact ⟨⟨by nlinarith [sq_nonneg ϱ], le_rfl⟩, subset_closure (mem_ball_self (half_pos hϱ))⟩
  have hc2 : (t + 60 * ϱ ^ 2, x') ∈ closure V := by
    rw [hV, closure_prod_eq, closure_Ioo (by linarith)]
    exact ⟨⟨by linarith, le_rfl⟩, subset_closure (by rwa [mem_ball_iff_norm])⟩
  have h5 (v) (hv : v ∈ V) : w (t, x) ≤ C * w v :=
    le_of_mem_closure (hw.continuousAt (hO.mem_nhds hz1)) hc1 (h4 v hv)
  have h6 : w (t, x) - C * w (t + 60 * ϱ ^ 2, x') ≤ 0 :=
    le_of_mem_closure (f := fun v ↦ w (t, x) - C * w v)
      (continuousAt_const.sub ((hw.continuousAt (hO.mem_nhds hz2)).const_mul C)) hc2
      fun v hv ↦ sub_nonpos.2 (h5 v hv)
  exact (sub_nonpos.1 h6).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 _ hz2))

/-- **The Harnack inequality on the whole space**: a nonnegative solution satisfies
`u(t₀, x₀) ≤ C exp(K |x₁ − x₀|² / (t₁ − t₀)) u(t₁, x₁)` for `t₀ < t₁` with
`t₁ − t₀ ≤ t₀ − T₀`. -/
theorem exists_harnack_whole_space (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 →
      ContinuousOn w (Ioo T₀ T₁ ×ˢ univ) → u =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ univ)] w →
      (∀ z ∈ Ioo T₀ T₁ ×ˢ univ, 0 ≤ w z) →
      ∀ (t₀ t₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)), t₀ < t₁ → t₁ - t₀ ≤ t₀ - T₀ → t₁ < T₁ →
        w (t₀, x₀) ≤ C * Real.exp (K * (‖x₁ - x₀‖ ^ 2 / (t₁ - t₀))) * w (t₁, x₁) := by
  obtain ⟨C, hC, hstep⟩ := exists_harnack_step d hlam Lam
  have hC0 : 0 < C := one_pos.trans_le hC
  refine ⟨C ^ 2, 60 * Real.log C + 1, by positivity, by linarith [Real.log_nonneg hC],
    fun T₀ T₁ A u w Du hu hA hw huw hw0 t₀ t₁ x₀ x₁ h01 hT0 hT1 ↦ ?_⟩
  set h := t₁ - t₀ with hh
  have hh0 : 0 < h := sub_pos.2 h01
  set q := ‖x₁ - x₀‖ ^ 2 / h with hq
  have hq0 : 0 ≤ q := by positivity
  set N : ℕ := ⌊60 * q⌋₊ + 2 with hN
  have hN1 : 60 * q < N := by
    rw [hN]
    push_cast
    linarith [Nat.lt_floor_add_one (60 * q)]
  have hN2 : (N : ℝ) ≤ 60 * q + 2 := by
    rw [hN]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 60 * q by positivity)]
  have hN3 : (2 : ℝ) ≤ N := by
    rw [hN]
    push_cast
    linarith [(Nat.cast_nonneg ⌊60 * q⌋₊ : (0 : ℝ) ≤ _)]
  have hN0 : (0 : ℝ) < N := by linarith
  -- the radius of the cylinders
  set ϱ := √(h / (60 * N)) with hϱ
  have hϱ0 : 0 < ϱ := Real.sqrt_pos.2 (by positivity)
  have hϱ2 : ϱ ^ 2 = h / (60 * N) := Real.sq_sqrt (by positivity)
  have hϱN : 60 * ϱ ^ 2 * N = h := by
    rw [hϱ2]
    field_simp
  have hϱ64 : 64 * ϱ ^ 2 ≤ h := by nlinarith [sq_nonneg ϱ]
  have hlen : ‖x₁ - x₀‖ / N < ϱ := by
    refine lt_of_pow_lt_pow_left₀ 2 hϱ0.le ?_
    have h1 : ‖x₁ - x₀‖ ^ 2 = q * h := by
      rw [hq]
      field_simp
    rw [hϱ2, div_pow, h1, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2 := mul_lt_mul_of_pos_right hN1 (mul_pos hh0 hN0)
    linarith
  -- the chain
  have key (k : ℕ) (hk : k ≤ N) : w (t₀, x₀) ≤
      C ^ k * w (t₀ + 60 * ϱ ^ 2 * k, x₀ + ((k : ℝ) / N) • (x₁ - x₀)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ 60 * ϱ ^ 2 * k := by positivity
      have h1 : 60 * ϱ ^ 2 * (k + 1) ≤ h := by
        rw [← hϱN]
        gcongr
      have h2 := hstep T₀ T₁ A u w Du hu hA hw huw hw0 (t₀ + 60 * ϱ ^ 2 * k) ϱ
        (x₀ + ((k : ℝ) / N) • (x₁ - x₀)) (x₀ + (((k + 1 : ℕ) : ℝ) / N) • (x₁ - x₀)) hϱ0
        (by linarith) (by linarith) (by
          rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_of_nonneg (by
            push_cast
            rw [← sub_div]
            simp)]
          refine lt_of_eq_of_lt ?_ hlen
          push_cast
          ring)
      have h3 : t₀ + 60 * ϱ ^ 2 * k + 60 * ϱ ^ 2 = t₀ + 60 * ϱ ^ 2 * ((k + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [h3] at h2
      rw [pow_succ C k, mul_assoc (C ^ k)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h1 := key N le_rfl
  rw [hϱN, div_self hN0.ne', one_smul, add_sub_cancel, add_sub_cancel] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hw0 _ ⟨⟨by linarith, hT1⟩, mem_univ _⟩))
  calc C ^ N = Real.exp (N * Real.log C) := by rw [Real.exp_natCast_mul, Real.exp_log hC0]
    _ ≤ Real.exp (2 * Real.log C + (60 * Real.log C + 1) * q) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_right hN2 (Real.log_nonneg hC)]
    _ = C ^ 2 * Real.exp ((60 * Real.log C + 1) * q) := by
        rw [Real.exp_add]
        congr 1
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hC0]

end EllipticRegularity.Parabolic
