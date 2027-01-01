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

/-- An inequality `w(y) ≤ C w(v)` for almost all `y ∈ U` and `v ∈ V` extends to the points of the
closures of the open sets `U` and `V` where `w` is continuous. -/
private theorem le_mul_of_ae_ae_le {O U V : Set (ℝ × EuclideanSpace ℝ (Fin d))} {C : ℝ}
    {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {p q : ℝ × EuclideanSpace ℝ (Fin d)} (hO : IsOpen O)
    (hw : ContinuousOn w O) (hU : IsOpen U) (hUO : U ⊆ O) (hV : IsOpen V) (hVO : V ⊆ O)
    (h : ∀ᵐ y ∂volume.restrict U, ∀ᵐ v ∂volume.restrict V, w y ≤ C * w v)
    (hp : p ∈ O) (hpU : p ∈ closure U) (hq : q ∈ O) (hqV : q ∈ closure V) : w p ≤ C * w q := by
  have h1 : ∀ᵐ y ∂volume.restrict U, ∀ v ∈ V, w y ≤ C * w v := h.mono fun y hy v hv ↦
    le_of_ae_le_of_continuousOn hV (continuousOn_const (c := w y)) ((hw.mono hVO).const_smul C)
      hy hv
  have h2 (v) (hv : v ∈ V) : w p ≤ C * w v :=
    le_of_mem_closure (hw.continuousAt (hO.mem_nhds hp)) hpU fun y hy ↦
      le_of_ae_le_of_continuousOn hU (hw.mono hUO) (continuousOn_const (c := C * w v))
        (h1.mono fun y h ↦ h v hv) hy
  exact sub_nonpos.1 (le_of_mem_closure (f := fun v ↦ w p - C * w v)
    (continuousAt_const.sub ((hw.continuousAt (hO.mem_nhds hq)).const_mul C)) hqV
    fun v hv ↦ sub_nonpos.2 (h2 v hv))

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
  have hUs : Ioo (t - (ϱ / 2) ^ 2) t ×ˢ ball x (ϱ / 2) ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo (by nlinarith) (by linarith)) (subset_univ _)
  have hVs : Ioo (t + 40 * ϱ ^ 2) (t + 60 * ϱ ^ 2) ×ˢ ball x ϱ ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo (by linarith) h1.le) (subset_univ _)
  have hq : (t + 60 * ϱ ^ 2, x') ∈ Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) :=
    ⟨⟨by linarith, h1⟩, mem_univ _⟩
  refine (le_mul_of_ae_ae_le (p := (t, x)) hO hw (isOpen_Ioo.prod isOpen_ball) hUs
    (isOpen_Ioo.prod isOpen_ball) hVs ?_ ⟨⟨by linarith, by linarith⟩, mem_univ _⟩ ?_ hq ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 _ hq))
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (prod_mono_left Ioo_subset_Ioc_self) key, ae_restrict_of_ae_restrict_of_subset hUs huw]
      with y hy hy'
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono_left Ioo_subset_Ioc_self) hy,
      ae_restrict_of_ae_restrict_of_subset hVs huw] with v h4 h5
    rwa [hy', h5] at h4
  · rw [closure_prod_eq, closure_Ioo (by nlinarith [sq_nonneg ϱ])]
    exact ⟨⟨by nlinarith [sq_nonneg ϱ], le_rfl⟩, subset_closure (mem_ball_self (half_pos hϱ))⟩
  · rw [closure_prod_eq, closure_Ioo (by linarith)]
    exact ⟨⟨by linarith, le_rfl⟩, subset_closure (by rwa [mem_ball_iff_norm])⟩

/-- **The chain of cylinders**: a bound `w(t, x) ≤ C w(t + 60 ϱ², x')` for `|x' − x| < ϱ` gives
`w(t₀, x₀) ≤ C^N w(t₀ + 60 ϱ² N, x₁)` if `|x₁ − x₀| < N ϱ`. -/
private theorem le_pow_mul_of_chain {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C ϱ S₀ S₁ t₀ : ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hC : 0 ≤ C) {N : ℕ} (hN : 0 < N)
    (hstep : ∀ (t : ℝ) (x x' : EuclideanSpace ℝ (Fin d)), S₀ ≤ t → t + 60 * ϱ ^ 2 < S₁ →
      ‖x' - x‖ < ϱ → w (t, x) ≤ C * w (t + 60 * ϱ ^ 2, x')) (h0 : S₀ ≤ t₀)
    (h1 : t₀ + 60 * ϱ ^ 2 * N < S₁) (hx : ‖x₁ - x₀‖ / N < ϱ) :
    w (t₀, x₀) ≤ C ^ N * w (t₀ + 60 * ϱ ^ 2 * N, x₁) := by
  have key (k : ℕ) (hk : k ≤ N) : w (t₀, x₀) ≤
      C ^ k * w (t₀ + 60 * ϱ ^ 2 * k, x₀ + ((k : ℝ) / N) • (x₁ - x₀)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      have hk' : 60 * ϱ ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ 60 * ϱ ^ 2 * N := by gcongr
      have h3 : t₀ + 60 * ϱ ^ 2 * k + 60 * ϱ ^ 2 = t₀ + 60 * ϱ ^ 2 * ((k + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have h2 := hstep (t₀ + 60 * ϱ ^ 2 * k) (x₀ + ((k : ℝ) / N) • (x₁ - x₀))
        (x₀ + (((k + 1 : ℕ) : ℝ) / N) • (x₁ - x₀))
        (h0.trans (le_add_of_nonneg_right (by positivity))) (by linarith) (by
          rw [add_sub_add_left_eq_sub, ← sub_smul, ← sub_div, Nat.cast_succ, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
          exact hx)
      rw [h3] at h2
      rw [pow_succ C k, mul_assoc (C ^ k)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
  simpa [div_self (Nat.cast_ne_zero.2 hN.ne' : (N : ℝ) ≠ 0)] using key N le_rfl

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
  obtain ⟨N, hN1, hN2, hN3⟩ : ∃ N : ℕ, 60 * q < N ∧ (N : ℝ) ≤ 60 * q + 2 ∧ (2 : ℝ) ≤ N := by
    refine ⟨⌊60 * q⌋₊ + 2, ?_, ?_, ?_⟩ <;> push_cast
    · linarith [Nat.lt_floor_add_one (60 * q)]
    · linarith [Nat.floor_le (show 0 ≤ 60 * q by positivity)]
    · linarith [(Nat.cast_nonneg ⌊60 * q⌋₊ : (0 : ℝ) ≤ _)]
  have hN0 : (0 : ℝ) < N := by linarith
  -- the radius of the cylinders
  set ϱ := √(h / (60 * N)) with hϱ
  have hϱ0 : 0 < ϱ := Real.sqrt_pos.2 (by positivity)
  have hϱ2 : ϱ ^ 2 = h / (60 * N) := Real.sq_sqrt (by positivity)
  have hϱN : 60 * ϱ ^ 2 * N = h := by
    rw [hϱ2]
    field_simp
  have hlen : ‖x₁ - x₀‖ / N < ϱ := by
    refine lt_of_pow_lt_pow_left₀ 2 hϱ0.le ?_
    have h1 : ‖x₁ - x₀‖ ^ 2 = q * h := (div_mul_cancel₀ _ hh0.ne').symm
    rw [hϱ2, div_pow, h1, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_lt_mul_of_pos_right hN1 (mul_pos hh0 hN0)]
  have h1 := le_pow_mul_of_chain hC0.le (Nat.cast_pos.1 hN0)
    (fun t x x' h2 h3 h4 ↦ hstep T₀ T₁ A u w Du hu hA hw huw hw0 t ϱ x x' hϱ0 (by linarith) h3 h4)
    (by nlinarith [sq_nonneg ϱ] : T₀ + 64 * ϱ ^ 2 ≤ t₀) (by linarith) hlen
  rw [hϱN, add_sub_cancel] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hw0 _ ⟨⟨by linarith, hT1⟩, mem_univ _⟩))
  calc C ^ N = Real.exp (N * Real.log C) := by rw [Real.exp_natCast_mul, Real.exp_log hC0]
    _ ≤ Real.exp ((2 : ℕ) * Real.log C + (60 * Real.log C + 1) * q) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hN2 (Real.log_nonneg hC)]
    _ = _ := by rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hC0]

end EllipticRegularity.Parabolic
