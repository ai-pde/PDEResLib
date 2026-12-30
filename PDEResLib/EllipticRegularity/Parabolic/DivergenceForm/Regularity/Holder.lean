import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Criteria

/-!
# Hölder continuity of weak solutions of parabolic equations

A weak solution of `∂ₜu − ∇·(A ∇u) + b·∇u = 0` with bounded measurable coefficients is a.e. equal to
a function that is locally Hölder continuous for the parabolic distance
`max (√|t − s|, |x − y|)`.

## Main definitions

* `parabolicDist z w`: the parabolic distance on `ℝ × ℝᵈ`.
* `SolutionsHolder`: the statement that weak solutions are Hölder continuous.

## Main results

* `exists_extension_of_le_dist`: the extension of a function with a modulus of continuity.
* `exists_holder_of_oscillation_decay`: a function whose oscillation on backward cylinders of radius
  `r` decays like `r^α` has a Hölder continuous representative.
* `exists_solutionsHolder`: weak solutions are Hölder continuous, with a scale-invariant estimate,
  if they are locally bounded and their oscillation decays.

## References

* J. Nash, *Continuity of solutions of parabolic and elliptic equations*, American Journal of
  Mathematics 80 (1958), 931–954.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapters II and III.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- **Extension with the same modulus of continuity**: if `|u x − u y| ≤ ω(x, y)` on a set `S`,
where `ω` is symmetric, vanishes on the diagonal and satisfies the triangle inequality, then `u`
agrees on `S` with a function `v` such that `|v x − v y| ≤ ω(x, y)` everywhere. -/
theorem exists_extension_of_le_dist {X : Type*} {ω : X → X → ℝ} (h0 : ∀ x, ω x x = 0)
    (hs : ∀ x y, ω x y = ω y x) (ht : ∀ x y z, ω x z ≤ ω x y + ω y z) {S : Set X}
    (hS : S.Nonempty) {u : X → ℝ} (hu : ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ ω x y) :
    ∃ v : X → ℝ, (∀ x ∈ S, v x = u x) ∧ ∀ x y, |v x - v y| ≤ ω x y := by
  obtain ⟨s₀, hs₀⟩ := hS
  have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have hbdd (x : X) : BddBelow (range fun s : S ↦ u s + ω x s) := by
    refine ⟨u s₀ - ω x s₀, ?_⟩
    rintro _ ⟨s, rfl⟩
    have h1 := (abs_le.1 (hu s₀ hs₀ s s.property)).2
    have h2 := ht s₀ x s
    rw [hs s₀ x] at h2
    dsimp only
    linarith
  have hle (x y : X) : (⨅ s : S, (u s + ω x s)) ≤ (⨅ s : S, (u s + ω y s)) + ω x y := by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun s ↦ ?_
    have := ciInf_le (hbdd x) s
    linarith [ht x y s]
  refine ⟨fun x ↦ ⨅ s : S, (u s + ω x s), fun x hx ↦ le_antisymm ?_ ?_, fun x y ↦ ?_⟩
  · simpa [h0] using ciInf_le (hbdd x) ⟨x, hx⟩
  · refine le_ciInf fun s ↦ ?_
    linarith [(abs_le.1 (hu x hx s s.property)).2]
  · have h1 := hle x y
    have h2 := hle y x
    rw [hs y x] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- The **parabolic distance** `max (√|t − s|, |x − y|)` between `(t, x)` and `(s, y)`. -/
def parabolicDist (z w : ℝ × E) : ℝ := max √|z.1 - w.1| (dist z.2 w.2)

/-- The parabolic distance is nonnegative. -/
theorem parabolicDist_nonneg (z w : ℝ × E) : 0 ≤ parabolicDist z w :=
  dist_nonneg.trans (le_max_right _ _)

/-- The parabolic distance vanishes on the diagonal. -/
theorem parabolicDist_self (z : ℝ × E) : parabolicDist z z = 0 := by
  simp [parabolicDist]

/-- The parabolic distance is symmetric. -/
theorem parabolicDist_comm (z w : ℝ × E) : parabolicDist z w = parabolicDist w z := by
  rw [parabolicDist, parabolicDist, abs_sub_comm, dist_comm]

/-- The triangle inequality for the parabolic distance. -/
theorem parabolicDist_triangle (z w y : ℝ × E) :
    parabolicDist z y ≤ parabolicDist z w + parabolicDist w y := by
  refine max_le ?_ ((dist_triangle _ w.2 _).trans
    (add_le_add (le_max_right _ _) (le_max_right _ _)))
  refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := abs_sub_le z.1 w.1 y.1
  have h2 := Real.sq_sqrt (abs_nonneg (z.1 - w.1))
  have h3 := Real.sq_sqrt (abs_nonneg (w.1 - y.1))
  nlinarith [mul_nonneg (Real.sqrt_nonneg |z.1 - w.1|) (Real.sqrt_nonneg |w.1 - y.1|)]

/-- The time difference is at most the square of the parabolic distance. -/
theorem abs_sub_le_sq_parabolicDist (z w : ℝ × E) : |z.1 - w.1| ≤ parabolicDist z w ^ 2 := by
  rw [← Real.sq_sqrt (abs_nonneg (z.1 - w.1))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2

/-- Points at parabolic distance zero are equal. -/
theorem eq_of_parabolicDist_eq_zero {z w : ℝ × E} (h : parabolicDist z w = 0) : z = w := by
  have h1 := abs_sub_le_sq_parabolicDist z w
  have h2 : dist z.2 w.2 ≤ 0 := (le_max_right _ _).trans_eq h
  rw [h, zero_pow two_ne_zero] at h1
  exact Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 h1)) (dist_le_zero.1 h2)

/-- A function that is Hölder continuous for the parabolic distance is continuous. -/
theorem continuous_of_le_parabolicDist {v : ℝ × E → ℝ} {C α R N : ℝ} (hα : 0 < α)
    (h : ∀ x y, |v x - v y| ≤ C * (parabolicDist x y / R) ^ α * N) : Continuous v := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun x ↦ C * (parabolicDist x y / R) ^ α * N := by
    unfold parabolicDist
    fun_prop (disch := exact fun _ ↦ Or.inr hα)
  have h0 := hc.tendsto y
  rw [parabolicDist_self, zero_div, Real.zero_rpow hα.ne', mul_zero, zero_mul] at h0
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun x ↦ by simpa [Real.dist_eq] using h x y) h0

/-- Subadditivity of the powers `x ↦ x^α`, `0 ≤ α ≤ 1`. -/
theorem add_rpow_le_of_le_one {x y α : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    (x + y) ^ α ≤ x ^ α + y ^ α := by
  have := NNReal.rpow_add_le_add_rpow ⟨x, hx⟩ ⟨y, hy⟩ hα hα1
  exact_mod_cast this

variable {d : ℕ+}

/-- Two points of an open set lie in a common backward cylinder whose center is one of the points of
a dense sequence in the set, and whose radius is comparable to their distance. -/
private theorem exists_center {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {x y : ℝ × EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hxy : y.1 ≤ x.1)
    (hδ : 0 < parabolicDist x y) {q : ℝ} (hq : 2 * parabolicDist x y < q) :
    ∃ n, denseSeq (ℝ × EuclideanSpace ℝ (Fin d)) n ∈ U ∧
      x ∈ cylinder (denseSeq (ℝ × EuclideanSpace ℝ (Fin d)) n) q ∧
      y ∈ cylinder (denseSeq (ℝ × EuclideanSpace ℝ (Fin d)) n) q := by
  set δ := parabolicDist x y
  have hO : IsOpen (U ∩ Ioo x.1 (x.1 + δ ^ 2) ×ˢ ball x.2 δ) :=
    hU.inter (isOpen_Ioo.prod isOpen_ball)
  have hne : (U ∩ Ioo x.1 (x.1 + δ ^ 2) ×ˢ ball x.2 δ).Nonempty := by
    have hc : ContinuousAt (fun s : ℝ ↦ (x.1 + s, x.2)) 0 := by fun_prop
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (x.1 + s, x.2) ∈ U :=
      (hc.eventually (hU.mem_nhds (by simpa using hx))).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (pow_pos hδ 2))).exists
    exact ⟨(x.1 + s, x.2), h2, ⟨by simpa using h3.1, by simpa using h3.2⟩, mem_ball_self hδ⟩
  obtain ⟨n, hnU, ⟨h1, h2⟩, h3⟩ :=
    (denseRange_denseSeq (ℝ × EuclideanSpace ℝ (Fin d))).exists_mem_open hO hne
  set w := denseSeq (ℝ × EuclideanSpace ℝ (Fin d)) n
  have h4 : x.1 - y.1 ≤ δ ^ 2 := (le_abs_self _).trans (abs_sub_le_sq_parabolicDist x y)
  have h5 : dist x.2 y.2 ≤ δ := le_max_right _ _
  have h6 : 4 * δ ^ 2 < q ^ 2 := by nlinarith
  have h7 : 0 < δ ^ 2 := pow_pos hδ 2
  rw [mem_ball] at h3
  refine ⟨n, hnU, ⟨⟨by linarith, h1.le⟩, ?_⟩, ⟨⟨by linarith, hxy.trans h1.le⟩, ?_⟩⟩
  · rw [mem_ball, dist_comm]
    linarith
  · rw [mem_ball]
    linarith [dist_triangle y.2 x.2 w.2, dist_comm y.2 x.2, dist_comm x.2 w.2]

/-- **Hölder representative from oscillation decay**: if `|u| ≤ M` a.e. on an open set `U` and, for
every `w ∈ U` and `r ≤ s`, `u` is a.e. within `K r^α` of a constant on `Q_r(w)`, then `u` is a.e.
equal on `U` to a function which is Hölder continuous for the parabolic distance. -/
theorem exists_holder_of_oscillation_decay {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUn : U.Nonempty) {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {M K α s : ℝ}
    (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hα : 0 < α) (hα1 : α ≤ 1) (hs : 0 < s)
    (hM : ∀ᵐ y ∂volume.restrict U, |u y| ≤ M)
    (h : ∀ w ∈ U, ∀ r, 0 < r → r ≤ s →
      ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (cylinder w r), |u y - c| ≤ K * r ^ α) :
    ∃ v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, u =ᵐ[volume.restrict U] v ∧
      ∀ x y, |v x - v y| ≤ 2 * (K + M / s ^ α) * 3 ^ α * parabolicDist x y ^ α := by
  set D := denseSeq (ℝ × EuclideanSpace ℝ (Fin d))
  have hex (n : ℕ) (q : ℚ) : ∃ c : ℝ, D n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ s →
      ∀ᵐ y ∂volume.restrict (cylinder (D n) q), |u y - c| ≤ K * (q : ℝ) ^ α := by
    by_cases hc : D n ∈ U ∧ 0 < (q : ℝ) ∧ (q : ℝ) ≤ s
    · obtain ⟨c, hc'⟩ := h _ hc.1 q hc.2.1 hc.2.2
      exact ⟨c, fun _ _ _ ↦ hc'⟩
    · exact ⟨0, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hc⟩
  choose c hc using hex
  have hall : ∀ᵐ y, ∀ (n : ℕ) (q : ℚ), D n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ s →
      y ∈ cylinder (D n) q → |u y - c n q| ≤ K * (q : ℝ) ^ α := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun q ↦ ?_
    by_cases hq : D n ∈ U ∧ 0 < (q : ℝ) ∧ (q : ℝ) ≤ s
    · filter_upwards [(ae_restrict_iff' (measurableSet_cylinder _ _)).1
        (hc n q hq.1 hq.2.1 hq.2.2)] with y hy _ _ _ using hy
    · exact ae_of_all _ fun y h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hq
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {y | y ∈ U ∧ |u y| ≤ M ∧
    ∀ (n : ℕ) (q : ℚ), D n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ s → y ∈ cylinder (D n) q →
      |u y - c n q| ≤ K * (q : ℝ) ^ α}
  have hS : ∀ᵐ y ∂volume.restrict U, y ∈ S := by
    filter_upwards [hM, ae_restrict_of_ae hall, ae_restrict_mem hU.measurableSet] with y h1 h2 h3
    exact ⟨h3, h1, h2⟩
  have hSne : S.Nonempty := by
    have : NeZero (volume.restrict U) := ⟨by
      rw [Ne, Measure.restrict_eq_zero]
      exact (hU.measure_pos volume hUn).ne'⟩
    exact hS.exists
  set H : ℝ := 2 * (K + M / s ^ α) * 3 ^ α
  have hH : 0 ≤ H := by positivity
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hpair : ∀ x ∈ S, ∀ y ∈ S, y.1 ≤ x.1 → |u x - u y| ≤ H * parabolicDist x y ^ α := by
    rintro x ⟨hxU, hxM, hx⟩ y ⟨-, hyM, hy⟩ hxy
    set δ := parabolicDist x y
    rcases (parabolicDist_nonneg x y).eq_or_lt with h0 | hδ
    · rw [eq_of_parabolicDist_eq_zero h0.symm, sub_self, abs_zero]
      exact mul_nonneg hH (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
    have hH' : H * δ ^ α = 2 * (K + M / s ^ α) * (3 * δ) ^ α := by
      rw [Real.mul_rpow (by norm_num) hδ.le, ← mul_assoc]
    rw [hH']
    have h3δ : 0 ≤ (3 * δ) ^ α := by positivity
    rcases le_or_gt (3 * δ) s with hds | hds
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : 2 * δ < 3 * δ)
      have hq0 : 0 < (q : ℝ) := by linarith
      obtain ⟨n, hnU, hxn, hyn⟩ := exists_center hU hxU hxy hδ hq1
      have h1 := hx n q hnU hq0 (hq2.le.trans hds) hxn
      have h2 := hy n q hnU hq0 (hq2.le.trans hds) hyn
      have h3 : K * (q : ℝ) ^ α ≤ K * (3 * δ) ^ α := by gcongr
      have h4 : |u x - u y| ≤ |u x - c n q| + |u y - c n q| := by
        rw [abs_sub_comm (u y)]
        exact abs_sub_le _ _ _
      have h5 : 0 ≤ M / s ^ α * (3 * δ) ^ α := by positivity
      linarith
    · have h1 : |u x - u y| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
      have h2 : M ≤ M / s ^ α * (3 * δ) ^ α := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsα]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hds.le hα.le) hM0
      have h3 : 0 ≤ K * (3 * δ) ^ α := by positivity
      linarith
  obtain ⟨v, hv, hvH⟩ := exists_extension_of_le_dist
    (ω := fun x y ↦ H * parabolicDist x y ^ α)
    (fun x ↦ by simp [parabolicDist_self, hα.ne'])
    (fun x y ↦ by rw [parabolicDist_comm])
    (fun x y z ↦ by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hH
      exact (Real.rpow_le_rpow (parabolicDist_nonneg _ _) (parabolicDist_triangle x y z)
        hα.le).trans (add_rpow_le_of_le_one (parabolicDist_nonneg _ _) (parabolicDist_nonneg _ _)
          hα.le hα1)) hSne (u := u) fun x hx y hy ↦ by
      rcases le_total y.1 x.1 with hxy | hxy
      · exact hpair x hx y hy hxy
      · rw [abs_sub_comm, parabolicDist_comm]
        exact hpair y hy x hx hxy
  exact ⟨v, hS.mono fun y hy ↦ (hv y hy).symm, hvH⟩

/-- **Hölder continuity** with the exponent `α`: a weak solution `u` is a.e. equal on `Q_{R/4}(z)`
to a function `v` with `|v(x) − v(y)| ≤ C (δ(x, y)/R)^α (⨍_{Q_R(z)} u²)^{1/2}`, where `δ` is the
parabolic distance. -/
def SolutionsHolder (d : ℕ+) (lam Lam κ α C : ℝ) : Prop :=
  ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
    IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
    IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
    ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
    ball z.2 R ⊆ Ω → B * R ≤ κ → ∃ v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      u =ᵐ[volume.restrict (cylinder z (R / 4))] v ∧ ∀ x y, |v x - v y| ≤
        C * (parabolicDist x y / R) ^ α *
          ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal

/-- **Hölder continuity from a bound and oscillation decay** for one function: if `|u| ≤ M` on
`Q_{R/2}(z)` and `u` differs from a constant by at most `C (2r/R)^{α₀} M'` on `Q_r(w)` for
`w ∈ Q_{R/4}(z)` and `r ≤ R/4`, then `u` is a.e. equal on `Q_{R/4}(z)` to a Hölder continuous
function, with the exponent `α = min α₀ 1`. -/
theorem exists_holder_of_abs_le_of_decay {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {R M M' C α₀ : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hα₀ : 0 < α₀)
    (hM0 : 0 ≤ M) (hM0' : 0 ≤ M') (hM : ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)), |u y| ≤ M)
    (hosc : ∀ w ∈ cylinder z (R / 2 / 2), ∀ r, 0 < r → r ≤ R / 2 / 2 →
      ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (cylinder w r), |u y - c| ≤ C * (r / (R / 2)) ^ α₀ * M') :
    ∃ v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      u =ᵐ[volume.restrict (cylinder z (R / 4))] v ∧ ∀ x y, |v x - v y| ≤
        2 * (C * 2 ^ min α₀ 1 * M' + M * 4 ^ min α₀ 1) * 3 ^ min α₀ 1 *
          (parabolicDist x y / R) ^ min α₀ 1 := by
  set α := min α₀ 1
  have hα : 0 < α := lt_min hα₀ one_pos
  set U : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    ↑(timeCylinder (z.1 - (R / 4) ^ 2) z.1 (openBall z.2 (R / 4)))
  have hUc : U ⊆ cylinder z (R / 4) := prod_mono Ioo_subset_Ioc_self Subset.rfl
  have hUn : U.Nonempty := ⟨(z.1 - (R / 4) ^ 2 / 2, z.2),
    ⟨by dsimp only; linarith [pow_pos (div_pos hR four_pos) 2],
      by dsimp only; linarith [pow_pos (div_pos hR four_pos) 2]⟩, mem_ball_self (by positivity)⟩
  have hRα : 0 < R ^ α := Real.rpow_pos_of_pos hR α
  obtain ⟨v, hv, hvh⟩ := exists_holder_of_oscillation_decay (u := u) (M := M)
    (K := C * (2 / R) ^ α * M') (s := R / 4)
    (timeCylinder (z.1 - (R / 4) ^ 2) z.1 (openBall z.2 (R / 4))).isOpen hUn hM0
    (by positivity) hα (min_le_right _ _) (by positivity)
    (ae_restrict_of_ae_restrict_of_subset
      (hUc.trans (cylinder_subset_cylinder z (by positivity) (by linarith))) hM)
    fun w hw r hr hrs ↦ by
      have hw' : w ∈ cylinder z (R / 2 / 2) := by
        rw [show R / 2 / 2 = R / 4 by ring]
        exact hUc hw
      obtain ⟨c, hc⟩ := hosc w hw' r hr (by linarith)
      refine ⟨c, hc.mono fun y hy ↦ hy.trans ?_⟩
      have h2 : (r / (R / 2)) ^ α₀ ≤ (r / (R / 2)) ^ α :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (by rw [div_le_one (by positivity)]; linarith) (min_le_left _ _)
      have h3 : (r / (R / 2)) ^ α = (2 / R) ^ α * r ^ α := by
        rw [← Real.mul_rpow (by positivity) hr.le]
        congr 1
        field_simp
      calc C * (r / (R / 2)) ^ α₀ * M' ≤ C * ((2 / R) ^ α * r ^ α) * M' := by
            rw [← h3]
            gcongr
        _ = _ := by ring
  refine ⟨v, by rwa [restrict_cylinder], fun x y ↦ (hvh x y).trans_eq ?_⟩
  rw [Real.div_rpow (by norm_num) hR.le, Real.div_rpow hR.le (by norm_num),
    Real.div_rpow (parabolicDist_nonneg _ _) hR.le]
  field_simp

/-- **Hölder continuity from local boundedness and oscillation decay.** -/
theorem exists_solutionsHolder {lam Lam κ C₁ α₀ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hbd : SolutionsLocallyBounded d lam Lam κ C₁) (hα₀ : 0 < α₀) (hC₂ : 0 < C₂)
    (hosc : SolutionsOscillationDecay d lam Lam κ α₀ C₂) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ SolutionsHolder d lam Lam κ α C := by
  refine ⟨min α₀ 1, 2 * (C₂ * 2 ^ min α₀ 1 * C₁ + C₁ * 4 ^ min α₀ 1) * 3 ^ min α₀ 1,
    lt_min hα₀ one_pos, min_le_right _ _, by positivity,
    fun T₀ T₁ Ω A b u Du B hu hA z R hR h0 h1 hΩ hκ ↦ ?_⟩
  set N := ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hM := hbd T₀ T₁ Ω A b u Du B hu hA z R hR h0 h1 hΩ hκ
  have hRhalf : (R / 2) ^ 2 ≤ R ^ 2 := by gcongr; linarith
  obtain ⟨v, hv, hvh⟩ := exists_holder_of_abs_le_of_decay hR hC₂.le hα₀ (by positivity)
    (by positivity) hM (hosc T₀ T₁ Ω A b u Du B hu hA z (R / 2) (half_pos hR) (by linarith) h1
      ((ball_subset_ball (by linarith)).trans hΩ)
      ((mul_le_mul_of_nonneg_left (by linarith) hA.bound_nonneg).trans hκ) (C₁ * N) hM)
  refine ⟨v, hv, fun x y ↦ (hvh x y).trans_eq ?_⟩
  ring

end EllipticRegularity.Parabolic
