import PDEResLib.EllipticRegularity.Nonlocal.Schauder.Interpolation

/-!
# The interior Schauder estimate for linear nonlocal equations

Let `u` be bounded and Hölder continuous on `ℝᵈ` with the exponent `α ∈ (0, 1)`, and a pointwise
solution of `∫ δ(u, x, y) K(x, y) dy = f(x)` in `B_1`, where `K` is comparable to
`(2 − σ) |y|^{−d−σ}` and Hölder continuous in `x`, and `f` is Hölder continuous. Then
`|Δ_h³ u| ≤ C ‖h‖^{σ+α}` in `B_{1/2}`, with a constant uniform for `σ ∈ [σ₀, 2)`. There is no
regularity of `K` in the jump `y`, and no assumption of differentiability.

## Main results

* `exists_schauder_linear`: the estimate for kernels which are Hölder continuous in `x`.
* `exists_schauder_translationInvariant`: the estimate for kernels which are independent of `x`;
  here the bound of the second differences is not needed even qualitatively.

## Proof
 The size `S` of the second differences enters the estimate for the third differences with a factor
which comes from the oscillation of `K` in `x`. By interpolation `S` is bounded by a small multiple
of the bound for the third differences. The argument is run on balls `B(x, g/2)`, `g` the distance
to the boundary, and `S` is absorbed with the weight `g^σ`.

## References

* H. Dong, D. Kim, *Schauder estimates for a class of non-local elliptic equations*, Discrete
  Contin. Dyn. Syst. 33 (2013).
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam H α : ℝ} {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The kernel after the change of variables `x = a + r z`. -/
def scaledKernel (σ : ℝ) (K : E → E → ℝ) (a : E) (r : ℝ) (z y : E) : ℝ :=
  r ^ ((d : ℝ) + σ) * K (a + r • z) (r • y)

/-- The kernel `|y|^{−d−σ}` is invariant under the change of variables. -/
theorem rpow_mul_nlKernel_smul (σ : ℝ) {r : ℝ} (hr : 0 < r) (y : E) :
    r ^ ((d : ℝ) + σ) * nlKernel d σ (r • y) = nlKernel d σ y := by
  rw [nlKernel_smul σ hr.le, ← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero,
    one_mul]

/-- **Scaling of the class of kernels**: the Hölder constant is multiplied by `r^α`. -/
theorem IsHolderKernel.comp_affine (hK : IsHolderKernel σ lam Lam H α Ω K) {a : E} {r : ℝ}
    (hr : 0 < r) {Ω' : Set E} (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsHolderKernel σ lam Lam (r ^ α * H) α Ω' (scaledKernel σ K a r) where
  measurable z hz := ((hK.measurable _ (hΩ z hz)).comp (measurable_const_smul r)).const_mul _
  lower z hz y := by
    have h1 := mul_le_mul_of_nonneg_left (hK.lower _ (hΩ z hz) (r • y))
      (by positivity : 0 ≤ r ^ ((d : ℝ) + σ))
    rwa [mul_left_comm, rpow_mul_nlKernel_smul σ hr] at h1
  upper z hz y := by
    have h1 := mul_le_mul_of_nonneg_left (hK.upper _ (hΩ z hz) (r • y))
      (by positivity : 0 ≤ r ^ ((d : ℝ) + σ))
    rwa [mul_left_comm _ (_ * _), rpow_mul_nlKernel_smul σ hr] at h1
  holder z hz z' hz' y := by
    have h1 := mul_le_mul_of_nonneg_left (hK.holder _ (hΩ z hz) _ (hΩ z' hz') (r • y))
      (by positivity : 0 ≤ r ^ ((d : ℝ) + σ))
    rw [mul_left_comm, rpow_mul_nlKernel_smul σ hr, norm_add_smul_sub_add_smul _ hr.le,
      Real.mul_rpow hr.le (norm_nonneg _)] at h1
    rw [scaledKernel, scaledKernel, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    exact h1.trans_eq (by ring)

/-- The class of kernels is monotone in the Hölder constant. -/
theorem IsHolderKernel.mono (hσ : σ ≤ 2) (hK : IsHolderKernel σ lam Lam H α Ω K) {H' : ℝ}
    (hH : H ≤ H') {Ω' : Set E} (hΩ : Ω' ⊆ Ω) : IsHolderKernel σ lam Lam H' α Ω' K where
  measurable x hx := hK.measurable x (hΩ hx)
  lower x hx := hK.lower x (hΩ hx)
  upper x hx := hK.upper x (hΩ hx)
  holder x hx x' hx' y := (hK.holder x (hΩ hx) x' (hΩ hx') y).trans <| by
    have h1 : 0 ≤ 2 - σ := by linarith
    have h2 := nlKernel_nonneg (d := d) σ y
    gcongr

/-- **Scaling of pointwise solutions**. -/
theorem IsPointwiseNonlocalSol.comp_affine (hu : IsPointwiseNonlocalSol σ K f Ω u) {a : E} {r : ℝ}
    (hr : 0 < r) {Ω' : Set E} (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsPointwiseNonlocalSol σ (scaledKernel σ K a r) (fun z ↦ r ^ σ * f (a + r • z)) Ω'
      (fun z ↦ u (a + r • z)) where
  integrable z hz := by
    refine (((hu.integrable _ (hΩ z hz)).comp_smul hr.ne').const_mul
      (r ^ ((d : ℝ) + σ))).congr (.of_forall fun y ↦ ?_)
    simp only [secondDiff_comp_affine]
    rw [← rpow_mul_nlKernel_smul σ hr y]
    ring
  eq z hz := by
    have h1 := Measure.integral_comp_smul_of_nonneg volume
      (fun y ↦ secondDiff u (a + r • z) y * K (a + r • z) y) r (hR := hr.le)
    rw [← hu.eq _ (hΩ z hz), linearNonlocal, linearNonlocal]
    simp only [secondDiff_comp_affine, scaledKernel, mul_left_comm _ (r ^ ((d : ℝ) + σ))]
    rw [integral_const_mul, h1, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      Real.rpow_add hr, Real.rpow_natCast]
    field_simp

/-- Differences under `z ↦ a + r z`. -/
theorem fwdDiff_iter_comp_affine (u : E → ℝ) (a h : E) (r : ℝ) (m : ℕ) (z : E) :
    Δ_[h]^[m] (fun z ↦ u (a + r • z)) z = Δ_[r • h]^[m] u (a + r • z) := by
  simp only [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [smul_add, add_assoc, smul_comm]

/-- Functions with a Hölder bound on a set are continuous there. -/
theorem continuousOn_of_abs_sub_le_rpow {A : ℝ} {S : Set E} (hα : 0 < α)
    (hu : ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ A * ‖x - y‖ ^ α) : ContinuousOn u S := by
  refine fun x hx ↦ tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦
    norm_nonneg _) (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hu y hy x hx) ?_)
  have h1 : Continuous fun y : E ↦ A * ‖y - x‖ ^ α :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ .inr hα.le)
  simpa [Real.zero_rpow hα.ne'] using (h1.tendsto x).mono_left nhdsWithin_le_nhds

/-- Functions with a Hölder bound are continuous. -/
theorem continuous_of_abs_sub_le_rpow {A : ℝ} (hα : 0 < α)
    (hu : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) : Continuous u :=
  continuousOn_univ.1 (continuousOn_of_abs_sub_le_rpow hα fun x _ y _ ↦ hu x y)

/-- **The estimate on small balls** `B(x, r) ⊆ B_1`, in terms of a bound `S` for the size of the
second differences there. -/
private theorem exists_local_estimate (hd : 0 < d) {σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) (hα : 0 < α) (hα1 : α < 1) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (A F S r : ℝ) (K : E → E → ℝ) (f u : E → ℝ)
      (x : E), 0 ≤ A → 0 ≤ F → 0 ≤ S → 0 < r → ‖x‖ + r ≤ 1 →
      IsHolderKernel σ lam Lam H α (ball 0 1) K → IsPointwiseNonlocalSol σ K f (ball 0 1) u →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ y ∈ ball (0 : E) 1, ∀ y' ∈ ball (0 : E) 1, |f y - f y'| ≤ F * ‖y - y'‖ ^ α) →
      (∀ y ∈ ball x r, r ^ σ * secondDiffSize σ u y ≤ S) →
      ∀ h : E, 3 * ‖h‖ < 1 / 4 → ∀ z ∈ ball (0 : E) (1 / 2),
        |Δ_[h]^[3] (fun z ↦ u (x + r • z)) z| ≤ C * (A + F + H * S) * ‖h‖ ^ (σ + α) := by
  obtain ⟨C, hC, key⟩ := exists_abs_fwdDiff_three_le_of_secondDiff_bound (d := d) hd hl hlL hσ₀ hα1
  refine ⟨C, hC, fun σ hσ0 hσ A F S r K f u x hA hF hS hr hxr hK hu huA hf hS' ↦ ?_⟩
  have hr1 : r ≤ 1 := by linarith [norm_nonneg x]
  have huc : Continuous u := continuous_of_abs_sub_le_rpow hα huA
  have hmap (z : E) (hz : z ∈ ball (0 : E) 1) : x + r • z ∈ ball x r := by
    simpa only [mul_one] using add_smul_mem_ball hr x hz
  have hmaps (z : E) (hz : z ∈ ball (0 : E) 1) : x + r • z ∈ ball (0 : E) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith) (hmap z hz)
  have hrα : r ^ α ≤ 1 := Real.rpow_le_one hr.le hr1 hα.le
  have hrσ : r ^ σ ≤ 1 := Real.rpow_le_one hr.le hr1 (hσ₀.le.trans hσ0)
  have hnorm (z z' : E) : ‖x + r • z - (x + r • z')‖ ^ α ≤ ‖z - z'‖ ^ α := by
    rw [norm_add_smul_sub_add_smul _ hr.le]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) hr1
  refine key σ hσ0 hσ α H A F S (scaledKernel σ K x r) (fun z ↦ r ^ σ * f (x + r • z))
    (fun z ↦ u (x + r • z)) hα.le le_rfl hH hA hF hS
    ((hK.comp_affine hr hmaps).mono hσ.le (mul_le_of_le_one_left hH hrα) subset_rfl)
    (huc.comp (by fun_prop)).aestronglyMeasurable (huc.comp (by fun_prop)).continuousOn
    (hu.comp_affine hr hmaps)
    (fun z z' ↦ (huA _ _).trans (mul_le_mul_of_nonneg_left (hnorm z z') hA))
    (fun z hz z' hz' ↦ ?_) fun _ z hz ↦ ?_
  · rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < r ^ σ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hrσ).trans
      ((hf _ (hmaps z hz) _ (hmaps z' hz')).trans (mul_le_mul_of_nonneg_left (hnorm z z') hF))
  · rw [secondDiffSize_comp_affine σ u x hr z]
    exact hS' _ (hmap z hz)

/-- Third differences of bounded functions for steps which are not small. -/
theorem abs_fwdDiff_three_le_of_le {A t β : ℝ} (hA : ∀ y, |u y| ≤ A) (ht : 0 < t) (hβ : 0 ≤ β)
    (hβ3 : β ≤ 3) {h : E} (hh : t ≤ ‖h‖) (x : E) :
    |Δ_[h]^[3] u x| ≤ 8 * A * (1 + t⁻¹) ^ 3 * ‖h‖ ^ β := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
  have hti : 0 < t⁻¹ := by positivity
  have h3 : 1 ≤ (t⁻¹ * ‖h‖) ^ β :=
    Real.one_le_rpow (by rw [inv_mul_eq_div, one_le_div ht]; exact hh) hβ
  have h4 : t⁻¹ ^ β ≤ (1 + t⁻¹) ^ 3 := by
    calc t⁻¹ ^ β ≤ (1 + t⁻¹) ^ β := by gcongr; linarith
      _ ≤ (1 + t⁻¹) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ3
      _ = _ := by norm_cast
  rw [Real.mul_rpow hti.le (norm_nonneg _)] at h3
  calc _ ≤ 2 ^ 3 * A := abs_fwdDiff_iter_le h 3 fun j _ ↦ hA _
    _ ≤ 2 ^ 3 * A * (t⁻¹ ^ β * ‖h‖ ^ β) := le_mul_of_one_le_right (by positivity) h3
    _ ≤ 2 ^ 3 * A * ((1 + t⁻¹) ^ 3 * ‖h‖ ^ β) := by gcongr
    _ = _ := by ring

/-- The weighted bound of the size of the second differences on a ball away from the boundary. -/
private theorem rpow_mul_secondDiffSize_le (hσ0 : 0 ≤ σ) (hσ : σ ≤ 2) {W r : ℝ}
    (hW : ∀ y ∈ ball (0 : E) (3 / 4), (3 / 4 - ‖y‖) ^ σ * secondDiffSize σ u y ≤ W) {x y : E}
    (hr : 0 ≤ r) (hx : ‖x‖ + 2 * r ≤ 3 / 4) (hy : y ∈ ball x r) :
    r ^ σ * secondDiffSize σ u y ≤ W := by
  have h3 : ‖y‖ < ‖x‖ + r := by linarith [norm_sub_norm_le y x, mem_ball_iff_norm.1 hy]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr (by linarith) hσ0)
    (secondDiffSize_nonneg hσ u y)).trans (hW y (by rw [mem_ball_zero_iff]; linarith))

/-- **Absorption of the size of the second differences**, with weights: a bound which is finite but
unknown is replaced by `C (A + F)`. -/
private theorem exists_weighted_secondDiffSize_le (hd : 0 < d) {σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) (hα : 0 < α) (hα1 : α < 1) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (A F : ℝ) (K : E → E → ℝ) (f u : E → ℝ),
      0 ≤ F → IsHolderKernel σ lam Lam H α (ball 0 1) K →
      IsPointwiseNonlocalSol σ K f (ball 0 1) u → (∀ x, |u x| ≤ A) →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      (∃ S₀, ∀ x ∈ ball (0 : E) (3 / 4), secondDiffSize σ u x ≤ S₀) →
      ∀ x ∈ ball (0 : E) (3 / 4), (3 / 4 - ‖x‖) ^ σ * secondDiffSize σ u x ≤ C * (A + F) := by
  obtain ⟨C₁, hC₁, loc⟩ := exists_local_estimate (d := d) (H := H) hd hl hlL hσ₀ hα hα1 hH
  set ε : ℝ := (8 * C₁ * (H + 1))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C₂, hC₂, int⟩ := exists_secondDiffSize_le (d := d) hd hσ₀ hα hα1 hε0
    (by norm_num : (0 : ℝ) < 1 / 12)
  refine ⟨8 * ε * C₁ + 8 * C₂, by positivity,
    fun σ hσ0 hσ A F K f u hF hK hu huA huh hf ⟨S₀, hS₀⟩ ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hsz := secondDiffSize_nonneg (d := d) hσ.le u
  have h1 := le_div_of_forall_le_mul_add (s := ball (0 : E) (3 / 4)) (θ := 1 / 2)
    (a := fun x ↦ (3 / 4 - ‖x‖) ^ σ * secondDiffSize σ u x) (S₀ := |S₀|)
    (b := 4 * (ε * C₁) * (A + F) + 4 * C₂ * (A + F)) (by norm_num) (fun x hx ↦ ?_)
    fun W hW x hx ↦ ?_
  · exact fun x hx ↦ (h1 x hx).trans_eq (by ring)
  · have hx' : ‖x‖ < 3 / 4 := by simpa using hx
    exact (mul_le_of_le_one_left (hsz x) (Real.rpow_le_one (by linarith)
      (by linarith [norm_nonneg x]) hσ'.le)).trans ((hS₀ x hx).trans (le_abs_self _))
  · have hx' : ‖x‖ < 3 / 4 := by simpa using hx
    have hx0 := norm_nonneg x
    obtain ⟨r, hr⟩ : ∃ r, 3 / 4 - ‖x‖ = 2 * r := ⟨(3 / 4 - ‖x‖) / 2, by ring⟩
    have hr0 : 0 < r := by linarith
    have hW0 : 0 ≤ W := (mul_nonneg (Real.rpow_nonneg (by linarith) _) (hsz x)).trans (hW x hx)
    have h4 := (int σ hσ0 hσ (fun z ↦ u (x + r • z)) 0 A (C₁ * (A + F + H * W)) hA (by positivity)
      ((continuous_of_abs_sub_le_rpow hα huh).comp (by fun_prop)).aestronglyMeasurable
      (fun y ↦ huA _) fun y hy z hz ↦ loc σ hσ0 hσ A F W r K f u x hA hF hW0 hr0 (by linarith) hK
        hu huh hf (fun y hy ↦ rpow_mul_secondDiffSize_le hσ'.le hσ.le hW hr0.le (by linarith) hy)
        y (by linarith) z (ball_subset_ball (by norm_num) hz)).2
    rw [secondDiffSize_comp_affine σ u x hr0, smul_zero, add_zero] at h4
    have h5 : (3 / 4 - ‖x‖) ^ σ ≤ 4 * r ^ σ := by
      rw [hr, Real.mul_rpow zero_le_two hr0.le]
      gcongr
      exact two_rpow_le_four hσ.le
    have h7 : 4 * (ε * C₁ * H) ≤ 1 / 2 := by
      have e : 4 * (ε * C₁ * H) = 1 / 2 * (H / (H + 1)) := by rw [hε]; field_simp; ring
      rw [e]
      linarith [(div_le_one (by positivity)).2 (by linarith : H ≤ H + 1)]
    have h10 : 0 ≤ C₂ * F := by positivity
    linarith [mul_le_mul_of_nonneg_right h5 (hsz x), mul_le_mul_of_nonneg_right h7 hW0]

/-- **The interior Schauder estimate for linear nonlocal equations.** Let `|u| ≤ A` and `|u(x) −
u(y)| ≤ A |x − y|^α` on `ℝᵈ`, `0 < α < 1`, let `u` be a pointwise solution in `B_1` for a kernel in
the class with the Hölder constant `H` in `x`, and `f` Hölder continuous with the constant `F`. If
the size of the second differences is bounded in `B_{3/4}`, by a constant which does not enter the
estimate, then `|Δ_h³ u| ≤ C (A + F) ‖h‖^{σ+α}` in `B_{1/2}`, and the size of the second differences
is at most `C (A + F)` there. The constant is uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_schauder_linear (hd : 0 < d) {σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) (hα : 0 < α) (hα1 : α < 1) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (A F : ℝ) (K : E → E → ℝ) (f u : E → ℝ),
      0 ≤ F → IsHolderKernel σ lam Lam H α (ball 0 1) K →
      IsPointwiseNonlocalSol σ K f (ball 0 1) u → (∀ x, |u x| ≤ A) →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      (∃ S₀, ∀ x ∈ ball (0 : E) (3 / 4), secondDiffSize σ u x ≤ S₀) →
      ∀ x ∈ ball (0 : E) (1 / 2), secondDiffSize σ u x ≤ C * (A + F) ∧
        ∀ h : E, |Δ_[h]^[3] u x| ≤ C * (A + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨C₁, hC₁, loc⟩ := exists_local_estimate (d := d) (H := H) hd hl hlL hσ₀ hα hα1 hH
  obtain ⟨C₃, hC₃, hW⟩ := exists_weighted_secondDiffSize_le (d := d) hd hl hlL hσ₀ hα hα1 hH
  refine ⟨16 * C₃ + 512 * C₁ * (1 + H * C₃) + 8 * (1 + (1 / 96)⁻¹) ^ 3, by positivity,
    fun σ hσ0 hσ A F K f u hF hK hu huA huh hf hS ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  replace hW := hW σ hσ0 hσ A F K f u hF hK hu huA huh hf hS
  set M := A + F
  have hM0 : 0 ≤ M := by positivity
  have hc : 0 < (1 + (1 / 96 : ℝ)⁻¹) ^ 3 := by positivity
  intro x hx
  have hx' : ‖x‖ < 1 / 2 := by simpa using hx
  refine ⟨?_, fun h ↦ ?_⟩
  · have h1 := rpow_mul_secondDiffSize_le hσ'.le hσ.le hW (x := x) (r := 1 / 8) (by norm_num)
      (by linarith) (mem_ball_self (by norm_num))
    have h2 : 1 / 16 ≤ (3 / 4 - ‖x‖) ^ σ := by
      calc (1 / 16 : ℝ) = (1 / 4) ^ (2 : ℝ) := by norm_num
        _ ≤ (1 / 4) ^ σ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hσ.le
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) hσ'.le
    have h3 := mul_le_mul_of_nonneg_right h2 (secondDiffSize_nonneg hσ.le u x)
    have h4 : 0 ≤ (512 * C₁ * (1 + H * C₃) + 8 * (1 + (1 / 96)⁻¹) ^ 3) * M := by positivity
    linarith [hW x (ball_subset_ball (by norm_num) hx)]
  rcases lt_or_ge ‖h‖ (1 / 96) with hh | hh
  · have hn : ‖(8 : ℝ) • h‖ = 8 * ‖h‖ := by rw [norm_smul, Real.norm_ofNat]
    have h3 := loc σ hσ0 hσ A F (C₃ * M) (1 / 8) K f u x hA hF (by positivity) (by norm_num)
      (by linarith) hK hu huh hf (fun y hy ↦ rpow_mul_secondDiffSize_le hσ'.le hσ.le hW
        (by norm_num) (by linarith) hy) ((8 : ℝ) • h) (by rw [hn]; linarith) 0
      (mem_ball_self (by norm_num))
    rw [fwdDiff_iter_comp_affine, smul_zero, add_zero, smul_smul, hn,
      show (1 / 8 : ℝ) * 8 = 1 by norm_num, one_smul] at h3
    have h4 : (8 * ‖h‖) ^ (σ + α) ≤ 512 * ‖h‖ ^ (σ + α) := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg h)]
      gcongr
      calc (8 : ℝ) ^ (σ + α) ≤ 8 ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 512 := by norm_num
    have h6 : 0 ≤ (16 * C₃ + 8 * (1 + (1 / 96)⁻¹) ^ 3) * M * ‖h‖ ^ (σ + α) := by positivity
    calc _ ≤ _ := h3
      _ ≤ C₁ * (M + H * (C₃ * M)) * (512 * ‖h‖ ^ (σ + α)) := by gcongr
      _ = 512 * C₁ * (1 + H * C₃) * M * ‖h‖ ^ (σ + α) := by ring
      _ ≤ _ := by linarith
  · refine (abs_fwdDiff_three_le_of_le (β := σ + α) huA (by norm_num) (by linarith)
      (by linarith) hh x).trans ?_
    have h6 : 0 ≤ (16 * C₃ + 512 * C₁ * (1 + H * C₃)) * M * ‖h‖ ^ (σ + α) := by positivity
    generalize (1 + (1 / 96 : ℝ)⁻¹) ^ 3 = c at *
    calc _ ≤ 8 * M * c * ‖h‖ ^ (σ + α) := by gcongr; exact le_add_of_nonneg_right hF
      _ = 8 * c * M * ‖h‖ ^ (σ + α) := by ring
      _ ≤ _ := by linarith

/-- **The Schauder estimate for translation invariant linear equations**
`∫ δ(u, x, y) k(y) dy = f(x)` in `B_1`, with `k` comparable to `(2 − σ) |y|^{−d−σ}` and without any
regularity: if `|u(x) − u(y)| ≤ A |x − y|^α` on `ℝᵈ` and `f` is Hölder continuous with the constant
`F`, then `|Δ_h³ u| ≤ C (A + F) ‖h‖^{σ+α}` in `B_{1/2}`. The case `α = 0` is allowed: a bounded
solution with bounded right-hand side is of class `C^σ` in the sense of third differences. The
constant is uniform for `σ ∈ [σ₀, 2)` and `α ∈ [0, α₀]`, `α₀ < 1`. -/
theorem exists_schauder_translationInvariant (hd : 0 < d) {σ₀ α₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) (hα₀ : α₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (α A F : ℝ) (k f u : E → ℝ),
      0 ≤ α → α ≤ α₀ → 0 ≤ A → 0 ≤ F → Measurable k →
      (∀ y, (2 - σ) * lam * nlKernel d σ y ≤ k y) → (∀ y, k y ≤ (2 - σ) * Lam * nlKernel d σ y) →
      AEStronglyMeasurable u volume → ContinuousOn u (ball 0 1) →
      IsPointwiseNonlocalSol σ (fun _ ↦ k) f (ball 0 1) u →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      ∀ h : E, 3 * ‖h‖ < 1 / 4 → ∀ x ∈ ball (0 : E) (1 / 2),
        |Δ_[h]^[3] u x| ≤ C * (A + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨C, hC, key⟩ := exists_abs_fwdDiff_three_le_of_secondDiff_bound (d := d) hd hl hlL hσ₀ hα₀
  refine ⟨C, hC, fun σ hσ0 hσ α A F k f u hα hαα hA hF hkm hkl hku hum huc hu huh hf h hh x hx ↦ ?_⟩
  have h1 := key σ hσ0 hσ α 0 A F 0 (fun _ ↦ k) f u hα hαα le_rfl hA hF le_rfl
    ⟨fun _ _ ↦ hkm, fun _ _ ↦ hkl, fun _ _ ↦ hku, fun _ _ _ _ y ↦ by simp⟩ hum huc hu huh hf
    (fun h ↦ absurd rfl h) h hh x hx
  simpa using h1

end EllipticRegularity
