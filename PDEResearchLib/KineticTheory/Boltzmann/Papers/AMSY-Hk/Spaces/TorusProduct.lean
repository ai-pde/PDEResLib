import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Bracket

/-! # Spatial Fourier product estimate for AMSY Proposition 3.4 -/

open MeasureTheory PDEResLib
open scoped PDEResLib.TorusSobolev InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : Type*} [Fintype d]

/-- The integer frequency lattice indexed by `d`. -/
local notation "Λ" => (d → ℤ)
/-- Local notation for `TorusSobolev.bracket (d := d)`. -/
local notation "b" => TorusSobolev.bracket (d := d)

/-- If `0 ≤ r` and `0 ≤ t`, then `b n ^ (-2 * r) * b m ^ (-2 * t)` is bounded above by `b n ^ (-2
* (r + t)) + b m ^ (-2 * (r + t))`. -/
private theorem inv_power_mul_le_add {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (n m : Λ) :
    b n ^ (-2 * r) * b m ^ (-2 * t) ≤
      b n ^ (-2 * (r + t)) + b m ^ (-2 * (r + t)) := by
  have hn := TorusSobolev.bracket_pos n
  have hm := TorusSobolev.bracket_pos m
  by_cases h : b n ≤ b m
  · calc
      _ ≤ b n ^ (-2 * r) * b n ^ (-2 * t) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn h (by linarith)) (Real.rpow_nonneg hn.le _)
      _ = b n ^ (-2 * (r + t)) := by rw [← Real.rpow_add hn]; congr 1; ring
      _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg hm.le _)
  · calc
      _ ≤ b m ^ (-2 * r) * b m ^ (-2 * t) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hm (le_of_not_ge h) (by linarith)) (Real.rpow_nonneg hm.le _)
      _ = b m ^ (-2 * (r + t)) := by rw [← Real.rpow_add hm]; congr 1; ring
      _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg hn.le _)

/-- Assume `0 ≤ r`, `0 ≤ t`, and `(Fintype.card d : ℝ) / 2 < r + t`. Then `(∑ nm ∈ S with nm.1 +
nm.2 = k, b nm.1 ^ (-2 * r) * b nm.2 ^ (-2 * t))` is bounded above by `2 * ∑' n : Λ, b n ^ (-2 *
(r + t))`. -/
private theorem sum_pair_fiber_inv_power_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hst : (Fintype.card d : ℝ) / 2 < r + t) (S : Finset (Λ × Λ)) (k : Λ) :
    (∑ nm ∈ S with nm.1 + nm.2 = k, b nm.1 ^ (-2 * r) * b nm.2 ^ (-2 * t)) ≤
      2 * ∑' n : Λ, b n ^ (-2 * (r + t)) := by
  classical
  let T := S.filter fun nm => nm.1 + nm.2 = k
  let u (n : Λ) := b n ^ (-2 * (r + t))
  have hu (n : Λ) : 0 ≤ u n := Real.rpow_nonneg (TorusSobolev.bracket_pos n).le _
  have hsum : Summable u := by
    simpa only [u, neg_mul] using
      (TorusSobolev.summable_rpow_bracket_neg (d := d) (r := 2 * (r + t)) (by linarith))
  have injectFirst : Set.InjOn Prod.fst (T : Set (Λ × Λ)) := by
    rintro ⟨n, m⟩ hp ⟨n', m'⟩ hq hn
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    change n = n' at hn
    subst n'
    exact Prod.ext rfl (add_left_cancel (hp'.trans hq'.symm))
  have injectSecond : Set.InjOn Prod.snd (T : Set (Λ × Λ)) := by
    rintro ⟨n, m⟩ hp ⟨n', m'⟩ hq hm
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    change m = m' at hm
    subst m'
    exact Prod.ext (add_right_cancel (hp'.trans hq'.symm)) rfl
  change ∑ nm ∈ T, b nm.1 ^ (-2 * r) * b nm.2 ^ (-2 * t) ≤ _
  calc
    _ ≤ ∑ nm ∈ T, (u nm.1 + u nm.2) :=
      Finset.sum_le_sum fun nm _ => inv_power_mul_le_add hr ht nm.1 nm.2
    _ = (∑ n ∈ T.image Prod.fst, u n) + ∑ m ∈ T.image Prod.snd, u m := by
      rw [Finset.sum_add_distrib, Finset.sum_image injectFirst, Finset.sum_image injectSecond]
    _ ≤ (∑' n, u n) + ∑' n, u n := add_le_add
      (hsum.sum_le_tsum _ fun n _ => hu n) (hsum.sum_le_tsum _ fun n _ => hu n)
    _ = _ := by rw [two_mul]

set_option maxHeartbeats 600000 in
/-- The finite Fourier pairing bound for two spatial regularities whose sum
exceeds half the spatial dimension. The third factor is in L². -/
theorem exists_finset_sum_frequency_product_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hst : (Fintype.card d : ℝ) / 2 < r + t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S T U : Finset Λ) (A B C : Λ → ℝ),
      (∀ n, 0 ≤ A n) → (∀ n, 0 ≤ B n) → (∀ n, 0 ≤ C n) →
      (∑ n ∈ S, ∑ m ∈ T with n + m ∈ U, A n * B m * C (n + m)) ≤
        D * Real.sqrt (∑ n ∈ S, b n ^ (2 * r) * A n ^ 2) *
          Real.sqrt (∑ m ∈ T, b m ^ (2 * t) * B m ^ 2) *
          Real.sqrt (∑ k ∈ U, C k ^ 2) := by
  classical
  let W : ℝ := 2 * ∑' n : Λ, b n ^ (-2 * (r + t))
  have hW : 0 ≤ W := mul_nonneg (by norm_num) (tsum_nonneg fun n =>
    Real.rpow_nonneg (TorusSobolev.bracket_pos n).le _)
  refine ⟨Real.sqrt W, Real.sqrt_nonneg _, fun S T U A B C hA hB hC => ?_⟩
  let addIndex (nm : Λ × Λ) := nm.1 + nm.2
  let R := (S ×ˢ T).filter fun nm => addIndex nm ∈ U
  let X (nm : Λ × Λ) := (b nm.1 ^ r * A nm.1) * (b nm.2 ^ t * B nm.2)
  let Y (nm : Λ × Λ) := (b nm.1 ^ (-r) * b nm.2 ^ (-t)) * C (addIndex nm)
  have hx (nm : Λ × Λ) : X nm * Y nm = A nm.1 * B nm.2 * C (addIndex nm) := by
    have h (n : Λ) (z : ℝ) : b n ^ z * b n ^ (-z) = 1 := by
      rw [← Real.rpow_add (TorusSobolev.bracket_pos n), add_neg_cancel, Real.rpow_zero]
    dsimp only [X, Y]
    calc
      _ = (b nm.1 ^ r * b nm.1 ^ (-r)) * (b nm.2 ^ t * b nm.2 ^ (-t)) *
          (A nm.1 * B nm.2 * C (addIndex nm)) := by ring
      _ = _ := by simp only [h, one_mul]
  have hpow (n : Λ) (z : ℝ) : (b n ^ z) ^ (2 : ℕ) = b n ^ (2 * z) := by
    rw [← Real.rpow_natCast (b n ^ z) 2, ← Real.rpow_mul (TorusSobolev.bracket_pos n).le]
    congr 1
    push_cast
    ring
  have hX :
      (∑ nm ∈ R, X nm ^ 2) ≤ (∑ n ∈ S, b n ^ (2 * r) * A n ^ 2) *
        ∑ m ∈ T, b m ^ (2 * t) * B m ^ 2 := calc
    _ ≤ ∑ nm ∈ S ×ˢ T, X nm ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = _ := by
      simp only [X, mul_pow, hpow, Finset.sum_product]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hY : (∑ nm ∈ R, Y nm ^ 2) ≤ W * ∑ k ∈ U, C k ^ 2 := by
    have hR : ∀ nm ∈ R, addIndex nm ∈ U := fun _ hn => (Finset.mem_filter.mp hn).2
    rw [← Finset.sum_fiberwise_of_maps_to hR (fun nm => Y nm ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have he :
        (∑ nm ∈ R with addIndex nm = k, Y nm ^ 2) =
          (∑ nm ∈ R with addIndex nm = k, b nm.1 ^ (-2 * r) * b nm.2 ^ (-2 * t)) *
            C k ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun nm hn => ?_
      simp only [Y, mul_pow, hpow, (Finset.mem_filter.mp hn).2]
      simp only [mul_neg, neg_mul]
    rw [he]
    exact mul_le_mul_of_nonneg_right (sum_pair_fiber_inv_power_le hr ht hst R k) (sq_nonneg _)
  have hnon : 0 ≤ ∑ nm ∈ R, X nm * Y nm := Finset.sum_nonneg fun nm _ => by
    rw [hx]
    exact mul_nonneg (mul_nonneg (hA _) (hB _)) (hC _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq R X Y
  have h := hc.trans (mul_le_mul hX hY (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hX))
  have h' := (Real.le_sqrt hnon ((sq_nonneg _).trans h)).mpr h
  have hsum :
      (∑ nm ∈ R, X nm * Y nm) =
        ∑ n ∈ S, ∑ m ∈ T with n + m ∈ U, A n * B m * C (n + m) := by
    simp only [R, hx, Finset.sum_filter, Finset.sum_product, addIndex]
  rw [hsum, Real.sqrt_mul
    (show 0 ≤ (∑ n ∈ S, b n ^ (2 * r) * A n ^ 2) * (∑ m ∈ T, b m ^ (2 * t) * B m ^ 2)
      from (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hX),
    Real.sqrt_mul (Finset.sum_nonneg fun n _ =>
      mul_nonneg (Real.rpow_nonneg (TorusSobolev.bracket_pos n).le _) (sq_nonneg _)),
    Real.sqrt_mul hW] at h'
  exact h'.trans_eq (by ring)


/-- `(∫ x : UnitAddTorus d, UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
UnitAddTorus.mFourier (-k) x)` equals `if n + m = k then 1 else 0`. -/
private theorem integral_mFourier_triple (n m k : Λ) [DecidableEq Λ] :
    (∫ x : UnitAddTorus d, UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
      UnitAddTorus.mFourier (-k) x) = if n + m = k then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := d))) k (n + m)
  rw [L2.inner_def] at h
  have he :
      (if k = n + m then (1 : ℂ) else 0) = if n + m = k then 1 else 0 := by
    by_cases h : k = n + m
    · simp only [if_pos h, if_pos h.symm]
    · simp only [if_neg h, if_neg (Ne.symm h)]
  refine (integral_congr_ae ?_).trans (h.trans he)
  filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 k,
    UnitAddTorus.coeFn_mFourierLp 2 (n + m)] with x hx hy
  rw [RCLike.inner_apply, hx, hy, ← UnitAddTorus.mFourier_neg, UnitAddTorus.mFourier_add]

set_option maxHeartbeats 600000 in
/-- Integrating three finite Fourier expansions pairs the test frequency
with the sum of the two input frequencies. -/
theorem integral_finset_sum_mFourier_triple (S T U : Finset Λ) (F : Λ → Λ → Λ → ℂ) :
    (∫ x : UnitAddTorus d, ∑ n ∈ S, ∑ m ∈ T, ∑ k ∈ U,
      (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
        UnitAddTorus.mFourier (-k) x) * F n m k) =
      ∑ n ∈ S, ∑ m ∈ T with n + m ∈ U, F n m (n + m) := by
  classical
  let f (n m k : Λ) (x : UnitAddTorus d) :=
    (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
      UnitAddTorus.mFourier (-k) x) * F n m k
  have hi (n m k : Λ) : Integrable (f n m k) :=
    (((UnitAddTorus.mFourier n).continuous.mul (UnitAddTorus.mFourier m).continuous).mul
      (UnitAddTorus.mFourier (-k)).continuous |>.mul continuous_const)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf (n m : Λ) :
      (∫ x : UnitAddTorus d, ∑ k ∈ U, f n m k x) =
        if n + m ∈ U then F n m (n + m) else 0 := by
    rw [integral_finsetSum _ fun k _ => hi n m k]
    simp only [f, integral_mul_const, integral_mFourier_triple, ite_mul, one_mul, zero_mul]
    exact Finset.sum_ite_eq U (n + m) (F n m)
  change (∫ x : UnitAddTorus d, ∑ n ∈ S, ∑ m ∈ T, ∑ k ∈ U, f n m k x) = _
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun k _ => hi n m k]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun k _ => hi n m k]
  simp only [hf, Finset.sum_filter]


/-- The integrated finite Fourier pairing bound used for each term of
the spatial Leibniz expansion in Proposition 3.4. -/
theorem exists_norm_integral_finset_sum_mFourier_triple_le {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hst : (Fintype.card d : ℝ) / 2 < r + t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S T U : Finset Λ) (A B C : Λ → ℝ) (F : Λ → Λ → Λ → ℂ),
      (∀ n, 0 ≤ A n) → (∀ n, 0 ≤ B n) → (∀ n, 0 ≤ C n) →
      (∀ n m k, ‖F n m k‖ ≤ A n * B m * C k) →
      ‖∫ x : UnitAddTorus d, ∑ n ∈ S, ∑ m ∈ T, ∑ k ∈ U,
        (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
          UnitAddTorus.mFourier (-k) x) * F n m k‖ ≤
        D * Real.sqrt (∑ n ∈ S, b n ^ (2 * r) * A n ^ 2) *
          Real.sqrt (∑ m ∈ T, b m ^ (2 * t) * B m ^ 2) *
          Real.sqrt (∑ k ∈ U, C k ^ 2) := by
  classical
  obtain ⟨D, hD, hbound⟩ := exists_finset_sum_frequency_product_le (d := d) hr ht hst
  refine ⟨D, hD, fun S T U A B C F hA hB hC hF => ?_⟩
  rw [integral_finset_sum_mFourier_triple]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans
    (hbound S T U A B C hA hB hC))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hF n m (n + m))

end KineticTheory.Boltzmann.AMSY
