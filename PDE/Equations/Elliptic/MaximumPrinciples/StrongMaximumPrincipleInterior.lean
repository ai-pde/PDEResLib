import PDE.Equations.Elliptic.MaximumPrinciples.NeumannUniquenessHopf

/-!
# Strong maximum principle without boundary regularity

The library's `Elliptic.strong_max_principle` assumes continuity on `closure U`. Here we remove that
assumption: for `u ∈ C²(U)` on an open connected `U` with `ellipticOp A b 0 u ≤ 0` (a subsolution),
if `u` attains its supremum over `U` at an interior point, then `u` is constant on `U`. The proof
applies the strong maximum principle on balls `B(x, r)` with `closure B ⊆ U` (where continuity on the
closure is automatic) and uses connectedness: the set `{u = max}` is nonempty, closed in `U` and open.

Specialization: for harmonic functions (`A = I`, `b = 0`), a nonnegative harmonic function vanishing
at an interior point vanishes identically.
-/

open Set Bornology

namespace Elliptic

/-- The elliptic operator vanishes on constant functions (with `c = 0`). -/
private lemma ellipticOp_const_zero {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp A b (fun _ => 0) (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x = 0 := by
  unfold ellipticOp
  have h_hess : ∀ i j : Fin n,
      hessianEntry (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x i j = 0 := by
    intro i j
    simp [hessianEntry, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  have h_fderiv : ∀ i : Fin n,
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x (EuclideanSpace.single i 1) = 0 := by
    intro i
    have : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x = 0 :=
      (hasFDerivAt_const (0 : ℝ) x).fderiv
    rw [this]; simp
  simp only [Pi.zero_apply, zero_mul, add_zero, h_hess, h_fderiv, mul_zero,
    Finset.sum_const_zero, neg_zero, zero_add]

/-- The elliptic operator negates: `L(-u) = -L(u)`. -/
private lemma ellipticOp_neg_eq {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    ellipticOp A b (fun _ => 0) (fun y => -u y) x =
      -ellipticOp A b (fun _ => 0) u x := by
  have heq : (fun y => -u y) =
      (fun y => (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) y + (-1 : ℝ) * u y) := by
    ext y; simp
  rw [heq, ellipticOp_add_mul contDiffAt_const hu (-1), ellipticOp_const_zero]
  ring

set_option maxHeartbeats 6400000 in
/-- **Strong maximum principle, interior version.** -/
theorem strong_max_principle_interior {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    (hUconn : IsPreconnected U)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ M K : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hAbd : ∀ x ∈ U, ∀ i j, |A x i j| ≤ K) (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ U, ellipticOp A b (fun _ => 0) u x ≤ 0)
    {xm : EuclideanSpace ℝ (Fin n)} (hxm : xm ∈ U) (hmax : ∀ x ∈ U, u x ≤ u xm) :
    ∀ x ∈ U, u x = u xm := by
  -- u is continuous on U (from C² smoothness)
  have hu_cont_U : ContinuousOn u U :=
    fun x hx => (hu_smooth x hx).continuousAt.continuousWithinAt
  -- V₁ = {x ∈ U | u x = u xm} is open: for each point, strong_max_principle on a ball gives a
  -- neighbourhood inside V₁
  have hV₁_open : IsOpen (U ∩ u ⁻¹' {u xm}) := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, hxeq : u x = u xm⟩
    obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp hUopen x hxU
    have hr2 : (0 : ℝ) < r / 2 := by linarith
    have hball_sub : Metric.ball x (r / 2) ⊆ U :=
      (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)).trans hball_r
    have hcl_sub : closure (Metric.ball x (r / 2)) ⊆ U :=
      (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by linarith : r / 2 < r))).trans hball_r
    refine ⟨Metric.ball x (r / 2), fun z hz => ⟨hball_sub hz, ?_⟩, Metric.isOpen_ball,
           Metric.mem_ball_self hr2⟩
    have := strong_max_principle Metric.isOpen_ball
      (convex_ball x (r / 2)).isPreconnected
      ⟨hA.1, fun y hy ξ => hA.2 y (hball_sub hy) ξ⟩
      (fun y hy => hAsymm y (hball_sub hy))
      (fun y hy i j => hAbd y (hball_sub hy) i j)
      (fun y hy i => hb y (hball_sub hy) i)
      (hu_cont_U.mono hcl_sub)
      (fun y hy => hu_smooth y (hball_sub hy))
      (fun y hy => hsub y (hball_sub hy))
      (Metric.mem_ball_self hr2)
      (fun y hy => le_of_le_of_eq (hmax y (hball_sub hy)) hxeq.symm)
      z hz
    exact this.trans hxeq
  -- V₂ = {x ∈ U | u x < u xm} is open by continuity
  have hV₂_open : IsOpen (U ∩ u ⁻¹' (Iio (u xm))) :=
    hu_cont_U.isOpen_inter_preimage hUopen isOpen_Iio
  -- Connectedness: V₁ and V₂ cover U, both are open, and V₁ ∩ V₂ = ∅.
  -- Since U is preconnected and V₁ is nonempty, V₂ must be empty.
  intro x hxU
  by_contra hne
  have hlt : u x < u xm := lt_of_le_of_ne (hmax x hxU) hne
  have hcover : U ⊆ (U ∩ u ⁻¹' {u xm}) ∪ (U ∩ u ⁻¹' Iio (u xm)) := by
    intro z hzU
    rcases eq_or_lt_of_le (hmax z hzU) with heq | hlt'
    · exact Or.inl ⟨hzU, heq⟩
    · exact Or.inr ⟨hzU, hlt'⟩
  obtain ⟨z, _, ⟨_, hzeq⟩, _, hzlt⟩ :=
    hUconn _ _ hV₁_open hV₂_open hcover ⟨xm, hxm, hxm, rfl⟩ ⟨x, hxU, hxU, hlt⟩
  exact absurd hzeq (ne_of_lt hzlt)

/-- **Strong minimum principle for supersolutions, interior version**: if
`ellipticOp A b 0 u ≥ 0` and `u` attains its infimum over `U` at an interior point, `u` is constant. -/
theorem strong_min_principle_interior {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    (hUconn : IsPreconnected U)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ M K : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hAbd : ∀ x ∈ U, ∀ i j, |A x i j| ≤ K) (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsuper : ∀ x ∈ U, 0 ≤ ellipticOp A b (fun _ => 0) u x)
    {xm : EuclideanSpace ℝ (Fin n)} (hxm : xm ∈ U) (hmin : ∀ x ∈ U, u xm ≤ u x) :
    ∀ x ∈ U, u x = u xm := by
  -- Apply strong_max_principle_interior to -u
  have h := strong_max_principle_interior hUopen hUconn hA hAsymm hAbd hb
    (fun x hx => (hu_smooth x hx).neg)
    (fun x hx => by rw [ellipticOp_neg_eq (hu_smooth x hx)]; linarith [hsuper x hx])
    hxm (fun x hx => neg_le_neg (hmin x hx))
  intro x hxU; linarith [h x hxU]

/-- **Harmonic functions**: a nonnegative harmonic function on an open connected set vanishing at
one point vanishes identically. -/
theorem harmonic_eq_zero_of_nonneg_of_eq_zero {n : ℕ} (_hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w x)
    (hharm : ∀ x ∈ U, Heat.laplacian w x = 0) (hnonneg : ∀ x ∈ U, 0 ≤ w x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) (hw₀ : w x₀ = 0) : ∀ x ∈ U, w x = 0 := by
  -- w satisfies ellipticOp I 0 0 w = -Δw = 0 ≥ 0, so w is a supersolution.
  -- w ≥ 0 with minimum 0 at x₀. Strong minimum principle gives w constant.
  have hA : IsUniformlyElliptic (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) U 1 := by
    refine ⟨one_pos, fun x _ ξ => ?_⟩
    simp only [one_mul, Matrix.one_mulVec]
    exact le_of_eq (by simp [dotProduct, sq])
  have hAsymm : ∀ x ∈ U, ((1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
    fun _ _ => Matrix.isSymm_one
  have hAbd : ∀ x ∈ U, ∀ i j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
    intro _ _ i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  have hbz : ∀ x ∈ U, ∀ i, |(fun (_ : Fin n) => (0 : ℝ)) i| ≤ 0 :=
    fun _ _ i => by simp
  have hsuper : ∀ x ∈ U,
      0 ≤ ellipticOp (fun _ => 1) (fun _ (_ : Fin n) => 0) (fun _ => 0) w x := by
    intro x hx
    rw [ellipticOp_identity_eq_neg_laplacian (hw x hx), hharm x hx, neg_zero]
  have h := strong_min_principle_interior hUopen hUconn hA hAsymm hAbd hbz hw hsuper hx₀
    (fun x hx => by linarith [hnonneg x hx])
  intro x hxU; linarith [h x hxU]

end Elliptic
