import PDE.Equations.Parabolic.MaximumPrinciples.WeakMaximumPrinciple
import PDE.Equations.Elliptic.MaximumPrinciples.WeakMaximumPrinciple

/-!
# Weak maximum principle for general linear parabolic operators

For a bounded open `U ⊆ ℝⁿ`, `T > 0`, and the operator

  `u_t + L u`,  `L u = −Σᵢⱼ aᵢⱼ(t,x) ∂ᵢⱼu + Σᵢ bᵢ(t,x) ∂ᵢu + c(t,x) u`

(`L = Elliptic.ellipticOp (A t) (b t) (c t)` acting on the spatial slice), with `A(t,x)` positive
semidefinite and `c ≥ 0` on `U × (0,T]`:

* `Parabolic.nonpos_of_subsolution_general` — a subsolution `u_t + Lu ≤ 0` in the class
  `C^{2,1}(U × (0,T]) ∩ C(Ū × [0,T])` which is `≤ 0` on the parabolic boundary
  `Γ_T = Ū × {0} ∪ ∂U × [0,T]` is `≤ 0` on `Ū × [0,T]`.
* `Parabolic.le_of_le_on_parabolicBoundary_general` — `u ≤ M` on `Γ_T`, `M ≥ 0` ⟹ `u ≤ M`
  (the "`max u ≤ max_Γ u⁺`" form); `Parabolic.ge_of_ge_on_parabolicBoundary_general` — the mirror
  statement for supersolutions; `Parabolic.abs_le_of_solution_general` — `|u| ≤ M` for solutions.
* `…_within` variants (`nonpos_of_subsolution_general_within`,
  `le_of_le_on_parabolicBoundary_general_within`, `ge_of_ge_on_parabolicBoundary_general_within`,
  `abs_le_of_solution_general_within`): the time derivative is only assumed within `Iic T`
  (`HasDerivWithinAt (u x) (ut x t) (Iic T) t`, one-sided at the top `t = T`), which is the exact
  regularity of Evans' class `C²₁(U_T)` (`Heat.IsC21On`); the two-sided versions are corollaries.

Proof: perturb `w = u − εt`.  At a positive maximum `(x₀,t₀)` of `w` over the compact cylinder,
`(x₀,t₀) ∉ Γ_T`, so `x₀ ∈ U`, `0 < t₀ ≤ T`; the spatial slice has a local maximum at `x₀`, hence
`∇u = 0` and the Hessian is negative semidefinite, so `−Σ aᵢⱼ ∂ᵢⱼu ≥ 0` for positive semidefinite
`A` (`Elliptic.sum_mul_nonpos_of_posSemidef`) and `c u ≥ 0`; the time slice is maximal at the right
end of `[0,t₀]`, so `u_t − ε ≥ 0`.  Thus `u_t + Lu ≥ ε > 0`, a contradiction.  Let `ε ↓ 0`.

No continuity, symmetry or uniform ellipticity of the coefficients is needed beyond positive
semidefiniteness of `A(t,x)` (symmetric uniformly positive definite matrices are positive
semidefinite: `Elliptic.IsUniformlyElliptic.posSemidef`).
-/

open Real Set Filter Topology Elliptic
open scoped Topology

namespace Parabolic

variable {n : ℕ}

/-- **Interior maximum forces `Lu ≥ 0`** (`c ≡ 0`), for a positive semidefinite coefficient
matrix. -/
theorem ellipticOp_nonneg_at_interior_max_of_posSemidef
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hA : (A x₀).PosSemidef) (hu : ContDiffAt ℝ 2 u x₀) (hmax : IsLocalMax u x₀) :
    0 ≤ ellipticOp A b (fun _ => 0) u x₀ := by
  set H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => hessianEntry u x₀ i j with hHdef
  have hsnd : IsSymmSndFDerivAt ℝ u x₀ := hu.isSymmSndFDerivAt (by simp)
  have hHsymm : H.IsSymm := Matrix.ext fun i j => by
    simp only [hHdef, Matrix.transpose_apply, Matrix.of_apply, hessianEntry,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hsnd.eq _ _
  have hH : ∀ ξ : Fin n → ℝ, ξ ⬝ᵥ H.mulVec ξ ≤ 0 := by
    intro ξ
    rw [hHdef, dotProduct_hessianEntry_mulVec]
    have h2 := hessian_nsd_at_interior_max hu hmax (∑ i, ξ i • EuclideanSpace.single i 1)
    rw [iteratedFDeriv_two_apply] at h2
    simpa using h2
  have htrace : ∑ i, ∑ j, A x₀ i j * H i j ≤ 0 := sum_mul_nonpos_of_posSemidef hA hH hHsymm
  have hf0 : fderiv ℝ u x₀ = 0 := hmax.fderiv_eq_zero
  simp only [ellipticOp, hf0, zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_mul, le_neg_iff_add_nonpos_left]
  simpa [hHdef] using htrace

/-- `ellipticOp A b c u = ellipticOp A b 0 u + c u`. -/
theorem ellipticOp_eq_add {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp A b c u x = ellipticOp A b (fun _ => 0) u x + c x * u x := by
  simp [ellipticOp]

/-- The operator on a constant: `L k = c k`. -/
theorem ellipticOp_const {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp A b c (fun _ => k) x = c x * k := by
  have h1 : ∀ i j : Fin n, hessianEntry (fun _ : EuclideanSpace ℝ (Fin n) => k) x i j = 0 := by
    intro i j
    simp [hessianEntry, iteratedFDeriv_const_of_ne (two_ne_zero)]
  simp [ellipticOp, h1]

/-- `L (u − k) = L u − c k` for `C²` functions `u`. -/
theorem ellipticOp_sub_const {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x)
    (k : ℝ) :
    ellipticOp A b c (fun y => u y - k) x = ellipticOp A b c u x - c x * k := by
  have h := ellipticOp_add_mul (A := A) (b := b) (c := c) hu
    (contDiffAt_const (c := (1:ℝ))) (-k) (x := x)
  have hfun : (fun y => u y + -k * (fun _ : EuclideanSpace ℝ (Fin n) => (1:ℝ)) y) =
      fun y => u y - k := by funext y; simp; ring
  rw [hfun] at h
  rw [h, ellipticOp_const]; ring

/-- `L (−u) = −L u` for `C²` functions `u`. -/
theorem ellipticOp_neg {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ellipticOp A b c (fun y => -u y) x = -ellipticOp A b c u x := by
  have h := ellipticOp_add_mul (A := A) (b := b) (c := c)
    (contDiffAt_const (c := (0:ℝ))) hu (-1) (x := x)
  have hfun : (fun y => (fun _ : EuclideanSpace ℝ (Fin n) => (0:ℝ)) y + -1 * u y) =
      fun y => -u y := by funext y; simp
  rw [hfun] at h
  rw [h, ellipticOp_const]; ring

/-- **Weak maximum principle for `u_t + Lu ≤ 0`** with `A` positive semidefinite and `c ≥ 0`,
one-sided time derivative: `u` is in the class `C^{2,1}(U × (0,T]) ∩ C(Ū × [0,T])` with time
derivative `ut x t` taken within `Iic T` (one-sided at the top `t = T`, as in Evans' class `C²₁`).
A subsolution which is `≤ 0` on the parabolic boundary is `≤ 0` on the closed cylinder. -/
theorem nonpos_of_subsolution_general_within {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u ut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u x) (ut x t) (Iic T) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      ut x t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x ≤ 0)
    (hpb : ∀ p ∈ parabolicBoundary U T, u p.1 p.2 ≤ 0) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, u q.1 q.2 ≤ 0 := by
  have hK_compact : IsCompact (closure U ×ˢ Icc 0 T) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUbdd.closure).prod isCompact_Icc
  have hK_ne : (closure U ×ˢ Icc 0 T).Nonempty :=
    ⟨⟨hUne.closure.some, 0⟩, mk_mem_prod hUne.closure.some_mem (left_mem_Icc.mpr hT.le)⟩
  have heps : ∀ ε : ℝ, 0 < ε → ∀ q ∈ closure U ×ˢ Icc 0 T, u q.1 q.2 - ε * q.2 ≤ 0 := by
    intro ε hε q hq
    set w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s => u y s - ε * s with hw
    have hw_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => w p.1 p.2)
        (closure U ×ˢ Icc 0 T) :=
      hu_cont.sub ((continuous_const.mul continuous_snd).continuousOn)
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hw_cont
    suffices hw_p0 : w p₀.1 p₀.2 ≤ 0 by
      exact le_trans (show w q.1 q.2 ≤ w p₀.1 p₀.2 from hp₀_max hq) hw_p0
    have hx₀_cl : p₀.1 ∈ closure U := (mem_prod.mp hp₀_mem).1
    have ht₀_Icc : p₀.2 ∈ Icc 0 T := (mem_prod.mp hp₀_mem).2
    by_contra hw_pos
    push Not at hw_pos
    have hu_pos : 0 < u p₀.1 p₀.2 := by
      have : 0 ≤ ε * p₀.2 := mul_nonneg hε.le ht₀_Icc.1
      simp only [hw] at hw_pos; linarith
    have hp₀_pb : p₀ ∉ parabolicBoundary U T := fun h => by linarith [hpb p₀ h]
    have hp₀_not_lat : p₀.1 ∉ frontier U := fun h => hp₀_pb (Or.inr ⟨h, ht₀_Icc⟩)
    have hx₀_U : p₀.1 ∈ U := by
      rcases closure_eq_self_union_frontier U ▸ hx₀_cl with h | h
      · exact h
      · exact absurd h hp₀_not_lat
    have ht₀_Ioc : p₀.2 ∈ Ioc 0 T :=
      ⟨lt_of_le_of_ne ht₀_Icc.1 fun h => hp₀_pb (Or.inl ⟨hx₀_cl, h.symm⟩), ht₀_Icc.2⟩
    -- spatial: interior local maximum of the slice
    have hslice_max : IsLocalMax (fun y => u y p₀.2) p₀.1 := by
      filter_upwards [hUopen.mem_nhds hx₀_U] with y hy
      have : u y p₀.2 - ε * p₀.2 ≤ u p₀.1 p₀.2 - ε * p₀.2 :=
        hp₀_max (mk_mem_prod (subset_closure hy) ht₀_Icc)
      linarith
    have hL0 : 0 ≤ ellipticOp (A p₀.2) (b p₀.2) (fun _ => 0) (fun y => u y p₀.2) p₀.1 :=
      ellipticOp_nonneg_at_interior_max_of_posSemidef (hA _ hx₀_U _ ht₀_Ioc)
        (hu_space _ hx₀_U _ ht₀_Ioc) hslice_max
    have hL : 0 ≤ ellipticOp (A p₀.2) (b p₀.2) (c p₀.2) (fun y => u y p₀.2) p₀.1 := by
      rw [ellipticOp_eq_add]
      have : 0 ≤ c p₀.2 p₀.1 * u p₀.1 p₀.2 := mul_nonneg (hc _ hx₀_U _ ht₀_Ioc) hu_pos.le
      linarith
    -- time: `w_t ≥ 0` at the maximum (approached from the left, within `Iic T`)
    have hw_time : HasDerivWithinAt (w p₀.1) (ut p₀.1 p₀.2 - ε) (Iic T) p₀.2 :=
      (hu_time p₀.1 hx₀_U p₀.2 ht₀_Ioc).sub
        (by simpa using ((hasDerivAt_id p₀.2).const_mul ε).hasDerivWithinAt (s := Iic T))
    have htime_nn : 0 ≤ ut p₀.1 p₀.2 - ε := by
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hw_time
      have hmono : 𝓝[Iio p₀.2] p₀.2 ≤ 𝓝[Iic T \ {p₀.2}] p₀.2 :=
        nhdsWithin_mono _ fun s hs =>
          ⟨le_trans (le_of_lt (mem_Iio.mp hs)) ht₀_Ioc.2, ne_of_lt (mem_Iio.mp hs)⟩
      apply ge_of_tendsto (hslope.mono_left hmono)
      filter_upwards [Ioo_mem_nhdsLT ht₀_Ioc.1] with s hs
      rw [slope_def_field]
      have hmem : (p₀.1, s) ∈ closure U ×ˢ Icc 0 T :=
        mk_mem_prod (subset_closure hx₀_U) ⟨hs.1.le, hs.2.le.trans ht₀_Ioc.2⟩
      have hle : w p₀.1 s ≤ w p₀.1 p₀.2 := hp₀_max hmem
      exact div_nonneg_of_nonpos (by linarith) (by linarith [hs.2])
    linarith [hsub p₀.1 hx₀_U p₀.2 ht₀_Ioc]
  -- Send ε → 0
  intro q hq
  have hq2_nn : (0 : ℝ) ≤ q.2 := (mem_prod.mp hq).2.1
  rcases eq_or_lt_of_le hq2_nn with h0 | hpos
  · have := heps 1 one_pos q hq
    have h2 : (1:ℝ) * q.2 = 0 := by rw [← h0]; ring
    linarith
  · apply le_of_forall_pos_le_add; intro δ hδ
    have := heps (δ / q.2) (div_pos hδ hpos) q hq
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    linarith

/-- **Weak maximum principle for `u_t + Lu ≤ 0`** with `A` positive semidefinite and `c ≥ 0`:
a subsolution in `C^{2,1}(U × (0,T]) ∩ C(Ū × [0,T])` (two-sided time derivative) which is `≤ 0` on
the parabolic boundary is `≤ 0` on the closed cylinder. -/
theorem nonpos_of_subsolution_general {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u x) (deriv (u x) t) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      deriv (u x) t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x ≤ 0)
    (hpb : ∀ p ∈ parabolicBoundary U T, u p.1 p.2 ≤ 0) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, u q.1 q.2 ≤ 0 :=
  nonpos_of_subsolution_general_within hUopen hUbdd hUne hT (ut := fun x t => deriv (u x) t)
    hA hc hu_cont hu_space (fun x hx t ht => (hu_time x hx t ht).hasDerivWithinAt) hsub hpb

/-- **`u ≤ max_Γ u⁺` form, one-sided time derivative.** If `u_t + Lu ≤ 0` (`A ⪰ 0`, `c ≥ 0`) and
`u ≤ M` on the parabolic boundary with `M ≥ 0`, then `u ≤ M` on the closed cylinder. -/
theorem le_of_le_on_parabolicBoundary_general_within {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u ut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u x) (ut x t) (Iic T) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      ut x t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x ≤ 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hpb : ∀ p ∈ parabolicBoundary U T, u p.1 p.2 ≤ M) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, u q.1 q.2 ≤ M := by
  have h := nonpos_of_subsolution_general_within hUopen hUbdd hUne hT
    (u := fun y s => u y s - M) (ut := ut) (A := A) (b := b) (c := c) hA hc
    (hu_cont.sub continuousOn_const)
    (fun x hx t ht => (hu_space x hx t ht).sub contDiffAt_const)
    (fun x hx t ht => (hu_time x hx t ht).sub_const M)
    (fun x hx t ht => by
      rw [ellipticOp_sub_const (hu_space x hx t ht)]
      have : 0 ≤ c t x * M := mul_nonneg (hc x hx t ht) hM0
      linarith [hsub x hx t ht])
    (fun p hp => by have := hpb p hp; show u p.1 p.2 - M ≤ 0; linarith)
  intro q hq
  have : u q.1 q.2 - M ≤ 0 := h q hq
  linarith

/-- **`u ≤ max_Γ u⁺` form.** If `u_t + Lu ≤ 0` (`A ⪰ 0`, `c ≥ 0`) and `u ≤ M` on the parabolic
boundary with `M ≥ 0`, then `u ≤ M` on the closed cylinder. -/
theorem le_of_le_on_parabolicBoundary_general {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u x) (deriv (u x) t) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      deriv (u x) t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x ≤ 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hpb : ∀ p ∈ parabolicBoundary U T, u p.1 p.2 ≤ M) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, u q.1 q.2 ≤ M :=
  le_of_le_on_parabolicBoundary_general_within hUopen hUbdd hUne hT
    (ut := fun x t => deriv (u x) t) hA hc hu_cont hu_space
    (fun x hx t ht => (hu_time x hx t ht).hasDerivWithinAt) hsub hM0 hpb

/-- **Minimum principle for supersolutions, one-sided time derivative** `u_t + Lu ≥ 0`
(`A ⪰ 0`, `c ≥ 0`): `u ≥ −M` on the parabolic boundary with `M ≥ 0` ⟹ `u ≥ −M` on the closed
cylinder. -/
theorem ge_of_ge_on_parabolicBoundary_general_within {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u ut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u x) (ut x t) (Iic T) t)
    (hsup : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      0 ≤ ut x t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x)
    {M : ℝ} (hM0 : 0 ≤ M) (hpb : ∀ p ∈ parabolicBoundary U T, -M ≤ u p.1 p.2) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, -M ≤ u q.1 q.2 := by
  have h := le_of_le_on_parabolicBoundary_general_within hUopen hUbdd hUne hT
    (u := fun y s => -u y s) (ut := fun y s => -ut y s) (A := A) (b := b) (c := c) hA hc
    hu_cont.neg (fun x hx t ht => (hu_space x hx t ht).neg)
    (fun x hx t ht => (hu_time x hx t ht).neg)
    (fun x hx t ht => by
      rw [ellipticOp_neg (hu_space x hx t ht)]
      linarith [hsup x hx t ht])
    hM0 (fun p hp => by have := hpb p hp; show -u p.1 p.2 ≤ M; linarith)
  intro q hq
  have : -u q.1 q.2 ≤ M := h q hq
  linarith

/-- **Minimum principle for supersolutions** `u_t + Lu ≥ 0` (`A ⪰ 0`, `c ≥ 0`): `u ≥ −M` on the
parabolic boundary with `M ≥ 0` ⟹ `u ≥ −M` on the closed cylinder. -/
theorem ge_of_ge_on_parabolicBoundary_general {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u x) (deriv (u x) t) t)
    (hsup : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      0 ≤ deriv (u x) t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x)
    {M : ℝ} (hM0 : 0 ≤ M) (hpb : ∀ p ∈ parabolicBoundary U T, -M ≤ u p.1 p.2) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, -M ≤ u q.1 q.2 :=
  ge_of_ge_on_parabolicBoundary_general_within hUopen hUbdd hUne hT
    (ut := fun x t => deriv (u x) t) hA hc hu_cont hu_space
    (fun x hx t ht => (hu_time x hx t ht).hasDerivWithinAt) hsup hM0 hpb

/-- **Two-sided bound for solutions, one-sided time derivative** of `u_t + Lu = 0` (`A ⪰ 0`,
`c ≥ 0`): `|u| ≤ M` on the parabolic boundary ⟹ `|u| ≤ M` on the closed cylinder. -/
theorem abs_le_of_solution_general_within {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u ut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u x) (ut x t) (Iic T) t)
    (heq : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      ut x t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x = 0)
    {M : ℝ} (hpb : ∀ p ∈ parabolicBoundary U T, |u p.1 p.2| ≤ M) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, |u q.1 q.2| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hpb (hUne.closure.some, 0) (Or.inl ⟨hUne.closure.some_mem, rfl⟩))
  have hup := le_of_le_on_parabolicBoundary_general_within hUopen hUbdd hUne hT hA hc hu_cont
    hu_space hu_time (fun x hx t ht => (heq x hx t ht).le) hM0
    (fun p hp => (le_abs_self _).trans (hpb p hp))
  have hlow := ge_of_ge_on_parabolicBoundary_general_within hUopen hUbdd hUne hT hA hc hu_cont
    hu_space hu_time (fun x hx t ht => (heq x hx t ht).ge) hM0
    (fun p hp => by linarith [(abs_le.mp (hpb p hp)).1])
  intro q hq
  exact abs_le.mpr ⟨hlow q hq, hup q hq⟩

/-- **Two-sided bound for solutions** of `u_t + Lu = 0` (`A ⪰ 0`, `c ≥ 0`): `|u| ≤ M` on the
parabolic boundary ⟹ `|u| ≤ M` on the closed cylinder. -/
theorem abs_le_of_solution_general {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u x) (deriv (u x) t) t)
    (heq : ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      deriv (u x) t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x = 0)
    {M : ℝ} (hpb : ∀ p ∈ parabolicBoundary U T, |u p.1 p.2| ≤ M) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, |u q.1 q.2| ≤ M :=
  abs_le_of_solution_general_within hUopen hUbdd hUne hT
    (ut := fun x t => deriv (u x) t) hA hc hu_cont hu_space
    (fun x hx t ht => (hu_time x hx t ht).hasDerivWithinAt) heq hpb

/-- The parabolic boundary is compact (for bounded `U`). -/
theorem isCompact_parabolicBoundary {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUbdd : Bornology.IsBounded U) (T : ℝ) : IsCompact (parabolicBoundary U T) := by
  have hcl : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUbdd.closure
  exact (hcl.prod isCompact_singleton).union
    ((hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod isCompact_Icc)

/-- The parabolic boundary is contained in the closed cylinder. -/
theorem parabolicBoundary_subset {U : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T) :
    parabolicBoundary U T ⊆ closure U ×ˢ Icc 0 T := by
  rintro ⟨x, t⟩ (⟨hx, ht⟩ | ⟨hx, ht⟩)
  · exact ⟨hx, by simp only [mem_singleton_iff] at ht; rw [ht]; exact left_mem_Icc.mpr hT⟩
  · exact ⟨frontier_subset_closure hx, ht⟩

theorem parabolicBoundary_nonempty {U : Set (EuclideanSpace ℝ (Fin n))} (hUne : U.Nonempty)
    (T : ℝ) : (parabolicBoundary U T).Nonempty :=
  ⟨(hUne.closure.some, 0), Or.inl ⟨hUne.closure.some_mem, rfl⟩⟩

/-! ### Versions with hypotheses only on the open time interval `(0,T)` -/

/-- **Weak maximum principle with interior-in-time hypotheses**: the equation/regularity is only
assumed for `t ∈ (0,T)` (the class `C^{2,1}(U × (0,T)) ∩ C(Ū × [0,T])`); the conclusion at `t = T`
follows by continuity. -/
theorem nonpos_of_subsolution_general_Ioo {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioo 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioo 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioo 0 T, HasDerivAt (u x) (deriv (u x) t) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioo 0 T,
      deriv (u x) t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x ≤ 0)
    (hpb : ∀ p ∈ parabolicBoundary U T, u p.1 p.2 ≤ 0) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, u q.1 q.2 ≤ 0 := by
  -- `t < T`: apply the theorem on the shorter cylinder `Ū × [0,t]`
  have h_lt : ∀ x ∈ closure U, ∀ t ∈ Ico 0 T, u x t ≤ 0 := by
    intro x hx t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]; exact hpb (x, 0) (Or.inl ⟨hx, rfl⟩)
    · have hsub' : Ioc 0 t ⊆ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
      refine nonpos_of_subsolution_general hUopen hUbdd hUne h0 (u := u) (A := A) (b := b) (c := c)
        (fun x hx s hs => hA x hx s (hsub' hs)) (fun x hx s hs => hc x hx s (hsub' hs))
        (hu_cont.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl ht.2.le)))
        (fun x hx s hs => hu_space x hx s (hsub' hs)) (fun x hx s hs => hu_time x hx s (hsub' hs))
        (fun x hx s hs => hsub x hx s (hsub' hs)) ?_ (x, t) ⟨hx, right_mem_Icc.mpr h0.le⟩
      rintro ⟨y, s⟩ (⟨hy, hs⟩ | ⟨hy, hs⟩)
      · exact hpb (y, s) (Or.inl ⟨hy, hs⟩)
      · exact hpb (y, s) (Or.inr ⟨hy, ⟨hs.1, hs.2.trans ht.2.le⟩⟩)
  -- `t = T` by continuity
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  simp only at hx ht
  obtain htT | htT := eq_or_lt_of_le ht.2
  · show u x t ≤ 0
    rw [htT]
    have hcx : ContinuousOn (fun s => u x s) (Icc 0 T) :=
      hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hx, hs⟩
    have hwa : ContinuousWithinAt (fun s => u x s) (Ico 0 T) T :=
      (hcx T ⟨hT.le, le_rfl⟩).mono Ico_subset_Icc_self
    haveI hne : (𝓝[Ico 0 T] T).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hT.ne]
      exact ⟨hT.le, le_rfl⟩
    exact le_of_tendsto hwa (eventually_nhdsWithin_of_forall fun s hs => h_lt x hx s hs)
  · exact h_lt x hx t ⟨ht.1, htT⟩

/-- **`u ≤ M` form with interior-in-time hypotheses** (`M ≥ 0`, `c ≥ 0`). -/
theorem le_of_le_on_parabolicBoundary_general_Ioo {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x ∈ U, ∀ t ∈ Ioo 0 T, (A t x).PosSemidef)
    (hc : ∀ x ∈ U, ∀ t ∈ Ioo 0 T, 0 ≤ c t x)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
      (closure U ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ U, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hu_time : ∀ x ∈ U, ∀ t ∈ Ioo 0 T, HasDerivAt (u x) (deriv (u x) t) t)
    (hsub : ∀ x ∈ U, ∀ t ∈ Ioo 0 T,
      deriv (u x) t + ellipticOp (A t) (b t) (c t) (fun y => u y t) x ≤ 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hpb : ∀ p ∈ parabolicBoundary U T, u p.1 p.2 ≤ M) :
    ∀ q ∈ closure U ×ˢ Icc 0 T, u q.1 q.2 ≤ M := by
  have h := nonpos_of_subsolution_general_Ioo hUopen hUbdd hUne hT (u := fun y s => u y s - M)
    (A := A) (b := b) (c := c) hA hc (hu_cont.sub continuousOn_const)
    (fun x hx t ht => (hu_space x hx t ht).sub contDiffAt_const)
    (fun x hx t ht => by
      have hd := (hu_time x hx t ht).sub_const M
      rw [hd.deriv]; exact hd)
    (fun x hx t ht => by
      have hd := (hu_time x hx t ht).sub_const M
      rw [hd.deriv, ellipticOp_sub_const (hu_space x hx t ht)]
      have : 0 ≤ c t x * M := mul_nonneg (hc x hx t ht) hM0
      linarith [hsub x hx t ht])
    (fun p hp => by have := hpb p hp; show u p.1 p.2 - M ≤ 0; linarith)
  intro q hq
  have : u q.1 q.2 - M ≤ 0 := h q hq
  linarith

/-- For the identity coefficient matrix and `c ≡ 0`, `ellipticOp 1 b 0 v x = −Δv(x) + Σᵢ bᵢ ∂ᵢv`
(with `Δ` the trace of the Hessian, `spatialLaplacian`). -/
theorem ellipticOp_one_eq {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ellipticOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) b (fun _ => 0) (fun y => v y t) x =
      -spatialLaplacian v x t + ∑ i, b x i * fderiv ℝ (fun y => v y t) x (EuclideanSpace.single i 1) := by
  simp only [ellipticOp, spatialLaplacian, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, zero_mul, add_zero]

end Parabolic
