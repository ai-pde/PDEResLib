import PDE.Basics.Heat.HeatMaximumPrinciple

/-!
# Weak maximum principle on a rectangle with interior regularity only (one space dimension)

For `u` continuous on the closed rectangle `[a,b] × [0,T]` which, in the open rectangle
`(a,b) × (0,T)`, is `C²` in `x` and differentiable in `t` with `u_t ≤ g(x) u_xx` (`g > 0` on
`(a,b)`), the maximum of `u` over the rectangle is attained on the parabolic boundary
`B = [a,b]×{0} ∪ {a}×[0,T] ∪ {b}×[0,T]` (`Heat.parabolicBoundary1D`).  Unlike
`HeatEquation.heat_equation_max_principle` / `heat_subsolution_le_zero`, no smoothness up to the
boundary is required — this is exactly the class `C^{2,1}(Q) ∩ C(Q̄)` of the qualifying-exam
problems — and the diffusion coefficient may depend on `x` (and may degenerate at the endpoints).

Proof: for `ε > 0` and `t₁ < T` the perturbation `v = u − εt` on `[a,b] × [0,t₁]` cannot attain its
maximum at a point with `a < x₀ < b`, `0 < t₀ ≤ t₁`: there `s ↦ v(x₀,s)` is maximal at the right end
of `[0,t₀]`, so `v_t(x₀,t₀) ≥ 0`, while `v_t = u_t − ε ≤ g u_xx − ε ≤ −ε < 0` because `u_xx ≤ 0` at a
spatial maximum.  Hence `u − εt ≤ max_B u` on `[a,b]×[0,t₁]`; let `ε → 0` and `t₁ → T`
(continuity of `u` on the closed rectangle).

Main results:
* `Heat.le_of_le_on_parabolicBoundary1D` — `u ≤ M` on `B` ⇒ `u ≤ M` on the closed rectangle;
* `Heat.sSup_image_eq_sSup_image_parabolicBoundary1D` — `sup_{Q̄} u = sup_B u`;
* `Heat.le_add_mul_of_source_le` — for `u_t = u_xx + F` with `F ≤ N` (`N ≥ 0`) and `u ≤ M` on `B`:
  `u ≤ M + N t`;
* `Heat.eq_of_parabolicBoundary1D_eqOn` — uniqueness for `u_t = g u_xx + F` with prescribed initial
  and lateral data;
* `Heat.eqOn_parabolicBoundary1D_of_eqOn_interior` — data prescribed only on the open bottom edge
  and the open lateral edges determine them on all of `B` by continuity.
-/

open Set Filter Topology

namespace Heat

/-- The parabolic boundary of `[a,b] × [0,T]`: bottom edge and the two lateral edges. -/
def parabolicBoundary1D (a b T : ℝ) : Set (ℝ × ℝ) :=
  (Icc a b ×ˢ {0}) ∪ ({a} ×ˢ Icc 0 T) ∪ ({b} ×ˢ Icc 0 T)

/-- The "open" part of the parabolic boundary: open bottom edge and open lateral edges. -/
def parabolicBoundary1DInterior (a b T : ℝ) : Set (ℝ × ℝ) :=
  (Ioo a b ×ˢ {0}) ∪ ({a} ×ˢ Ioo 0 T) ∪ ({b} ×ˢ Ioo 0 T)

theorem mem_parabolicBoundary1D {a b T x t : ℝ} :
    (x, t) ∈ parabolicBoundary1D a b T ↔
      (x ∈ Icc a b ∧ t = 0) ∨ (a = x ∧ t ∈ Icc 0 T) ∨ (b = x ∧ t ∈ Icc 0 T) := by
  constructor
  · rintro ((⟨hx, ht⟩ | ⟨hx, ht⟩) | ⟨hx, ht⟩)
    · exact Or.inl ⟨hx, ht⟩
    · exact Or.inr (Or.inl ⟨(mem_singleton_iff.mp hx).symm, ht⟩)
    · exact Or.inr (Or.inr ⟨(mem_singleton_iff.mp hx).symm, ht⟩)
  · rintro (⟨hx, ht⟩ | ⟨hx, ht⟩ | ⟨hx, ht⟩)
    · exact Or.inl (Or.inl ⟨hx, ht⟩)
    · exact Or.inl (Or.inr ⟨mem_singleton_iff.mpr hx.symm, ht⟩)
    · exact Or.inr ⟨mem_singleton_iff.mpr hx.symm, ht⟩

theorem mem_parabolicBoundary1DInterior {a b T x t : ℝ} :
    (x, t) ∈ parabolicBoundary1DInterior a b T ↔
      (x ∈ Ioo a b ∧ t = 0) ∨ (a = x ∧ t ∈ Ioo 0 T) ∨ (b = x ∧ t ∈ Ioo 0 T) := by
  constructor
  · rintro ((⟨hx, ht⟩ | ⟨hx, ht⟩) | ⟨hx, ht⟩)
    · exact Or.inl ⟨hx, ht⟩
    · exact Or.inr (Or.inl ⟨(mem_singleton_iff.mp hx).symm, ht⟩)
    · exact Or.inr (Or.inr ⟨(mem_singleton_iff.mp hx).symm, ht⟩)
  · rintro (⟨hx, ht⟩ | ⟨hx, ht⟩ | ⟨hx, ht⟩)
    · exact Or.inl (Or.inl ⟨hx, ht⟩)
    · exact Or.inl (Or.inr ⟨mem_singleton_iff.mpr hx.symm, ht⟩)
    · exact Or.inr ⟨mem_singleton_iff.mpr hx.symm, ht⟩

theorem parabolicBoundary1D_subset {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) :
    parabolicBoundary1D a b T ⊆ Icc a b ×ˢ Icc 0 T := by
  rintro ⟨x, t⟩ ((⟨hx, ht⟩ | ⟨hx, ht⟩) | ⟨hx, ht⟩)
  · rw [mem_singleton_iff] at ht; subst ht; exact ⟨hx, ⟨le_rfl, hT⟩⟩
  · rw [mem_singleton_iff] at hx; subst hx; exact ⟨⟨le_rfl, hab⟩, ht⟩
  · rw [mem_singleton_iff] at hx; subst hx; exact ⟨⟨hab, le_rfl⟩, ht⟩

theorem isCompact_parabolicBoundary1D (a b T : ℝ) : IsCompact (parabolicBoundary1D a b T) :=
  ((isCompact_Icc.prod isCompact_singleton).union (isCompact_singleton.prod isCompact_Icc)).union
    (isCompact_singleton.prod isCompact_Icc)

theorem parabolicBoundary1D_nonempty {a b T : ℝ} (hab : a ≤ b) :
    (parabolicBoundary1D a b T).Nonempty :=
  ⟨(a, 0), Or.inl (Or.inl ⟨⟨le_rfl, hab⟩, rfl⟩)⟩

/-- The parabolic boundary is `closure D \ D` for `D = (a,b) × (0,T]`. -/
theorem closure_diff_eq_parabolicBoundary1D {a b T : ℝ} (hab : a < b) (hT : 0 < T) :
    closure (Ioo a b ×ˢ Ioc 0 T) \ (Ioo a b ×ˢ Ioc 0 T) = parabolicBoundary1D a b T := by
  rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioc hT.ne]
  ext ⟨x, t⟩
  simp only [parabolicBoundary1D, Set.mem_sdiff, mem_prod, mem_Icc, mem_Ioc, mem_union]
  constructor
  · rintro ⟨⟨⟨hax, hxb⟩, ⟨h0t, htT⟩⟩, h⟩
    by_cases hx : a < x ∧ x < b
    · have ht0 : t = 0 := by
        by_contra hne
        exact h ⟨hx, ⟨lt_of_le_of_ne h0t (Ne.symm hne), htT⟩⟩
      exact Or.inl (Or.inl ⟨⟨hax, hxb⟩, ht0⟩)
    · rcases not_and_or.mp hx with h1 | h1
      · exact Or.inl (Or.inr ⟨le_antisymm (not_lt.mp h1) hax, ⟨h0t, htT⟩⟩)
      · exact Or.inr ⟨le_antisymm hxb (not_lt.mp h1), ⟨h0t, htT⟩⟩
  · rintro ((⟨⟨hax, hxb⟩, ht⟩ | ⟨hx, h0t, htT⟩) | ⟨hx, h0t, htT⟩)
    · rw [mem_singleton_iff] at ht; subst ht
      exact ⟨⟨⟨hax, hxb⟩, ⟨le_rfl, hT.le⟩⟩, fun h => lt_irrefl _ h.2.1⟩
    · rw [mem_singleton_iff] at hx; subst hx
      exact ⟨⟨⟨le_rfl, hab.le⟩, ⟨h0t, htT⟩⟩, fun h => lt_irrefl _ h.1.1⟩
    · rw [mem_singleton_iff] at hx; subst hx
      exact ⟨⟨⟨hab.le, le_rfl⟩, ⟨h0t, htT⟩⟩, fun h => lt_irrefl _ h.1.2⟩

/-- The closure of `(a,b) × (0,T]` is the closed rectangle. -/
theorem closure_Ioo_prod_Ioc {a b T : ℝ} (hab : a < b) (hT : 0 < T) :
    closure (Ioo a b ×ˢ Ioc 0 T) = Icc a b ×ˢ Icc 0 T := by
  rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioc hT.ne]

/-- The closure of `(a,b) × (0,T)` is the closed rectangle. -/
theorem closure_Ioo_prod_Ioo {a b T : ℝ} (hab : a < b) (hT : 0 < T) :
    closure (Ioo a b ×ˢ Ioo 0 T) = Icc a b ×ˢ Icc 0 T := by
  rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hT.ne]

/-- Continuous functions on the closed rectangle agreeing on the open part of the parabolic
boundary agree on the whole parabolic boundary. -/
theorem eqOn_parabolicBoundary1D_of_eqOn_interior {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {u v : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc a b ×ˢ Icc 0 T))
    (hv : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc a b ×ˢ Icc 0 T))
    (h : EqOn (fun p : ℝ × ℝ => u p.1 p.2) (fun p : ℝ × ℝ => v p.1 p.2)
      (parabolicBoundary1DInterior a b T)) :
    EqOn (fun p : ℝ × ℝ => u p.1 p.2) (fun p : ℝ × ℝ => v p.1 p.2) (parabolicBoundary1D a b T) := by
  have hsub := parabolicBoundary1D_subset hab.le hT.le
  refine h.of_subset_closure (hu.mono hsub) (hv.mono hsub) ?_ ?_
  · rintro ⟨x, t⟩ ((⟨hx, ht⟩ | ⟨hx, ht⟩) | ⟨hx, ht⟩)
    · exact Or.inl (Or.inl ⟨Ioo_subset_Icc_self hx, ht⟩)
    · exact Or.inl (Or.inr ⟨hx, Ioo_subset_Icc_self ht⟩)
    · exact Or.inr ⟨hx, Ioo_subset_Icc_self ht⟩
  · simp only [parabolicBoundary1DInterior, closure_union, closure_prod_eq, closure_Ioo hab.ne,
      closure_Ioo hT.ne, closure_singleton]
    exact Subset.rfl

/-- If `f` has derivative `d` at `t₀ > 0` and `f ≤ f t₀` on `[0, t₀]`, then `0 ≤ d`. -/
theorem nonneg_of_hasDerivAt_of_isMaxOn_Icc {f : ℝ → ℝ} {t₀ d : ℝ} (ht₀ : 0 < t₀)
    (hf : HasDerivAt f d t₀) (hmax : IsMaxOn f (Icc 0 t₀) t₀) : 0 ≤ d := by
  have hy : (-t₀ : ℝ) ∈ posTangentConeAt (Icc 0 t₀) t₀ := by
    apply mem_posTangentConeAt_of_segment_subset
    rintro _ ⟨c, e, hc, he, hsum, rfl⟩
    simp only [smul_eq_mul, add_neg_cancel, mul_zero, add_zero]
    exact ⟨by nlinarith, by nlinarith⟩
  have h := hmax.localize.hasFDerivWithinAt_nonpos hf.hasFDerivAt.hasFDerivWithinAt hy
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  nlinarith

/-- `deriv U` is differentiable at `x` when `U` is `C²` at `x`. -/
theorem differentiableAt_deriv_of_contDiffAt_two {U : ℝ → ℝ} {x : ℝ} (hU : ContDiffAt ℝ 2 U x) :
    DifferentiableAt ℝ (deriv U) x := by
  obtain ⟨s, hs, hUs⟩ := hU.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨o, ho_sub, ho_open, hxo⟩ := mem_nhds_iff.mp hs
  have hUo : ContDiffOn ℝ (1 + 1) U o := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]; exact hUs.mono ho_sub
  have h := (contDiffOn_succ_iff_deriv_of_isOpen ho_open).mp hUo
  exact (h.2.2.differentiableOn (by norm_num) x hxo).differentiableAt (ho_open.mem_nhds hxo)

/-- Second derivative of a difference of `C²` functions. -/
theorem deriv_deriv_sub_of_contDiffAt {U V : ℝ → ℝ} {x : ℝ} (hU : ContDiffAt ℝ 2 U x)
    (hV : ContDiffAt ℝ 2 V x) :
    deriv (deriv (fun y => U y - V y)) x = deriv (deriv U) x - deriv (deriv V) x := by
  have hev : deriv (fun y => U y - V y) =ᶠ[𝓝 x] fun y => deriv U y - deriv V y := by
    filter_upwards [hU.eventually (by simp), hV.eventually (by simp)] with y hUy hVy
    exact deriv_sub (hUy.differentiableAt (by norm_num)) (hVy.differentiableAt (by norm_num))
  rw [hev.deriv_eq]
  exact deriv_sub (differentiableAt_deriv_of_contDiffAt_two hU)
    (differentiableAt_deriv_of_contDiffAt_two hV)

/-- Second derivative of a `C²` function minus a constant. -/
theorem deriv_deriv_sub_const (U : ℝ → ℝ) (c x : ℝ) :
    deriv (deriv (fun y => U y - c)) x = deriv (deriv U) x := by
  rw [show deriv (fun y => U y - c) = deriv U from funext fun y => deriv_sub_const c]

variable {a b T : ℝ} {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

/-- **Weak maximum principle with interior regularity.** If `u` is continuous on
`[a,b] × [0,T]`, `C²` in `x` and differentiable in `t` on `(a,b) × (0,T)` with
`u_t ≤ g(x) u_xx` there (`g > 0` on `(a,b)`), and `u ≤ M` on the parabolic boundary, then `u ≤ M`
on the whole closed rectangle. -/
theorem le_of_le_on_parabolicBoundary1D (hab : a < b) (hT : 0 < T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc a b ×ˢ Icc 0 T))
    (hg : ∀ x ∈ Ioo a b, 0 < g x)
    (hspace : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      ∃ d, HasDerivAt (fun s => u x s) d t ∧ d ≤ g x * deriv (deriv (fun y => u y t)) x)
    {M : ℝ} (hM : ∀ p ∈ parabolicBoundary1D a b T, u p.1 p.2 ≤ M) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, u x t ≤ M := by
  -- Step 1: the perturbed function `u − εt` on `[a,b] × [0,t₁]`, `t₁ < T`.
  have key : ∀ t₁ ∈ Ioo 0 T, ∀ ε > 0, ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 t₁, u x t - ε * t ≤ M := by
    intro t₁ ht₁ ε hε x hx t ht
    set v : ℝ × ℝ → ℝ := fun p => u p.1 p.2 - ε * p.2 with hv
    set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 t₁ with hK
    have hKsub : K ⊆ Icc a b ×ˢ Icc 0 T :=
      prod_mono Subset.rfl (Icc_subset_Icc le_rfl ht₁.2.le)
    have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKne : K.Nonempty := ⟨(a, 0), ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, ht₁.1.le⟩⟩⟩
    have hvc : ContinuousOn v K :=
      (hcont.mono hKsub).sub (continuousOn_const.mul continuousOn_snd)
    obtain ⟨⟨x₀, t₀⟩, hp₀K, hp₀max⟩ := hKc.exists_isMaxOn hKne hvc
    have hx₀ : x₀ ∈ Icc a b := hp₀K.1
    have ht₀ : t₀ ∈ Icc 0 t₁ := hp₀K.2
    -- the maximum point lies on the parabolic boundary
    have hbd : (x₀, t₀) ∈ parabolicBoundary1D a b T := by
      by_contra hnot
      have hx₀' : x₀ ∈ Ioo a b := by
        refine ⟨lt_of_le_of_ne hx₀.1 ?_, lt_of_le_of_ne hx₀.2 ?_⟩
        · rintro rfl
          exact hnot (Or.inl (Or.inr ⟨rfl, ⟨ht₀.1, ht₀.2.trans ht₁.2.le⟩⟩))
        · rintro rfl
          exact hnot (Or.inr ⟨rfl, ⟨ht₀.1, ht₀.2.trans ht₁.2.le⟩⟩)
      have ht₀' : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀.1 with h0 | h0
        · exact absurd (Or.inl (Or.inl ⟨hx₀, h0.symm⟩)) hnot
        · exact h0
      have ht₀T : t₀ ∈ Ioo 0 T := ⟨ht₀', ht₀.2.trans_lt ht₁.2⟩
      -- spatial second-derivative test
      have hsmax : IsLocalMax (fun y => u y t₀) x₀ := by
        filter_upwards [Icc_mem_nhds hx₀'.1 hx₀'.2] with y hy
        have h1 : u y t₀ - ε * t₀ ≤ u x₀ t₀ - ε * t₀ := hp₀max (show (y, t₀) ∈ K from ⟨hy, ht₀⟩)
        linarith
      have huxx : deriv (deriv (fun y => u y t₀)) x₀ ≤ 0 :=
        (HeatEquation.local_max_implies_second_deriv_nonpos (hspace x₀ hx₀' t₀ ht₀T) hsmax).2
      -- time derivative at a maximum reached from the left
      obtain ⟨d, hd, hpde⟩ := htime x₀ hx₀' t₀ ht₀T
      have htmax : IsMaxOn (fun s => u x₀ s - ε * s) (Icc 0 t₀) t₀ := by
        intro s hs
        exact hp₀max (show (x₀, s) ∈ K from ⟨hx₀, ⟨hs.1, hs.2.trans ht₀.2⟩⟩)
      have hd' : HasDerivAt (fun s => u x₀ s - ε * s) (d - ε) t₀ := by
        have h1 : HasDerivAt (fun s => ε * s) ε t₀ := by
          simpa using (hasDerivAt_id t₀).const_mul ε
        exact hd.sub h1
      have hge := nonneg_of_hasDerivAt_of_isMaxOn_Icc ht₀' hd' htmax
      have hgpos := hg x₀ hx₀'
      have hprod : g x₀ * deriv (deriv (fun y => u y t₀)) x₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hgpos.le huxx
      linarith
    -- conclude on `K`
    have h1 : u x t - ε * t ≤ u x₀ t₀ - ε * t₀ := hp₀max (show (x, t) ∈ K from ⟨hx, ht⟩)
    have h3 := hM _ hbd
    have h4 : 0 ≤ ε * t₀ := mul_nonneg hε.le ht₀.1
    linarith
  -- Step 2: remove `ε`, for `t < T`.
  have h_lt : ∀ x ∈ Icc a b, ∀ t ∈ Ico 0 T, u x t ≤ M := by
    intro x hx t ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ht₁ : (t + T) / 2 ∈ Ioo 0 T := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have h1 := key _ ht₁ (ε / (T + 1)) (by positivity) x hx t ⟨ht.1, by linarith [ht.2]⟩
    have h2 : ε / (T + 1) * t ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [ht.2]
    linarith
  -- Step 3: `t = T` by continuity.
  intro x hx t ht
  obtain htT | htT := eq_or_lt_of_le ht.2
  · rw [htT]
    have hcx : ContinuousOn (fun s => u x s) (Icc 0 T) :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hx, hs⟩
    have hwa : ContinuousWithinAt (fun s => u x s) (Ico 0 T) T :=
      (hcx T ⟨hT.le, le_rfl⟩).mono Ico_subset_Icc_self
    haveI hne : (𝓝[Ico 0 T] T).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hT.ne]
      exact ⟨hT.le, le_rfl⟩
    exact le_of_tendsto hwa (eventually_nhdsWithin_of_forall fun s hs => h_lt x hx s hs)
  · exact h_lt x hx t ⟨ht.1, htT⟩

/-- **`sSup` form of the maximum principle**: the supremum of `u` over the closed rectangle equals
its supremum over the parabolic boundary. -/
theorem sSup_image_eq_sSup_image_parabolicBoundary1D (hab : a < b) (hT : 0 < T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc a b ×ˢ Icc 0 T))
    (hg : ∀ x ∈ Ioo a b, 0 < g x)
    (hspace : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      ∃ d, HasDerivAt (fun s => u x s) d t ∧ d ≤ g x * deriv (deriv (fun y => u y t)) x) :
    sSup ((fun p : ℝ × ℝ => u p.1 p.2) '' (Icc a b ×ˢ Icc 0 T)) =
      sSup ((fun p : ℝ × ℝ => u p.1 p.2) '' parabolicBoundary1D a b T) := by
  have hBsub := parabolicBoundary1D_subset hab.le hT.le
  have hBbdd : BddAbove ((fun p : ℝ × ℝ => u p.1 p.2) '' parabolicBoundary1D a b T) :=
    ((isCompact_parabolicBoundary1D a b T).image_of_continuousOn (hcont.mono hBsub)).bddAbove
  have hKbdd : BddAbove ((fun p : ℝ × ℝ => u p.1 p.2) '' (Icc a b ×ˢ Icc 0 T)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcont).bddAbove
  have hKne : (Icc a b ×ˢ Icc 0 T).Nonempty := ⟨(a, 0), ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hT.le⟩⟩⟩
  apply le_antisymm
  · apply csSup_le (hKne.image _)
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact le_of_le_on_parabolicBoundary1D hab hT hcont hg hspace htime
      (fun p hp => le_csSup hBbdd ⟨p, hp, rfl⟩) x hx t ht
  · exact csSup_le_csSup hKbdd ((parabolicBoundary1D_nonempty hab.le).image _) (image_mono hBsub)

/-- **Comparison with a linear-in-time barrier.** If `u_t = u_xx + F` in `(a,b) × (0,T)` with
`F ≤ N`, `N ≥ 0`, and `u ≤ M` on the parabolic boundary, then `u ≤ M + N t`. -/
theorem le_add_mul_of_source_le (hab : a < b) (hT : 0 < T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc a b ×ˢ Icc 0 T))
    (hspace : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    {F : ℝ → ℝ → ℝ}
    (htime : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => u x s) (deriv (deriv (fun y => u y t)) x + F x t) t)
    {N : ℝ} (hN : 0 ≤ N) (hF : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, F x t ≤ N)
    {M : ℝ} (hM : ∀ p ∈ parabolicBoundary1D a b T, u p.1 p.2 ≤ M) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, u x t ≤ M + N * t := by
  have h := le_of_le_on_parabolicBoundary1D (u := fun x t => u x t - N * t) (g := fun _ => 1)
    hab hT (hcont.sub (continuousOn_const.mul continuousOn_snd)) (fun _ _ => one_pos)
    (fun x hx t ht => (hspace x hx t ht).sub contDiffAt_const)
    (fun x hx t ht => by
      refine ⟨deriv (deriv (fun y => u y t)) x + F x t - N, ?_, ?_⟩
      · have h1 : HasDerivAt (fun s => N * s) N t := by
          simpa using (hasDerivAt_id t).const_mul N
        exact (htime x hx t ht).sub h1
      · rw [one_mul, deriv_deriv_sub_const]
        linarith [hF x hx t ht])
    (M := M) (fun p hp => by
      have h1 := hM p hp
      have h2 : 0 ≤ p.2 := (parabolicBoundary1D_subset hab.le hT.le hp).2.1
      have h3 : 0 ≤ N * p.2 := mul_nonneg hN h2
      show u p.1 p.2 - N * p.2 ≤ M
      linarith)
  intro x hx t ht
  have h' : u x t - N * t ≤ M := h x hx t ht
  linarith

/-- **Uniqueness for the initial–boundary value problem** `u_t = g(x) u_xx + F(x,t)` in
`(a,b) × (0,T)`: two solutions, continuous on the closed rectangle, which agree on the parabolic
boundary agree everywhere. -/
theorem eq_of_parabolicBoundary1D_eqOn (hab : a < b) (hT : 0 < T) {u v : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc a b ×ˢ Icc 0 T))
    (hv : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc a b ×ˢ Icc 0 T))
    (hg : ∀ x ∈ Ioo a b, 0 < g x)
    (hu_space : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hv_space : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y => v y t) x)
    {F : ℝ → ℝ → ℝ}
    (hu_time : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => u x s) (g x * deriv (deriv (fun y => u y t)) x + F x t) t)
    (hv_time : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => v x s) (g x * deriv (deriv (fun y => v y t)) x + F x t) t)
    (hB : EqOn (fun p : ℝ × ℝ => u p.1 p.2) (fun p : ℝ × ℝ => v p.1 p.2)
      (parabolicBoundary1D a b T)) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, u x t = v x t := by
  -- the difference `w = u − v` is a solution of `w_t = g w_xx` with zero boundary data
  have hdiff : ∀ (u v : ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc a b ×ˢ Icc 0 T) →
      ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc a b ×ˢ Icc 0 T) →
      (∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y => u y t) x) →
      (∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y => v y t) x) →
      (∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s => u x s) (g x * deriv (deriv (fun y => u y t)) x + F x t) t) →
      (∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s => v x s) (g x * deriv (deriv (fun y => v y t)) x + F x t) t) →
      EqOn (fun p : ℝ × ℝ => u p.1 p.2) (fun p : ℝ × ℝ => v p.1 p.2) (parabolicBoundary1D a b T) →
      ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, u x t - v x t ≤ 0 := by
    intro u v hu hv hu_space hv_space hu_time hv_time hB
    exact le_of_le_on_parabolicBoundary1D (u := fun x t => u x t - v x t) hab hT (hu.sub hv) hg
      (fun x hx t ht => (hu_space x hx t ht).sub (hv_space x hx t ht))
      (fun x hx t ht => by
        refine ⟨g x * deriv (deriv (fun y => u y t)) x + F x t -
          (g x * deriv (deriv (fun y => v y t)) x + F x t), ?_, ?_⟩
        · exact (hu_time x hx t ht).sub (hv_time x hx t ht)
        · rw [deriv_deriv_sub_of_contDiffAt (hu_space x hx t ht) (hv_space x hx t ht)]
          linarith)
      (M := 0) (fun p hp => by
        have h1 : u p.1 p.2 = v p.1 p.2 := hB hp
        show u p.1 p.2 - v p.1 p.2 ≤ 0
        linarith)
  intro x hx t ht
  have h1 := hdiff u v hu hv hu_space hv_space hu_time hv_time hB x hx t ht
  have h2 := hdiff v u hv hu hv_space hu_space hv_time hu_time hB.symm x hx t ht
  linarith

end Heat
