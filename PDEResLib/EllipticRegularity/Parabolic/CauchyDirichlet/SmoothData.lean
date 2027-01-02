import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.HolderTwoBound
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.ImplicitEuler
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.TimeFactors
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.DifferenceQuotients

/-!
# The heat equation with data which are smooth in time

The solutions of the implicit Euler scheme converge uniformly as the step tends to zero, if the data
are smooth in time. The time derivative of the limit is the limit for the time derivative of the
data. Therefore the limit satisfies `u − Δu = f − ∂ₜu` at every time with a right side which is
Hölder continuous in space, and `u` belongs to `C^{2+α,1+α/2}` by the elliptic theory.

## Main definitions

* `IsTimeSmooth α Ω F`: the functions `F k` are the time derivatives of `F 0`, they are bounded in
  `C^α(Ω)` uniformly in time, and vanish up to the time zero.

## Main results

* `exists_tendstoUniformlyOn_of_abs_sub_le`: uniform convergence of sequences.
* `IsTimeSmooth.exists_limit`, `IsTimeSmooth.isTimeSmooth_of_limit`: the limit of the scheme.
* `IsTimeSmooth.exists_isResolvent`: the equation of the limit and its time derivatives.
* `parabolicHolderBound_of_slices`: Hölder bounds in space and Lipschitz bounds in time give
  parabolic Hölder bounds.
* `IsTimeSmooth.exists_isClassicalSolution`: classical solutions of `∂ₜu = Δu − u + f`.

## References

* E. Rothe, *Zweidimensionale parabolische Randwertaufgaben als Grenzfall eindimensionaler
  Randwertaufgaben*, Mathematische Annalen 102 (1930), 650–670.
-/

open Metric Set Filter Bornology TopologicalSpace
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-! ### Increments in time -/

section Increments

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g g' g'' : ℝ → G} {N s : ℝ}

/-- The mean value inequality for backward increments. -/
theorem norm_sub_shift_le (hg : ∀ t, HasDerivAt g (g' t) t) (hN : ∀ t, ‖g' t‖ ≤ N) (hs : 0 ≤ s)
    (t : ℝ) : ‖g t - g (t - s)‖ ≤ N * s := by
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun r _ ↦ (hg r).hasDerivWithinAt) (fun r _ ↦ hN r) (mem_univ (t - s)) (mem_univ t)
  rwa [sub_sub_cancel, Real.norm_of_nonneg hs] at h1

/-- Taylor's inequality for backward increments. -/
theorem norm_taylor_shift_le (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (hN : ∀ t, ‖g'' t‖ ≤ N) (hs : 0 ≤ s) (t : ℝ) :
    ‖g t - g (t - s) - s • g' t‖ ≤ N * s ^ 2 := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN t)
  have h1 : ∀ r ∈ Icc (t - s) t, HasDerivWithinAt (fun r ↦ g r - r • g' t) (g' r - g' t)
      (Icc (t - s) t) r := fun r _ ↦ by
    have h2 := (hg r).sub ((hasDerivAt_id r).smul_const (g' t))
    rw [one_smul] at h2
    exact h2.hasDerivWithinAt
  have h3 := (convex_Icc (t - s) t).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (C := N * s) h1 (fun r hr ↦ by
      have h4 := norm_sub_shift_le hg' hN (sub_nonneg.2 hr.2) t
      rw [sub_sub_cancel, norm_sub_rev] at h4
      refine h4.trans ?_
      gcongr
      linarith [hr.1]) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  rw [sub_sub_cancel, Real.norm_of_nonneg hs] at h3
  calc _ = ‖g t - t • g' t - (g (t - s) - (t - s) • g' t)‖ := by
        congr 1
        module
    _ ≤ N * s * s := h3
    _ = _ := by ring

/-- A function is differentiable if Taylor's inequality holds for backward increments and the
candidate for the derivative is Lipschitz continuous. -/
theorem hasDerivAt_of_taylor_shift {B : ℝ}
    (h : ∀ s, 0 ≤ s → ∀ t, ‖g t - g (t - s) - s • g' t‖ ≤ B * s ^ 2)
    (h' : ∀ s, 0 ≤ s → ∀ t, ‖g' t - g' (t - s)‖ ≤ N * s) (t : ℝ) : HasDerivAt g (g' t) t := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (h 1 zero_le_one 0)
  have hN : 0 ≤ N := by simpa using (norm_nonneg _).trans (h' 1 zero_le_one 0)
  have key : ∀ r, ‖g r - g t - (r - t) • g' t‖ ≤ (B + N) * (r - t) ^ 2 := fun r ↦ by
    rcases le_total r t with hr | hr
    · have h1 := h (t - r) (sub_nonneg.2 hr) t
      rw [sub_sub_cancel] at h1
      calc _ = ‖g t - g r - (t - r) • g' t‖ := by
            rw [← norm_neg]
            congr 1
            module
        _ ≤ B * (t - r) ^ 2 := h1
        _ = B * (r - t) ^ 2 := by ring
        _ ≤ _ := by
            gcongr
            linarith
    · have hr0 : 0 ≤ r - t := sub_nonneg.2 hr
      have h1 := h (r - t) hr0 r
      have h2 := h' (r - t) hr0 r
      rw [sub_sub_cancel] at h1 h2
      calc _ = ‖g r - g t - (r - t) • g' r + (r - t) • (g' r - g' t)‖ := by
            congr 1
            module
        _ ≤ B * (r - t) ^ 2 + (r - t) * (N * (r - t)) := by
            refine (norm_add_le _ _).trans (add_le_add h1 ?_)
            rw [norm_smul, Real.norm_of_nonneg hr0]
            gcongr
        _ = _ := by ring
  rw [hasDerivAt_iff_isLittleO]
  exact Asymptotics.IsBigO.trans_isLittleO (.of_bound (B + N) (.of_forall fun r ↦ by
    simpa using key r)) (Asymptotics.isLittleO_pow_sub_sub t one_lt_two)

variable {X : Type*} [PseudoMetricSpace X] {α M : ℝ}

/-- The increments in time of a family with a Hölder bound of the time derivatives. -/
theorem holderBound_sub_shift {w w' : ℝ → X → G} {S : Set X}
    (hw : ∀ t, ∀ x ∈ S, HasDerivAt (fun r ↦ w r x) (w' t x) t)
    (hM : ∀ t, HolderBound α M (w' t) S) (hs : 0 ≤ s) (t : ℝ) :
    HolderBound α (M * s) (fun x ↦ w t x - w (t - s) x) S := by
  refine ⟨mul_nonneg (hM t).nonneg hs, fun x hx ↦
    norm_sub_shift_le (fun r ↦ hw r x hx) (fun r ↦ (hM r).norm_le x hx) hs t, fun x hx y hy ↦ ?_⟩
  have h1 := norm_sub_shift_le (fun r ↦ (hw r x hx).sub (hw r y hy))
    (fun r ↦ (hM r).norm_sub_le x hx y hy) hs t
  calc _ = ‖w t x - w t y - (w (t - s) x - w (t - s) y)‖ := by
        congr 1
        abel
    _ ≤ _ := h1.trans_eq (by ring)

omit [NormedSpace ℝ G] in
/-- **Hölder bounds in space and Lipschitz bounds in time** give parabolic Hölder bounds. -/
theorem parabolicHolderBound_of_slices {E : Type*} [NormedAddCommGroup E] {w : ℝ × E → G}
    {S : Set E} {L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hL : 0 ≤ L)
    (h : ∀ t, HolderBound α M (fun x ↦ w (t, x)) S)
    (h' : ∀ s, 0 ≤ s → ∀ t, ∀ x ∈ S, ‖w (t, x) - w (t - s, x)‖ ≤ L * s) :
    ParabolicHolderBound α (3 * M + L) w (univ ×ˢ S) := by
  have hM := (h 0).nonneg
  -- the increments in time
  have h2 : ∀ t r : ℝ, ∀ x ∈ S, ‖w (t, x) - w (r, x)‖ ≤ (2 * M + L) * √|t - r| ^ α := by
    intro t r x hx
    wlog hr : r ≤ t generalizing t r
    · rw [norm_sub_rev, abs_sub_comm]
      exact this r t (le_of_not_ge hr)
    have hs : 0 ≤ t - r := sub_nonneg.2 hr
    have h2 := h' (t - r) hs t x hx
    rw [sub_sub_cancel] at h2
    rw [abs_of_nonneg hs]
    exact le_add_mul_rpow_of_le hα hα1 (by positivity) hL (Real.sqrt_nonneg _)
      ((norm_sub_le _ _).trans (by linarith [(h t).norm_le x hx, (h r).norm_le x hx])) fun hq ↦
        h2.trans (mul_le_mul_of_nonneg_left ((Real.mul_self_sqrt hs).symm.trans_le
          (mul_le_of_le_one_left (Real.sqrt_nonneg _) hq)) hL)
  refine ⟨by positivity, fun z hz ↦ ((h z.1).norm_le z.2 hz.2).trans (by linarith),
    fun y hy z hz ↦ ?_⟩
  change ‖w y - w z‖ ≤ (3 * M + L) * parabolicDist y z ^ α
  have h3 := h2 y.1 z.1 y.2 hy.2
  have h4 := (h z.1).norm_sub_le y.2 hy.2 z.2 hz.2
  have h5 : √|y.1 - z.1| ^ α ≤ parabolicDist y z ^ α :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (le_max_left _ _) hα
  have h6 : dist y.2 z.2 ^ α ≤ parabolicDist y z ^ α :=
    Real.rpow_le_rpow dist_nonneg (le_max_right _ _) hα
  calc ‖w y - w z‖ = ‖w (y.1, y.2) - w (z.1, y.2) + (w (z.1, y.2) - w (z.1, z.2))‖ :=
        congrArg norm (sub_add_sub_cancel (w (y.1, y.2)) (w (z.1, y.2)) (w (z.1, z.2))).symm
    _ ≤ (2 * M + L) * parabolicDist y z ^ α + M * parabolicDist y z ^ α :=
        (norm_add_le _ _).trans (add_le_add (h3.trans (by gcongr)) (h4.trans (by gcongr)))
    _ = _ := by ring

/-- Differences as linear combinations. -/
private theorem norm_sub_le_of_add_smul {a b : G} {r : ℝ}
    (h : ‖a + (-1 : ℝ) • b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

/-- **Bounds in `C^{2+α,1+α/2}` from the time slices**: the slices are bounded in `C^{2,α}`, and
their increments in time are bounded in `C^{2,α}` by the length of the time interval. -/
theorem ParabolicHolderTwoBound.of_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ × E → G} {S : Set E} {P Q : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hS : IsOpen S) (hQ : 0 ≤ Q)
    (hcd : ∀ t, ContDiffOn ℝ 2 (fun x ↦ w (t, x)) S)
    (h : ∀ t, HolderTwoBound α P (fun x ↦ w (t, x)) S)
    (h' : ∀ s, 0 ≤ s → ∀ t, HolderTwoBound α (Q * s) (fun x ↦ w (t, x) + (-1 : ℝ) • w (t - s, x)) S)
    (ht : ParabolicHolderBound α N (timeDeriv w) (univ ×ˢ S)) :
    ParabolicHolderTwoBound α (3 * P + Q + N) w (univ ×ˢ S) := by
  have hP := (h 0).zero.nonneg
  have hN : 0 ≤ N := ht.nonneg
  have hc' : ∀ t, ContDiffOn ℝ 2 (fun x ↦ (-1 : ℝ) • w (t, x)) S := fun t ↦
    (hcd t).const_smul (-1 : ℝ)
  have hcs : ∀ t, ∀ x ∈ S, ContDiffAt ℝ 2 (fun x ↦ w (t, x)) x := fun t x hx ↦
    (hcd t).contDiffAt (hS.mem_nhds hx)
  have h1 : ParabolicHolderBound α (3 * P + Q) (spaceFDeriv w) (univ ×ˢ S) := by
    refine parabolicHolderBound_of_slices hα hα1 hQ (fun t ↦ (h t).one) fun s hs t x hx ↦ ?_
    have h3 := (h' s hs t).one.norm_le x hx
    have h4 : DifferentiableAt ℝ (fun x ↦ (-1 : ℝ) • w (t - s, x)) x :=
      ((hcs (t - s) x hx).differentiableAt two_ne_zero).const_smul (-1 : ℝ)
    rw [fderiv_fun_add ((hcs t x hx).differentiableAt two_ne_zero) h4,
      fderiv_const_smul_fun] at h3
    exact norm_sub_le_of_add_smul h3
  have h2 : ParabolicHolderBound α (3 * P + Q) (spaceFDeriv (spaceFDeriv w)) (univ ×ˢ S) := by
    refine parabolicHolderBound_of_slices hα hα1 hQ (fun t ↦ (h t).two) fun s hs t x hx ↦ ?_
    have h3 := (h' s hs t).two.norm_le x hx
    rw [fderiv_fderiv_add hS (hcd t) (hc' (t - s)) hx, fderiv_fderiv_const_smul] at h3
    exact norm_sub_le_of_add_smul h3
  have h0 : ParabolicHolderBound α (3 * P + Q) w (univ ×ˢ S) := by
    refine parabolicHolderBound_of_slices hα hα1 hQ (fun t ↦ (h t).zero) fun s hs t x hx ↦ ?_
    exact norm_sub_le_of_add_smul ((h' s hs t).zero.norm_le x hx)
  have hle : 3 * P + Q ≤ 3 * P + Q + N := le_add_of_nonneg_right hN
  exact ⟨h0.mono Subset.rfl hle, h1.mono Subset.rfl hle, h2.mono Subset.rfl hle,
    ht.mono Subset.rfl (by linarith)⟩

end Increments

/-! ### Limits of sequences -/

/-- **Uniform convergence** of a sequence of real functions with `|v n − v m| ≤ C (e n + e m)`,
where `e n` tends to zero. -/
theorem exists_tendstoUniformlyOn_of_abs_sub_le {X : Type*} {v : ℕ → X → ℝ} {U : Set X} {C : ℝ}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n m, ∀ z ∈ U, |v n z - v m z| ≤ C * (e n + e m)) :
    ∃ u, TendstoUniformlyOn v u atTop U := by
  have hcauchy : UniformCauchySeqOn v atTop U := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    have h2 : Tendsto (fun n ↦ C * e n) atTop (𝓝 0) := by simpa using he.const_mul C
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h2.eventually_lt_const (half_pos hε))
    refine ⟨n₀, fun m hm n hn z hz ↦ (h m n z hz).trans_lt ?_⟩
    linarith [hn₀ m hm, hn₀ n hn]
  exact ⟨fun z ↦ limUnder atTop fun n ↦ v n z, hcauchy.tendstoUniformlyOn_of_tendsto fun z hz ↦
    (hcauchy.cauchySeq hz).tendsto_limUnder⟩

/-- Convergence of a sequence with `|a n − b| ≤ B / (n + 1)`. -/
private theorem tendsto_of_abs_sub_le_one_div {a : ℕ → ℝ} {b B : ℝ}
    (h : ∀ n, |a n - b| ≤ B * (1 / ((n : ℝ) + 1))) : Tendsto a atTop (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) h ?_
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul B

/-! ### Data which are smooth in time -/

variable {d : ℕ+} {α : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {Ω : Opens (𝔼 d)}

/-- The functions `F k` are the **time derivatives** of the order `k` of `F 0`. They are bounded in
`C^α(Ω)` uniformly in time, and vanish up to the time zero. -/
structure IsTimeSmooth (α : ℝ) (Ω : Opens (𝔼 d)) (F : ℕ → ℝ → (𝔼 d) → ℝ) : Prop where
  /-- The functions vanish up to the time zero. -/
  eq_zero : ∀ k, ∀ t ≤ 0, ∀ x ∈ Ω, F k t x = 0
  /-- Every function is the time derivative of the previous one. -/
  hasDerivAt : ∀ k t, ∀ x ∈ Ω, HasDerivAt (fun s ↦ F k s x) (F (k + 1) t x) t
  /-- The bounds in space are uniform in time. -/
  exists_bound : ∀ k, ∃ N, ∀ t, HolderBound α N (F k t) Ω

namespace IsTimeSmooth

variable {F : ℕ → ℝ → (𝔼 d) → ℝ}

/-- Taylor's inequality for the functions `F k`. -/
theorem abs_taylor_le (hF : IsTimeSmooth α Ω F) {k : ℕ} {N s : ℝ}
    (hN : ∀ t, HolderBound α N (F (k + 2) t) Ω) (hs : 0 ≤ s) (t : ℝ) {x : 𝔼 d} (hx : x ∈ Ω) :
    |F k t x - F k (t - s) x - s * F (k + 1) t x| ≤ N * s ^ 2 :=
  norm_taylor_shift_le (fun r ↦ hF.hasDerivAt k r x hx) (fun r ↦ hF.hasDerivAt (k + 1) r x hx)
    (fun r ↦ (hN r).norm_le x hx) hs t

/-- **Convergence of the scheme.** There are functions `V k` and constants `B k` such that the
solutions of the scheme with the step `h` for `F k` differ from `V k` by at most `B k * h`. -/
theorem exists_limit (hF : IsTimeSmooth α Ω F) (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) :
    ∃ (V : ℕ → ℝ → (𝔼 d) → ℝ) (B : ℕ → ℝ), ∀ k h, 0 < h → ∀ u, IsEuler α Ω h (F k) u →
      ∀ t, ∀ x ∈ Ω, |u t x - V k t x| ≤ B k * h := by
  choose N hN using hF.exists_bound
  have hex : ∀ k, ∀ h : ℝ, 0 < h → ∃ u, IsEuler α Ω h (F k) u := fun k h hh ↦
    exists_isEuler hΩb hα hα1 hbd hh (fun t ↦ ⟨N k, hN k t⟩) (hF.eq_zero k)
  have hcomp : ∀ k h h', 0 < h → 0 < h' → ∀ u u', IsEuler α Ω h (F k) u →
      IsEuler α Ω h' (F k) u' → ∀ t, ∀ x ∈ Ω, |u t x - u' t x| ≤ N (k + 2) * (h + h') :=
    fun k h h' hh hh' u u' hu hu' t x hx ↦
      let ⟨_, hv⟩ := hex (k + 1) h' hh'
      hu.abs_sub_le_of_steps hΩb hh hh' hu' hv
        (fun _ hs t _ hx ↦ hF.abs_taylor_le (hN (k + 2)) hs.le t hx) t hx
  -- the sequence with the steps `1/(n+1)`
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ Nat.one_div_pos_of_nat
  choose E hE using fun k (n : ℕ) ↦ hex k _ (hpos n)
  choose V hV using fun k ↦ exists_tendstoUniformlyOn_of_abs_sub_le
    (v := fun n (z : ℝ × 𝔼 d) ↦ E k n z.1 z.2) (U := univ ×ˢ (Ω : Set (𝔼 d)))
    tendsto_one_div_add_atTop_nhds_zero_nat fun n m z hz ↦
      hcomp k _ _ (hpos n) (hpos m) _ _ (hE k n) (hE k m) z.1 z.2 hz.2
  refine ⟨fun k t x ↦ V k (t, x), fun k ↦ N (k + 2), fun k h hh u hu t x hx ↦ ?_⟩
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_add h).const_mul (N (k + 2))
  rw [add_zero] at h1
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub ((hV k).tendsto_at
    (show (t, x) ∈ univ ×ˢ (Ω : Set (𝔼 d)) from ⟨mem_univ _, hx⟩))).abs) h1 fun n ↦
      hcomp k _ _ hh (hpos n) _ _ hu (hE k n) t x hx

/-- **The limits of the scheme are smooth in time.** -/
theorem isTimeSmooth_of_limit (hF : IsTimeSmooth α Ω F) (hΩb : IsBounded (Ω : Set (𝔼 d)))
    (hα : 0 < α) (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d)))
    {V : ℕ → ℝ → (𝔼 d) → ℝ} {B : ℕ → ℝ} (hV : ∀ k h, 0 < h → ∀ u, IsEuler α Ω h (F k) u →
      ∀ t, ∀ x ∈ Ω, |u t x - V k t x| ≤ B k * h) : IsTimeSmooth α Ω V := by
  obtain ⟨C, hC, hres⟩ := exists_isResolvent_holderBound hΩb hα hα1 hbd
  choose N hN using hF.exists_bound
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ Nat.one_div_pos_of_nat
  choose E hE using fun k (n : ℕ) ↦
    exists_isEuler hΩb hα hα1 hbd (hpos n) (fun t ↦ ⟨N k, hN k t⟩) (hF.eq_zero k)
  have hlim : ∀ k t, ∀ x ∈ Ω, Tendsto (fun n ↦ E k n t x) atTop (𝓝 (V k t x)) := fun k t x hx ↦
    tendsto_of_abs_sub_le_one_div fun n ↦ hV k _ (hpos n) _ (hE k n) t x hx
  have hinc : ∀ k n s, 0 ≤ s → ∀ t, ∀ x ∈ Ω,
      |E k n t x - E k n (t - s) x| ≤ N (k + 1) * s := fun k n s hs t x hx ↦
    (hE k n).abs_sub_shift_le hΩb (hpos n) hs (fun t x hx ↦ norm_sub_shift_le
      (fun r ↦ hF.hasDerivAt k r x hx) (fun r ↦ (hN (k + 1) r).norm_le x hx) hs t) t hx
  refine ⟨fun k t ht x hx ↦ ?_, fun k t x hx ↦ ?_, fun k ↦ ⟨C * (N k + N (k + 1)), fun t ↦ ?_⟩⟩
  · exact tendsto_nhds_unique (hlim k t x hx)
      (tendsto_const_nhds.congr fun n ↦ ((hE k n).eq_zero t ht x hx).symm)
  · refine hasDerivAt_of_taylor_shift (G := ℝ) (g := fun r ↦ V k r x)
      (g' := fun r ↦ V (k + 1) r x) (B := N (k + 2)) (N := N (k + 2)) (fun s hs t ↦ ?_)
      (fun s hs t ↦ ?_) t
    · have h1 := (((hlim k t x hx).sub (hlim k (t - s) x hx)).sub
        ((hlim (k + 1) t x hx).const_mul s)).abs
      exact le_of_tendsto' h1 fun n ↦ (hE k n).abs_taylor_le hΩb (hpos n) (hE (k + 1) n) hs
        (fun t x hx ↦ hF.abs_taylor_le (hN (k + 2)) hs t hx) t hx
    · exact le_of_tendsto' ((hlim (k + 1) t x hx).sub (hlim (k + 1) (t - s) x hx)).abs fun n ↦
        hinc (k + 1) n s hs t x hx
  · refine HolderBound.of_tendsto (l := atTop) (fun n ↦ ?_) (hlim k t)
    refine hres _ _ _ (add_nonneg (hN k 0).nonneg (hN (k + 1) 0).nonneg)
      ((hE k n).isResolvent_one t) fun x hx ↦ ?_
    refine (abs_sub _ _).trans (add_le_add ((hN k t).norm_le x hx) ?_)
    rw [abs_mul, abs_of_pos (one_div_pos.2 (hpos n)), one_div_mul_eq_div, div_le_iff₀ (hpos n)]
    exact hinc k n _ (hpos n).le t x hx

/-- **The limit of the scheme.** The limits `V k` for the data `F k` are again smooth in time, and
satisfy `V k − ΔV k = F k − ∂ₜ(V k)` at every time, with zero boundary values. -/
theorem exists_isResolvent (hF : IsTimeSmooth α Ω F) (hΩb : IsBounded (Ω : Set (𝔼 d)))
    (hα : 0 < α) (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) :
    ∃ V, IsTimeSmooth α Ω V ∧
      ∀ k t, IsResolvent α Ω 1 (fun x ↦ F k t x - V (k + 1) t x) (V k t) := by
  obtain ⟨V, B, hV⟩ := hF.exists_limit hΩb hα hα1 hbd
  have hVS := hF.isTimeSmooth_of_limit hΩb hα hα1 hbd hV
  refine ⟨V, hVS, fun k t ↦ ?_⟩
  choose N hN using hF.exists_bound
  obtain ⟨K, hK⟩ := hVS.exists_bound (k + 1)
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ Nat.one_div_pos_of_nat
  choose E hE using fun k (n : ℕ) ↦
    exists_isEuler hΩb hα hα1 hbd (hpos n) (fun t ↦ ⟨N k, hN k t⟩) (hF.eq_zero k)
  -- the solutions of the scheme also tend to the solution `w` of the limit equation
  obtain ⟨w, hw⟩ := Parabolic.exists_isResolvent hΩb hα hα1 hbd zero_le_one ((hN k t).sub (hK t))
  refine hw.congr (fun _ _ ↦ rfl) fun x hx ↦ tendsto_nhds_unique
    (tendsto_of_abs_sub_le_one_div fun n ↦ hV k _ (hpos n) _ (hE k n) t x hx)
    (tendsto_of_abs_sub_le_one_div (B := N (k + 2) + B (k + 1)) fun n ↦ ?_)
  have h3 := (((hE k n).isResolvent_one t).sub hw).abs_le
    (S := (N (k + 2) + B (k + 1)) * (1 / ((n : ℝ) + 1))) hΩb one_pos (fun y hy ↦ ?_) hx
  · rwa [div_one] at h3
  have h4 := (hE k n).abs_diffQuot_sub_le hΩb (hpos n) (hE (k + 1) n) (hpos n)
    (fun t x hx ↦ hF.abs_taylor_le (hN (k + 2)) (hpos n).le t hx) t hy
  have h5 := hV (k + 1) _ (hpos n) _ (hE (k + 1) n) t y hy
  rw [sub_sub_sub_cancel_left, abs_sub_comm, add_mul]
  exact (abs_sub_le _ (E (k + 1) n t y) _).trans (add_le_add h4 h5)

/-- **Classical solutions for data which are smooth in time.** There is a solution `u ∈
C^{2+α,1+α/2}(ℝ × Ω)` of `∂ₜu = Δu − u + f`, `f = F 0`, with zero boundary values which vanishes up
to the time zero. -/
theorem exists_isClassicalSolution (hF : IsTimeSmooth α Ω F) (hΩb : IsBounded (Ω : Set (𝔼 d)))
    (hα : 0 < α) (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) :
    ∃ u : ℝ × (𝔼 d) → ℝ, IsClassicalSolution (univ ×ˢ (Ω : Set (𝔼 d)))
        (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 (fun _ ↦ -1) (fun z ↦ F 0 z.1 z.2) u ∧
      (∃ K, ParabolicHolderTwoBound α K u (univ ×ˢ (Ω : Set (𝔼 d)))) ∧
      (∀ t, ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0)) ∧
      ∀ z ∈ univ ×ˢ (Ω : Set (𝔼 d)), z.1 ≤ 0 → u z = 0 := by
  obtain ⟨V, hV, hVres⟩ := hF.exists_isResolvent hΩb hα hα1 hbd
  obtain ⟨C, hC, hest⟩ := exists_isResolvent_holderTwoBound hΩb hα hα1 hbd
  choose N hN using hF.exists_bound
  choose K hK using hV.exists_bound
  have hopen : IsOpen (univ ×ˢ (Ω : Set (𝔼 d)) : Set (ℝ × 𝔼 d)) := isOpen_univ.prod Ω.isOpen
  set u : ℝ × (𝔼 d) → ℝ := fun z ↦ V 0 z.1 z.2 with hu
  -- the bounds in space
  have h2 : ∀ t, HolderTwoBound α (C * (N 0 + K 1)) (V 0 t) Ω := fun t ↦
    hest _ _ _ (hVres 0 t) ((hN 0 t).sub (hK 1 t))
  -- the bounds of the increments in time
  have h3 : ∀ s, 0 ≤ s → ∀ t, HolderTwoBound α (C * ((N 1 + K 2) * s))
      (fun x ↦ V 0 t x + (-1 : ℝ) • V 0 (t - s) x) Ω := fun s hs t ↦ by
    refine hest _ _ _ ((hVres 0 t).add_smul (hVres 0 (t - s)) (-1)) ?_
    have h4 := (holderBound_sub_shift (hF.hasDerivAt 0) (hN 1) hs t).sub
      (holderBound_sub_shift (hV.hasDerivAt 1) (hK 2) hs t)
    refine (h4.mono Subset.rfl (add_mul _ _ _).ge).congr fun x _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  have hcd : ∀ t, ContDiffOn ℝ 2 (V 0 t) (Ω : Set (𝔼 d)) := fun t ↦
    (hVres 0 t).isClassicalSolution.contDiffOn
  have hL : 0 ≤ C * (N 1 + K 2) := mul_nonneg hC (add_nonneg (hN 1 0).nonneg (hK 2 0).nonneg)
  have htime : EqOn (timeDeriv u) (fun z ↦ V 1 z.1 z.2) (univ ×ˢ (Ω : Set (𝔼 d))) := fun z hz ↦
    (hV.hasDerivAt 0 z.1 z.2 hz.2).deriv
  have hV1 : ParabolicHolderBound α (3 * K 1 + K 2) (fun z : ℝ × (𝔼 d) ↦ V 1 z.1 z.2)
      (univ ×ˢ (Ω : Set (𝔼 d))) :=
    parabolicHolderBound_of_slices hα.le hα1.le (hK 2 0).nonneg (hK 1) fun s hs t x hx ↦
      (holderBound_sub_shift (hV.hasDerivAt 1) (hK 2) hs t).norm_le x hx
  have hB : ParabolicHolderTwoBound α (3 * (C * (N 0 + K 1)) + C * (N 1 + K 2) + (3 * K 1 + K 2)) u
      (univ ×ˢ (Ω : Set (𝔼 d))) :=
    .of_slices hα.le hα1.le Ω.isOpen hL hcd h2
      (fun s hs t ↦ (h3 s hs t).mono Subset.rfl (mul_assoc _ _ _).ge)
      (hV1.congr htime)
  refine ⟨u, ⟨hB.isC21On hα hopen (fun z hz ↦ (hV.hasDerivAt 0 z.1 z.2 hz.2).differentiableAt)
    fun z hz ↦ (hcd z.1).contDiffAt (Ω.isOpen.mem_nhds hz.2), fun z hz ↦ ?_⟩, ⟨_, hB⟩,
    fun t ↦ (hVres 0 t).tendsto_zero, fun z hz ht ↦ hV.eq_zero 0 z.1 ht z.2 hz.2⟩
  have h4 := (hVres 0 z.1).isClassicalSolution.equation z.2 hz.2
  have h5 : hessianTrace (ContinuousLinearMap.id ℝ (𝔼 d)) (spaceFDeriv (spaceFDeriv u) z) +
      spaceFDeriv u z ((0 : (𝔼 d) → 𝔼 d) z.2) + -1 * u z = -(F 0 z.1 z.2 - V (0 + 1) z.1 z.2) := h4
  rw [htime hz]
  have h6 : spaceFDeriv u z ((0 : (𝔼 d) → 𝔼 d) z.2) =
      spaceFDeriv u z ((0 : ℝ × (𝔼 d) → 𝔼 d) z) := rfl
  rw [← h6, h5]
  ring

end IsTimeSmooth

end EllipticRegularity.Parabolic
