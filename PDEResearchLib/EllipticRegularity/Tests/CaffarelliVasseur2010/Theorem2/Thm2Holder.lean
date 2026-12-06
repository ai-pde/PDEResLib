import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2Iter

/-!
# Theorem 2, helpers: a Hölder representative from oscillation decay along moving frames

Generic (Campanato-type) step: suppose that for every point `p = (t₀, x₀)` of
`D = [−1/2, 0] × B_{1/2}` and every `k` there are a frame `X_{p,k}` (`|X_{p,k}(s) − x₀| ≤ k rₖ Λ |s|`,
`rₖ = ρᵏ/8`) and a level `A_{p,k}` with `A_{p,k} ≤ θ(t₀ + rₖ s, ·) ≤ A_{p,k} + 2Mγᵏ` a.e. on
`X_{p,k}(s) + B_{rₖ}`, `s ∈ (−1, 0]` (`FrameData`). Then `g(p) = sup_k A_{p,k}` is Hölder on `D`,
`|g(p) − g(q)| ≤ C M |p − q|^α` with `α = log γ / (2 log ρ)`, and `θ(t) = g(t, ·)` a.e. on `B_{1/2}`
(`holder_of_frameData`). Only the frames at the later of the two times are used (the cylinders
point backwards in time).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The domain `[−1/2, 0] × B_{1/2}`. -/
def holderDom (N : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin N)) :=
  Icc (-1 / 2 : ℝ) 0 ×ˢ BMO.cube 0 (1 / 2)

/-- Oscillation decay along frames at every point of `holderDom`. -/
structure FrameData (θ : ℝ → E → ℝ) (M ρ γ Λ : ℝ) (X : ℝ × E → ℕ → ℝ → E)
    (A : ℝ × E → ℕ → ℝ) : Prop where
  frame : ∀ p ∈ holderDom N, ∀ k : ℕ, ∀ s ∈ Icc (-1 : ℝ) 0,
    ‖X p k s - p.2‖ ≤ k * (1 / 8 * ρ ^ k) * Λ * |s|
  level : ∀ p ∈ holderDom N, ∀ k : ℕ, ∀ s ∈ Ioc (-1 : ℝ) 0,
    ∀ᵐ x ∂(volume.restrict (BMO.cube (X p k s) (1 / 8 * ρ ^ k))),
      A p k ≤ θ (p.1 + 1 / 8 * ρ ^ k * s) x ∧ θ (p.1 + 1 / 8 * ρ ^ k * s) x ≤ A p k + 2 * M * γ ^ k

theorem mem_cube_self (x : E) {r : ℝ} (hr : 0 < r) : x ∈ BMO.cube x r := by
  simp only [BMO.cube, Set.mem_setOf_eq, sub_self, abs_zero]; exact fun _ => hr

/-- Two a.e. properties on nested sets of positive measure hold at a common point. -/
theorem exists_of_ae_restrict {S S' : Set E} (hsub : S ⊆ S') (hpos : volume S ≠ 0) {P Q : E → Prop}
    (h1 : ∀ᵐ y ∂(volume.restrict S), P y) (h2 : ∀ᵐ y ∂(volume.restrict S'), Q y) :
    ∃ y, P y ∧ Q y := by
  haveI := ae_restrict_neBot.2 hpos
  exact (h1.and (ae_restrict_of_ae_restrict_of_subset hsub h2)).exists

section FrameData

variable {θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {M ρ γ Λ : ℝ}
  {X : ℝ × EuclideanSpace ℝ (Fin N) → ℕ → ℝ → EuclideanSpace ℝ (Fin N)}
  {A : ℝ × EuclideanSpace ℝ (Fin N) → ℕ → ℝ}

theorem FrameData.frame_zero (hF : FrameData θ M ρ γ Λ X A) {p : ℝ × E} (hp : p ∈ holderDom N)
    (k : ℕ) : X p k 0 = p.2 := by
  have := hF.frame p hp k 0 ⟨by norm_num, le_rfl⟩
  rw [abs_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **Comparison of levels** at nested cylinders. -/
theorem FrameData.meet (hF : FrameData θ M ρ γ Λ X A) {p q : ℝ × E} (hp : p ∈ holderDom N)
    (hq : q ∈ holderDom N) {k m : ℕ} (hρ : 0 < ρ)
    (hs : (p.1 - q.1) / (1 / 8 * ρ ^ k) ∈ Ioc (-1 : ℝ) 0)
    (hsub : BMO.cube p.2 (1 / 8 * ρ ^ m) ⊆
      BMO.cube (X q k ((p.1 - q.1) / (1 / 8 * ρ ^ k))) (1 / 8 * ρ ^ k)) :
    A p m ≤ A q k + 2 * M * γ ^ k ∧ A q k ≤ A p m + 2 * M * γ ^ m := by
  have h1 := hF.level p hp m 0 ⟨by norm_num, le_rfl⟩
  rw [hF.frame_zero hp m, mul_zero, add_zero] at h1
  have h2 := hF.level q hq k _ hs
  have e : q.1 + 1 / 8 * ρ ^ k * ((p.1 - q.1) / (1 / 8 * ρ ^ k)) = p.1 := by
    field_simp; ring
  rw [e] at h2
  obtain ⟨y, hy1, hy2⟩ := exists_of_ae_restrict hsub (BMO.volume_cube_pos _ (by positivity)).ne' h1 h2
  constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2]

theorem rr_le_of_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {m n : ℕ} (h : m ≤ n) :
    1 / 8 * ρ ^ n ≤ 1 / 8 * ρ ^ m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1 h) (by norm_num)

theorem FrameData.level_le (hF : FrameData θ M ρ γ Λ X A) {p : ℝ × E} (hp : p ∈ holderDom N)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (m n : ℕ) : A p n ≤ A p m + 2 * M * γ ^ m := by
  have hs : ∀ k : ℕ, (p.1 - p.1) / (1 / 8 * ρ ^ k) ∈ Ioc (-1 : ℝ) 0 := fun k => by simp
  have hX : ∀ k : ℕ, X p k ((p.1 - p.1) / (1 / 8 * ρ ^ k)) = p.2 := fun k => by
    rw [sub_self, zero_div]; exact hF.frame_zero hp k
  rcases le_total m n with h | h
  · refine (hF.meet hp hp (k := m) (m := n) hρ (hs m) ?_).1
    rw [hX]; exact BMO.cube_mono _ (rr_le_of_le hρ hρ1 h)
  · refine (hF.meet hp hp (k := n) (m := m) hρ (hs n) ?_).2
    rw [hX]; exact BMO.cube_mono _ (rr_le_of_le hρ hρ1 h)

/-- The representative `g(p) = sup_k A_{p,k}`. -/
def frameRep (A : ℝ × E → ℕ → ℝ) (p : ℝ × E) : ℝ := ⨆ k, A p k

theorem FrameData.rep_bounds (hF : FrameData θ M ρ γ Λ X A) {p : ℝ × E} (hp : p ∈ holderDom N)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (m : ℕ) :
    A p m ≤ frameRep A p ∧ frameRep A p ≤ A p m + 2 * M * γ ^ m := by
  have hbdd : BddAbove (range (A p)) :=
    ⟨A p 0 + 2 * M * γ ^ 0, by rintro _ ⟨n, rfl⟩; exact hF.level_le hp hρ hρ1 0 n⟩
  exact ⟨le_ciSup hbdd m, ciSup_le fun n => hF.level_le hp hρ hρ1 m n⟩

/-- **Key estimate**: if `p` lies in the cylinder of `q` at step `k`, then
`A_{q,k} ≤ g(p) ≤ A_{q,k} + 2Mγᵏ`. -/
theorem FrameData.rep_mem (hF : FrameData θ M ρ γ Λ X A) {p q : ℝ × E} (hp : p ∈ holderDom N)
    (hq : q ∈ holderDom N) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ}
    (hs : (p.1 - q.1) / (1 / 8 * ρ ^ k) ∈ Ioc (-1 : ℝ) 0)
    (hpx : p.2 ∈ BMO.cube (X q k ((p.1 - q.1) / (1 / 8 * ρ ^ k))) (1 / 8 * ρ ^ k)) :
    A q k ≤ frameRep A p ∧ frameRep A p ≤ A q k + 2 * M * γ ^ k := by
  set c := X q k ((p.1 - q.1) / (1 / 8 * ρ ^ k))
  set R := 1 / 8 * ρ ^ k
  -- a margin `δ` around `p.2`
  obtain ⟨δ, hδ, hδi⟩ : ∃ δ > 0, ∀ i, |p.2 i - c i| + δ ≤ R := by
    rcases isEmpty_or_nonempty (Fin N) with hE | hE
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => |p.2 i - c i|
      have h0 : |p.2 i₀ - c i₀| < R := hpx i₀
      exact ⟨R - |p.2 i₀ - c i₀|, by linarith, fun i => by linarith [hi₀ i]⟩
  have hr0 : Tendsto (fun m : ℕ => 1 / 8 * ρ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).const_mul (1 / 8 : ℝ)
  have hw0 : Tendsto (fun m : ℕ => 2 * M * γ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul (2 * M)
  have hev : ∀ᶠ m : ℕ in atTop, BMO.cube p.2 (1 / 8 * ρ ^ m) ⊆ BMO.cube c R := by
    filter_upwards [hr0.eventually (eventually_le_nhds hδ)] with m hm y hy i
    have h1 : |y i - p.2 i| < 1 / 8 * ρ ^ m := hy i
    calc |y i - c i| = |(y i - p.2 i) + (p.2 i - c i)| := by ring_nf
      _ ≤ |y i - p.2 i| + |p.2 i - c i| := abs_add_le _ _
      _ < R := by linarith [hδi i]
  have hmeet : ∀ᶠ m : ℕ in atTop, A p m ≤ A q k + 2 * M * γ ^ k ∧
      A q k ≤ A p m + 2 * M * γ ^ m := hev.mono fun m hm => hF.meet hp hq hρ hs hm
  have hρ1' : ρ ≤ 1 := hρ1.le
  constructor
  · -- `A q k − 2Mγᵐ ≤ g(p)` for large `m`
    have := (tendsto_const_nhds (x := A q k)).sub hw0
    rw [sub_zero] at this
    refine le_of_tendsto this (hmeet.mono fun m hm => ?_)
    linarith [hm.2, (hF.rep_bounds hp hρ hρ1' m).1]
  · have := (tendsto_const_nhds (x := A q k + 2 * M * γ ^ k)).add hw0
    rw [add_zero] at this
    refine ge_of_tendsto this (hmeet.mono fun m hm => ?_)
    linarith [hm.1, (hF.rep_bounds hp hρ hρ1' m).2]

/-- `|g| ≤ M`. -/
theorem FrameData.abs_rep_le (hF : FrameData θ M ρ γ Λ X A) {p : ℝ × E} (hp : p ∈ holderDom N)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hθb : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, ∀ᵐ x, |θ t x| ≤ M) : |frameRep A p| ≤ M := by
  have hw0 : Tendsto (fun m : ℕ => 2 * M * γ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul (2 * M)
  have key : ∀ m : ℕ, A p m ≤ M ∧ -M ≤ A p m + 2 * M * γ ^ m := fun m => by
    have h1 := hF.level p hp m 0 ⟨by norm_num, le_rfl⟩
    rw [hF.frame_zero hp m, mul_zero, add_zero] at h1
    obtain ⟨y, hy1, hy2⟩ := exists_of_ae_restrict subset_rfl
      (BMO.volume_cube_pos _ (by positivity)).ne' h1 (ae_restrict_of_ae (hθb p.1 hp.1))
    rw [abs_le] at hy2
    constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2]
  rw [abs_le]
  constructor
  · have := (tendsto_const_nhds (x := -M)).sub hw0
    rw [sub_zero] at this
    refine le_of_tendsto this (Eventually.of_forall fun m => ?_)
    linarith [(key m).2, (hF.rep_bounds hp hρ hρ1 m).1]
  · have := (tendsto_const_nhds (x := M)).add hw0
    rw [add_zero] at this
    refine ge_of_tendsto this (Eventually.of_forall fun m => ?_)
    linarith [(key m).1, (hF.rep_bounds hp hρ hρ1 m).2]

/-- The Hölder exponent `α = log γ / (2 log ρ)`. -/
def holderα (ρ γ : ℝ) : ℝ := Real.log γ / (2 * Real.log ρ)

/-- The Hölder constant `2 (128 (1 + Λ)/ρ²)^α`. -/
def holderC (ρ γ Λ : ℝ) : ℝ := 2 * (64 / (1 / (2 * (1 + Λ)) * ρ ^ 2)) ^ holderα ρ γ

theorem holderα_pos {ρ γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < holderα ρ γ :=
  div_pos_of_neg_of_neg (Real.log_neg hγ0 hγ1) (by linarith [Real.log_neg hρ hρ1])

theorem holderC_pos (ρ γ : ℝ) {Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) : 0 < holderC ρ γ Λ := by
  unfold holderC; positivity

/-- `γᵏ = (ρ^{2k})^α`. -/
theorem pow_eq_rpow_holderα {ρ γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (k : ℕ) :
    γ ^ k = (ρ ^ (2 * k)) ^ holderα ρ γ := by
  have hl : Real.log ρ ≠ 0 := (Real.log_neg hρ hρ1).ne
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, ← Real.exp_log (pow_pos hγ0 k),
    Real.log_pow, holderα]
  congr 1
  push_cast
  field_simp

theorem nat_mul_pow_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (k : ℕ) : (k : ℝ) * ρ ^ k ≤ 1 := by
  have h1 : ρ ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ hρ.le hρ1 k
  have h2 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  calc (k : ℝ) * ρ ^ k ≤ k * (1 / 2) ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 2 ^ k * (1 / 2) ^ k := mul_le_mul_of_nonneg_right h2.le (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

set_option maxHeartbeats 1000000 in
/-- **Hölder estimate**, when `p` is not later than `q`. -/
theorem FrameData.holder_aux (hF : FrameData θ M ρ γ Λ X A) {p q : ℝ × E} (hp : p ∈ holderDom N)
    (hq : q ∈ holderDom N) (hpq : p.1 ≤ q.1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hθb : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, ∀ᵐ x, |θ t x| ≤ M) :
    |frameRep A p - frameRep A q| ≤ holderC ρ γ Λ * M * dist p q ^ holderα ρ γ := by
  have hρ1' : ρ < 1 := by linarith
  set α := holderα ρ γ with hα
  have hα0 : 0 < α := holderα_pos hρ hρ1' hγ0 hγ1
  set c : ℝ := 1 / (2 * (1 + Λ)) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 2 := by rw [hc]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set K₀ : ℝ := 64 / (c * ρ ^ 2) with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  have hC : holderC ρ γ Λ = 2 * K₀ ^ α := rfl
  set d := dist p q with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hd1 : |p.1 - q.1| ≤ d := by
    rw [hd, Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : ‖p.2 - q.2‖ ≤ d := by
    rw [hd, Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
  have hρ1'' : ρ ≤ 1 := by linarith
  have hgp := hF.abs_rep_le hp hρ hρ1'' hγ0.le hγ1 hθb
  have hgq := hF.abs_rep_le hq hρ hρ1'' hγ0.le hγ1 hθb
  have h2M : |frameRep A p - frameRep A q| ≤ 2 * M := by
    rw [abs_le] at hgp hgq ⊢; constructor <;> linarith
  rcases eq_or_lt_of_le hd0 with hd0' | hdpos
  · -- `p = q`
    have : p = q := dist_eq_zero.1 hd0'.symm
    rw [this, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (holderC_pos ρ γ hρ hΛ).le hM) (Real.rpow_nonneg dist_nonneg _)
  by_cases hfar : c / 64 ≤ d
  · refine h2M.trans ?_
    rw [hC, show 2 * K₀ ^ α * M * d ^ α = 2 * M * (K₀ * d) ^ α by
      rw [Real.mul_rpow hK₀0.le hd0]; ring]
    have h1 : 1 ≤ K₀ * d := by
      rw [hK₀, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have : 1 ≤ (K₀ * d) ^ α := Real.one_le_rpow h1 hα0.le
    nlinarith
  push_neg at hfar
  -- the step `k`
  have hr0 : Tendsto (fun k : ℕ => c * (1 / 8 * ρ ^ (k + 1)) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1').comp (tendsto_add_atTop_nat 1)
    have := ((h.const_mul (1 / 8 : ℝ)).pow 2).const_mul c
    simpa using this
  have hex : ∃ k : ℕ, c * (1 / 8 * ρ ^ (k + 1)) ^ 2 < d :=
    (hr0.eventually (gt_mem_nhds hdpos)).exists
  classical
  set k := Nat.find hex with hk
  have hk1 : c * (1 / 8 * ρ ^ (k + 1)) ^ 2 < d := Nat.find_spec hex
  have hk2 : d ≤ c * (1 / 8 * ρ ^ k) ^ 2 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; norm_num; linarith
    · have := Nat.find_min hex (show k - 1 < k by omega)
      push_neg at this
      rwa [Nat.sub_add_cancel hpos] at this
  set R := 1 / 8 * ρ ^ k with hR
  have hR0 : 0 < R := by positivity
  have hR1 : R ≤ 1 / 8 := by
    rw [hR]; have : ρ ^ k ≤ 1 := pow_le_one₀ hρ.le hρ1''; linarith
  have hkR : (k : ℝ) * R ≤ 1 := by
    rw [hR]; have := nat_mul_pow_le hρ hρ1 k; nlinarith
  have hdR : d < R := by
    calc d ≤ c * R ^ 2 := hk2
      _ ≤ 1 / 2 * R * R := by rw [sq, ← mul_assoc]; gcongr
      _ < R := by nlinarith
  set s := (p.1 - q.1) / R with hs
  have hsI : s ∈ Ioc (-1 : ℝ) 0 := by
    have := abs_lt.1 (hd1.trans_lt hdR)
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith) hR0.le⟩
    rw [hs, lt_div_iff₀ hR0]; linarith
  have hX : ‖X q k s - q.2‖ ≤ k * R * Λ * |s| := hF.frame q hq k s ⟨hsI.1.le, hsI.2⟩
  have hsabs : (k : ℝ) * R * Λ * |s| ≤ k * Λ * d := by
    rw [hs, abs_div, abs_of_pos hR0]
    have : (k : ℝ) * R * Λ * (|p.1 - q.1| / R) = k * Λ * |p.1 - q.1| := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hd1 (by positivity)
  have hpx : p.2 ∈ BMO.cube (X q k s) R := by
    simp only [BMO.cube, mem_setOf_eq]
    intro i
    have h1 : |p.2 i - q.2 i| ≤ d := by
      have := abs_apply_le_norm (p.2 - q.2) i
      rw [PiLp.sub_apply] at this; linarith
    have h2 : |q.2 i - X q k s i| ≤ k * Λ * d := by
      have := abs_apply_le_norm (X q k s - q.2) i
      rw [PiLp.sub_apply, abs_sub_comm] at this; linarith [hX, hsabs]
    have h3 : d * (1 + k * Λ) < R := by
      calc d * (1 + k * Λ) ≤ c * R ^ 2 * (1 + k * Λ) := by gcongr
        _ = c * R * (R + k * R * Λ) := by ring
        _ ≤ c * R * (1 + 1 * Λ) :=
            mul_le_mul_of_nonneg_left (by nlinarith [hkR, hR1, hΛ]) (by positivity)
        _ = R / 2 := by rw [hc]; field_simp
        _ < R := by linarith
    calc |p.2 i - X q k s i| = |(p.2 i - q.2 i) + (q.2 i - X q k s i)| := by ring_nf
      _ ≤ |p.2 i - q.2 i| + |q.2 i - X q k s i| := abs_add_le _ _
      _ ≤ d + k * Λ * d := add_le_add h1 h2
      _ < R := by linarith [h3, show d * (1 + k * Λ) = d + k * Λ * d by ring]
  have hgp' := hF.rep_mem hp hq hρ hρ1' hγ0.le hγ1 hsI hpx
  have hsq : (q.1 - q.1) / R ∈ Ioc (-1 : ℝ) 0 := by
    rw [sub_self, zero_div]; exact ⟨by norm_num, le_rfl⟩
  have hqx : q.2 ∈ BMO.cube (X q k ((q.1 - q.1) / R)) R := by
    rw [sub_self q.1, zero_div, hF.frame_zero hq k]
    exact mem_cube_self _ hR0
  have hgq' := hF.rep_mem hq hq hρ hρ1' hγ0.le hγ1 hsq hqx
  have hw : |frameRep A p - frameRep A q| ≤ 2 * M * γ ^ k := by
    rw [abs_le]; constructor <;> linarith [hgp'.1, hgp'.2, hgq'.1, hgq'.2]
  refine hw.trans ?_
  -- `γᵏ ≤ (K₀ d)^α`
  have hγk : γ ^ k ≤ K₀ ^ α * d ^ α := by
    rw [pow_eq_rpow_holderα hρ hρ1' hγ0 k, ← hα, ← Real.mul_rpow hK₀0.le hd0]
    refine Real.rpow_le_rpow (by positivity) ?_ hα0.le
    have e : c * (1 / 8 * ρ ^ (k + 1)) ^ 2 = c * ρ ^ 2 / 64 * ρ ^ (2 * k) := by ring
    rw [e] at hk1
    rw [hK₀, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  rw [hC]
  calc 2 * M * γ ^ k ≤ 2 * M * (K₀ ^ α * d ^ α) := by gcongr
    _ = 2 * K₀ ^ α * M * d ^ α := by ring

/-- **Hölder estimate.** -/
theorem FrameData.holder (hF : FrameData θ M ρ γ Λ X A) {p q : ℝ × E} (hp : p ∈ holderDom N)
    (hq : q ∈ holderDom N) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hθb : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, ∀ᵐ x, |θ t x| ≤ M) :
    |frameRep A p - frameRep A q| ≤ holderC ρ γ Λ * M * dist p q ^ holderα ρ γ := by
  rcases le_total p.1 q.1 with h | h
  · exact hF.holder_aux hp hq h hρ hρ1 hγ0 hγ1 hΛ hM hθb
  · rw [abs_sub_comm, dist_comm]
    exact hF.holder_aux hq hp h hρ hρ1 hγ0 hγ1 hΛ hM hθb

/-- **The representative agrees with `θ`** a.e. at every time. -/
theorem FrameData.ae_eq {N : ℕ} {θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {X : ℝ × EuclideanSpace ℝ (Fin N) → ℕ → ℝ → EuclideanSpace ℝ (Fin N)}
    {A : ℝ × EuclideanSpace ℝ (Fin N) → ℕ → ℝ} (hF : FrameData θ M ρ γ Λ X A) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) 0) :
    ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : EuclideanSpace ℝ (Fin N)) (1 / 2))), θ t x = frameRep A (t, x) := by
  have hSm : MeasurableSet (BMO.cube (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) := BMO.measurableSet_cube _ _
  have hstep : ∀ m : ℕ, ∀ᵐ y ∂(volume.restrict (BMO.cube (0 : EuclideanSpace ℝ (Fin N)) (1 / 2))), |θ t y - frameRep A (t, y)| ≤ 2 * M * γ ^ m := by
    intro m
    set R := 1 / 8 * ρ ^ m
    have hR0 : 0 < R := by positivity
    -- local statement around each `x ∈ S`
    have hloc : ∀ x ∈ BMO.cube (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), volume {y | y ∈ BMO.cube x R ∧ y ∈ BMO.cube (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) ∧
        ¬ |θ t y - frameRep A (t, y)| ≤ 2 * M * γ ^ m} = 0 := by
      intro x hx
      have hpx : (t, x) ∈ holderDom _ := ⟨ht, hx⟩
      have h1 := hF.level (t, x) hpx m 0 ⟨by norm_num, le_rfl⟩
      rw [hF.frame_zero hpx m, mul_zero, add_zero] at h1
      rw [ae_restrict_iff' (BMO.measurableSet_cube _ _)] at h1
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h1)
      intro hb
      obtain ⟨hyc, hyS, hnot⟩ := hy
      apply hnot
      have hθy := hb hyc
      have hs : ((t, y).1 - (t, x).1) / R ∈ Ioc (-1 : ℝ) 0 := by simp
      have hpy : (t, y).2 ∈ BMO.cube (X (t, x) m (((t, y).1 - (t, x).1) / R)) R := by
        simp only [sub_self, zero_div]; rw [hF.frame_zero hpx m]; exact hyc
      have hg := hF.rep_mem (p := (t, y)) (q := (t, x)) ⟨ht, hyS⟩ hpx hρ hρ1 hγ0 hγ1 hs hpy
      simp only at hθy
      rw [abs_le]; constructor <;> linarith [hθy.1, hθy.2, hg.1, hg.2]
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : BMO.cube (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) => BMO.cube (x : EuclideanSpace ℝ (Fin N)) R) (fun x => BMO.isOpen_cube _ _)
    rw [ae_restrict_iff' hSm, ae_iff]
    refine measure_mono_null (fun y hy => ?_) ((measure_biUnion_null_iff hTc).2
      (fun x _ => hloc x x.2))
    rw [Set.mem_setOf_eq, Classical.not_imp] at hy
    obtain ⟨hyS, hnot⟩ := hy
    have hyU : y ∈ ⋃ x : BMO.cube (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), BMO.cube (x : EuclideanSpace ℝ (Fin N)) R :=
      Set.mem_iUnion.2 ⟨⟨y, hyS⟩, mem_cube_self _ hR0⟩
    rw [← hTU] at hyU
    obtain ⟨x, hxT, hyx⟩ := Set.mem_iUnion₂.1 hyU
    exact Set.mem_iUnion₂.2 ⟨x, hxT, hyx, hyS, hnot⟩
  have hw0 : Tendsto (fun m : ℕ => 2 * M * γ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul (2 * M)
  filter_upwards [ae_all_iff.2 hstep] with y hy
  have : |θ t y - frameRep A (t, y)| ≤ 0 := ge_of_tendsto' hw0 hy |> fun h => h
  rw [← sub_eq_zero]; exact abs_nonpos_iff.1 this

end FrameData

end CaffarelliVasseur2010
