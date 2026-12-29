import PDEResLib.ConvexIntegration.Scheme.Convergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The abstract convex-integration iteration

This file formalizes the *abstract* part of the convex-integration argument of
Modena–Székelyhidi, *Non-uniqueness for the transport equation with Sobolev vector fields*,
Ann. PDE 4:18 (2018), Section 3: how the main proposition (Proposition 3.1, one step of the
scheme) is iterated and how the limit is obtained (Lemma 3.2 and the estimates (28)–(31)).
Nothing here depends on the PDE; everything is phrased in terms of

* a type `S` of "approximate solutions" (in the paper, smooth solutions `(ρ, u, R)` of the
  continuity-defect equation),
* observation maps `ρ : S → ℝ → X`, `u : S → ℝ → Y`, `w : S → ℝ → Z` into normed spaces (in the
  paper, `ρ(t) ∈ L^p`, `u(t) ∈ L^{p'}` and the same `u(t)` measured in `W^{1,p̃}`),
* a defect size `defect : S → ℝ → ℝ` (in the paper, `‖R(t)‖_{L¹}`),

packaged in `ConvexIntegration.Scheme`, and the step property `Scheme.HasStep`, which is
Proposition 3.1 verbatim: for all `η, δ, σ > 0` and every `s₀` there is `s₁` with the estimates
(26a)–(26d) on the intervals `I_σ = (σ, 1 - σ)` (`Scheme.StepEstimates`).

Main results, for `hs : sch.HasStep`, `η > 0` and an initial state `s₀`:

* `Scheme.seq hs hη s₀ : ℕ → S` is the iteration of the paper (step `q → q + 1` uses
  `δ = 2^{-(q+2)}`, `σ = 2^{-(q+1)}`);
* `Scheme.defectEstimates_seq` is (28d) and `Scheme.dyadicIncrements_ρ`/`dyadicIncrements_u`
  are (28a)/(28b), `Scheme.locallySummableIncrements_w` is (28c);
* the limits `limit (fun q ↦ sch.ρ (seq q))` etc. exist on `(0,1)`, the convergence is locally
  uniform there (`Scheme.tendstoLocallyUniformlyOn_ρ`, …), the limit is continuous on `(0,1)`
  whenever the approximations are (`Scheme.continuousOn_limit_ρ`, …), and
  `Scheme.defect_seq_le` says the defect tends to zero uniformly on compacts;
* the quantitative bounds (30)–(31) on `‖ρ_∞(t) − ρ_0(t)‖`: `Scheme.norm_limit_ρ_sub_le`
  (in terms of `defect s₀ t`) and `Scheme.norm_limit_ρ_sub_le_of_defect_eq_zero`
  (`≤ C · min(t, 1-t)^a` where the initial defect vanishes, which gives the endpoint limits
  `ρ(t) → ρ̄(0)` as `t → 0`).

The intermediate layer `ConvexIntegration.DyadicIncrements` isolates the four-case estimate
(28a) for a single sequence `G : ℕ → ℝ → X`, so that the convergence and the bounds are proved
once and instantiated for `ρ` and `u`.
-/

open Filter Topology Set

namespace ConvexIntegration

/-! ### The time intervals `I_σ = (σ, 1 - σ)` and the dyadic scales `2^{-q}` -/

/-- The open time interval `I_σ = (σ, 1 - σ)`. -/
def Iσ (σ : ℝ) : Set ℝ := Ioo σ (1 - σ)

/-- `t` belongs to `Iσ σ` if and only if `σ` is strictly less than `t` and `t` is strictly less
than `1 - σ`. -/
lemma mem_Iσ {σ t : ℝ} : t ∈ Iσ σ ↔ σ < t ∧ t < 1 - σ := Iff.rfl

/-- `Iσ σ` is open. -/
lemma isOpen_Iσ (σ : ℝ) : IsOpen (Iσ σ) := isOpen_Ioo

/-- If `σ ≤ σ'`, then `Iσ σ'` is contained in `Iσ σ`. -/
lemma Iσ_subset_Iσ {σ σ' : ℝ} (h : σ ≤ σ') : Iσ σ' ⊆ Iσ σ :=
  fun _ ht ↦ ⟨h.trans_lt ht.1, ht.2.trans_le (by linarith)⟩

/-- If `1 / 2 ≤ σ`, then `Iσ σ` is empty. -/
lemma Iσ_eq_empty {σ : ℝ} (h : 1 / 2 ≤ σ) : Iσ σ = ∅ := Ioo_eq_empty (by linarith)

/-- If `0 ≤ σ`, then `Iσ σ` is contained in `Ioo 0 1`. -/
lemma Iσ_subset_Ioo {σ : ℝ} (h : 0 ≤ σ) : Iσ σ ⊆ Ioo 0 1 :=
  fun _ ht ↦ ⟨h.trans_lt ht.1, ht.2.trans_le (by linarith)⟩

/-- `t` belongs to `Iσ σ` if and only if `σ` is strictly less than `min t (1 - t)`. -/
lemma mem_Iσ_iff_lt_min {σ t : ℝ} : t ∈ Iσ σ ↔ σ < min t (1 - t) := by
  rw [mem_Iσ, lt_min_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The dyadic scale `dyad q = 2^{-q}` (the `δ_q = σ_q` of the paper). -/
noncomputable def dyad (q : ℕ) : ℝ := (1 / 2 : ℝ) ^ q

/-- `dyad q` is positive. -/
lemma dyad_pos (q : ℕ) : 0 < dyad q := pow_pos (by norm_num) q

/-- `dyad q` is bounded above by `1`. -/
lemma dyad_le_one (q : ℕ) : dyad q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- `dyad 0` equals one. -/
@[simp] lemma dyad_zero : dyad 0 = 1 := pow_zero _

/-- `dyad 1` equals `1 / 2`. -/
lemma dyad_one : dyad 1 = 1 / 2 := pow_one _

/-- `dyad (q + 1)` equals `dyad q / 2`. -/
lemma dyad_succ (q : ℕ) : dyad (q + 1) = dyad q / 2 := by
  simp only [dyad, pow_succ]; ring

/-- `dyad (q + 1)` is bounded above by `dyad q`. -/
lemma dyad_succ_le (q : ℕ) : dyad (q + 1) ≤ dyad q := by
  rw [dyad_succ]; linarith [dyad_pos q]

/-- `dyad` is antitone. -/
lemma dyad_antitone : Antitone dyad := antitone_nat_of_succ_le dyad_succ_le

/-- `dyad q ^ c` equals `((1 / 2 : ℝ) ^ c) ^ q`. -/
lemma dyad_rpow (q : ℕ) (c : ℝ) : dyad q ^ c = ((1 / 2 : ℝ) ^ c) ^ q := by
  rw [dyad, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- `dyad` converges to `0` at infinity. -/
lemma tendsto_dyad : Tendsto dyad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- If `0 < m`, then there exists `q` such that `dyad q` is strictly less than `m`. -/
lemma exists_dyad_lt {m : ℝ} (hm : 0 < m) : ∃ q, dyad q < m :=
  (tendsto_dyad.eventually (gt_mem_nhds hm)).exists

/-- The intervals `J q = I_{2^{-q}} = (2^{-q}, 1 - 2^{-q})` (the `I_q` of the paper). -/
noncomputable def J (q : ℕ) : Set ℝ := Iσ (dyad q)

/-- `t` belongs to `J q` if and only if `dyad q` is strictly less than `t` and `t` is strictly
less than `1 - dyad q`. -/
lemma mem_J {q : ℕ} {t : ℝ} : t ∈ J q ↔ dyad q < t ∧ t < 1 - dyad q := Iff.rfl

/-- `t` belongs to `J q` if and only if `dyad q` is strictly less than `min t (1 - t)`. -/
lemma mem_J_iff_lt_min {q : ℕ} {t : ℝ} : t ∈ J q ↔ dyad q < min t (1 - t) := mem_Iσ_iff_lt_min

/-- `J` is monotone. -/
lemma J_mono : Monotone J := fun _ _ h ↦ Iσ_subset_Iσ (dyad_antitone h)

/-- `J q` is open. -/
lemma isOpen_J (q : ℕ) : IsOpen (J q) := isOpen_Ioo

/-- `J 0` is empty. -/
lemma J_zero : J 0 = ∅ := Iσ_eq_empty (by rw [dyad_zero]; norm_num)

/-- `J 1` is empty. -/
lemma J_one : J 1 = ∅ := Iσ_eq_empty (by rw [dyad_one])

/-- `J q` is contained in `Ioo 0 1`. -/
lemma J_subset_Ioo (q : ℕ) : J q ⊆ Ioo 0 1 := Iσ_subset_Ioo (dyad_pos q).le

/-- If `t ∈ Ioo 0 1`, then there exists `q` such that `t` belongs to `J q`. -/
lemma exists_mem_J {t : ℝ} (ht : t ∈ Ioo 0 1) : ∃ q, t ∈ J q := by
  obtain ⟨q, hq⟩ := exists_dyad_lt (lt_min ht.1 (by linarith [ht.2]) : 0 < min t (1 - t))
  exact ⟨q, mem_J_iff_lt_min.2 hq⟩

/-- `⋃ q, J q` equals `Ioo 0 1`. -/
lemma iUnion_J : ⋃ q, J q = Ioo 0 1 := by
  ext t
  simp only [mem_iUnion]
  exact ⟨fun ⟨q, hq⟩ ↦ J_subset_Ioo q hq, exists_mem_J⟩

/-- `Iσ (dyad (q+1) / 2) = J (q + 2)`: the `σ/2` of the step is the next dyadic scale. -/
lemma Iσ_dyad_half (q : ℕ) : Iσ (dyad (q + 1) / 2) = J (q + 1 + 1) := by
  rw [J, dyad_succ (q + 1)]

/-- The geometric ratio `ratio c = 2^{-c}`, so that `dyad q ^ c = ratio c ^ q`. -/
noncomputable def ratio (c : ℝ) : ℝ := (1 / 2 : ℝ) ^ c

/-- `ratio c` is positive. -/
lemma ratio_pos (c : ℝ) : 0 < ratio c := Real.rpow_pos_of_pos (by norm_num) c

/-- If `0 < c`, then `ratio c` is strictly less than `1`. -/
lemma ratio_lt_one {c : ℝ} (hc : 0 < c) : ratio c < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hc

/-- `dyad q ^ c` equals `ratio c ^ q`. -/
lemma dyad_rpow_eq (q : ℕ) (c : ℝ) : dyad q ^ c = ratio c ^ q := dyad_rpow q c

/-- If `0 < c`, then the map `fun q ↦ dyad (q + 1) ^ c` is summable. -/
lemma summable_dyad_rpow {c : ℝ} (hc : 0 < c) : Summable fun q ↦ dyad (q + 1) ^ c := by
  have : (fun q ↦ dyad (q + 1) ^ c) = fun q ↦ ratio c * ratio c ^ q := by
    funext q; rw [dyad_rpow_eq, pow_succ, mul_comm]
  rw [this]
  exact (summable_geometric_of_lt_one (ratio_pos c).le (ratio_lt_one hc)).mul_left _

/-- If `0 < c`, then `∑' q, dyad (q + 1) ^ c` is bounded above by `(1 - ratio c)⁻¹`. -/
lemma tsum_dyad_rpow_le {c : ℝ} (hc : 0 < c) : ∑' q, dyad (q + 1) ^ c ≤ (1 - ratio c)⁻¹ := by
  have h0 := (ratio_pos c).le
  have h1 := ratio_lt_one hc
  have : (fun q ↦ dyad (q + 1) ^ c) = fun q ↦ ratio c * ratio c ^ q := by
    funext q; rw [dyad_rpow_eq, pow_succ, mul_comm]
  rw [this, tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  have : 0 ≤ (1 - ratio c)⁻¹ := inv_nonneg.2 (by linarith)
  calc ratio c * (1 - ratio c)⁻¹ ≤ 1 * (1 - ratio c)⁻¹ := by gcongr
    _ = (1 - ratio c)⁻¹ := one_mul _

/-- A sum of at most one nonzero term, each bounded by `x ≥ 0`, is bounded by `x`. -/
lemma sum_ite_le_of_subsingleton {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ m n, P m → P n → m = n) {x : ℝ} (hx : 0 ≤ x) (s : Finset ℕ) :
    ∑ n ∈ s, (if P n then x else 0) ≤ x := by
  by_cases hex : ∃ n ∈ s, P n
  · obtain ⟨n₀, hn₀s, hn₀⟩ := hex
    rw [Finset.sum_eq_single_of_mem n₀ hn₀s fun n _ hne ↦ ite_eq_right fun hn ↦
    hne (hP n n₀ hn hn₀),
      ite_eq_left hn₀]
  · simp only [not_exists, not_and] at hex
    rw [Finset.sum_eq_zero fun n hn ↦ ite_eq_right (hex n hn)]
    exact hx

/-- At most one `q` satisfies `t ∈ J (q+1) \ J q`. -/
lemma mid_subsingleton (t : ℝ) (m n : ℕ) (hm : t ∈ J (m + 1) ∧ t ∉ J m)
    (hn : t ∈ J (n + 1) ∧ t ∉ J n) : m = n := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hn.2 (J_mono (Nat.succ_le_of_lt hlt) hm.1)
  · exact hm.2 (J_mono (Nat.succ_le_of_lt hlt) hn.1)

/-- At most one `q` satisfies `t ∈ J (q+2) \ J (q+1)`. -/
lemma out_subsingleton (t : ℝ) (m n : ℕ) (hm : t ∈ J (m + 2) ∧ t ∉ J (m + 1))
    (hn : t ∈ J (n + 2) ∧ t ∉ J (n + 1)) : m = n :=
  Nat.succ_injective (mid_subsingleton t (m + 1) (n + 1) hm hn)

/-- The geometric tail `∑_{q₀ ≤ q < N} dyad (q+1)^c ≤ dyad (q₀+1)^c (1 - 2^{-c})⁻¹`. -/
lemma sum_ite_dyad_rpow_le {c : ℝ} (hc : 0 < c) (q₀ N : ℕ) :
    ∑ q ∈ Finset.range N, (if q₀ ≤ q then dyad (q + 1) ^ c else 0)
      ≤ dyad (q₀ + 1) ^ c * (1 - ratio c)⁻¹ := by
  have hr0 := (ratio_pos c).le
  have hr1 := ratio_lt_one hc
  calc ∑ q ∈ Finset.range N, (if q₀ ≤ q then dyad (q + 1) ^ c else 0)
      = ∑ q ∈ (Finset.range N).filter (fun q ↦ q₀ ≤ q), dyad (q + 1) ^ c :=
        (Finset.sum_filter _ _).symm
    _ = ∑ q ∈ Finset.Ico q₀ N, dyad (q + 1) ^ c := by
        congr 1
        ext q
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        exact and_comm
    _ = ∑ k ∈ Finset.range (N - q₀), dyad (q₀ + k + 1) ^ c := Finset.sum_Ico_eq_sum_range _ _ _
    _ = ∑ k ∈ Finset.range (N - q₀), dyad (q₀ + 1) ^ c * ratio c ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [dyad_rpow_eq, dyad_rpow_eq, ← pow_add]
        congr 1
        ring
    _ = dyad (q₀ + 1) ^ c * ∑ k ∈ Finset.range (N - q₀), ratio c ^ k := by rw [Finset.mul_sum]
    _ ≤ dyad (q₀ + 1) ^ c * ∑' k, ratio c ^ k :=
        mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _)
          (Real.rpow_nonneg (dyad_pos _).le _)
    _ = dyad (q₀ + 1) ^ c * (1 - ratio c)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]

/-! ### Sequences with dyadic four-case increment estimates -/

variable {X : Type*} [NormedAddCommGroup X]

/-- The four-case increment estimate (28a)/(28b) of Modena–Székelyhidi for a sequence
`G q : ℝ → X`, with constant `K`, exponent `c` and initial defect `D : ℝ → ℝ`:
on `J q` the increment is `≤ K 2^{-(q+1)c}`, on `J (q+1) \ J q` it is `≤ K (D t + 2^{-(q+1)})^c`,
on `J (q+2) \ J (q+1)` it is `≤ K (D t)^c`, and outside `J (q+2)` it vanishes. -/
structure DyadicIncrements (G : ℕ → ℝ → X) (D : ℝ → ℝ) (K c : ℝ) : Prop where
  /-- `K` is nonnegative. -/
  K_nonneg : 0 ≤ K
  /-- `c` is positive. -/
  c_pos : 0 < c
  /-- For every `t`, `D t` is nonnegative. -/
  D_nonneg : ∀ t, 0 ≤ D t
  /-- For every `q`, for every `t ∈ J q`, the norm of `G (q + 1) t - G q t` is bounded above by `K
  * dyad (q + 1) ^ c`. -/
  on : ∀ q, ∀ t ∈ J q, ‖G (q + 1) t - G q t‖ ≤ K * dyad (q + 1) ^ c
  /-- For every `q`, for every `t ∈ J (q + 1)`, if `t` lies outside `J q`, then the norm of `G (q
  + 1) t - G q t` is bounded above by `K * (D t + dyad (q + 1)) ^ c`. -/
  mid : ∀ q, ∀ t ∈ J (q + 1), t ∉ J q → ‖G (q + 1) t - G q t‖ ≤ K * (D t + dyad (q + 1)) ^ c
  /-- For every `q`, for every `t ∈ J (q + 2)`, if `t` lies outside `J (q + 1)`, then the norm of
  `G (q + 1) t - G q t` is bounded above by `K * D t ^ c`. -/
  out : ∀ q, ∀ t ∈ J (q + 2), t ∉ J (q + 1) → ‖G (q + 1) t - G q t‖ ≤ K * D t ^ c
  /-- For every `q`, for every `t ∉ J (q + 2)`, `G (q + 1) t` equals `G q t`. -/
  eq : ∀ q, ∀ t ∉ J (q + 2), G (q + 1) t = G q t

namespace DyadicIncrements

variable {G : ℕ → ℝ → X} {D : ℝ → ℝ} {K c : ℝ}

/-- Geometrically decaying dyadic increment bounds give locally summable increments on the
intervals `J`. -/
lemma locallySummableIncrements (h : DyadicIncrements G D K c) :
    LocallySummableIncrements G J fun q ↦ K * dyad (q + 1) ^ c where
  mono := J_mono
  summable := (summable_dyad_rpow h.c_pos).mul_left K
  dist_le q t ht := by rw [dist_eq_norm]; exact h.on q t ht

open scoped Classical in
/-- The pointwise four-case bound on the `q`-th increment at time `t`. -/
noncomputable def bound (D : ℝ → ℝ) (K c : ℝ) (t : ℝ) (q : ℕ) : ℝ :=
  (if t ∈ J q then K * dyad (q + 1) ^ c else 0)
    + (if t ∈ J (q + 1) ∧ t ∉ J q then K * (D t + dyad (q + 1)) ^ c else 0)
    + (if t ∈ J (q + 2) ∧ t ∉ J (q + 1) then K * D t ^ c else 0)

/-- If `DyadicIncrements G D K c`, then the norm of `G (q + 1) t - G q t` is bounded above by
`bound D K c t q`. -/
lemma norm_sub_le_bound (h : DyadicIncrements G D K c) (q : ℕ) (t : ℝ) :
    ‖G (q + 1) t - G q t‖ ≤ bound D K c t q := by
  have h1 : 0 ≤ K * dyad (q + 1) ^ c :=
    mul_nonneg h.K_nonneg (Real.rpow_nonneg (dyad_pos _).le _)
  have h2 : 0 ≤ K * (D t + dyad (q + 1)) ^ c :=
    mul_nonneg h.K_nonneg (Real.rpow_nonneg (add_nonneg (h.D_nonneg t) (dyad_pos _).le) _)
  have h3 : 0 ≤ K * D t ^ c := mul_nonneg h.K_nonneg (Real.rpow_nonneg (h.D_nonneg t) _)
  unfold bound
  rcases em (t ∈ J q) with hq | hq
  · rw [ite_eq_left hq]
    refine (h.on q t hq).trans ?_
    split_ifs <;> linarith
  rcases em (t ∈ J (q + 1)) with hq1 | hq1
  · rw [ite_eq_right hq, ite_eq_left ⟨hq1, hq⟩]
    refine (h.mid q t hq1 hq).trans ?_
    split_ifs <;> linarith
  rcases em (t ∈ J (q + 2)) with hq2 | hq2
  · rw [ite_eq_right hq, ite_eq_right fun h' ↦ hq1 h'.1, ite_eq_left ⟨hq2, hq1⟩]
    linarith [h.out q t hq2 hq1]
  · rw [h.eq q t hq2, sub_self, norm_zero, ite_eq_right hq, ite_eq_right fun h' ↦ hq1 h'.1,
      ite_eq_right fun h' ↦ hq2 h'.1]
    simp

/-- If `DyadicIncrements G D K c`, then `bound D K c t q` is nonnegative. -/
lemma bound_nonneg (h : DyadicIncrements G D K c) (t : ℝ) (q : ℕ) : 0 ≤ bound D K c t q :=
  (norm_nonneg _).trans (h.norm_sub_le_bound q t)

/-- The partial sums of the increment bounds are bounded by
`K ((1 - 2^{-c})⁻¹ + 2 (D t + 1)^c)`, uniformly in `N` and `t`. -/
lemma sum_bound_le (h : DyadicIncrements G D K c) (t : ℝ) (N : ℕ) :
    ∑ q ∈ Finset.range N, bound D K c t q ≤ K * ((1 - ratio c)⁻¹ + 2 * (D t + 1) ^ c) := by
  classical
  have hK := h.K_nonneg
  have hD := h.D_nonneg t
  have hD1 : 0 ≤ K * (D t + 1) ^ c := mul_nonneg hK (Real.rpow_nonneg (by linarith) _)
  have e1 : ∑ q ∈ Finset.range N, (if t ∈ J q then K * dyad (q + 1) ^ c else 0)
      ≤ K * (1 - ratio c)⁻¹ := by
    calc ∑ q ∈ Finset.range N, (if t ∈ J q then K * dyad (q + 1) ^ c else 0)
        ≤ ∑ q ∈ Finset.range N, K * dyad (q + 1) ^ c := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hK (Real.rpow_nonneg (dyad_pos _).le _)
      _ = K * ∑ q ∈ Finset.range N, dyad (q + 1) ^ c := by rw [Finset.mul_sum]
      _ ≤ K * ∑' q, dyad (q + 1) ^ c := by
          gcongr
          exact (summable_dyad_rpow h.c_pos).sum_le_tsum _ fun _ _ ↦
            Real.rpow_nonneg (dyad_pos _).le _
      _ ≤ K * (1 - ratio c)⁻¹ := by gcongr; exact tsum_dyad_rpow_le h.c_pos
  have e2 : ∑ q ∈ Finset.range N,
      (if t ∈ J (q + 1) ∧ t ∉ J q then K * (D t + dyad (q + 1)) ^ c else 0)
      ≤ K * (D t + 1) ^ c := by
    calc ∑ q ∈ Finset.range N,
          (if t ∈ J (q + 1) ∧ t ∉ J q then K * (D t + dyad (q + 1)) ^ c else 0)
        ≤ ∑ q ∈ Finset.range N, (if t ∈ J (q + 1) ∧ t ∉ J q then K * (D t + 1) ^ c else 0) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith [dyad_pos (q + 1)])
                (by linarith [dyad_le_one (q + 1)]) h.c_pos.le) hK
          · exact le_rfl
      _ ≤ K * (D t + 1) ^ c := sum_ite_le_of_subsingleton (mid_subsingleton t) hD1 _
  have e3 : ∑ q ∈ Finset.range N,
      (if t ∈ J (q + 2) ∧ t ∉ J (q + 1) then K * D t ^ c else 0) ≤ K * (D t + 1) ^ c := by
    calc ∑ q ∈ Finset.range N, (if t ∈ J (q + 2) ∧ t ∉ J (q + 1) then K * D t ^ c else 0)
        ≤ ∑ q ∈ Finset.range N,
            (if t ∈ J (q + 2) ∧ t ∉ J (q + 1) then K * (D t + 1) ^ c else 0) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hD (by linarith) h.c_pos.le) hK
          · exact le_rfl
      _ ≤ K * (D t + 1) ^ c := sum_ite_le_of_subsingleton (out_subsingleton t) hD1 _
  unfold bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

/-- The partial sums of the increment bounds where the initial defect vanishes:
`≤ K (1 + (1 - 2^{-c})⁻¹) min(t, 1-t)^c`. -/
lemma sum_bound_le_of_D_eq_zero (h : DyadicIncrements G D K c) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hD : D t = 0) (N : ℕ) :
    ∑ q ∈ Finset.range N, bound D K c t q
      ≤ K * (1 + (1 - ratio c)⁻¹) * min t (1 - t) ^ c := by
  classical
  have hK := h.K_nonneg
  set m := min t (1 - t) with hm_def
  have hm : 0 < m := lt_min ht.1 (by linarith [ht.2])
  have hex : ∃ q, dyad q < m := exists_dyad_lt hm
  set q₀ := Nat.find hex with hq₀_def
  have hq₀ : dyad q₀ < m := Nat.find_spec hex
  have key : ∀ q, t ∈ J q → q₀ ≤ q := fun q hq ↦ Nat.find_min' hex (mem_J_iff_lt_min.1 hq)
  have hmc : 0 ≤ K * m ^ c := mul_nonneg hK (Real.rpow_nonneg hm.le _)
  have e1 : ∑ q ∈ Finset.range N, (if t ∈ J q then K * dyad (q + 1) ^ c else 0)
      ≤ K * m ^ c * (1 - ratio c)⁻¹ := by
    calc ∑ q ∈ Finset.range N, (if t ∈ J q then K * dyad (q + 1) ^ c else 0)
        ≤ ∑ q ∈ Finset.range N, K * (if q₀ ≤ q then dyad (q + 1) ^ c else 0) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          by_cases hq : t ∈ J q
          · rw [ite_eq_left hq, ite_eq_left (key q hq)]
          · rw [ite_eq_right hq]
            split_ifs
            · exact mul_nonneg hK (Real.rpow_nonneg (dyad_pos _).le _)
            · simp
      _ = K * ∑ q ∈ Finset.range N, (if q₀ ≤ q then dyad (q + 1) ^ c else 0) := by
          rw [Finset.mul_sum]
      _ ≤ K * (dyad (q₀ + 1) ^ c * (1 - ratio c)⁻¹) := by
          gcongr
          exact sum_ite_dyad_rpow_le h.c_pos q₀ N
      _ ≤ K * (m ^ c * (1 - ratio c)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (dyad_pos _).le ((dyad_succ_le q₀).trans hq₀.le) h.c_pos.le)
              (inv_nonneg.2 (by linarith [ratio_lt_one h.c_pos]))) hK
      _ = K * m ^ c * (1 - ratio c)⁻¹ := by ring
  have e2 : ∑ q ∈ Finset.range N,
      (if t ∈ J (q + 1) ∧ t ∉ J q then K * (D t + dyad (q + 1)) ^ c else 0) ≤ K * m ^ c := by
    calc ∑ q ∈ Finset.range N,
          (if t ∈ J (q + 1) ∧ t ∉ J q then K * (D t + dyad (q + 1)) ^ c else 0)
        ≤ ∑ q ∈ Finset.range N, (if t ∈ J (q + 1) ∧ t ∉ J q then K * m ^ c else 0) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          split_ifs with hq
          · rw [hD, zero_add]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (dyad_pos _).le (mem_J_iff_lt_min.1 hq.1).le h.c_pos.le) hK
          · exact le_rfl
      _ ≤ K * m ^ c := sum_ite_le_of_subsingleton (mid_subsingleton t) hmc _
  have e3 : ∑ q ∈ Finset.range N,
      (if t ∈ J (q + 2) ∧ t ∉ J (q + 1) then K * D t ^ c else 0) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [hD, Real.zero_rpow h.c_pos.ne', mul_zero]
    simp
  unfold bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

variable [CompleteSpace X]

/-- `G q t → limit G t` for `t ∈ (0,1)`. -/
lemma tendsto_limit (h : DyadicIncrements G D K c) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun q ↦ G q t) atTop (𝓝 (limit G t)) := by
  obtain ⟨q, hq⟩ := exists_mem_J ht
  exact h.locallySummableIncrements.tendsto_limit hq

/-- Uniform convergence on each `J q`. -/
lemma tendstoUniformlyOn (h : DyadicIncrements G D K c) (q : ℕ) :
    TendstoUniformlyOn G (limit G) atTop (J q) :=
  h.locallySummableIncrements.tendstoUniformlyOn q

/-- The tail bound `‖limit G t - G q t‖ ≤ K 2^{-(q+1)c} (1 - 2^{-c})⁻¹` on `J q`. -/
lemma norm_limit_sub_le (h : DyadicIncrements G D K c) {q : ℕ} {t : ℝ} (ht : t ∈ J q) :
    ‖limit G t - G q t‖ ≤ K * dyad (q + 1) ^ c * (1 - ratio c)⁻¹ := by
  rw [← dist_eq_norm]
  refine (h.locallySummableIncrements.dist_limit_le ht).trans ?_
  have hr0 := (ratio_pos c).le
  have hr1 := ratio_lt_one h.c_pos
  calc ∑' j, K * dyad (j + q + 1) ^ c = K * ∑' j, dyad (q + 1) ^ c * ratio c ^ j := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        rw [dyad_rpow_eq, dyad_rpow_eq, ← pow_add]
        congr 2
        ring
    _ = K * dyad (q + 1) ^ c * (1 - ratio c)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, mul_assoc]
    _ ≤ K * dyad (q + 1) ^ c * (1 - ratio c)⁻¹ := le_rfl

/-- Locally uniform convergence on `(0,1)`. -/
lemma tendstoLocallyUniformlyOn (h : DyadicIncrements G D K c) :
    TendstoLocallyUniformlyOn G (limit G) atTop (Ioo 0 1) := by
  rw [← iUnion_J]
  exact h.locallySummableIncrements.tendstoLocallyUniformlyOn isOpen_J

/-- The limit is continuous on `(0,1)` when the approximations are. -/
lemma continuousOn_limit (h : DyadicIncrements G D K c)
    (hG : ∀ q, ContinuousOn (G q) (Ioo 0 1)) : ContinuousOn (limit G) (Ioo 0 1) :=
  h.tendstoLocallyUniformlyOn.continuousOn (Eventually.of_forall hG).frequently

/-- The estimate (30)–(31): `‖limit G t - G 0 t‖ ≤ K ((1 - 2^{-c})⁻¹ + 2 (D t + 1)^c)` on
`(0,1)`. -/
theorem norm_limit_sub_zero_le (h : DyadicIncrements G D K c) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ‖limit G t - G 0 t‖ ≤ K * ((1 - ratio c)⁻¹ + 2 * (D t + 1) ^ c) := by
  obtain ⟨q, hq⟩ := exists_mem_J ht
  rw [← dist_eq_norm, dist_comm]
  refine h.locallySummableIncrements.dist_limit_le_of_forall_sum_le hq fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, dist (G n t) (G (n + 1) t)
      ≤ ∑ n ∈ Finset.range N, bound D K c t n :=
        Finset.sum_le_sum fun n _ ↦ by rw [dist_comm, dist_eq_norm]; exact h.norm_sub_le_bound n t
    _ ≤ _ := h.sum_bound_le t N

/-- Where the initial defect vanishes, `‖limit G t - G 0 t‖ ≤ C min(t, 1-t)^c`; this is the
estimate behind the endpoint limits `ρ(t) → ρ̄(0)` as `t → 0` and `ρ(t) → ρ̄(1)` as `t → 1`. -/
theorem norm_limit_sub_zero_le_of_D_eq_zero (h : DyadicIncrements G D K c) {t : ℝ}
    (ht : t ∈ Ioo 0 1) (hD : D t = 0) :
    ‖limit G t - G 0 t‖ ≤ K * (1 + (1 - ratio c)⁻¹) * min t (1 - t) ^ c := by
  obtain ⟨q, hq⟩ := exists_mem_J ht
  rw [← dist_eq_norm, dist_comm]
  refine h.locallySummableIncrements.dist_limit_le_of_forall_sum_le hq fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, dist (G n t) (G (n + 1) t)
      ≤ ∑ n ∈ Finset.range N, bound D K c t n :=
        Finset.sum_le_sum fun n _ ↦ by rw [dist_comm, dist_eq_norm]; exact h.norm_sub_le_bound n t
    _ ≤ _ := h.sum_bound_le_of_D_eq_zero ht hD N

end DyadicIncrements

/-! ### The abstract scheme -/

/-- The data of an abstract convex-integration scheme: a type `S` of approximate solutions,
observed through `ρ`, `u`, `w` (time-dependent elements of normed spaces) and a nonnegative
defect size `defect`, with the constant `M` and the exponents `a = 1/p`, `b = 1/p'` of
Proposition 3.1. -/
structure Scheme (S X Y Z : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] where
  /-- the density `ρ(t)` -/
  ρ : S → ℝ → X
  /-- the field `u(t)` in the first norm (`L^{p'}` in the paper) -/
  u : S → ℝ → Y
  /-- the field `u(t)` in the second norm (`W^{1,p̃}` in the paper) -/
  w : S → ℝ → Z
  /-- the size of the defect, `‖R(t)‖_{L¹}` in the paper -/
  defect : S → ℝ → ℝ
  /-- For every `s t`, `defect s t` is nonnegative. -/
  defect_nonneg : ∀ s t, 0 ≤ defect s t
  /-- The common constant in the density and velocity increment estimates. -/
  M : ℝ
  /-- `M` is positive. -/
  M_pos : 0 < M
  /-- The power of the previous defect in the density increment bound. -/
  a : ℝ
  /-- `a` is positive. -/
  a_pos : 0 < a
  /-- The power of the previous defect in the velocity increment bound. -/
  b : ℝ
  /-- `b` is positive. -/
  b_pos : 0 < b

namespace Scheme

variable {S X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
variable (sch : Scheme S X Y Z)

/-- The estimates (26a)–(26d) of Proposition 3.1 for one step `s₀ ↦ s₁` with parameters
`η, δ, σ`. -/
structure StepEstimates (η δ σ : ℝ) (s₀ s₁ : S) : Prop where
  /-- For every `t ∈ Iσ (σ / 2)`, the norm of `sch.ρ s₁ t - sch.ρ s₀ t` is bounded above by `sch.M
  * η * sch.defect s₀ t ^ sch.a`. -/
  ρ_le : ∀ t ∈ Iσ (σ / 2), ‖sch.ρ s₁ t - sch.ρ s₀ t‖ ≤ sch.M * η * sch.defect s₀ t ^ sch.a
  /-- For every `t ∉ Iσ (σ / 2)`, `sch.ρ s₁ t` equals `sch.ρ s₀ t`. -/
  ρ_eq : ∀ t ∉ Iσ (σ / 2), sch.ρ s₁ t = sch.ρ s₀ t
  /-- For every `t ∈ Iσ (σ / 2)`, the norm of `sch.u s₁ t - sch.u s₀ t` is bounded above by `sch.M
  * η⁻¹ * sch.defect s₀ t ^ sch.b`. -/
  u_le : ∀ t ∈ Iσ (σ / 2), ‖sch.u s₁ t - sch.u s₀ t‖ ≤ sch.M * η⁻¹ * sch.defect s₀ t ^ sch.b
  /-- For every `t ∉ Iσ (σ / 2)`, `sch.u s₁ t` equals `sch.u s₀ t`. -/
  u_eq : ∀ t ∉ Iσ (σ / 2), sch.u s₁ t = sch.u s₀ t
  /-- For every `t`, the norm of `sch.w s₁ t - sch.w s₀ t` is bounded above by `δ`. -/
  w_le : ∀ t, ‖sch.w s₁ t - sch.w s₀ t‖ ≤ δ
  /-- For every `t ∉ Iσ (σ / 2)`, `sch.w s₁ t` equals `sch.w s₀ t`. -/
  w_eq : ∀ t ∉ Iσ (σ / 2), sch.w s₁ t = sch.w s₀ t
  /-- For every `t ∈ Iσ σ`, `sch.defect s₁ t` is bounded above by `δ`. -/
  defect_le : ∀ t ∈ Iσ σ, sch.defect s₁ t ≤ δ
  /-- For every `t ∈ Iσ (σ / 2)`, `sch.defect s₁ t` is bounded above by `sch.defect s₀ t + δ`. -/
  defect_le_add : ∀ t ∈ Iσ (σ / 2), sch.defect s₁ t ≤ sch.defect s₀ t + δ
  /-- For every `t ∉ Iσ (σ / 2)`, `sch.defect s₁ t` is bounded above by `sch.defect s₀ t`. -/
  defect_le_self : ∀ t ∉ Iσ (σ / 2), sch.defect s₁ t ≤ sch.defect s₀ t

/-- Proposition 3.1: every state can be improved with the estimates `StepEstimates`. -/
def HasStep : Prop :=
  ∀ ⦃η δ σ : ℝ⦄, 0 < η → 0 < δ → 0 < σ → ∀ s₀ : S, ∃ s₁ : S, sch.StepEstimates η δ σ s₀ s₁

variable {sch}

section iteration

variable (hs : sch.HasStep) {η : ℝ} (hη : 0 < η)

/-- One step of the iteration, with `δ = 2^{-(q+2)}` and `σ = 2^{-(q+1)}`. -/
noncomputable def next (q : ℕ) (s : S) : S :=
  Classical.choose (hs hη (dyad_pos (q + 2)) (dyad_pos (q + 1)) s)

/-- Consecutive states of the dyadic iteration satisfy the one-step estimates for the
corresponding dyadic tolerances. -/
lemma next_spec (q : ℕ) (s : S) :
    sch.StepEstimates η (dyad (q + 2)) (dyad (q + 1)) s (next hs hη q s) :=
  Classical.choose_spec (hs hη (dyad_pos (q + 2)) (dyad_pos (q + 1)) s)

/-- The iteration `s_0 = s₀`, `s_{q+1} = next q s_q`. -/
noncomputable def seq (s₀ : S) : ℕ → S
  | 0 => s₀
  | q + 1 => next hs hη q (seq s₀ q)

/-- `seq hs hη s₀ 0` equals `s₀`. -/
@[simp] lemma seq_zero (s₀ : S) : seq hs hη s₀ 0 = s₀ := rfl

/-- `seq hs hη s₀ (q + 1)` equals `next hs hη q (seq hs hη s₀ q)`. -/
lemma seq_succ (s₀ : S) (q : ℕ) : seq hs hη s₀ (q + 1) = next hs hη q (seq hs hη s₀ q) := rfl

/-- Consecutive states of the dyadic iteration satisfy the one-step estimates for the
corresponding dyadic tolerances. -/
lemma seq_succ_spec (s₀ : S) (q : ℕ) :
    sch.StepEstimates η (dyad (q + 2)) (dyad (q + 1)) (seq hs hη s₀ q) (seq hs hη s₀ (q + 1)) :=
  next_spec hs hη q _

/-- The inductive defect estimates (28d). -/
structure DefectEstimates (s₀ : S) (q : ℕ) (s : S) : Prop where
  /-- For every `t ∈ J q`, `sch.defect s t` is bounded above by `dyad (q + 1)`. -/
  on : ∀ t ∈ J q, sch.defect s t ≤ dyad (q + 1)
  /-- For every `t ∈ J (q + 1)`, if `t` lies outside `J q`, then `sch.defect s t` is bounded above
  by `sch.defect s₀ t + dyad (q + 1)`. -/
  mid : ∀ t ∈ J (q + 1), t ∉ J q → sch.defect s t ≤ sch.defect s₀ t + dyad (q + 1)
  /-- For every `t ∉ J (q + 1)`, `sch.defect s t` is bounded above by `sch.defect s₀ t`. -/
  off : ∀ t ∉ J (q + 1), sch.defect s t ≤ sch.defect s₀ t

/-- Lemma 3.2, estimate (28d). -/
theorem defectEstimates_seq (s₀ : S) (q : ℕ) : sch.DefectEstimates s₀ q (seq hs hη s₀ q) := by
  induction q with
  | zero =>
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ le_rfl⟩
    · rw [J_zero] at ht; exact absurd ht (Set.notMem_empty t)
    · rw [J_one] at ht; exact absurd ht (Set.notMem_empty t)
  | succ q ih =>
    have sp := seq_succ_spec hs hη s₀ q
    have h2 := Iσ_dyad_half q
    refine ⟨fun t ht ↦ sp.defect_le t ht, fun t ht ht' ↦ ?_, fun t ht ↦ ?_⟩
    · have ht2 : t ∈ Iσ (dyad (q + 1) / 2) := by rw [h2]; exact ht
      exact (sp.defect_le_add t ht2).trans (add_le_add (ih.off t ht') le_rfl)
    · have ht2 : t ∉ Iσ (dyad (q + 1) / 2) := by rw [h2]; exact ht
      exact (sp.defect_le_self t ht2).trans
        (ih.off t fun h' ↦ ht (J_mono (Nat.le_succ _) h'))

/-- The defect tends to zero uniformly on each `J q` (hence on compacts of `(0,1)`). -/
theorem defect_seq_le (s₀ : S) (q : ℕ) {t : ℝ} (ht : t ∈ J q) :
    sch.defect (seq hs hη s₀ q) t ≤ dyad (q + 1) :=
  (defectEstimates_seq hs hη s₀ q).on t ht

/-- Lemma 3.2, estimate (28a): the density increments satisfy the four-case estimate. -/
theorem dyadicIncrements_ρ (s₀ : S) :
    DyadicIncrements (fun q ↦ sch.ρ (seq hs hη s₀ q)) (sch.defect s₀) (sch.M * η) sch.a where
  K_nonneg := (mul_pos sch.M_pos hη).le
  c_pos := sch.a_pos
  D_nonneg := sch.defect_nonneg s₀
  on q t ht := by
    have sp := seq_succ_spec hs hη s₀ q
    have de := defectEstimates_seq hs hη s₀ q
    have ht2 : t ∈ Iσ (dyad (q + 1) / 2) := by
      rw [Iσ_dyad_half]; exact J_mono (by omega) ht
    exact (sp.ρ_le t ht2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sch.defect_nonneg _ _) (de.on t ht) sch.a_pos.le)
      (mul_pos sch.M_pos hη).le)
  mid q t ht ht' := by
    have sp := seq_succ_spec hs hη s₀ q
    have de := defectEstimates_seq hs hη s₀ q
    have ht2 : t ∈ Iσ (dyad (q + 1) / 2) := by
      rw [Iσ_dyad_half]; exact J_mono (by omega) ht
    exact (sp.ρ_le t ht2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sch.defect_nonneg _ _) (de.mid t ht ht') sch.a_pos.le)
      (mul_pos sch.M_pos hη).le)
  out q t ht ht' := by
    have sp := seq_succ_spec hs hη s₀ q
    have de := defectEstimates_seq hs hη s₀ q
    have ht2 : t ∈ Iσ (dyad (q + 1) / 2) := by rw [Iσ_dyad_half]; exact ht
    exact (sp.ρ_le t ht2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sch.defect_nonneg _ _) (de.off t ht') sch.a_pos.le)
      (mul_pos sch.M_pos hη).le)
  eq q t ht := by
    have sp := seq_succ_spec hs hη s₀ q
    have ht2 : t ∉ Iσ (dyad (q + 1) / 2) := by rw [Iσ_dyad_half]; exact ht
    exact sp.ρ_eq t ht2

/-- Lemma 3.2, estimate (28b): the field increments satisfy the four-case estimate. -/
theorem dyadicIncrements_u (s₀ : S) :
    DyadicIncrements (fun q ↦ sch.u (seq hs hη s₀ q)) (sch.defect s₀) (sch.M * η⁻¹) sch.b where
  K_nonneg := (mul_pos sch.M_pos (inv_pos.2 hη)).le
  c_pos := sch.b_pos
  D_nonneg := sch.defect_nonneg s₀
  on q t ht := by
    have sp := seq_succ_spec hs hη s₀ q
    have de := defectEstimates_seq hs hη s₀ q
    have ht2 : t ∈ Iσ (dyad (q + 1) / 2) := by
      rw [Iσ_dyad_half]; exact J_mono (by omega) ht
    exact (sp.u_le t ht2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sch.defect_nonneg _ _) (de.on t ht) sch.b_pos.le)
      (mul_pos sch.M_pos (inv_pos.2 hη)).le)
  mid q t ht ht' := by
    have sp := seq_succ_spec hs hη s₀ q
    have de := defectEstimates_seq hs hη s₀ q
    have ht2 : t ∈ Iσ (dyad (q + 1) / 2) := by
      rw [Iσ_dyad_half]; exact J_mono (by omega) ht
    exact (sp.u_le t ht2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sch.defect_nonneg _ _) (de.mid t ht ht') sch.b_pos.le)
      (mul_pos sch.M_pos (inv_pos.2 hη)).le)
  out q t ht ht' := by
    have sp := seq_succ_spec hs hη s₀ q
    have de := defectEstimates_seq hs hη s₀ q
    have ht2 : t ∈ Iσ (dyad (q + 1) / 2) := by rw [Iσ_dyad_half]; exact ht
    exact (sp.u_le t ht2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sch.defect_nonneg _ _) (de.off t ht') sch.b_pos.le)
      (mul_pos sch.M_pos (inv_pos.2 hη)).le)
  eq q t ht := by
    have sp := seq_succ_spec hs hη s₀ q
    have ht2 : t ∉ Iσ (dyad (q + 1) / 2) := by rw [Iσ_dyad_half]; exact ht
    exact sp.u_eq t ht2

/-- Lemma 3.2, estimate (28c): the increments of `w` are bounded by `2^{-(q+2)}` everywhere. -/
theorem locallySummableIncrements_w (s₀ : S) :
    LocallySummableIncrements (fun q ↦ sch.w (seq hs hη s₀ q)) (fun _ ↦ univ)
      (fun q ↦ dyad (q + 2)) where
  mono := monotone_const
  summable := by
    have : (fun q ↦ dyad (q + 2)) = fun q ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ q := by
      funext q; simp only [dyad, pow_add]; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  dist_le q t _ := by rw [dist_eq_norm]; exact (seq_succ_spec hs hη s₀ q).w_le t

end iteration

/-! ### The limits -/

section limits

variable (hs : sch.HasStep) {η : ℝ} (hη : 0 < η) (s₀ : S)

section ρ

variable [CompleteSpace X]

/-- The limiting density `ρ_∞ = lim_q ρ(s_q)`. -/
noncomputable def limitρ : ℝ → X := limit fun q ↦ sch.ρ (seq hs hη s₀ q)

/-- If `t ∈ Ioo 0 1`, then the map `fun q ↦ sch.ρ (seq hs hη s₀ q) t` converges to `limitρ hs hη
s₀ t` at infinity. -/
theorem tendsto_limitρ {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun q ↦ sch.ρ (seq hs hη s₀ q) t) atTop (𝓝 (limitρ hs hη s₀ t)) :=
  (dyadicIncrements_ρ hs hη s₀).tendsto_limit ht

/-- The map `fun q ↦ sch.ρ (seq hs hη s₀ q)` converges locally uniformly to `limitρ hs hη s₀` on
`Ioo 0 1` along `atTop`. -/
theorem tendstoLocallyUniformlyOn_ρ :
    TendstoLocallyUniformlyOn (fun q ↦ sch.ρ (seq hs hη s₀ q)) (limitρ hs hη s₀) atTop
      (Ioo 0 1) :=
  (dyadicIncrements_ρ hs hη s₀).tendstoLocallyUniformlyOn

/-- If `∀ q, ContinuousOn (sch.ρ (seq hs hη s₀ q)) (Ioo 0 1)`, then `limitρ hs hη s₀` is
continuous on `Ioo 0 1`. -/
theorem continuousOn_limitρ (hρ : ∀ q, ContinuousOn (sch.ρ (seq hs hη s₀ q)) (Ioo 0 1)) :
    ContinuousOn (limitρ hs hη s₀) (Ioo 0 1) :=
  (dyadicIncrements_ρ hs hη s₀).continuousOn_limit hρ

/-- The estimate (30): on `(0,1)`,
`‖ρ_∞(t) - ρ_0(t)‖ ≤ M η ((1 - 2^{-a})⁻¹ + 2 (‖R_0(t)‖ + 1)^a)`. -/
theorem norm_limitρ_sub_le {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ‖limitρ hs hη s₀ t - sch.ρ s₀ t‖
      ≤ sch.M * η * ((1 - ratio sch.a)⁻¹ + 2 * (sch.defect s₀ t + 1) ^ sch.a) :=
  (dyadicIncrements_ρ hs hη s₀).norm_limit_sub_zero_le ht

/-- Where the initial defect vanishes, `‖ρ_∞(t) - ρ_0(t)‖ ≤ C min(t, 1-t)^a`. -/
theorem norm_limitρ_sub_le_of_defect_eq_zero {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hR : sch.defect s₀ t = 0) :
    ‖limitρ hs hη s₀ t - sch.ρ s₀ t‖
      ≤ sch.M * η * (1 + (1 - ratio sch.a)⁻¹) * min t (1 - t) ^ sch.a :=
  (dyadicIncrements_ρ hs hη s₀).norm_limit_sub_zero_le_of_D_eq_zero ht hR

end ρ

section u

variable [CompleteSpace Y]

/-- The limiting field `u_∞ = lim_q u(s_q)` (in the first norm). -/
noncomputable def limitu : ℝ → Y := limit fun q ↦ sch.u (seq hs hη s₀ q)

/-- If `t ∈ Ioo 0 1`, then the map `fun q ↦ sch.u (seq hs hη s₀ q) t` converges to `limitu hs hη
s₀ t` at infinity. -/
theorem tendsto_limitu {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun q ↦ sch.u (seq hs hη s₀ q) t) atTop (𝓝 (limitu hs hη s₀ t)) :=
  (dyadicIncrements_u hs hη s₀).tendsto_limit ht

/-- The map `fun q ↦ sch.u (seq hs hη s₀ q)` converges locally uniformly to `limitu hs hη s₀` on
`Ioo 0 1` along `atTop`. -/
theorem tendstoLocallyUniformlyOn_u :
    TendstoLocallyUniformlyOn (fun q ↦ sch.u (seq hs hη s₀ q)) (limitu hs hη s₀) atTop
      (Ioo 0 1) :=
  (dyadicIncrements_u hs hη s₀).tendstoLocallyUniformlyOn

/-- If `∀ q, ContinuousOn (sch.u (seq hs hη s₀ q)) (Ioo 0 1)`, then `limitu hs hη s₀` is
continuous on `Ioo 0 1`. -/
theorem continuousOn_limitu (hu : ∀ q, ContinuousOn (sch.u (seq hs hη s₀ q)) (Ioo 0 1)) :
    ContinuousOn (limitu hs hη s₀) (Ioo 0 1) :=
  (dyadicIncrements_u hs hη s₀).continuousOn_limit hu

/-- If `t ∈ Ioo 0 1`, then the norm of `limitu hs hη s₀ t - sch.u s₀ t` is bounded above by `sch.M
* η⁻¹ * ((1 - ratio sch.b)⁻¹ + 2 * (sch.defect s₀ t + 1) ^ sch.b)`. -/
theorem norm_limitu_sub_le {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ‖limitu hs hη s₀ t - sch.u s₀ t‖
      ≤ sch.M * η⁻¹ * ((1 - ratio sch.b)⁻¹ + 2 * (sch.defect s₀ t + 1) ^ sch.b) :=
  (dyadicIncrements_u hs hη s₀).norm_limit_sub_zero_le ht

/-- If `t ∈ Ioo 0 1` and `sch.defect s₀ t = 0`, then the norm of `limitu hs hη s₀ t - sch.u s₀ t`
is bounded above by `sch.M * η⁻¹ * (1 + (1 - ratio sch.b)⁻¹) * min t (1 - t) ^ sch.b`. -/
theorem norm_limitu_sub_le_of_defect_eq_zero {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hR : sch.defect s₀ t = 0) :
    ‖limitu hs hη s₀ t - sch.u s₀ t‖
      ≤ sch.M * η⁻¹ * (1 + (1 - ratio sch.b)⁻¹) * min t (1 - t) ^ sch.b :=
  (dyadicIncrements_u hs hη s₀).norm_limit_sub_zero_le_of_D_eq_zero ht hR

end u

section w

variable [CompleteSpace Z]

/-- The limiting field `w_∞ = lim_q w(s_q)` (in the second norm). -/
noncomputable def limitw : ℝ → Z := limit fun q ↦ sch.w (seq hs hη s₀ q)

/-- The map `fun q ↦ sch.w (seq hs hη s₀ q) t` converges to `limitw hs hη s₀ t` at infinity. -/
theorem tendsto_limitw (t : ℝ) :
    Tendsto (fun q ↦ sch.w (seq hs hη s₀ q) t) atTop (𝓝 (limitw hs hη s₀ t)) :=
  (locallySummableIncrements_w hs hη s₀).tendsto_limit (q := 0) (mem_univ t)

/-- The map `fun q ↦ sch.w (seq hs hη s₀ q)` converges uniformly to `limitw hs hη s₀` along
`atTop`. -/
theorem tendstoUniformly_w :
    TendstoUniformly (fun q ↦ sch.w (seq hs hη s₀ q)) (limitw hs hη s₀) atTop := by
  rw [← tendstoUniformlyOn_univ]
  exact (locallySummableIncrements_w hs hη s₀).tendstoUniformlyOn 0

/-- If `∀ q, Continuous (sch.w (seq hs hη s₀ q))`, then `limitw hs hη s₀` is continuous. -/
theorem continuous_limitw (hw : ∀ q, Continuous (sch.w (seq hs hη s₀ q))) :
    Continuous (limitw hs hη s₀) :=
  (tendstoUniformly_w hs hη s₀).continuous (Eventually.of_forall hw).frequently

/-- `‖w_∞(t) - w_0(t)‖ ≤ ∑_q 2^{-(q+2)} = 1/2` everywhere. -/
theorem norm_limitw_sub_le (t : ℝ) : ‖limitw hs hη s₀ t - sch.w s₀ t‖ ≤ 1 / 2 := by
  rw [← dist_eq_norm]
  refine ((locallySummableIncrements_w hs hη s₀).dist_limit_le (q := 0) (mem_univ t)).trans ?_
  have : (fun j : ℕ ↦ dyad (j + 0 + 2)) = fun j ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    funext j; simp only [dyad, add_zero, pow_add]; ring
  rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end w

end limits

end Scheme

end ConvexIntegration
