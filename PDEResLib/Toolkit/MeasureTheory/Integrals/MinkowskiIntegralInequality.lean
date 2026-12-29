import Mathlib.MeasureTheory.Integral.Prod

/-!
# Minkowski's integral inequality

For a measurable `F : α × β → ℝ≥0∞` on a product of σ-finite measure spaces and `1 ≤ p < ∞`,

  `(∫ (∫ F(x,y) dν(y))^p dμ(x))^{1/p} ≤ ∫ (∫ F(x,y)^p dμ(x))^{1/p} dν(y)`

(`MinkowskiIntegral.lintegral_rpow_lintegral_le`), i.e. `‖∫ F(·,y) dy‖_{L^p_x} ≤ ∫ ‖F(·,y)‖_{L^p_x}
dy`. For vector-valued `f` this gives (`MinkowskiIntegral.eLpNorm_integral_le`)

  `‖x ↦ ∫ f(x,y) dν(y)‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν(y)`.

The proof is the classical duality/Hölder argument: with `H(x) = ∫ F(x,y) dy` and a truncation
`H_N = min(H, N) 𝟙_{S_N}` (`S_N` the spanning sets of `μ`, so that `∫ H_N^p < ∞`),

  `∫ H_N^p ≤ ∫ H_N^{p-1} H = ∫∫ H_N(x)^{p-1} F(x,y) dx dy ≤ (∫ H_N^p)^{1/q} ∫ ‖F(·,y)‖_p dy`

by Tonelli and Hölder in `x` for each `y`; cancelling `(∫ H_N^p)^{1/q}` and letting `N → ∞`
(monotone convergence) gives the result. The case `p = 1` is Tonelli's theorem.
-/

open MeasureTheory ENNReal
open scoped ENNReal

namespace MinkowskiIntegral

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-! ### Truncation of a nonnegative function on a σ-finite space -/

section Truncation

variable [SigmaFinite μ]

/-- The truncation `H_N = min(H, N) 𝟙_{S_N}` of `H`, with `S_N` the spanning sets of `μ`. -/
noncomputable def trunc (μ : Measure α) [SigmaFinite μ] (H : α → ℝ≥0∞) (N : ℕ) : α → ℝ≥0∞ :=
  (spanningSets μ N).indicator fun x ↦ min (H x) N

/-- The truncation is at most the function. -/
theorem trunc_le (H : α → ℝ≥0∞) (N : ℕ) (x : α) : trunc μ H N x ≤ H x := by
  unfold trunc
  by_cases hx : x ∈ spanningSets μ N
  · rw [Set.indicator_of_mem hx]; exact min_le_left _ _
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- The truncation at level `N` is at most `N`. -/
theorem trunc_le_nat (H : α → ℝ≥0∞) (N : ℕ) (x : α) : trunc μ H N x ≤ N := by
  unfold trunc
  by_cases hx : x ∈ spanningSets μ N
  · rw [Set.indicator_of_mem hx]; exact min_le_right _ _
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- The truncation of a measurable function is measurable. -/
theorem measurable_trunc {H : α → ℝ≥0∞} (hH : Measurable H) (N : ℕ) :
    Measurable (trunc μ H N) :=
  (hH.min measurable_const).indicator (measurableSet_spanningSets μ N)

/-- The truncations increase with the level. -/
theorem trunc_mono (H : α → ℝ≥0∞) {N M : ℕ} (hNM : N ≤ M) (x : α) :
    trunc μ H N x ≤ trunc μ H M x := by
  unfold trunc
  by_cases hx : x ∈ spanningSets μ N
  · have hxM : x ∈ spanningSets μ M := monotone_spanningSets μ hNM hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxM]
    exact min_le_min le_rfl (by exact_mod_cast hNM)
  · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- `∫ H_N^p ≤ N^p μ(S_N) < ∞`. -/
theorem lintegral_trunc_rpow_lt_top (H : α → ℝ≥0∞) (N : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, trunc μ H N x ^ p ∂μ < ∞ := by
  have hle : ∀ x, trunc μ H N x ^ p ≤ (spanningSets μ N).indicator (fun _ ↦ (N : ℝ≥0∞) ^ p) x := by
    intro x
    by_cases hx : x ∈ spanningSets μ N
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.rpow_le_rpow (trunc_le_nat H N x) hp.le
    · rw [Set.indicator_of_notMem hx]
      have : trunc μ H N x = 0 := by
        unfold trunc; rw [Set.indicator_of_notMem hx]
      rw [this, ENNReal.zero_rpow_of_pos hp]
  calc ∫⁻ x, trunc μ H N x ^ p ∂μ
      ≤ ∫⁻ x, (spanningSets μ N).indicator (fun _ ↦ (N : ℝ≥0∞) ^ p) x ∂μ := lintegral_mono hle
    _ = (N : ℝ≥0∞) ^ p * μ (spanningSets μ N) := by
        rw [lintegral_indicator (measurableSet_spanningSets μ N), setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le (by simp))
        (measure_spanningSets_lt_top μ N)

/-- Pointwise, `H^p ≤ ⨆ N, H_N^p` (for `p ≥ 1`). -/
theorem rpow_le_iSup_trunc_rpow (H : α → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) (x : α) :
    H x ^ p ≤ ⨆ N, trunc μ H N x ^ p := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, x ∈ spanningSets μ N₀ := by
    have : x ∈ ⋃ i, spanningSets μ i := by rw [iUnion_spanningSets]; trivial
    exact Set.mem_iUnion.mp this
  by_cases htop : H x = ∞
  · -- the truncations equal `N` for large `N`, whose `p`-th powers are unbounded
    have key : ∀ r : NNReal, (r : ℝ≥0∞) ≤ ⨆ N, trunc μ H N x ^ p := by
      intro r
      obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
      set N := max (max n N₀) 1 with hN
      have hxN : x ∈ spanningSets μ N :=
        monotone_spanningSets μ ((le_max_right n N₀).trans (le_max_left _ 1)) hN₀
      have hval : trunc μ H N x = N := by
        unfold trunc
        rw [Set.indicator_of_mem hxN, htop, min_eq_right le_top]
      refine le_iSup_of_le N ?_
      rw [hval]
      have h1N : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast le_max_right _ 1
      calc (r : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
        _ ≤ (N : ℝ≥0∞) := by exact_mod_cast (le_max_left n N₀).trans (le_max_left _ 1)
        _ = (N : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ (N : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow_of_exponent_le h1N hp
    have : (⨆ N, trunc μ H N x ^ p) = ∞ := ENNReal.eq_top_of_forall_nnreal_le key
    rw [this]; exact le_top
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htop
    set N := max n N₀ with hN
    have hxN : x ∈ spanningSets μ N := monotone_spanningSets μ (le_max_right n N₀) hN₀
    have hval : trunc μ H N x = H x := by
      unfold trunc
      rw [Set.indicator_of_mem hxN]
      refine min_eq_left ?_
      calc H x ≤ n := hn.le
        _ ≤ N := by exact_mod_cast le_max_left n N₀
    exact le_iSup_of_le N (le_of_eq (by rw [hval]))

end Truncation

/-! ### Minkowski's integral inequality, `ℝ≥0∞` version -/

section Main

variable [SigmaFinite μ] [SFinite ν]

/-- The core estimate: with `T = H_N` a truncation of `H(x) = ∫ F(x,y) dν`,
`∫ T^p ≤ (∫ T^p)^{1/q} · ∫ (∫ F(·,y)^p dμ)^{1/p} dν`. -/
theorem lintegral_trunc_rpow_le {F : α × β → ℝ≥0∞} (hF : Measurable F) {p q : ℝ}
    (hpq : p.HolderConjugate q) (N : ℕ) :
    ∫⁻ x, trunc μ (fun x ↦ ∫⁻ y, F (x, y) ∂ν) N x ^ p ∂μ ≤
      (∫⁻ x, trunc μ (fun x ↦ ∫⁻ y, F (x, y) ∂ν) N x ^ p ∂μ) ^ (1 / q) *
        ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν := by
  set H : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, F (x, y) ∂ν with hHdef
  have hH : Measurable H := hF.lintegral_prod_right'
  set T := trunc μ H N with hTdef
  have hT : Measurable T := measurable_trunc hH N
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 ≤ p - 1 := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  -- Step 1: `T^p ≤ T^{p-1} H`
  have h1 : ∫⁻ x, T x ^ p ∂μ ≤ ∫⁻ x, T x ^ (p - 1) * H x ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    have : T x ^ p = T x ^ (p - 1) * T x ^ (1 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hp0 zero_le_one]; congr 1; ring
    rw [this, ENNReal.rpow_one]
    gcongr
    exact trunc_le H N x
  -- Step 2: Tonelli
  have h2 : ∫⁻ x, T x ^ (p - 1) * H x ∂μ = ∫⁻ y, ∫⁻ x, T x ^ (p - 1) * F (x, y) ∂μ ∂ν := by
    have hmeas : Measurable fun z : α × β ↦ T z.1 ^ (p - 1) * F z := by
      exact ((hT.comp measurable_fst).pow_const _).mul hF
    calc ∫⁻ x, T x ^ (p - 1) * H x ∂μ
        = ∫⁻ x, ∫⁻ y, T x ^ (p - 1) * F (x, y) ∂ν ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          simp only [hHdef]
          have hm : Measurable fun y ↦ F (x, y) := hF.comp measurable_prodMk_left
          rw [lintegral_const_mul _ hm]
      _ = ∫⁻ y, ∫⁻ x, T x ^ (p - 1) * F (x, y) ∂μ ∂ν :=
          lintegral_lintegral_swap hmeas.aemeasurable
  -- Step 3: Hölder in `x` for each `y`
  have h3 : ∀ y, ∫⁻ x, T x ^ (p - 1) * F (x, y) ∂μ ≤
      (∫⁻ x, T x ^ p ∂μ) ^ (1 / q) * (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) := by
    intro y
    have hFy : Measurable fun x ↦ F (x, y) := hF.comp measurable_prodMk_right
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm
      (f := fun x ↦ T x ^ (p - 1)) (g := fun x ↦ F (x, y))
      ((hT.pow_const (p - 1)).aemeasurable) hFy.aemeasurable
    simp only [Pi.mul_apply] at hH
    refine hH.trans (le_of_eq ?_)
    congr 2
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
  -- Step 4: assemble
  calc ∫⁻ x, T x ^ p ∂μ ≤ ∫⁻ x, T x ^ (p - 1) * H x ∂μ := h1
    _ = ∫⁻ y, ∫⁻ x, T x ^ (p - 1) * F (x, y) ∂μ ∂ν := h2
    _ ≤ ∫⁻ y, (∫⁻ x, T x ^ p ∂μ) ^ (1 / q) * (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν :=
        lintegral_mono h3
    _ = (∫⁻ x, T x ^ p ∂μ) ^ (1 / q) * ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν := by
        rw [lintegral_const_mul]
        exact (hF.pow_const p).lintegral_prod_left'.pow_const _

/-- **Minkowski's integral inequality** (`ℝ≥0∞` version, `1 ≤ p < ∞`): for measurable
`F : α × β → ℝ≥0∞`,
`(∫ (∫ F(x,y) dν)^p dμ)^{1/p} ≤ ∫ (∫ F(x,y)^p dμ)^{1/p} dν`. -/
theorem lintegral_rpow_lintegral_le {F : α × β → ℝ≥0∞} (hF : Measurable F) {p : ℝ}
    (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, F (x, y) ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · -- `p = 1`: Tonelli
    subst hp1
    simp only [ENNReal.rpow_one, one_div, inv_one]
    exact le_of_eq (lintegral_lintegral_swap hF.aemeasurable)
  set R := ∫⁻ y, (∫⁻ x, F (x, y) ^ p ∂μ) ^ (1 / p) ∂ν with hR
  set H : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, F (x, y) ∂ν with hHdef
  have hH : Measurable H := hF.lintegral_prod_right'
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp1
  set q := p.conjExponent with hq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hp0' : (0 : ℝ) ≤ 1 / p := by positivity
  have hq0' : (0 : ℝ) ≤ 1 / q := by positivity
  have hsum : 1 / p + 1 / q = 1 := by
    have := hpq.inv_add_inv_eq_one
    simpa [one_div] using this
  -- each truncation satisfies the bound
  have hN : ∀ N : ℕ, ∫⁻ x, trunc μ H N x ^ p ∂μ ≤ R ^ p := by
    intro N
    set I := ∫⁻ x, trunc μ H N x ^ p ∂μ with hI
    have hIlt : I < ∞ := lintegral_trunc_rpow_lt_top H N hp0
    have hkey : I ≤ I ^ (1 / q) * R := lintegral_trunc_rpow_le hF hpq N
    have hIp : I ^ (1 / p) ≤ R := by
      by_cases hI0 : I = 0
      · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
      have hIq0 : I ^ (1 / q) ≠ 0 := by
        rw [Ne, ENNReal.rpow_eq_zero_iff]
        push Not
        exact ⟨fun h ↦ absurd h hI0, fun h ↦ absurd h hIlt.ne⟩
      have hIqt : I ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0' hIlt.ne
      have hsplit : I = I ^ (1 / p) * I ^ (1 / q) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hp0' hq0', hsum, ENNReal.rpow_one]
      have hkey' : I ^ (1 / p) * I ^ (1 / q) ≤ R * I ^ (1 / q) :=
        calc I ^ (1 / p) * I ^ (1 / q) = I := hsplit.symm
          _ ≤ I ^ (1 / q) * R := hkey
          _ = R * I ^ (1 / q) := mul_comm _ _
      exact (ENNReal.mul_le_mul_iff_left hIq0 hIqt).mp hkey'
    calc I = (I ^ (1 / p)) ^ p := by rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
      _ ≤ R ^ p := ENNReal.rpow_le_rpow hIp hp0.le
  -- monotone convergence
  have hmono : Monotone fun N : ℕ ↦ fun x ↦ trunc μ H N x ^ p := fun N M hNM x ↦
    ENNReal.rpow_le_rpow (trunc_mono H hNM x) hp0.le
  have hint : ∫⁻ x, H x ^ p ∂μ ≤ R ^ p := by
    calc ∫⁻ x, H x ^ p ∂μ ≤ ∫⁻ x, ⨆ N, trunc μ H N x ^ p ∂μ :=
          lintegral_mono fun x ↦ rpow_le_iSup_trunc_rpow H hp x
      _ = ⨆ N, ∫⁻ x, trunc μ H N x ^ p ∂μ :=
          lintegral_iSup (fun N ↦ (measurable_trunc hH N).pow_const p) hmono
      _ ≤ R ^ p := iSup_le hN
  calc (∫⁻ x, H x ^ p ∂μ) ^ (1 / p) ≤ (R ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hint hp0'
    _ = R := by rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']

end Main

/-! ### The case `p = ∞` -/

section Top

variable [SFinite μ] [SFinite ν]

/-- The value `(q : ℝ).toNNReal` of a rational, as an element of `ℝ≥0∞`. -/
noncomputable def ratVal (q : ℚ) : ℝ≥0∞ := ((q : ℝ).toNNReal : ℝ≥0∞)

open Classical in
/-- An upward-closed set of `ℝ≥0∞` has the same infimum as its rational members. -/
theorem sInf_eq_iInf_ratVal {S : Set ℝ≥0∞} (hS : ∀ a ∈ S, ∀ b, a ≤ b → b ∈ S) :
    sInf S = ⨅ q : ℚ, (if ratVal q ∈ S then ratVal q else ⊤) := by
  apply le_antisymm
  · refine le_iInf fun q ↦ ?_
    split_ifs with h
    · exact sInf_le h
    · exact le_top
  · refine le_sInf fun a ha ↦ ?_
    refine le_of_forall_gt_imp_ge_of_dense fun b hab ↦ ?_
    obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hab
    have hqS : ratVal q ∈ S := hS a ha _ hq1.le
    refine (iInf_le _ q).trans ?_
    rw [ite_eq_left hqS]
    exact hq2.le

omit [SFinite ν] in
open Classical in
/-- `y ↦ ess sup_x F(x, y)` is measurable for measurable `F` (σ-finite `μ`). -/
theorem measurable_essSup_section {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun y ↦ essSup (fun x ↦ F (x, y)) μ := by
  have hrepr : ∀ y, essSup (fun x ↦ F (x, y)) μ =
      ⨅ q : ℚ, (if μ {x | ratVal q < F (x, y)} = 0 then ratVal q else ⊤) := by
    intro y
    rw [essSup_eq_sInf]
    have hup : ∀ a ∈ {a : ℝ≥0∞ | μ {x | a < F (x, y)} = 0}, ∀ b, a ≤ b →
        b ∈ {a : ℝ≥0∞ | μ {x | a < F (x, y)} = 0} := by
      intro a ha b hab
      have hsub : {x | b < F (x, y)} ⊆ {x | a < F (x, y)} := fun x hx ↦ lt_of_le_of_lt hab hx
      exact measure_mono_null hsub ha
    convert sInf_eq_iInf_ratVal hup using 4
  simp_rw [hrepr]
  refine Measurable.iInf fun q ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  have hs : MeasurableSet {z : α × β | ratVal q < F z} := measurableSet_lt measurable_const hF
  exact measurable_measure_prodMk_right hs (measurableSet_singleton 0)

/-- **Minkowski's integral inequality for `p = ∞`**: `ess sup_x ∫ F(x,y) dν ≤ ∫ ess sup_x F(x,y)
dν`. -/
theorem essSup_lintegral_le {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    essSup (fun x ↦ ∫⁻ y, F (x, y) ∂ν) μ ≤ ∫⁻ y, essSup (fun x ↦ F (x, y)) μ ∂ν := by
  set M : β → ℝ≥0∞ := fun y ↦ essSup (fun x ↦ F (x, y)) μ with hM
  have hMm : Measurable M := measurable_essSup_section hF
  have h1 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, F (x, y) ≤ M y :=
    Filter.Eventually.of_forall fun y ↦ ENNReal.ae_le_essSup _
  have hset : MeasurableSet {z : α × β | F (z.1, z.2) ≤ M z.2} :=
    measurableSet_le hF (hMm.comp measurable_snd)
  have h2 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F (x, y) ≤ M y :=
    (Measure.ae_ae_comm (p := fun x y ↦ F (x, y) ≤ M y) hset).mpr h1
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h2] with x hx
  exact lintegral_mono_ae hx

end Top

/-! ### The `L^p`-norm formulation -/

section Lp

variable [SigmaFinite μ] [SFinite ν]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Minkowski's integral inequality** for vector-valued functions, `1 ≤ p < ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le_of_ne_top {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp_top hp
  have hpr : (0 : ℝ) ≤ 1 / p.toReal := by positivity
  have hFm : Measurable fun z : α × β ↦ ‖f z‖ₑ := hf.eNorm
  have hmain := lintegral_rpow_lintegral_le (μ := μ) (ν := ν) (F := fun z ↦ ‖f z‖ₑ) hFm hp1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    hf.integral_prod_right'.aestronglyMeasurable]
  calc (∫⁻ x, ‖∫ y, f (x, y) ∂ν‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ y, ‖f (x, y)‖ₑ ∂ν) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) hpr
        exact ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by linarith)
    _ ≤ ∫⁻ y, (∫⁻ x, ‖f (x, y)‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂ν := hmain
    _ = ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν := by
        refine lintegral_congr fun y ↦ ?_
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun x ↦ f (x, y)) hp0 hp_top
          (hf.comp_measurable (by fun_prop)).aestronglyMeasurable]

/-- **Minkowski's integral inequality** for vector-valued functions, `p = ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^∞(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^∞(μ)} dν`. -/
theorem eLpNorm_integral_le_top {f : α × β → E} (hf : StronglyMeasurable f) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) ∞ μ ≤ ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) ∞ μ ∂ν := by
  have hFm : Measurable fun z : α × β ↦ ‖f z‖ₑ := hf.eNorm
  have h1 : (fun x ↦ ‖∫ y, f (x, y) ∂ν‖ₑ) ≤ᵐ[μ] fun x ↦ ∫⁻ y, ‖f (x, y)‖ₑ ∂ν :=
    Filter.Eventually.of_forall fun x ↦ eNorm_integral_le_lintegral_eNorm _
  have h2 : essSup (fun x ↦ ‖∫ y, f (x, y) ∂ν‖ₑ) μ ≤
      essSup (fun x ↦ ∫⁻ y, ‖f (x, y)‖ₑ ∂ν) μ := essSup_mono_ae h1
  have h3 : essSup (fun x ↦ ∫⁻ y, ‖f (x, y)‖ₑ ∂ν) μ ≤
      ∫⁻ y, essSup (fun x ↦ ‖f (x, y)‖ₑ) μ ∂ν :=
    essSup_lintegral_le (F := fun z ↦ ‖f z‖ₑ) hFm
  have hL : eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) ∞ μ = essSup (fun x ↦ ‖∫ y, f (x, y) ∂ν‖ₑ) μ :=
    eLpNorm_exponent_top hf.integral_prod_right'.aestronglyMeasurable
  have hR : ∀ y, eLpNorm (fun x ↦ f (x, y)) ∞ μ = essSup (fun x ↦ ‖f (x, y)‖ₑ) μ := fun y ↦
    eLpNorm_exponent_top (hf.comp_measurable (by fun_prop)).aestronglyMeasurable
  have hR' : ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) ∞ μ ∂ν = ∫⁻ y, essSup (fun x ↦ ‖f (x, y)‖ₑ) μ ∂ν :=
    lintegral_congr fun y ↦ hR y
  rw [hL, hR']
  exact h2.trans h3

/-- **Minkowski's integral inequality**, all `1 ≤ p ≤ ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν := by
  by_cases hp_top : p = ∞
  · subst hp_top; exact eLpNorm_integral_le_top hf
  · exact eLpNorm_integral_le_of_ne_top hf hp hp_top

end Lp

/-! ### Consequences: the inner integral is genuine a.e., and the a.e.-measurable version -/

section Consequences

variable [SigmaFinite μ] [SFinite ν]
variable {E : Type*} [NormedAddCommGroup E]

/-- If the right side of Minkowski's integral inequality is finite,
`∫ ‖f(·,y)‖_{L^p(μ)} dν(y) < ∞` for some `1 ≤ p ≤ ∞`, then `∫ ‖f(x,y)‖ dν(y) < ∞` for `μ`-a.e.
`x`.  (Apply the inequality to `‖f‖`; for `p < ∞` the `L^p(μ)` norm of `x ↦ ∫ ‖f(x,y)‖ dν` is
finite, for `p = ∞` its essential supremum is.) -/
theorem ae_lintegral_enorm_lt_top {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hfin : ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν < ∞) :
    ∀ᵐ x ∂μ, ∫⁻ y, ‖f (x, y)‖ₑ ∂ν < ∞ := by
  have hFm : Measurable fun z : α × β ↦ ‖f z‖ₑ := hf.eNorm
  have hHm : Measurable fun x ↦ ∫⁻ y, ‖f (x, y)‖ₑ ∂ν := hFm.lintegral_prod_right'
  by_cases hp_top : p = ∞
  · subst hp_top
    have h3 : essSup (fun x ↦ ∫⁻ y, ‖f (x, y)‖ₑ ∂ν) μ ≤
        ∫⁻ y, essSup (fun x ↦ ‖f (x, y)‖ₑ) μ ∂ν :=
      essSup_lintegral_le (F := fun z ↦ ‖f z‖ₑ) hFm
    have hR' : ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) ∞ μ ∂ν =
        ∫⁻ y, essSup (fun x ↦ ‖f (x, y)‖ₑ) μ ∂ν :=
      lintegral_congr fun y ↦ eLpNorm_exponent_top
        (hf.comp_measurable (by fun_prop)).aestronglyMeasurable
    rw [hR'] at hfin
    filter_upwards [ENNReal.ae_le_essSup (fun x ↦ ∫⁻ y, ‖f (x, y)‖ₑ ∂ν)] with x hx
    exact lt_of_le_of_lt hx (lt_of_le_of_lt h3 hfin)
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hp1 : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hp_top hp
    have hppos : 0 < p.toReal := by linarith
    have hmain := lintegral_rpow_lintegral_le (μ := μ) (ν := ν) (F := fun z ↦ ‖f z‖ₑ) hFm hp1
    have hR' : ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν =
        ∫⁻ y, (∫⁻ x, ‖f (x, y)‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂ν :=
      lintegral_congr fun y ↦ eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (hf.comp_measurable (by fun_prop)).aestronglyMeasurable
    rw [hR'] at hfin
    have h1 : (∫⁻ x, (∫⁻ y, ‖f (x, y)‖ₑ ∂ν) ^ p.toReal ∂μ) < ∞ := by
      have := lt_of_le_of_lt hmain hfin
      rwa [ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at this
    filter_upwards [ae_lt_top (hHm.pow_const _) h1.ne] with x hx
    rwa [ENNReal.rpow_lt_top_iff_of_pos hppos] at hx

/-- If `∫ ‖f(·,y)‖_{L^p(μ)} dν(y) < ∞` for some `1 ≤ p ≤ ∞`, then `y ↦ f(x,y)` is `ν`-integrable
for `μ`-a.e. `x`, so the inner integral `∫ f(x,y) dν(y)` of Minkowski's inequality is a genuine
Bochner integral a.e. -/
theorem ae_integrable_section {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hfin : ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν < ∞) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν := by
  filter_upwards [ae_lintegral_enorm_lt_top hf hp hfin] with x hx
  exact ⟨(hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable, hx⟩

omit [SigmaFinite μ] in
/-- Sections of `μ.prod ν`-a.e. equal functions agree `ν`-a.e. in `y`, for `μ`-a.e. `x`. -/
theorem ae_ae_eq_section_left {γ : Type*} {f g : α × β → γ} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ x ∂μ, (fun y ↦ f (x, y)) =ᵐ[ν] fun y ↦ g (x, y) :=
  Measure.ae_ae_eq_curry_of_prod h

/-- Sections of `μ.prod ν`-a.e. equal functions agree `μ`-a.e. in `x`, for `ν`-a.e. `y`. -/
theorem ae_ae_eq_section_right {γ : Type*} {f g : α × β → γ} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ y ∂ν, (fun x ↦ f (x, y)) =ᵐ[μ] fun x ↦ g (x, y) := by
  have h' : (fun z : β × α ↦ f z.swap) =ᵐ[ν.prod μ] fun z ↦ g z.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_eq_curry_of_prod h'

/-- The right side of Minkowski's inequality only depends on the `μ.prod ν`-a.e. class of `f`. -/
theorem lintegral_eLpNorm_section_congr_ae {f g : α × β → E} (hfg : f =ᵐ[μ.prod ν] g)
    (p : ℝ≥0∞) :
    ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν = ∫⁻ y, eLpNorm (fun x ↦ g (x, y)) p μ ∂ν := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ae_eq_section_right hfg] with y hy
  exact eLpNorm_congr_ae hy

/-- **Minkowski's integral inequality** for `f` merely a.e.-strongly measurable with respect to
the product measure (e.g. a Lebesgue measurable function on `Ω₁ × Ω₂`), all `1 ≤ p ≤ ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le_of_aestronglyMeasurable [NormedSpace ℝ E] {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hL : eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ =
      eLpNorm (fun x ↦ ∫ y, g (x, y) ∂ν) p μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_ae_eq_section_left hfg] with x hx
    exact integral_congr_ae hx
  rw [hL, lintegral_eLpNorm_section_congr_ae hfg p]
  exact eLpNorm_integral_le hg hp

/-- A.e.-strongly measurable version of `ae_integrable_section`: when the right side of
Minkowski's inequality is finite, `y ↦ f(x,y)` is `ν`-integrable for `μ`-a.e. `x`. -/
theorem ae_integrable_section_of_aestronglyMeasurable {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hfin : ∫⁻ y, eLpNorm (fun x ↦ f (x, y)) p μ ∂ν < ∞) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν := by
  obtain ⟨g, hg, hfg⟩ := hf
  rw [lintegral_eLpNorm_section_congr_ae hfg p] at hfin
  filter_upwards [ae_ae_eq_section_left hfg, ae_integrable_section hg hp hfin] with x hx hint
  exact hint.congr hx.symm

end Consequences

end MinkowskiIntegral
