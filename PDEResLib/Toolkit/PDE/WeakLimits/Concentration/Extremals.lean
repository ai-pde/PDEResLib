import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.MassAtInfinity
import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.Rescaling
import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.Subsequence

/-!
# Extremal functions of the Sobolev inequality

Let `1 < p < n` and `1/q = 1/p - 1/n`. The best constant in `‖u‖_{L^q} ≤ S ‖Du‖_{Lᵖ}` is attained by
a function `u ∈ L^q(E; F)` with gradient in `Lᵖ` (P.-L. Lions). The space `W^{1,p}` is too small in
general: for `p² ≥ n` the extremal functions of Aubin and Talenti are not in `Lᵖ`.

A minimising sequence is rescaled so that the unit ball carries half of the mass of `|uₙ|^q` and no
unit ball carries more. With `ν = |u|^q dx + ∑ ν_x δ_x` and the mass at infinity `ν_∞`, the
numbers `t ∈ {∫|u|^q, ν_x, ν_∞}` satisfy `∑ t = 1` and `∑ t^{p/q} ≤ 1`, so exactly one of them is
not zero. By the normalisation it is not `ν_x` or `ν_∞`, since these are at most `1/2`.

The norm of the gradient is the operator norm of `Du(x) : E → F`.

## Main definitions

* `PDEResLib.sobolevInf μ p q F`: the infimum of `‖Du‖_{Lᵖ}` over `‖u‖_{L^q} = 1`.

## Main results

* `PDEResLib.sobolevInf_mul_eLpNorm_le`: the Sobolev inequality with the best constant.
* `PDEResLib.exists_sobolev_extremal`: **existence of extremal functions**.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Metric Module Distributions
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of `|f|ʳ` is the `r`-th power of the `Lʳ` norm. -/
private theorem lintegral_rpow_eq {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {r : ℝ≥0} (hr : r ≠ 0) {ν : Measure X} {f : X → G} (hf : AEStronglyMeasurable f ν) :
    ∫⁻ x, ‖f x‖ₑ ^ (r : ℝ) ∂ν = eLpNorm f r ν ^ (r : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr) ENNReal.coe_ne_top hf,
    ENNReal.coe_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel (by exact_mod_cast hr),
    ENNReal.rpow_one]

/-- The infimum of `‖Du‖_{Lᵖ}` over the functions `u ∈ L^q(E; F)` with `‖u‖_{L^q} = 1` and gradient
in `Lᵖ`: the inverse of the best constant in the Sobolev inequality. -/
def sobolevInf (μ : Measure E) (p q : ℝ≥0∞) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] : ℝ≥0∞ :=
  sInf {t | ∃ u : E → F, MemD1 μ p q u ∧ eLpNorm u q μ = 1 ∧ eLpNorm (weakFDeriv μ ⊤ u) p μ = t}

variable {μ : Measure E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The Sobolev inequality with the best constant**, which is trivial if the infimum is zero. -/
theorem sobolevInf_mul_eLpNorm_le {p q : ℝ≥0∞} {u : E → F} (hu : MemD1 μ p q u) :
    sobolevInf μ p q F * eLpNorm u q μ ≤ eLpNorm (weakFDeriv μ ⊤ u) p μ := by
  set t := eLpNorm u q μ with ht
  have htt : t ≠ ⊤ := hu.memLp.eLpNorm_ne_top
  rcases eq_or_ne t 0 with h0 | h0
  · rw [h0, mul_zero]
    exact zero_le
  have ht0 : 0 < t.toReal := ENNReal.toReal_pos h0 htt
  have hc : ‖t.toReal⁻¹‖ₑ = t⁻¹ := by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos ht0,
      ENNReal.ofReal_toReal htt]
  have hgrad : weakFDeriv μ ⊤ (t.toReal⁻¹ • u) =ᵐ[μ] t.toReal⁻¹ • weakFDeriv μ ⊤ u := by
    have := (hu.hasWeakFDeriv.const_smul t.toReal⁻¹).weakFDeriv_ae_eq
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  have h1 : sobolevInf μ p q F ≤ t⁻¹ * eLpNorm (weakFDeriv μ ⊤ u) p μ := by
    refine sInf_le ⟨t.toReal⁻¹ • u, hu.const_smul _, ?_, ?_⟩
    · rw [eLpNorm_const_smul, hc, ← ht, ENNReal.inv_mul_cancel h0 htt]
    · rw [eLpNorm_congr_ae hgrad]
      exact (eLpNorm_const_smul _ _ _ _).trans (by rw [hc])
  calc sobolevInf μ p q F * t ≤ t⁻¹ * eLpNorm (weakFDeriv μ ⊤ u) p μ * t := by gcongr
    _ = eLpNorm (weakFDeriv μ ⊤ u) p μ := by
        rw [mul_right_comm, ENNReal.inv_mul_cancel h0 htt, one_mul]

/-- **Strict concavity**: if `a + ∑ b_i + c = 1`, `a^s + ∑ b_i^s + c^s ≤ 1` for some `s < 1`,
and `b_i < 1`, `c < 1`, then `a = 1`. -/
theorem eq_one_of_sum_rpow_le {ι : Type*} {a c : ℝ≥0∞} {b : ι → ℝ≥0∞} {s : ℝ} (hs1 : s < 1)
    (h1 : a + ∑' i, b i + c = 1) (hs : a ^ s + ∑' i, b i ^ s + c ^ s ≤ 1)
    (hb : ∀ i, b i < 1) (hc : c < 1) : a = 1 := by
  have hle {t : ℝ≥0∞} (ht : t ≤ 1) : t ≤ t ^ s := by
    have := ENNReal.rpow_le_rpow_of_exponent_ge ht hs1.le
    rwa [ENNReal.rpow_one] at this
  have hlt {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t < 1) : t < t ^ s := by
    have := ENNReal.rpow_lt_rpow_of_exponent_gt (pos_iff_ne_zero.2 ht0) ht hs1
    rwa [ENNReal.rpow_one] at this
  have ha1 : a ≤ 1 := h1 ▸ (le_self_add.trans le_self_add)
  have hB1 : ∑' i, b i ≤ 1 := h1 ▸ (le_add_self.trans le_self_add)
  have hab : a + ∑' i, b i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_self_add)
  have hBt : ∑' i, b i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  have hBs : ∑' i, b i ≤ ∑' i, b i ^ s := tsum_le_tsum fun i ↦ hle (hb i).le
  have hc0 : c = 0 := by
    by_contra h
    have h2 : a + ∑' i, b i + c < a ^ s + ∑' i, b i ^ s + c ^ s :=
      ENNReal.add_lt_add_of_le_of_lt hab (add_le_add (hle ha1) hBs) (hlt h hc)
    rw [h1] at h2
    exact h2.not_ge hs
  have hb0 (i : ι) : b i = 0 := by
    by_contra h
    have h2 : ∑' i, b i < ∑' i, b i ^ s :=
      ENNReal.tsum_lt_tsum hBt (fun i ↦ hle (hb i).le) (hlt h (hb i))
    have h3 : a + ∑' i, b i < a ^ s + ∑' i, b i ^ s :=
      ENNReal.add_lt_add_of_le_of_lt hat (hle ha1) h2
    have h4 : a + ∑' i, b i = 1 := by rw [← h1, hc0, add_zero]
    rw [h4] at h3
    exact (h3.trans_le (le_self_add.trans hs)).false
  simpa [hc0, hb0] using h1

variable [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] {p q : ℝ≥0}

/-- The infimum is positive, by the Sobolev inequality, and finite. -/
theorem sobolevInf_pos_and_ne_top [Nontrivial F] (hp : 1 ≤ p) (hq0 : 0 < q) (hn : 0 < finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    0 < sobolevInf μ p q F ∧ sobolevInf μ p q F ≠ ⊤ := by
  have hq0' : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq0.ne'
  constructor
  · set S : ℝ≥0∞ := ((SNormLESNormFDerivOfEqConst F μ p : ℝ≥0) : ℝ≥0∞) with hS
    have h1 : (S + 1)⁻¹ ≤ sobolevInf μ p q F := by
      refine le_sInf ?_
      rintro _ ⟨u, hu, hu1, rfl⟩
      have h2 := hu.eLpNorm_le hp (lt_of_inv_eq_sub hp hn hq0 hq).le hn hq ENNReal.coe_ne_top
        fun w hw ↦ hw.eLpNorm_le_weakFDeriv hp hn hq
      rw [hu1] at h2
      rw [← one_div]
      refine ENNReal.div_le_of_le_mul' ?_
      exact h2.trans (by gcongr; exact le_self_add)
    exact (ENNReal.inv_pos.2 (by finiteness)).trans_le h1
  · obtain ⟨e, he⟩ := exists_ne (0 : F)
    obtain ⟨φ, hφ, hφc, -, hφ1, -⟩ := exists_smooth_cutoff (isCompact_singleton (x := (0 : E)))
      isOpen_univ (subset_univ _)
    let Φ : 𝓓((⊤ : Opens E), F) :=
      ⟨fun x ↦ φ x • e, hφ.smul contDiff_const, hφc.smul_right, subset_univ _⟩
    have hΦ : MemD1 μ p q (fun x ↦ φ x • e) :=
      (memWkp_testFunction (μ := μ) (p := p) (k := 1) Φ).memD1 hp hn hq0.ne' hq
    have hne : eLpNorm (fun x ↦ φ x • e) q μ ≠ 0 := by
      intro h
      rw [eLpNorm_eq_zero_iff hq0'] at h
      have h1 := (hφ.continuous.smul continuous_const).ae_eq_iff_eq μ continuous_const |>.1 h
      have h2 : φ 0 • e = 0 := congrFun h1 0
      rw [hφ1 (mem_singleton _), Pi.one_apply, one_smul] at h2
      exact he h2
    intro h
    have h1 := sobolevInf_mul_eLpNorm_le hΦ
    rw [h, ENNReal.top_mul hne] at h1
    exact hΦ.memLp_weakFDeriv.eLpNorm_ne_top (top_le_iff.1 h1)

/-- **Existence of extremal functions for the Sobolev inequality** (P.-L. Lions): let `1 < p < n`,
`1/q = 1/p - 1/n`, and `F ≠ 0` finite-dimensional. There is `u ∈ L^q(E; F)` with `‖u‖_{L^q} = 1` and
gradient in `Lᵖ` which minimises `‖Du‖_{Lᵖ}`; thus `‖w‖_{L^q} ‖Du‖_{Lᵖ} ≤ ‖Dw‖_{Lᵖ}` for every
`w ∈ L^q(E; F)` with gradient in `Lᵖ`. -/
theorem exists_sobolev_extremal [Nontrivial F] (hp : 1 < p) (hq0 : 0 < q) (hn : 0 < finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    ∃ u : E → F, MemD1 μ p q u ∧ eLpNorm u q μ = 1 ∧
      eLpNorm (weakFDeriv μ ⊤ u) p μ = sobolevInf μ p q F ∧
      ∀ w : E → F, MemD1 μ p q w →
        eLpNorm w q μ * eLpNorm (weakFDeriv μ ⊤ u) p μ ≤ eLpNorm (weakFDeriv μ ⊤ w) p μ := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hp0 : 0 < p := one_pos.trans hp
  have hp0' : (0 : ℝ) < p := hp0
  have hq0' : (0 : ℝ) < q := hq0
  have hpq : p < q := lt_of_inv_eq_sub hp.le hn hq0 hq
  have hpqR : (p : ℝ) < q := hpq
  obtain ⟨hI0, hIt⟩ := sobolevInf_pos_and_ne_top (μ := μ) (F := F) hp.le hq0 hn hq
  set I := sobolevInf μ p q F with hI
  suffices h : ∃ u : E → F, MemD1 μ p q u ∧ eLpNorm u q μ = 1 ∧
      eLpNorm (weakFDeriv μ ⊤ u) p μ ≤ I by
    obtain ⟨u, hu, hu1, huI⟩ := h
    have e : eLpNorm (weakFDeriv μ ⊤ u) p μ = I := le_antisymm huI (sInf_le ⟨u, hu, hu1, rfl⟩)
    refine ⟨u, hu, hu1, e, fun w hw ↦ ?_⟩
    rw [e, mul_comm]
    exact sobolevInf_mul_eLpNorm_le hw
  -- the inequality with the best constant
  have hSt : I⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hI0.ne'
  have hS (w : E → F) (hw : MemWkp μ ⊤ p 1 w) :
      eLpNorm w q μ ≤ I⁻¹ * eLpNorm (weakFDeriv μ ⊤ w) p μ := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hI0.ne') (.inl hIt), mul_comm]
    exact sobolevInf_mul_eLpNorm_le (hw.memD1 hp.le hn hq0.ne' hq)
  have hraise {t T : ℝ≥0∞} (h : t ^ (1 / (q : ℝ)) ≤ I⁻¹ * T ^ (1 / (p : ℝ))) :
      t ^ ((p : ℝ) / q) ≤ I⁻¹ ^ (p : ℝ) * T := by
    calc t ^ ((p : ℝ) / q) = (t ^ (1 / (q : ℝ))) ^ (p : ℝ) := by
          rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
      _ ≤ (I⁻¹ * T ^ (1 / (p : ℝ))) ^ (p : ℝ) := ENNReal.rpow_le_rpow h hp0'.le
      _ = I⁻¹ ^ (p : ℝ) * T := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0'.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0'.ne', ENNReal.rpow_one]
  -- a normalised minimising sequence
  have hne : {t | ∃ u : E → F, MemD1 μ p q u ∧ eLpNorm u q μ = 1 ∧
      eLpNorm (weakFDeriv μ ⊤ u) p μ = t}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hIt (by rw [hI, sobolevInf, h, sInf_empty])
  obtain ⟨s, hsa, hs, hsA⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow _)
  choose u hu hu1 hus using hsA
  have hhalf : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  choose v hv hv1 hvD hvc hvz using fun n ↦ (hu n).exists_normalized hp.le hq0 hn hq
    (c := 2⁻¹) (by simp) (by
      rw [lintegral_rpow_eq hq0.ne' (hu n).memLp.aestronglyMeasurable, hu1 n, ENNReal.one_rpow]
      exact hhalf)
  have hvm (n : ℕ) := (hv n).memLp.aestronglyMeasurable
  have hDvm (n : ℕ) := (hv n).memLp_weakFDeriv.aestronglyMeasurable
  have hvI : Tendsto (fun n ↦ eLpNorm (weakFDeriv μ ⊤ (v n)) p μ) atTop (𝓝 I) :=
    hs.congr fun n ↦ by rw [hvD n, hus n]
  have hs0 : s 0 ≠ ⊤ := by
    rw [← hus 0]
    exact (hu 0).memLp_weakFDeriv.eLpNorm_ne_top
  obtain ⟨φ, u₀, m, ν, hφ, hu₀, hmf, hνf, -, hloc, -, hmv, hνv, -, hνeq, hmle, hatom⟩ :=
    MemD1.exists_subseq_concentration_compactness hp hpq hn hSt hS hv (M := 1 + s 0)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hs0⟩)
      (fun n ↦ by rw [hv1 n, hu1 n]; exact le_self_add)
      (fun n ↦ by rw [hvD n, hus n]; exact (hsa (Nat.zero_le n)).trans le_add_self)
  have hone (n : ℕ) : ∫⁻ x, ‖v n x‖ₑ ^ (q : ℝ) ∂μ = 1 := by
    rw [lintegral_rpow_eq hq0.ne' (hvm n), hv1 n, hu1 n, ENNReal.one_rpow]
  -- the balance of the masses
  set γ := massAtInfinity (fun n x ↦ ‖v (φ n) x‖ₑ ^ (q : ℝ)) μ with hγ
  set κ := massAtInfinity (fun n x ↦ ‖weakFDeriv μ ⊤ (v (φ n)) x‖ₑ ^ (p : ℝ)) μ with hκ
  have hbal1 : ν univ + γ = 1 := by
    rw [hγ, ← hνv.limsup_lintegral_eq fun n ↦ (hvm _).eNorm.pow_const _]
    simp only [hone, limsup_const]
  have hbal2 : m univ + κ = I ^ (p : ℝ) := by
    rw [hκ, ← hmv.limsup_lintegral_eq fun n ↦ (hDvm _).eNorm.pow_const _]
    simp only [lintegral_rpow_eq hp0.ne' (hDvm _)]
    exact (((ENNReal.continuous_rpow_const (y := (p : ℝ))).tendsto _).comp
      (hvI.comp hφ.tendsto_atTop)).limsup_eq
  set α := ∫⁻ x, ‖u₀ x‖ₑ ^ (q : ℝ) ∂μ with hα
  set δ := ∫⁻ x, ‖weakFDeriv μ ⊤ u₀ x‖ₑ ^ (p : ℝ) ∂μ with hδ
  have hsum (ρ : Measure E) : Measure.sum (fun x : {x | m {x} ≠ 0} ↦
      ρ {(x : E)} • Measure.dirac (x : E)) univ = ∑' x : {x | m {x} ≠ 0}, ρ {(x : E)} := by
    rw [Measure.sum_apply _ .univ]
    refine tsum_congr fun x ↦ ?_
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hνu : ν univ = α + ∑' x : {x | m {x} ≠ 0}, ν {(x : E)} := by
    have h1 := congrArg (fun ρ : Measure E ↦ ρ univ) hνeq
    simp only [add_apply] at h1
    rwa [withDensity_apply _ .univ, Measure.restrict_univ, hsum] at h1
  have hmu : δ + ∑' x : {x | m {x} ≠ 0}, m {(x : E)} ≤ m univ := by
    have h1 := hmle univ
    rwa [add_apply, withDensity_apply _ .univ, Measure.restrict_univ, hsum] at h1
  -- the Sobolev inequality for the parts
  have hαδ : α ^ ((p : ℝ) / q) ≤ I⁻¹ ^ (p : ℝ) * δ := by
    refine hraise ?_
    have h1 := hu₀.eLpNorm_le hp.le hpq.le hn hq hSt hS
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hq0.ne') ENNReal.coe_ne_top
        hu₀.memLp.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hp0.ne') ENNReal.coe_ne_top
        hu₀.memLp_weakFDeriv.aestronglyMeasurable, ENNReal.coe_toReal, ENNReal.coe_toReal] at h1
  have hγκ : γ ^ ((p : ℝ) / q) ≤ I⁻¹ ^ (p : ℝ) * κ :=
    hraise (massAtInfinity_rpow_le hp.le hq0 hn hq hSt hS (fun n ↦ hv (φ n)) hu₀ hloc)
  have hle : α ^ ((p : ℝ) / q) + ∑' x : {x | m {x} ≠ 0}, ν {(x : E)} ^ ((p : ℝ) / q) +
      γ ^ ((p : ℝ) / q) ≤ 1 := by
    calc _ ≤ I⁻¹ ^ (p : ℝ) * δ + ∑' x : {x | m {x} ≠ 0}, I⁻¹ ^ (p : ℝ) * m {(x : E)} +
          I⁻¹ ^ (p : ℝ) * κ := by
          gcongr with x
          exact hraise (hatom x)
      _ = I⁻¹ ^ (p : ℝ) * (δ + ∑' x : {x | m {x} ≠ 0}, m {(x : E)} + κ) := by
          rw [ENNReal.tsum_mul_left, mul_add, mul_add]
      _ ≤ I⁻¹ ^ (p : ℝ) * (m univ + κ) := by gcongr
      _ = 1 := by
          rw [hbal2, ← ENNReal.mul_rpow_of_nonneg _ _ hp0'.le,
            ENNReal.inv_mul_cancel hI0.ne' hIt, ENNReal.one_rpow]
  -- atoms and infinity carry at most half of the mass
  have hνx (x : E) : ν {x} ≤ 2⁻¹ := by
    obtain ⟨χ, hχ, hχc, hχs, hχ1, hχI⟩ := exists_smooth_cutoff (isCompact_singleton (x := x))
      (isOpen_ball : IsOpen (ball x 1)) (singleton_subset_iff.2 (mem_ball_self one_pos))
    calc ν {x} = ∫⁻ y, ({x} : Set E).indicator 1 y ∂ν :=
          (lintegral_indicator_one (measurableSet_singleton x)).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal (χ y) ∂ν := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ ({x} : Set E)
          · simp [hy, hχ1 hy]
          · simp [hy]
      _ ≤ 2⁻¹ := by
          refine le_of_tendsto' (hνv χ hχ.continuous hχc fun y ↦ (hχI y).1) fun n ↦ ?_
          refine le_trans ?_ (hvz (φ n) x)
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ ball x 1
          · rw [indicator_of_mem hy]
            exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (hχI y).2)
          · have h0 : χ y = 0 := by
              by_contra h0
              exact hy (hχs (subset_tsupport _ h0))
            simp [h0]
  have hγ2 : γ ≤ 2⁻¹ := by
    refine (iInf_le _ 1).trans (limsup_le_of_le (by isBoundedDefault) (.of_forall fun n ↦ ?_))
    have h1 : ∫⁻ x in closedBall 0 1, ‖v (φ n) x‖ₑ ^ (q : ℝ) ∂μ +
        ∫⁻ x in (ball 0 (((1 : ℕ) : ℝ) + 1))ᶜ, ‖v (φ n) x‖ₑ ^ (q : ℝ) ∂μ ≤ 1 := by
      refine le_trans ?_ ((lintegral_add_compl (fun x ↦ ‖v (φ n) x‖ₑ ^ (q : ℝ))
        (measurableSet_closedBall (x := (0 : E)) (ε := 1))).trans (hone (φ n))).le
      have hsub : (ball (0 : E) (((1 : ℕ) : ℝ) + 1))ᶜ ⊆ (closedBall 0 1)ᶜ :=
        compl_subset_compl.2 (closedBall_subset_ball (by norm_num))
      exact add_le_add le_rfl (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
    have h2 : 2⁻¹ + ∫⁻ x in (ball 0 (((1 : ℕ) : ℝ) + 1))ᶜ, ‖v (φ n) x‖ₑ ^ (q : ℝ) ∂μ ≤
        2⁻¹ + 2⁻¹ := by
      rw [ENNReal.inv_two_add_inv_two]
      exact le_trans (by gcongr; exact hvc (φ n)) h1
    exact (ENNReal.add_le_add_iff_left (by simp)).1 h2
  have hα1 : α = 1 := eq_one_of_sum_rpow_le (s := (p : ℝ) / q)
    ((div_lt_one hq0').2 hpqR) (by rw [← hνu]; exact hbal1) hle
    (fun x ↦ (hνx x).trans_lt hhalf) (hγ2.trans_lt hhalf)
  refine ⟨u₀, hu₀, ?_, ?_⟩
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hq0.ne') ENNReal.coe_ne_top
      hu₀.memLp.aestronglyMeasurable, ENNReal.coe_toReal, ← hα, hα1, ENNReal.one_rpow]
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hp0.ne') ENNReal.coe_ne_top
      hu₀.memLp_weakFDeriv.aestronglyMeasurable, ENNReal.coe_toReal, ← hδ]
    have h1 : δ ≤ I ^ (p : ℝ) := (le_self_add.trans hmu).trans (le_self_add.trans hbal2.le)
    calc δ ^ (1 / (p : ℝ)) ≤ (I ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
          ENNReal.rpow_le_rpow h1 (by positivity)
      _ = I := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0'.ne', ENNReal.rpow_one]

end PDEResLib
