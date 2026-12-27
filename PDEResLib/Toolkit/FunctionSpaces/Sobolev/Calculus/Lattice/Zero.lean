import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density

/-!
# Order properties of `W₀^{1,p}(Ω)`: the squeeze property and boundary values

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open
and `1 ≤ p < ∞`. `Sobolev/Calculus/Truncation.lean` shows that `W₀^{1,p}(Ω)` is a lattice.
This file proves that it is an order ideal of `W^{1,p}(Ω)` between `0` and its elements, and the
resulting comparison principles for boundary values (Gilbarg–Trudinger, §8.1): "`u ≤ c` on `∂Ω`"
in the weak sense `(u - c)⁺ ∈ W₀^{1,p}(Ω)`.

## Main results

* `PDEResLib.tendsto_eLpNorm_posPart_sub`: continuity of `u ↦ u⁺` in `W^{1,p}(Ω)` for the
  functions themselves (the differentials are `PDEResLib.tendsto_eLpNorm_weakFDeriv_posPart_sub`).
* `PDEResLib.MemWkpZero.of_nonneg_of_le`: **the squeeze property**: `u ∈ W^{1,p}(Ω)`,
  `v ∈ W₀^{1,p}(Ω)` and `0 ≤ u ≤ v` a.e. imply `u ∈ W₀^{1,p}(Ω)`.
* `PDEResLib.MemWkpZero.posPart_sub_of_sub`: if `u - ψ ∈ W₀^{1,p}(Ω)` and
  `(ψ - c)⁺ ∈ W₀^{1,p}(Ω)`, then `(u - c)⁺ ∈ W₀^{1,p}(Ω)`; and
  `PDEResLib.MemWkpZero.posPart_sub_of_ae_le`: the same if `ψ ≤ c` a.e. in `Ω`.
* `PDEResLib.MemWkp.memWkpZero_posPart_sub_const_of_continuousOn`: **continuous boundary values**:
  for bounded `Ω`, if `ψ ∈ W^{1,p}(Ω)` agrees a.e. with a function continuous on `closure Ω`
  which is `≤ M` on `∂Ω`, then `(ψ - M)⁺ ∈ W₀^{1,p}(Ω)`.

## Implementation notes

* For the squeeze property, `v` is approximated by test functions `φₙ` (the definition of
  `W₀^{1,p}`); `min(u, φₙ⁺) = u - (u - φₙ⁺)⁺` vanishes a.e. outside `tsupport φₙ`, hence lies in
  `W₀^{1,p}(Ω)` (`PDEResLib.MemWkp.memWkpZero_of_ae_eq_zero`), and converges to
  `min(u, v⁺) = u` in `W^{1,p}(Ω)` by the continuity of the positive part.
* For continuous boundary values, `(ψ - M - ε)⁺` vanishes outside the compact set
  `{x ∈ closure Ω | ψ x ≥ M + ε} ⊆ Ω`, and converges to `(ψ - M)⁺` in `W^{1,p}(Ω)` as `ε → 0` by
  dominated convergence for the differentials `1_{ψ > M + ε} Dψ`.
* The statements only ask the functions involved to be in `W^{1,p}(Ω)` where needed (for instance
  `(u - c)⁺`, not `u` and `c` separately), so constants `c` are allowed on sets of infinite
  measure.
-/

open MeasureTheory TopologicalSpace Filter Set Distributions
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞}

/-! ### Convergence in `W^{1,p}` -/

section Convergence

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Continuity of the positive part in `Lᵖ`**: `|a⁺ - b⁺| ≤ |a - b|`. -/
theorem tendsto_eLpNorm_posPart_sub {a : ℕ → E → ℝ} {a₀ : E → ℝ}
    (h : Tendsto (fun n => eLpNormWithoutMeasurability (fun x => a n x - a₀ x) p (μ.restrict Ω))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNormWithoutMeasurability (fun x => Max.max (a n x) 0 - Max.max (a₀ x) 0) p
      (μ.restrict Ω)) atTop (𝓝 0) :=
  tendsto_eLpNorm_zero_of_ae_le_mul 1 (fun n => ae_of_all _ fun x => by
    simp only [one_mul, Real.norm_eq_abs]
    exact abs_max_sub_max_le_abs _ _ _) h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem tendsto_eLpNorm_posPart_sub_of_aestronglyMeasurable {a : ℕ → E → ℝ} {a₀ : E → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) (μ.restrict Ω))
    (ha₀ : AEStronglyMeasurable a₀ (μ.restrict Ω))
    (h : Tendsto (fun n => eLpNorm (fun x => a n x - a₀ x) p (μ.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => Max.max (a n x) 0 - Max.max (a₀ x) 0) p
      (μ.restrict Ω)) atTop (𝓝 0) := by
  have hmax : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => max (a n x) 0 - max (a₀ x) 0)
      (μ.restrict Ω) :=
    (hmax.comp_aestronglyMeasurable (ha n)).sub (hmax.comp_aestronglyMeasurable ha₀)
  refine tendsto_eLpNorm_zero_of_ae_le_mul_of_aestronglyMeasurable 1 hm
    (fun n => ae_of_all _ fun x => ?_) h
  simp only [one_mul, Real.norm_eq_abs]
  exact abs_max_sub_max_le_abs _ _ _

omit [μ.IsAddHaarMeasure] in
/-- The differentials of `u - aₙ` converge if those of `aₙ` do. -/
private theorem tendsto_eLpNorm_weakFDeriv_sub_left {u : E → ℝ} {a : ℕ → E → ℝ} {a₀ : E → ℝ}
    (hu : MemWkp μ Ω p 1 u) (ha : ∀ n, MemWkp μ Ω p 1 (a n)) (ha₀ : MemWkp μ Ω p 1 a₀)
    (h : Tendsto (fun n => eLpNorm (fun x => weakFDeriv μ Ω (a n) x - weakFDeriv μ Ω a₀ x) p
      (μ.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => weakFDeriv μ Ω (fun y => u y - a n y) x -
      weakFDeriv μ Ω (fun y => u y - a₀ y) x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  have hDu := hu.hasWeakFDeriv_weakFDeriv le_rfl
  have hm : ∀ n, AEStronglyMeasurable (fun x => weakFDeriv μ Ω (fun y => u y - a n y) x -
      weakFDeriv μ Ω (fun y => u y - a₀ y) x) (μ.restrict Ω) :=
    fun n => ((hu.sub (ha n)).memLp_weakFDeriv le_rfl).aestronglyMeasurable.sub
      ((hu.sub ha₀).memLp_weakFDeriv le_rfl).aestronglyMeasurable
  refine tendsto_eLpNorm_zero_of_ae_le_mul_of_aestronglyMeasurable 1 hm (fun n => ?_) h
  have e1 : weakFDeriv μ Ω (fun y => u y - a n y) =ᵐ[μ.restrict Ω]
      weakFDeriv μ Ω u - weakFDeriv μ Ω (a n) :=
    (hDu.sub ((ha n).hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq
  have e2 : weakFDeriv μ Ω (fun y => u y - a₀ y) =ᵐ[μ.restrict Ω]
      weakFDeriv μ Ω u - weakFDeriv μ Ω a₀ :=
    (hDu.sub (ha₀.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq
  filter_upwards [e1, e2] with x h1 h2
  rw [one_mul, h1, h2, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left, norm_sub_rev]

end Convergence

/-! ### The squeeze property -/

section Squeeze

variable {u v : E → ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The test functions approximating an element of `W₀^{1,p}(Ω)`, in terms of the function and
its weak differential. -/
private theorem MemWkpZero.exists_testFunction_tendsto (hv : MemWkpZero μ Ω p 1 v) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ),
      Tendsto (fun n => eLpNorm (fun x => φ n x - v x) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (φ n) x - weakFDeriv μ Ω v x) p
        (μ.restrict Ω)) atTop (𝓝 0) := by
  exact (memWkpZero_one_iff.1 hv).2

/-- **The squeeze property of `W₀^{1,p}`**, `1 ≤ p < ∞`: if `u ∈ W^{1,p}(Ω)`, `v ∈ W₀^{1,p}(Ω)` and
`0 ≤ u ≤ v` a.e. on `Ω`, then `u ∈ W₀^{1,p}(Ω)`. -/
theorem MemWkpZero.of_nonneg_of_le (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkp μ Ω p 1 u)
    (hv : MemWkpZero μ Ω p 1 v) (h0 : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ u x)
    (huv : ∀ᵐ x ∂μ.restrict Ω, u x ≤ v x) : MemWkpZero μ Ω p 1 u := by
  obtain ⟨φ, hφ0, hφ1⟩ := hv.exists_testFunction_tendsto
  set g : ℕ → E → ℝ := fun n => φ n
  have hg : ∀ n, MemWkp μ Ω p 1 (g n) := fun n => memWkp_testFunction (φ n)
  have hv' := hv.memWkp
  -- `gₙ → v` in `W^{1,p}`
  have hg1 : Tendsto (fun n => eLpNorm (fun x => weakFDeriv μ Ω (g n) x - weakFDeriv μ Ω v x) p
      (μ.restrict Ω)) atTop (𝓝 0) :=
    hφ1.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae (by
      filter_upwards [weakFDeriv_ae_eq_fderiv (μ := μ) (Ω := Ω)
        ((φ n).contDiff.of_le (by exact_mod_cast le_top)).contDiffOn] with x hx
      simp only [g, hx]))
  -- `gₙ⁺ → v⁺`
  set gp : ℕ → E → ℝ := fun n x => Max.max (g n x) 0
  set vp : E → ℝ := fun x => Max.max (v x) 0
  have hgp : ∀ n, MemWkp μ Ω p 1 (gp n) := fun n => (hg n).posPart
  have hgp0 := tendsto_eLpNorm_posPart_sub_of_aestronglyMeasurable
    (fun n => (hg n).aestronglyMeasurable) hv'.aestronglyMeasurable hφ0
  have hgp1 := tendsto_eLpNorm_weakFDeriv_posPart_sub hp hp' hg hv' hφ0 hg1
  -- `aₙ = u - gₙ⁺ → a₀ = u - v⁺`
  set a : ℕ → E → ℝ := fun n x => u x - gp n x
  set a₀ : E → ℝ := fun x => u x - vp x
  have ha : ∀ n, MemWkp μ Ω p 1 (a n) := fun n => hu.sub (hgp n)
  have ha₀ : MemWkp μ Ω p 1 a₀ := hu.sub hv'.posPart
  have ha0 : Tendsto (fun n => eLpNorm (fun x => a n x - a₀ x) p (μ.restrict Ω)) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_le_mul_of_aestronglyMeasurable 1
      (fun n => (ha n).aestronglyMeasurable.sub ha₀.aestronglyMeasurable)
      (fun n => ae_of_all _ fun x => by
        simp only [a, a₀, gp, vp, one_mul, sub_sub_sub_cancel_left, norm_sub_rev]; exact le_rfl) hgp0
  have ha1 := tendsto_eLpNorm_weakFDeriv_sub_left hu hgp hv'.posPart hgp1
  -- `hₙ = u - aₙ⁺ → u - a₀⁺`
  set h : ℕ → E → ℝ := fun n x => u x - Max.max (a n x) 0
  have hh0 : Tendsto (fun n => eLpNorm (fun x => h n x - (u x - Max.max (a₀ x) 0)) p
      (μ.restrict Ω)) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_le_mul_of_aestronglyMeasurable 1
      (fun n => (hu.sub (ha n).posPart).aestronglyMeasurable.sub
        (hu.sub ha₀.posPart).aestronglyMeasurable)
      (fun n => ae_of_all _ fun x => by simp only [h, one_mul, sub_sub_sub_cancel_left, norm_sub_rev]; exact le_rfl)
      (tendsto_eLpNorm_posPart_sub_of_aestronglyMeasurable
        (fun n => (ha n).aestronglyMeasurable) ha₀.aestronglyMeasurable ha0)
  have hh1 := tendsto_eLpNorm_weakFDeriv_sub_left hu (fun n => (ha n).posPart) ha₀.posPart
    (tendsto_eLpNorm_weakFDeriv_posPart_sub hp hp' ha ha₀ ha0 ha1)
  -- `u - a₀⁺ = u` a.e.
  have hlim : (fun x => u x - Max.max (a₀ x) 0) =ᵐ[μ.restrict Ω] u := by
    filter_upwards [huv] with x hx
    have : a₀ x ≤ 0 := by simp only [a₀, vp]; linarith [le_max_left (v x) 0]
    simp [max_eq_right this]
  -- each `hₙ` lies in `W₀^{1,p}`
  have hhZ : ∀ n, MemWkpZero μ Ω p 1 (h n) := fun n => by
    refine (hu.sub (ha n).posPart).memWkpZero_of_ae_eq_zero hp hp' (φ n).hasCompactSupport
      (φ n).tsupport_subset ?_
    filter_upwards [h0] with x hx hxK
    have hφx : φ n x = 0 := image_eq_zero_of_notMem_tsupport hxK
    simp [h, a, gp, g, hφx, max_eq_left hx]
  refine memWkpZero_of_tendsto hp hhZ hu
    (hh0.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae (by
      filter_upwards [hlim] with x hx
      simp only [hx])))
    (hh1.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae (by
      filter_upwards [weakFDeriv_congr_ae (μ := μ) (Ω := Ω) hlim] with x hx
      simp only [hx, h])))

/-! ### Boundary values -/

variable {ψ c : E → ℝ}

/-- **Comparison of boundary values**, `1 ≤ p < ∞`: if `u - ψ ∈ W₀^{1,p}(Ω)` and
`(ψ - c)⁺ ∈ W₀^{1,p}(Ω)` ("`ψ ≤ c` on `∂Ω`"), and `(u - c)⁺ ∈ W^{1,p}(Ω)`, then
`(u - c)⁺ ∈ W₀^{1,p}(Ω)`: indeed `0 ≤ (u - c)⁺ ≤ ((u - ψ) + (ψ - c)⁺)⁺`. -/
theorem MemWkpZero.posPart_sub_of_sub (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hw : MemWkp μ Ω p 1 (fun x => Max.max (u x - c x) 0))
    (h1 : MemWkpZero μ Ω p 1 (fun x => u x - ψ x))
    (h2 : MemWkpZero μ Ω p 1 (fun x => Max.max (ψ x - c x) 0)) :
    MemWkpZero μ Ω p 1 (fun x => Max.max (u x - c x) 0) :=
  MemWkpZero.of_nonneg_of_le hp hp' hw ((h1.add h2).posPart hp hp')
    (ae_of_all _ fun x => le_max_right _ _) (ae_of_all _ fun x => by
      simp only [Pi.add_apply]
      exact max_le_max (by linarith [le_max_left (ψ x - c x) 0]) le_rfl)

/-- **Comparison of boundary values**, `1 ≤ p < ∞`: if `u - ψ ∈ W₀^{1,p}(Ω)`, `ψ ≤ c` a.e. on `Ω`
and `(u - c)⁺ ∈ W^{1,p}(Ω)`, then `(u - c)⁺ ∈ W₀^{1,p}(Ω)`: `0 ≤ (u - c)⁺ ≤ (u - ψ)⁺`. -/
theorem MemWkpZero.posPart_sub_of_ae_le (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hw : MemWkp μ Ω p 1 (fun x => Max.max (u x - c x) 0))
    (h1 : MemWkpZero μ Ω p 1 (fun x => u x - ψ x)) (hle : ∀ᵐ x ∂μ.restrict Ω, ψ x ≤ c x) :
    MemWkpZero μ Ω p 1 (fun x => Max.max (u x - c x) 0) :=
  MemWkpZero.of_nonneg_of_le hp hp' hw (h1.posPart hp hp')
    (ae_of_all _ fun x => le_max_right _ _) (hle.mono fun x hx => max_le_max (by linarith) le_rfl)

/-- **Continuous boundary values**, `1 ≤ p < ∞`: let `Ω` be bounded and `ψ ∈ W^{1,p}(Ω)` agree
a.e. on `Ω` with a function `ψc` continuous on `closure Ω` with `ψc ≤ M` on `∂Ω`. Then
`(ψ - M)⁺ ∈ W₀^{1,p}(Ω)`. -/
theorem MemWkp.memWkpZero_posPart_sub_const_of_continuousOn (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hψ : MemWkp μ Ω p 1 ψ) {ψc : E → ℝ}
    (hψc : ContinuousOn ψc (closure Ω)) (hψψc : ψ =ᵐ[μ.restrict Ω] ψc) {M : ℝ}
    (hM : ∀ x ∈ frontier (Ω : Set E), ψc x ≤ M) :
    MemWkpZero μ Ω p 1 (fun x => Max.max (ψ x - M) 0) := by
  have hμΩ : μ Ω ≠ ⊤ := hΩ.measure_lt_top.ne
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set w : ℕ → E → ℝ := fun n x => Max.max (ψ x - (M + ε n)) 0
  have hw : ∀ n, MemWkp μ Ω p 1 (w n) := fun n => hψ.posPart_sub_const_of_measure_ne_top hμΩ _
  have hw₀ : MemWkp μ Ω p 1 (fun x => Max.max (ψ x - M) 0) :=
    hψ.posPart_sub_const_of_measure_ne_top hμΩ M
  -- each truncation vanishes outside a compact subset of `Ω`
  have hwZ : ∀ n, MemWkpZero μ Ω p 1 (w n) := fun n => by
    set K : Set E := closure Ω ∩ ψc ⁻¹' Ici (M + ε n)
    have hKc : IsClosed K := hψc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    have hK : IsCompact K :=
      Metric.isCompact_of_isClosed_isBounded hKc (hΩ.closure.subset inter_subset_left)
    have hKΩ : K ⊆ Ω := fun x hx => by
      by_contra hxΩ
      have hfr : x ∈ frontier (Ω : Set E) := by
        rw [Ω.isOpen.frontier_eq]
        exact ⟨hx.1, hxΩ⟩
      have h1 := hM x hfr
      have h2 : M + ε n ≤ ψc x := hx.2
      linarith [hε n]
    refine (hw n).memWkpZero_of_ae_eq_zero hp hp' hK hKΩ ?_
    filter_upwards [hψψc, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ hxK
    have hlt : ψc x < M + ε n := by
      by_contra hge
      exact hxK ⟨subset_closure hxΩ, not_lt.1 hge⟩
    simp only [w, hx]
    exact max_eq_right (by linarith)
  -- convergence of the functions: `|(a - ε)⁺ - a⁺| ≤ ε`
  have h0 : Tendsto (fun n => eLpNorm (fun x => w n x - Max.max (ψ x - M) 0) p (μ.restrict Ω))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => (μ.restrict Ω) univ ^ p.toReal⁻¹ * ENNReal.ofReal (ε n)) atTop
        (𝓝 ((μ.restrict Ω) univ ^ p.toReal⁻¹ * ENNReal.ofReal 0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hε0) (Or.inr (ENNReal.rpow_ne_top_of_nonneg
        (by positivity) (by rwa [Measure.restrict_apply_univ])))
    rw [ENNReal.ofReal_zero, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      fun n => eLpNorm_le_of_ae_bound ((hw n).aestronglyMeasurable.sub hw₀.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show ψ x - (M + ε n) - (ψ x - M) = -ε n by ring, abs_neg, abs_of_pos (hε n)]
  -- convergence of the differentials: `1_{M < ψ ≤ M + ε} Dψ → 0` by dominated convergence
  have hDψ := hψ.memLp_weakFDeriv le_rfl
  have h1 : Tendsto (fun n => eLpNorm (fun x => weakFDeriv μ Ω (w n) x -
      weakFDeriv μ Ω (fun y => Max.max (ψ y - M) 0) x) p (μ.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated hp' (fun n => ((hw n).memLp_weakFDeriv le_rfl).aestronglyMeasurable.sub
      (hw₀.memLp_weakFDeriv le_rfl).aestronglyMeasurable) hDψ.norm (fun n => ?_) ?_
    · filter_upwards [hψ.weakFDeriv_posPart_sub_const (M + ε n),
        hψ.weakFDeriv_posPart_sub_const M] with x h1 h2
      rw [h1, h2]
      by_cases ha : M + ε n < ψ x
      · have hb : M < ψ x := by linarith [hε n]
        simp [indicator, ha, hb]
      · by_cases hb : M < ψ x
        · simp [indicator, ha, hb]
        · simp [indicator, ha, hb]
    · filter_upwards [ae_all_iff.2 fun n => hψ.weakFDeriv_posPart_sub_const (M + ε n),
        hψ.weakFDeriv_posPart_sub_const M] with x h1 h2
      have hev : ∀ᶠ n in atTop, weakFDeriv μ Ω (w n) x -
          weakFDeriv μ Ω (fun y => Max.max (ψ y - M) 0) x = 0 := by
        rcases le_or_gt (ψ x) M with hx | hx
        · refine Eventually.of_forall fun n => ?_
          have hx' : ¬ M + ε n < ψ x := not_lt.2 (hx.trans (by linarith [hε n]))
          rw [h1 n, h2]
          simp [indicator, not_lt.2 hx, hx']
        · filter_upwards [hε0.eventually (gt_mem_nhds (sub_pos.2 hx))] with n hn
          have hx' : M + ε n < ψ x := by linarith
          rw [h1 n, h2]
          simp [indicator, hx, hx']
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  exact memWkpZero_of_tendsto hp hwZ hw₀ h0 h1

end Squeeze

end PDEResLib
