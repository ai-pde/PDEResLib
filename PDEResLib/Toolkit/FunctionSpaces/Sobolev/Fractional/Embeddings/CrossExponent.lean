import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.HigherOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Lyapunov
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.Holder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.LipschitzEmbedding
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.LipschitzDomain

/-!
# The Sobolev embedding `W^{t,p}(Ω) ⊂ W^{s,q}(Ω)` across exponents on Lipschitz domains

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 1` with an additive Haar
measure `μ`, `F` a Banach space and `Ω` a bounded open set with Lipschitz boundary. For real orders
`0 ≤ s < t`, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` with the strict Sobolev condition `s - n/q < t - n/p`
(`1/∞ = 0`), every `f ∈ W^{t,p}(Ω)` lies in `W^{s,q}(Ω)`.

## Route

* integer part: `D^j f ∈ L^q(Ω)` for `j ≤ ⌊s⌋` (`MemWsp.memWkp_of_hasConeCondition`, cone domains);
* fractional part, same band (`⌊s⌋ = ⌊t⌋`, the Gagliardo seminorm of `D^k f`, `k = ⌊t⌋`):
  `HasLipschitzBoundary.fracDiffENorm_lt_top_of_fracDiffENorm`, from Lyapunov's inequality with an
  `L^{q₂}` leg (`θ p ≤ n`, `Fractional/Interpolation/Lyapunov.lean` and the cone embedding) or a
  Hölder leg (`θ p > n`, the fractional Morrey embedding `Fractional/Embeddings/Morrey.lean`);
* fractional part, lower band (`⌊s⌋ < ⌊t⌋`): `D^{⌊s⌋} f ∈ W^{1,a}(Ω) ⊂ W^{θ,a}(Ω)` for suitable
  `a` and `θ < 1` (`HasLipschitzBoundary.exists_fracDiffENorm_le`), then the same-band step.

## Main results

* `HasLipschitzBoundary.fracDiffENorm_lt_top_of_fracDiffENorm`: `W^{θ,p}(Ω) ⊂ W^{σ,q}(Ω)`,
  `0 ≤ σ < θ < 1`, `σ - n/q < θ - n/p`, at the level of the Gagliardo seminorm.
* **`MemWsp.of_hasLipschitzBoundary`**: `W^{t,p}(Ω) ⊂ W^{s,q}(Ω)`.
-/

open MeasureTheory Set Module TopologicalSpace Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local notation "n" => (finrank ℝ E : ℝ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A bounded set has bounded diameter in the form used by
`PDEResLib.fracDiffENorm_le_of_le_of_norm_sub_le`. -/
private theorem exists_norm_sub_le_of_isBounded {Ω : Set E} (hb : Bornology.IsBounded Ω) :
    ∃ R : ℝ, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ R := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  exact ⟨C + C, fun x hx y hy ↦ (norm_sub_le x y).trans (add_le_add (hC x hx) (hC y hy))⟩

section SameBand

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {Ω : Set E} {p q : ℝ≥0∞}

/-- The exponents in the embedding `W^{θ,p} ⊂ W^{σ,q}` for `p < q < ∞` and `θ p ≤ ν`: an exponent
`q₂` below the critical one for `W^{θ,p} ⊂ L^{q₂}` such that `q` lies between `p` and `q₂`, at a
parameter `ϑ` with `σ < ϑ θ`. -/
private theorem exists_interpolation_exponent {ν : ℝ} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hpq : p < q) (hqt : q ≠ ⊤) {θ σ : ℝ} (hθ0 : 0 < θ) (hσ0 : 0 ≤ σ)
    (hθn : θ * p.toReal ≤ ν)
    (hsob : σ - ν * q.toReal⁻¹ < θ - ν * p.toReal⁻¹) :
    ∃ (q₂ : ℝ≥0∞) (ϑ : ℝ), 1 ≤ q₂ ∧ q₂ ≠ ⊤ ∧ p ≤ q₂ ∧ p.toReal⁻¹ - θ / ν < q₂.toReal⁻¹ ∧
      0 < ϑ ∧ ϑ < 1 ∧ q.toReal⁻¹ = ϑ * p.toReal⁻¹ + (1 - ϑ) * q₂.toReal⁻¹ ∧ σ < ϑ * θ := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hPQ : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp hqt).2 hpq
  have hν : 0 < ν := (mul_pos hθ0 hP).trans_le hθn
  have hQP : q.toReal⁻¹ < p.toReal⁻¹ := inv_strictAnti₀ hP hPQ
  have hι0 : 0 ≤ p.toReal⁻¹ - θ / ν := by
    rw [sub_nonneg, div_le_iff₀ hν, ← div_eq_inv_mul, le_div_iff₀ hP]
    exact hθn
  have hιq : p.toReal⁻¹ - θ / ν < q.toReal⁻¹ := by
    rw [sub_lt_comm, lt_div_iff₀ hν]
    linarith
  have hισ : σ * (p.toReal⁻¹ - (p.toReal⁻¹ - θ / ν)) <
      θ * (q.toReal⁻¹ - (p.toReal⁻¹ - θ / ν)) := by
    have h := mul_pos (div_pos hθ0 hν) (sub_pos.2 hsob)
    have e : θ / ν * (θ - ν * p.toReal⁻¹ - (σ - ν * q.toReal⁻¹)) =
        θ * (q.toReal⁻¹ - (p.toReal⁻¹ - θ / ν)) - σ * (θ / ν) := by field_simp; ring
    linarith
  -- `1/q₂ = x` slightly larger than the critical value `1/p - θ/ν`
  have hev : ∀ᶠ x in 𝓝 (p.toReal⁻¹ - θ / ν),
      x < q.toReal⁻¹ ∧ σ * (p.toReal⁻¹ - x) < θ * (q.toReal⁻¹ - x) :=
    (eventually_lt_nhds hιq).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) hισ)
  obtain ⟨x, ⟨hxq, hkey⟩, hxι⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (p.toReal⁻¹ - θ / ν)))).exists
  have hxι' : p.toReal⁻¹ - θ / ν < x := hxι
  have hx0 : 0 < x := hι0.trans_lt hxι'
  have hxp : x ≤ p.toReal⁻¹ := (hxq.trans hQP).le
  set q₂ := (ENNReal.ofReal x)⁻¹
  have hq₂x : q₂.toReal⁻¹ = x := ENNReal.toReal_inv_inv_ofReal hx0.le
  have hPi1 : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp hp1)
  have hq₂1 : 1 ≤ q₂ := ENNReal.one_le_inv_ofReal (hxp.trans hPi1)
  have hq₂t : q₂ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx0).ne'
  have hpq₂ : p ≤ q₂ := (ENNReal.le_iff_toReal_inv_le hp1 hq₂1).2 (hq₂x ▸ hxp)
  set ϑ := (q.toReal⁻¹ - x) / (p.toReal⁻¹ - x)
  have hden : 0 < p.toReal⁻¹ - x := sub_pos.2 (hxq.trans hQP)
  have hϑ0 : 0 < ϑ := div_pos (by linarith) hden
  have hϑ1 : ϑ < 1 := by
    rw [div_lt_one hden]
    exact sub_lt_sub_right hQP _
  have hϑmul : ϑ * (p.toReal⁻¹ - x) = q.toReal⁻¹ - x := div_mul_cancel₀ _ hden.ne'
  have hrel : q.toReal⁻¹ = ϑ * p.toReal⁻¹ + (1 - ϑ) * q₂.toReal⁻¹ := by
    rw [hq₂x]
    linear_combination -hϑmul
  have hσϑ : σ < ϑ * θ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    linarith
  exact ⟨q₂, ϑ, hq₂1, hq₂t, hpq₂, by rwa [hq₂x], hϑ0, hϑ1, hrel, hσϑ⟩

omit [μ.IsAddHaarMeasure] [CompleteSpace G] in
/-- **Interpolation with a Hölder seminorm**, qualitative form: if `‖x - y‖ ≤ R` on `Ω`,
`1 ≤ p < q ≤ ∞`, `n < θ p` and the seminorms of `g` of orders `(θ, p)` and `(θ - n/p, ∞)` are
finite, then the one of order `(σ, q)` is finite if `σ - n/q < θ - n/p`. -/
private theorem fracDiffENorm_lt_top_of_fracDiffENorm_top {R : ℝ}
    (hR : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ R) (hp1 : 1 ≤ p) (hpq : p < q) {θ σ : ℝ}
    (hsob : σ - n * q.toReal⁻¹ < θ - n * p.toReal⁻¹) {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hgθ : fracDiffENorm μ Ω p θ g ≠ ⊤)
    (hH : fracDiffENorm μ Ω ⊤ (θ - n / p.toReal) g ≠ ⊤) :
    fracDiffENorm μ Ω q σ g < ⊤ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpq.ne_top
  rcases eq_or_ne q ⊤ with rfl | hqt
  · simp only [ENNReal.toReal_top, inv_zero, mul_zero, sub_zero] at hsob
    have hσα : σ ≤ θ - n / p.toReal := by rw [div_eq_mul_inv]; linarith
    exact (fracDiffENorm_le_of_le_of_norm_sub_le (μ := μ) hσα hR g).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH.lt_top)
  have hPQ : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hpq.ne_top hqt).2 hpq
  have hQ : 0 < q.toReal := hP.trans hPQ
  have hPQ' : 0 ≤ q.toReal - p.toReal := sub_nonneg.2 hPQ.le
  set α := θ - n / p.toReal
  have hτθ : (σ * q.toReal - α * (q.toReal - p.toReal)) / p.toReal ≤ θ := by
    rw [div_le_iff₀ hP]
    have e : σ * q.toReal - α * (q.toReal - p.toReal) - θ * p.toReal =
        q.toReal * (σ - n * q.toReal⁻¹ - (θ - n * p.toReal⁻¹)) := by
      simp only [α]
      field_simp
      ring
    nlinarith
  have hτ : fracDiffENorm μ Ω p _ g ≠ ⊤ :=
    ((fracDiffENorm_le_of_le_of_norm_sub_le (μ := μ) hτθ hR g).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgθ.lt_top)).ne
  exact (ENNReal.rpow_lt_top_iff_of_pos hQ).1 ((fracDiffENorm_rpow_le_of_fracDiffENorm_top hg hp0
    hpq.le hqt hH σ).trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hPQ' hH)
      (ENNReal.rpow_lt_top_of_nonneg hP.le hτ)))

/-- **`W^{θ,p}(Ω) ⊂ W^{σ,q}(Ω)` for `0 ≤ σ < θ < 1`, at the level of the Gagliardo seminorm**: let
`Ω` be bounded and measurable with Lipschitz boundary, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and
`σ - n/q < θ - n/p`. Every `g ∈ Lᵖ(Ω; G)` with `[g]_{W^{θ,p}(Ω)} < ∞` has
`[g]_{W^{σ,q}(Ω)} < ∞`. -/
theorem HasLipschitzBoundary.fracDiffENorm_lt_top_of_fracDiffENorm (hL : HasLipschitzBoundary Ω)
    (hb : Bornology.IsBounded Ω) (hΩ : MeasurableSet Ω) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {θ σ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ0 : 0 ≤ σ) (hσθ : σ < θ) (hq1 : 1 ≤ q)
    (hsob : σ - n * q.toReal⁻¹ < θ - n * p.toReal⁻¹) {g : E → G}
    (hg : MemLp g p (μ.restrict Ω)) (hgθ : fracDiffENorm μ Ω p θ g ≠ ⊤) :
    fracDiffENorm μ Ω q σ g < ⊤ := by
  have _ := hθ1
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hgp := hg.eLpNorm_ne_top
  rcases lt_trichotomy q p with hqp | rfl | hpq
  · obtain ⟨C, hC, hle⟩ := exists_fracDiffENorm_le_mul (μ := μ) (G := G) hb
      (zero_lt_one.trans_le hq1).ne' hqp hσθ
    exact (hle g hg.aestronglyMeasurable).trans_lt (by finiteness)
  · exact fracDiffENorm_lt_top_of_le hp1 hp hb.measure_lt_top.ne hσ0 hσθ.le
      hg.aestronglyMeasurable hgθ hgp
  by_cases hθn : n < θ * p.toReal
  · obtain ⟨R, hR⟩ := exists_norm_sub_le_of_isBounded hb
    obtain ⟨C, hC, hle⟩ := hL.exists_fracDiffENorm_top_le (μ := μ) (G := G) hb hp1 hp hθn
    exact fracDiffENorm_lt_top_of_fracDiffENorm_top hR hp1 hpq hsob hg.aestronglyMeasurable hgθ
      ((hle g hg.aestronglyMeasurable).trans_lt (by finiteness)).ne
  have hqt : q ≠ ⊤ := by
    rintro rfl
    simp only [ENNReal.toReal_top, inv_zero, mul_zero, sub_zero] at hsob
    refine hθn ((div_lt_iff₀ (ENNReal.toReal_pos hp0 hp)).1 ?_)
    rw [div_eq_mul_inv]
    linarith
  obtain ⟨q₂, ϑ, hq₂1, hq₂t, hpq₂, hq₂, hϑ0, hϑ1, hrel, hσϑ⟩ :=
    exists_interpolation_exponent hp1 hp hpq hqt hθ0 hσ0 (not_lt.1 hθn) hsob
  obtain ⟨C, hC, hle⟩ := hL.exists_eLpNorm_le_fracDiffENorm μ G hΩ hb hp1 hp hpq₂ (s := θ)
    (by rwa [one_div, one_div])
  exact fracDiffENorm_lt_top_of_fracDiffENorm_ne_top hb hp0 hp hq₂1 hq₂t hϑ0 hϑ1 hrel hσϑ
    hg.aestronglyMeasurable hgθ ((hle g hg).trans_lt (by finiteness)).ne

end SameBand

section Embedding

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}
  {p q : ℝ≥0∞}

/-- The fractional part of `MemWsp.of_hasLipschitzBoundary` in the lower band: if `m < ⌊t⌋`, then
`Dᵐ f ∈ W^{1,a}(Ω) ⊂ W^{θ,a}(Ω)` for suitable `a` and `θ < 1`, hence `[Dᵐ f]_{W^{σ,q}(Ω)} < ∞`. -/
private theorem MemWsp.fracDiffENorm_lt_top_of_lt_floor [Nontrivial E]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) (hq1 : 1 ≤ q) {σ t : ℝ} {m : ℕ} (ht : 0 ≤ t) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlt : m < ⌊t⌋₊) (hsob : m + σ - n * q.toReal⁻¹ < t - n * p.toReal⁻¹) {f : E → F}
    (h : MemWsp μ Ω p t f) : fracDiffENorm μ Ω q σ (weakIteratedFDeriv μ Ω m f) < ⊤ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 finrank_pos
  have hΩc : HasConeCondition (Ω : Set E) := hL.hasConeCondition hb
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  set L₀ := p.toReal⁻¹ - (t - m - 1) / n with hL₀
  set Dg := (t - m - n * p.toReal⁻¹) - (σ - n * q.toReal⁻¹) with hDg
  have hDg0 : 0 < Dg := by linarith
  set γ := min Dg (1 - σ) / 3 with hγ
  have hγ0 : 0 < γ := div_pos (lt_min hDg0 (by linarith)) (by norm_num)
  have hγD : 3 * γ ≤ Dg := by linarith [min_le_left Dg (1 - σ)]
  have hγσ : 3 * γ ≤ 1 - σ := by linarith [min_le_right Dg (1 - σ)]
  set θ := 1 - γ with hθ
  obtain ⟨a, ha1, hat, haL, hle⟩ := ENNReal.exists_le_or_lt_toReal_inv hp1 hp L₀
    (div_pos hγ0 hn)
  have hcondA : ∀ j : ℕ, j ≤ m + 1 → a ≤ p ∨ p.toReal⁻¹ - (t - j) / n < a.toReal⁻¹ :=
    fun j hj ↦ haL.imp_right fun h' ↦ h'.trans_le' <| by
      have hj' : (j : ℝ) ≤ m + 1 := by exact_mod_cast hj
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hn.le) _
  have hgA : MemLp (weakIteratedFDeriv μ Ω m f) a (μ.restrict Ω) :=
    h.memLp_weakIteratedFDeriv_of_hasConeCondition hΩc hb hp1 hp ht hlt.le ha1
      (hcondA m (by omega))
  have hDA : MemLp (weakIteratedFDeriv μ Ω (m + 1) f) a (μ.restrict Ω) :=
    h.memLp_weakIteratedFDeriv_of_hasConeCondition hΩc hb hp1 hp ht hlt ha1
      (hcondA (m + 1) le_rfl)
  have hW : MemWkp μ Ω p 1 (weakIteratedFDeriv μ Ω m f) :=
    h.1.weakIteratedFDeriv_memWkp (by omega)
  have hDg' : MemLp (weakFDeriv μ Ω (weakIteratedFDeriv μ Ω m f)) a (μ.restrict Ω) :=
    h.1.memLp_weakFDeriv_weakIteratedFDeriv hlt hDA
  have hgW : MemWkp μ Ω a 1 (weakIteratedFDeriv μ Ω m f) :=
    memWkp_one_iff.2 ⟨hgA, _, hW.hasWeakFDeriv_weakFDeriv le_rfl, hDg'⟩
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hθfin := hgW.fracDiffENorm_lt_top_of_hasLipschitzBoundary hL hb ha1 hat hθ0.le hθ1
  refine hL.fracDiffENorm_lt_top_of_fracDiffENorm hb hΩm ha1 hat hθ0 hθ1 hσ0.le
    (by linarith) hq1 ?_ hgA hθfin.ne
  -- the Sobolev condition at `(θ, a)`
  have hny := mul_le_mul_of_nonneg_left hle hn.le
  have hnγ : n * (γ / n) = γ := by field_simp
  have hnL : n * L₀ = n * p.toReal⁻¹ - (t - m - 1) := by rw [hL₀]; field_simp
  have hQ0 : 0 ≤ n * q.toReal⁻¹ := by positivity
  rcases max_cases L₀ 0 with h3 | h3 <;> rw [h3.1, mul_add, hnγ] at hny
  · linarith
  · nlinarith

/-- **The Sobolev embedding `W^{t,p}(Ω) ⊂ W^{s,q}(Ω)` on bounded Lipschitz domains**, all real
orders and exponents: let `Ω` be bounded and open with Lipschitz boundary (`n = dim E ≥ 1`),
`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, `0 ≤ s < t` with `s - n/q < t - n/p` (`1/∞ = 0`). Then every
`f ∈ W^{t,p}(Ω; F)` lies in `W^{s,q}(Ω; F)`. -/
theorem MemWsp.of_hasLipschitzBoundary [Nontrivial E] (hL : HasLipschitzBoundary (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hq1 : 1 ≤ q) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hsob : s - n * q.toReal⁻¹ < t - n * p.toReal⁻¹) {f : E → F}
    (h : MemWsp μ Ω p t f) : MemWsp μ Ω q s f := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 finrank_pos
  have ht : 0 ≤ t := by linarith
  have hΩc : HasConeCondition (Ω : Set E) := hL.hasConeCondition hb
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hm : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
  have hmk : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor hst.le
  -- the integer part
  have hcond : ∀ j : ℕ, (j : ℝ) ≤ s → q ≤ p ∨ p.toReal⁻¹ - (t - j) / n < q.toReal⁻¹ :=
    fun j hj ↦ by
    rcases le_or_gt q p with h' | -
    · exact Or.inl h'
    right
    have e : p.toReal⁻¹ - (t - j) / n = (n * p.toReal⁻¹ - (t - j)) / n := by
      field_simp
    rw [e, div_lt_iff₀ hn]
    linarith
  refine ⟨h.memWkp_of_hasConeCondition hΩc hb hp1 hp ht (hm.trans hst.le) hq1
    (hcond _ hm), fun hσ ↦ ?_⟩
  -- the fractional part
  set m := ⌊s⌋₊ with hmdef
  set σ := Int.fract s with hσdef
  have hσm : σ = s - m := by
    rw [hσdef, hmdef, natCast_floor_eq_intCast_floor hs, Int.self_sub_floor]
  have hσ0 : 0 < σ := lt_of_le_of_ne (Int.fract_nonneg s) (Ne.symm hσ)
  have hσ1 : σ < 1 := Int.fract_lt_one s
  rcases hmk.lt_or_eq with hlt | heq
  · exact h.fracDiffENorm_lt_top_of_lt_floor hL hb hp1 hp hq1 ht hσ0 hσ1 hlt (by linarith)
  · -- same band: `⌊s⌋ = ⌊t⌋`
    set θ := Int.fract t with hθdef
    have hθk : θ = t - ⌊t⌋₊ := by
      rw [hθdef, natCast_floor_eq_intCast_floor ht, Int.self_sub_floor]
    have hσθ : σ < θ := by
      rw [hσm, hθk, ← heq]
      linarith
    have hθ0 : 0 < θ := hσ0.trans hσθ
    rw [heq]
    refine hL.fracDiffENorm_lt_top_of_fracDiffENorm hb hΩm hp1 hp hθ0 (Int.fract_lt_one t)
      hσ0.le hσθ hq1 ?_ (h.1.memLp_weakIteratedFDeriv le_rfl) (h.2 hθ0.ne').ne
    rw [hσm, hθk, ← heq]
    linarith

end Embedding

end PDEResLib
