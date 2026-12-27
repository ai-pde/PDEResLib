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

open MeasureTheory Set Module TopologicalSpace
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
  exact ⟨C + C, fun x hx y hy => (norm_sub_le x y).trans (add_le_add (hC x hx) (hC y hy))⟩

section SameBand

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {Ω : Set E} {p q : ℝ≥0∞}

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
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hPi : 0 < p.toReal⁻¹ := inv_pos.2 hP
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨R, hR⟩ := exists_norm_sub_le_of_isBounded hb
  -- `q ≤ p`: Hölder in the exponent
  rcases le_or_gt q p with hqp | hpq
  · rcases hqp.lt_or_eq with hqp | rfl
    · obtain ⟨C, hC, hle⟩ := exists_fracDiffENorm_le_mul (μ := μ) (G := G) hb
        (zero_lt_one.trans_le hq1).ne' hqp hσθ
      exact (hle g hg.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hC.lt_top hgθ.lt_top)
    · exact fracDiffENorm_lt_top_of_le hp1 hp hb.measure_lt_top.ne hσ0 hσθ.le hg.aestronglyMeasurable hgθ hg.eLpNorm_ne_top
  have hMorrey : n < θ * p.toReal → fracDiffENorm μ Ω ⊤ (θ - n / p.toReal) g < ⊤ := fun hθn => by
    obtain ⟨C, hC, hle⟩ := hL.exists_fracDiffENorm_top_le (μ := μ) (G := G) hb hΩ hp1 hp hθ0
      hθ1 hθn
    exact (hle g hg.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2
      ⟨hg.eLpNorm_lt_top, hgθ.lt_top⟩))
  -- `q = ∞`: Morrey
  rcases eq_or_ne q ⊤ with rfl | hqt
  · simp only [ENNReal.toReal_top, inv_zero, mul_zero, sub_zero] at hsob
    have hθn : n < θ * p.toReal := by
      have : n * p.toReal⁻¹ < θ := by linarith
      rwa [← div_eq_mul_inv, div_lt_iff₀ hP] at this
    refine (fracDiffENorm_le_of_le_of_norm_sub_le (μ := μ) (by
      rw [div_eq_mul_inv]; linarith) hR g).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hMorrey hθn))
  have hQ : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hqt
  have hPQ : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp hqt).2 hpq
  by_cases hθn : n < θ * p.toReal
  · -- Hölder leg
    set α := θ - n / p.toReal
    have hH := hMorrey hθn
    have h := fracDiffENorm_rpow_le_of_fracDiffENorm_top (μ := μ) (Ω := Ω) (g := g) hg.aestronglyMeasurable hp0
      hpq.le hqt hH.ne σ
    set τ := (σ * q.toReal - α * (q.toReal - p.toReal)) / p.toReal
    have hτθ : τ ≤ θ := by
      rw [div_le_iff₀ hP]
      have e : σ * q.toReal - α * (q.toReal - p.toReal) - θ * p.toReal =
          q.toReal * (σ - n * q.toReal⁻¹ - (θ - n * p.toReal⁻¹)) := by
        simp only [α]
        field_simp
        ring
      nlinarith
    have hτ : fracDiffENorm μ Ω p τ g < ⊤ :=
      (fracDiffENorm_le_of_le_of_norm_sub_le (μ := μ) hτθ hR g).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgθ.lt_top)
    have hfin := h.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
      (by linarith) hH.ne) (ENNReal.rpow_lt_top_of_nonneg hP.le hτ.ne))
    exact (ENNReal.rpow_lt_top_iff_of_pos hQ).1 hfin
  · -- `L^{q₂}` leg
    rw [not_lt] at hθn
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (mul_pos hθ0 hP) hθn
    set ι := p.toReal⁻¹ - θ / n
    set D := θ - n * p.toReal⁻¹ + n * q.toReal⁻¹ - σ
    have hD : 0 < D := by simp only [D]; linarith
    have hι0 : 0 ≤ ι := by
      simp only [ι]
      rw [sub_nonneg, div_le_iff₀ hnpos]
      calc θ = θ * p.toReal * p.toReal⁻¹ := by field_simp
        _ ≤ n * p.toReal⁻¹ := by gcongr
        _ = _ := by ring
    have hιq : ι < q.toReal⁻¹ := by
      have : n * ι < n * q.toReal⁻¹ := by
        simp only [ι, D] at hD ⊢
        rw [mul_sub, mul_div_cancel₀ _ hnpos.ne']
        linarith
      exact lt_of_mul_lt_mul_left this hnpos.le
    set c := 1 / (2 * (1 + D))
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hDc : D * c < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    set η := θ * D / n * c
    have hη : 0 < η := by positivity
    have hηθ : η < θ / n := by
      have e : η = θ / n * (D * c) := by simp only [η]; ring
      rw [e]
      exact mul_lt_of_lt_one_right (by positivity) hDc
    have hηD : η ≤ D / (2 * n) := by
      have e : η = D / n * (θ * c) := by simp only [η]; ring
      have : θ * c ≤ 1 / 2 := by nlinarith
      rw [e, show D / (2 * n) = D / n * (1 / 2) by ring]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hηc : η * (θ - σ) < θ * D / n := by
      have h1 : η * (θ - σ) ≤ η := mul_le_of_le_one_right hη.le (by linarith)
      have h2 : η < θ * D / n := mul_lt_of_lt_one_right (by positivity) (by linarith)
      linarith
    set x := ι + η
    have hx0 : 0 < x := by positivity
    have hxp : x ≤ p.toReal⁻¹ := by
      simp only [x, ι]; linarith
    have hxq : x < q.toReal⁻¹ := by
      have : D / (2 * n) < D / n + σ / n := by
        have : D / (2 * n) < D / n := by
          rw [div_lt_div_iff₀ (by positivity) hnpos]; nlinarith
        have : 0 ≤ σ / n := by positivity
        linarith
      have e : q.toReal⁻¹ - ι = D / n + σ / n := by
        simp only [ι, D]; field_simp; ring
      simp only [x]; linarith
    set q₂ := (ENNReal.ofReal x)⁻¹
    have hq₂x : q₂.toReal⁻¹ = x := ENNReal.toReal_inv_inv_ofReal hx0.le
    have hPi1 : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp hp1)
    have hq₂1 : 1 ≤ q₂ := ENNReal.one_le_inv_ofReal (hxp.trans hPi1)
    have hq₂t : q₂ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx0).ne'
    have hpq₂ : p ≤ q₂ := (ENNReal.le_iff_toReal_inv_le hp1 hq₂1).2 (hq₂x ▸ hxp)
    have hg₂ : eLpNorm g q₂ (μ.restrict Ω) ≠ ⊤ := by
      obtain ⟨C, hC, hle⟩ := hL.exists_eLpNorm_le_fracDiffENorm μ G hΩ hb hp1 hp hpq₂ (s := θ)
        (by rw [one_div, one_div, hq₂x]; simp only [x, ι]; linarith)
      exact ((hle g hg).trans_lt (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.2
        ⟨hg.eLpNorm_lt_top, hgθ.lt_top⟩))).ne
    set ϑ := (q.toReal⁻¹ - x) / (p.toReal⁻¹ - x)
    have hden : 0 < p.toReal⁻¹ - x := by
      have : q.toReal⁻¹ < p.toReal⁻¹ := inv_strictAnti₀ hP hPQ
      linarith
    have hϑ0 : 0 < ϑ := div_pos (by linarith) hden
    have hϑ1 : ϑ < 1 := by
      rw [div_lt_one hden]
      exact sub_lt_sub_right (inv_strictAnti₀ hP hPQ) _
    have hϑmul : ϑ * (p.toReal⁻¹ - x) = q.toReal⁻¹ - x := div_mul_cancel₀ _ hden.ne'
    have hrel : q.toReal⁻¹ = ϑ * p.toReal⁻¹ + (1 - ϑ) * q₂.toReal⁻¹ := by
      rw [hq₂x]
      linear_combination -hϑmul
    have hσϑ : σ < ϑ * θ := by
      have e1 : p.toReal⁻¹ - x = θ / n - η := by simp only [x, ι]; ring
      have e2 : q.toReal⁻¹ - x = D / n + σ / n - η := by
        have : q.toReal⁻¹ - ι = D / n + σ / n := by
          simp only [ι, D]; field_simp; ring
        simp only [x]; linarith
      have key : σ * (p.toReal⁻¹ - x) < ϑ * θ * (p.toReal⁻¹ - x) := by
        rw [mul_right_comm, hϑmul, e1, e2]
        have : σ * (θ / n - η) - (D / n + σ / n - η) * θ = η * (θ - σ) - θ * D / n := by ring
        linarith
      exact lt_of_mul_lt_mul_right key hden.le
    exact fracDiffENorm_lt_top_of_fracDiffENorm_ne_top hb hp0 hp hq₂1 hq₂t hϑ0 hϑ1 hrel hσϑ hg.aestronglyMeasurable hgθ
        hg₂

end SameBand

section Embedding

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}
  {p q : ℝ≥0∞}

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
  have hP0 : 0 ≤ p.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hQ0 : 0 ≤ q.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  -- the integer part
  have hcond : ∀ j : ℕ, (j : ℝ) ≤ s → q ≤ p ∨ p.toReal⁻¹ - (t - j) / n < q.toReal⁻¹ :=
    fun j hj => by
    rcases le_or_gt q p with h' | -
    · exact Or.inl h'
    right
    have e : p.toReal⁻¹ - (t - j) / n = (n * p.toReal⁻¹ - (t - j)) / n := by
      field_simp
    rw [e, div_lt_iff₀ hn]
    linarith
  refine ⟨h.memWkp_of_hasConeCondition hΩc hb hp1 hp ht (hm.trans hst.le) hq1
    (hcond _ hm), fun hσ => ?_⟩
  -- the fractional part
  set m := ⌊s⌋₊ with hmdef
  set σ := Int.fract s with hσdef
  have hσm : σ = s - m := by
    rw [hσdef, hmdef, natCast_floor_eq_intCast_floor hs, Int.self_sub_floor]
  have hσ0 : 0 < σ := lt_of_le_of_ne (Int.fract_nonneg s) (Ne.symm hσ)
  have hσ1 : σ < 1 := Int.fract_lt_one s
  rcases hmk.lt_or_eq with hlt | heq
  · -- lower band: `D^m f ∈ W^{1,a}(Ω) ⊂ W^{θ,a}(Ω)`
    set L₀ := p.toReal⁻¹ - (t - m - 1) / n with hL₀
    set Dg := (t - m - n * p.toReal⁻¹) - (σ - n * q.toReal⁻¹) with hDg
    have hDg0 : 0 < Dg := by rw [hDg, hσm]; linarith
    set γ := min Dg (1 - σ) / 3 with hγ
    have hγ0 : 0 < γ := by rw [hγ]; exact div_pos (lt_min hDg0 (by linarith)) (by norm_num)
    have hγD : 3 * γ ≤ Dg := by rw [hγ]; linarith [min_le_left Dg (1 - σ)]
    have hγσ : 3 * γ ≤ 1 - σ := by rw [hγ]; linarith [min_le_right Dg (1 - σ)]
    set θ := 1 - γ with hθ
    set y := max L₀ 0 + γ / n with hy
    set x := min p.toReal⁻¹ y with hx
    have hPpos : 0 < p.toReal⁻¹ :=
      inv_pos.2 (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp)
    have hx0 : 0 < x := lt_min hPpos (by rw [hy]; positivity)
    have hPi1 : p.toReal⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp hp1)
    set a := (ENNReal.ofReal x)⁻¹
    have hax : a.toReal⁻¹ = x := ENNReal.toReal_inv_inv_ofReal hx0.le
    have ha1 : 1 ≤ a := ENNReal.one_le_inv_ofReal ((min_le_left _ _).trans hPi1)
    have hat : a ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx0).ne'
    have hcondA : ∀ j : ℕ, j ≤ m + 1 → a ≤ p ∨ p.toReal⁻¹ - (t - j) / n < a.toReal⁻¹ :=
      fun j hj => by
      by_cases hyp : y ≤ p.toReal⁻¹
      · right
        rw [hax, hx, min_eq_right hyp, hy]
        have hj' : (j : ℝ) ≤ m + 1 := by exact_mod_cast hj
        have : (t - (m + 1)) / n ≤ (t - j) / n :=
          div_le_div_of_nonneg_right (by linarith) hn.le
        have : L₀ ≤ max L₀ 0 := le_max_left _ _
        have : 0 < γ / n := by positivity
        rw [hL₀] at *
        have e : (t - m - 1) / n = (t - (m + 1)) / n := by ring
        linarith
      · left
        refine (ENNReal.le_iff_toReal_inv_le ha1 hp1).2 ?_
        rw [hax, hx, min_eq_left (le_of_not_ge hyp)]
    have hgA : MemLp (weakIteratedFDeriv μ Ω m f) a (μ.restrict Ω) :=
      h.memLp_weakIteratedFDeriv_of_hasConeCondition hΩc hb hp1 hp ht hmk ha1
        (hcondA m (by omega))
    have hDA : MemLp (weakIteratedFDeriv μ Ω (m + 1) f) a (μ.restrict Ω) :=
      h.memLp_weakIteratedFDeriv_of_hasConeCondition hΩc hb hp1 hp ht hlt ha1
        (hcondA (m + 1) le_rfl)
    have hW : MemWkp μ Ω p 1 (weakIteratedFDeriv μ Ω m f) :=
      h.1.weakIteratedFDeriv_memWkp (by omega)
    have hDg' : MemLp (weakFDeriv μ Ω (weakIteratedFDeriv μ Ω m f)) a (μ.restrict Ω) :=
      (hDA.congr_norm ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E)
        F).continuous.comp_aestronglyMeasurable hDA.aestronglyMeasurable) (Filter.Eventually.of_forall fun x =>
        (LinearIsometryEquiv.norm_map _ _).symm)).ae_eq
        (h.1.hasWeakFDeriv_weakIteratedFDeriv hlt).weakFDeriv_ae_eq.symm
    have hgW : MemWkp μ Ω a 1 (weakIteratedFDeriv μ Ω m f) :=
      memWkp_one_iff.2 ⟨hgA, _, hW.hasWeakFDeriv_weakFDeriv le_rfl, hDg'⟩
    have hθ0 : 0 < θ := by rw [hθ]; linarith
    have hθ1 : θ < 1 := by rw [hθ]; linarith
    have hθfin := hgW.fracDiffENorm_lt_top_of_hasLipschitzBoundary hL hb ha1 hat hθ0.le hθ1
    refine hL.fracDiffENorm_lt_top_of_fracDiffENorm hb hΩm ha1 hat hθ0 hθ1 hσ0.le
      (by rw [hθ]; linarith) hq1 ?_ hgA hθfin.ne
    -- the Sobolev condition at `(θ, a)`
    have hxy : x ≤ y := min_le_right _ _
    have hny : n * a.toReal⁻¹ ≤ n * y := by rw [hax]; exact mul_le_mul_of_nonneg_left hxy hn.le
    have hnγ : n * (γ / n) = γ := by field_simp
    rcases le_total L₀ 0 with hL0 | hL0
    · rw [hy, max_eq_right hL0, zero_add, hnγ] at hny
      rw [hθ]
      nlinarith
    · rw [hy, max_eq_left hL0, mul_add, hnγ, hL₀, mul_sub, mul_div_cancel₀ _ hn.ne'] at hny
      rw [hθ, hDg] at *
      rw [hσm] at hγD
      linarith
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
