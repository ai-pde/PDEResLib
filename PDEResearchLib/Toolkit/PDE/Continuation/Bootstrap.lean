import PDEResearchLib.Toolkit.PDE.Continuation.UniformStep

/-!
# Small-data global existence: energy steps and the bootstrap

The quantitative continuation theorems. A state `x : X` has an energy `E x`, a trajectory value
`v : Y` has an energy `e v` and a dissipation density `D v`, all in `ℝ≥0∞`. `D` may be `⊤` off
the dissipation space, and the dissipation is the lower integral `∫⁻ D (u t)`, which is additive
under concatenation for any function (no integrability side conditions). Almost-everywhere
measurability of `D ∘ u` is carried along, so the conclusions are honest Lebesgue integrals.

* `SegmentBound E e D δ κ a b u y`: the bootstrap regime on `[a, b]`.
* `HasUniformLocalExistence`: local existence with a lifespan `τ` uniform on the admissible
  states of energy at most `ε`, from every initial time, and with a margin: the local segments
  stay in a prescribed regime.
* `HasAprioriEstimate`: the a priori estimate from the initial time `0` under the bootstrap
  assumption, with an energy constant `C₁`, a dissipation constant `C₂` and a decay profile `g`.

## Main results

* `IsSegmentFamily.exists_global_of_dissipative_steps` (**Theorem B**): if every local segment
  from the sublevel set `{E ≤ η}` does not increase the energy and pays for its dissipation,
  `E y + c ∫ D ≤ E x`, every admissible state of energy at most `η` has a global trajectory with
  `e ≤ E x` and `c ∫₀^∞ D ≤ E x`.
* `IsSegmentFamily.exists_global_of_bootstrap` (**Theorem C**): local existence with margin and an
  a priori estimate from time `0` under the bootstrap assumption give a global trajectory with
  `e (u t) ≤ g t · C₁ E x` and `∫₀^∞ D ≤ C₂ E x`, under explicit smallness conditions on `E x`.
* `IsSegmentFamily.exists_global_of_closed_estimate`: the case of an estimate valid without
  smallness (`δ = κ = ⊤`).
* `IsSegmentFamily.exists_pos_forall_global_of_bootstrap`: the packaged form with the explicit
  threshold `ε = min (min εL εA) (min (εL / C₁) (min (δ / C₁) (κ / 2 / C₂)))`.

## Implementation notes

The estimate in Theorem C is applied to the *concatenated* segment from time `0`, not to each
local piece: a per-piece estimate with `C₁ > 1` would compound as `C₁ⁿ`. Theorem B is the case
`C₁ = 1`, where per-piece estimates from any initial time suffice.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS 106 (2006), §1.3
  (the bootstrap principle).
* Y. Guo, *The Vlasov–Poisson–Boltzmann system near Maxwellians*, CPAM 55 (2002); R. Alexandre,
  Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, J. Funct. Anal. 262 (2012), §6 (the continuation
  argument for the energy method).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PDEResLib

variable {X Y : Type*}

section Definitions

variable (E : X → ℝ≥0∞) (e D : Y → ℝ≥0∞)

/-- The **bootstrap regime** `(δ, κ)` on `[a, b]`: the trajectory energy is at most `δ` almost
everywhere, the final state has energy at most `δ`, and the dissipation is almost-everywhere
measurable with lower integral at most `κ` (`κ = ⊤`: no dissipation budget). -/
def SegmentBound (δ κ : ℝ≥0∞) (a b : ℝ) (u : ℝ → Y) (y : X) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioo a b), e (u t) ≤ δ) ∧ E y ≤ δ ∧
    AEMeasurable (fun t => D (u t)) (volume.restrict (Ioo a b)) ∧
    ∫⁻ t in Ioo a b, D (u t) ≤ κ

/-- **Uniform local existence with margin**: from every time `a ≥ 0`, every admissible state of
energy at most `ε` starts a segment of length at least `τ` that ends in `I` and stays in the
regime `(δ, κ)`. -/
def HasUniformLocalExistence (P : ℝ → ℝ → X → (ℝ → Y) → X → Prop) (I : Set X) (ε : ℝ≥0∞)
    (τ : ℝ) (δ κ : ℝ≥0∞) : Prop :=
  ∀ a, 0 ≤ a → ∀ x ∈ I, E x ≤ ε → ∃ b, a + τ ≤ b ∧ ∃ u y, y ∈ I ∧ P a b x u y ∧
    SegmentBound E e D δ κ a b u y

/-- **A priori estimate from the initial time under the bootstrap assumption `(δ, κ)`**: every
segment from time `0` of an admissible state of energy at most `ε` that stays in the regime
satisfies `e (u t) ≤ g t · C₁ E x` almost everywhere, `E y ≤ C₁ E x` and `∫ D ≤ C₂ E x`. -/
def HasAprioriEstimate (P : ℝ → ℝ → X → (ℝ → Y) → X → Prop) (I : Set X) (ε δ κ : ℝ≥0∞)
    (C₁ C₂ : ℝ≥0) (g : ℝ → ℝ≥0∞) : Prop :=
  ∀ ⦃b : ℝ⦄ ⦃x : X⦄ ⦃u : ℝ → Y⦄ ⦃y : X⦄, 0 < b → x ∈ I → E x ≤ ε → P 0 b x u y →
    SegmentBound E e D δ κ 0 b u y →
    (∀ᵐ t ∂volume.restrict (Ioo 0 b), e (u t) ≤ g t * (C₁ * E x)) ∧ E y ≤ C₁ * E x ∧
      ∫⁻ t in Ioo 0 b, D (u t) ≤ C₂ * E x

end Definitions

variable {E : X → ℝ≥0∞} {e D : Y → ℝ≥0∞}

namespace SegmentBound

variable {δ κ δ' κ' : ℝ≥0∞} {a b c : ℝ} {u v : ℝ → Y} {y z : X}

/-- The regime is monotone in its bounds. -/
theorem mono (h : SegmentBound E e D δ κ a b u y) (hδ : δ ≤ δ') (hκ : κ ≤ κ') :
    SegmentBound E e D δ' κ' a b u y :=
  ⟨h.1.mono fun _ ht => ht.trans hδ, h.2.1.trans hδ, h.2.2.1, h.2.2.2.trans hκ⟩

/-- The regime depends only on the trajectory on `(a, b)`. -/
theorem congr (h : SegmentBound E e D δ κ a b u y) (huv : EqOn u v (Icc a b)) :
    SegmentBound E e D δ κ a b v y := by
  have hIoo : ∀ t ∈ Ioo a b, u t = v t := fun t ht => huv (Ioo_subset_Icc_self ht)
  refine ⟨?_, h.2.1, h.2.2.1.congr ?_, ?_⟩
  · filter_upwards [h.1, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rwa [← hIoo t htI]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hIoo t ht]
  · have hI : ∫⁻ t in Ioo a b, D (u t) = ∫⁻ t in Ioo a b, D (v t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hIoo t ht]
    exact hI ▸ h.2.2.2

/-- **Gluing the regime.** A trajectory on `(a, b)` with energy at most `δ`, measurable
dissipation of integral at most `κ₁`, followed by a segment in the regime `(δ, κ₂)`, is in the
regime `(δ, κ₁ + κ₂)` on `[a, c]`. -/
theorem piecewise {κ₁ κ₂ : ℝ≥0∞} (hab : a ≤ b) (hbc : b ≤ c)
    (he : ∀ᵐ t ∂volume.restrict (Ioo a b), e (u t) ≤ δ)
    (hm : AEMeasurable (fun t => D (u t)) (volume.restrict (Ioo a b)))
    (hD : ∫⁻ t in Ioo a b, D (u t) ≤ κ₁) (h : SegmentBound E e D δ κ₂ b c v z) :
    SegmentBound E e D δ (κ₁ + κ₂) a c ((Iic b).piecewise u v) z := by
  have hl : ∀ t ∈ Ioo a b, (Iic b).piecewise u v t = u t := fun t ht =>
    piecewise_eq_of_mem _ _ _ (mem_Iic.2 ht.2.le)
  have hr : ∀ t ∈ Ioo b c, (Iic b).piecewise u v t = v t := fun t ht =>
    piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 ht.1)
  refine ⟨?_, h.2.1, ?_, ?_⟩
  · rw [ae_restrict_Ioo_iff_of_le hab hbc]
    constructor
    · filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t ht htI
      rwa [hl t htI]
    · filter_upwards [h.1, ae_restrict_mem measurableSet_Ioo] with t ht htI
      rwa [hr t htI]
  · rw [aemeasurable_restrict_Ioo_iff_of_le hab hbc]
    refine ⟨hm.congr ?_, h.2.2.1.congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hl t ht]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hr t ht]
  · have hIl : ∫⁻ t in Ioo a b, D ((Iic b).piecewise u v t) = ∫⁻ t in Ioo a b, D (u t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hl t ht]
    have hIr : ∫⁻ t in Ioo b c, D ((Iic b).piecewise u v t) = ∫⁻ t in Ioo b c, D (v t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hr t ht]
    rw [setLIntegral_Ioo_eq_add _ hab hbc, hIl, hIr]
    exact add_le_add hD h.2.2.2

end SegmentBound

variable {P : ℝ → ℝ → X → (ℝ → Y) → X → Prop} {I : Set X}

/-- **Theorem B: continuation by dissipative steps.** Suppose that from every time `a ≥ 0`, every
admissible state `x` with `E x ≤ η` starts a segment of length at least `τ > 0` ending in `I`,
along which `e ≤ E x` almost everywhere, with measurable dissipation and the energy–dissipation
inequality `E y + c ∫ D ≤ E x`. Then every admissible `x` with `E x ≤ η` starts a global
trajectory: segments from time `0` reach every horizon, `e (u t) ≤ E x` almost everywhere on
`(0, ∞)`, and `c ∫₀^∞ D ≤ E x`. -/
theorem IsSegmentFamily.exists_global_of_dissipative_steps (hP : IsSegmentFamily P)
    {η : ℝ≥0∞} {c : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (hstep : ∀ a, 0 ≤ a → ∀ x ∈ I, E x ≤ η → ∃ b, a + τ ≤ b ∧ ∃ u y, y ∈ I ∧ P a b x u y ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), e (u t) ≤ E x) ∧
      AEMeasurable (fun t => D (u t)) (volume.restrict (Ioo a b)) ∧
      E y + c * ∫⁻ t in Ioo a b, D (u t) ≤ E x)
    {x : X} (hx : x ∈ I) (hxη : E x ≤ η) :
    ∃ u : ℝ → Y, (∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y ∧ E y ≤ E x) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), e (u t) ≤ E x) ∧
      AEMeasurable (fun t => D (u t)) (volume.restrict (Ioi 0)) ∧
      c * ∫⁻ t in Ioi 0, D (u t) ≤ E x := by
  -- the family of dissipative segments
  let Q : ℝ → ℝ → X → (ℝ → Y) → X → Prop := fun a b x u y => P a b x u y ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b), e (u t) ≤ E x) ∧
    AEMeasurable (fun t => D (u t)) (volume.restrict (Ioo a b)) ∧
    E y + c * ∫⁻ t in Ioo a b, D (u t) ≤ E x
  have hQ : IsSegmentFamily Q := by
    refine ⟨fun a b x y u v h huv => ?_, fun a b c' x y z u v hab hbc h₁ h₂ => ?_⟩
    · obtain ⟨hB, -, hm, -⟩ := (show SegmentBound E e D (E x) ⊤ a b u y from
        ⟨h.2.1, le_self_add.trans h.2.2.2, h.2.2.1, le_top⟩).congr huv
      refine ⟨hP.congr h.1 huv, hB, hm, ?_⟩
      have hI : ∫⁻ t in Ioo a b, D (u t) = ∫⁻ t in Ioo a b, D (v t) :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
          rw [huv (Ioo_subset_Icc_self ht)]
      exact hI ▸ h.2.2.2
    · have hy : E y ≤ E x := le_self_add.trans h₁.2.2.2
      have hreg := SegmentBound.piecewise (E := E) (κ₁ := ⊤) hab.le hbc.le h₁.2.1 h₁.2.2.1 le_top
        (show SegmentBound E e D (E x) ⊤ b c' v z from
          ⟨h₂.2.1.mono fun _ ht => ht.trans hy, (le_self_add.trans h₂.2.2.2).trans hy,
            h₂.2.2.1, le_top⟩)
      refine ⟨hP.glue hab hbc h₁.1 h₂.1, hreg.1, hreg.2.2.1, ?_⟩
      have hIl : ∫⁻ t in Ioo a b, D ((Iic b).piecewise u v t) = ∫⁻ t in Ioo a b, D (u t) :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
          rw [piecewise_eq_of_mem _ _ _ (mem_Iic.2 ht.2.le)]
      have hIr : ∫⁻ t in Ioo b c', D ((Iic b).piecewise u v t) = ∫⁻ t in Ioo b c', D (v t) :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
          rw [piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 ht.1)]
      rw [setLIntegral_Ioo_eq_add _ hab.le hbc.le, hIl, hIr]
      calc E z + c * ((∫⁻ t in Ioo a b, D (u t)) + ∫⁻ t in Ioo b c', D (v t))
          = (E z + c * ∫⁻ t in Ioo b c', D (v t)) + c * ∫⁻ t in Ioo a b, D (u t) := by
            rw [mul_add, add_comm (c * _ : ℝ≥0∞), add_assoc]
        _ ≤ E y + c * ∫⁻ t in Ioo a b, D (u t) := by gcongr; exact h₂.2.2.2
        _ ≤ E x := h₁.2.2.2
  obtain ⟨u, hu⟩ := hQ.exists_forall_of_uniformStep (I := {y | y ∈ I ∧ E y ≤ η}) hτ
    (fun a ha y hy => by
      obtain ⟨b, hb, u, z, hz, h⟩ := hstep a ha y hy.1 hy.2
      exact ⟨b, hb, u, z, h, hz, (le_self_add.trans h.2.2.2).trans hy.2⟩) ⟨hx, hxη⟩
  refine ⟨u, fun T => ?_, ae_restrict_Ioi_of_forall_exists_le fun T => ?_,
    aemeasurable_restrict_Ioi_of_forall_exists_le fun T => ?_, ?_⟩
  · obtain ⟨b, hT, y, hy, h⟩ := hu T
    exact ⟨b, hT, y, hy.1, h.1, le_self_add.trans h.2.2.2⟩
  · obtain ⟨b, hT, y, -, h⟩ := hu T
    exact ⟨b, hT, h.2.1⟩
  · obtain ⟨b, hT, y, -, h⟩ := hu T
    exact ⟨b, hT, h.2.2.1⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_Ioi_le_of_forall_exists_le fun T => ?_
    obtain ⟨b, hT, y, -, h⟩ := hu T
    refine ⟨b, hT, ?_⟩
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact le_add_self.trans h.2.2.2

/-- **Theorem C: small-data global existence by the bootstrap.** Assume local existence with
margin in the regime `(δ, κL)` for admissible states of energy at most `εL`, and the a priori
estimate from time `0` under the bootstrap assumption `(δ, κ)` with constants `C₁`, `C₂` and a
decay profile `g ≤ 1`. If the admissible state `x` satisfies the smallness conditions
`E x ≤ εL`, `E x ≤ εA`, `C₁ E x ≤ εL` (restart), `C₁ E x ≤ δ` (bootstrap) and
`C₂ E x + κL ≤ κ` (dissipation budget), then `x` starts a global trajectory: segments from time
`0` reach every horizon and end in `I` with `E y ≤ C₁ E x`, `e (u t) ≤ g t · C₁ E x` almost
everywhere on `(0, ∞)`, and `∫₀^∞ D ≤ C₂ E x`. -/
theorem IsSegmentFamily.exists_global_of_bootstrap (hP : IsSegmentFamily P)
    {εL εA δ κ κL : ℝ≥0∞} {C₁ C₂ : ℝ≥0} {g : ℝ → ℝ≥0∞} {τ : ℝ} (hτ : 0 < τ)
    (hloc : HasUniformLocalExistence E e D P I εL τ δ κL)
    (hest : HasAprioriEstimate E e D P I εA δ κ C₁ C₂ g) (hg : ∀ t, g t ≤ 1)
    {x : X} (hx : x ∈ I) (hxL : E x ≤ εL) (hxA : E x ≤ εA)
    (h_restart : C₁ * E x ≤ εL) (h_sup : C₁ * E x ≤ δ) (h_diss : C₂ * E x + κL ≤ κ) :
    ∃ u : ℝ → Y, (∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y ∧ E y ≤ C₁ * E x) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), e (u t) ≤ g t * (C₁ * E x)) ∧
      AEMeasurable (fun t => D (u t)) (volume.restrict (Ioi 0)) ∧
      ∫⁻ t in Ioi 0, D (u t) ≤ C₂ * E x := by
  let S : ℝ → (ℝ → Y) → X → Prop := fun b u y =>
    0 < b ∧ y ∈ I ∧ P 0 b x u y ∧ SegmentBound E e D δ κ 0 b u y
  have hκL : κL ≤ κ := le_add_self.trans h_diss
  obtain ⟨u, hu⟩ := exists_forall_exists_le_of_extend (S := S) hτ
    (fun _ _ _ _ h huv => ⟨h.1, h.2.1, hP.congr h.2.2.1 huv, h.2.2.2.congr huv⟩)
    (by
      obtain ⟨b, hb, u, y, hy, h, hB⟩ := hloc 0 le_rfl x hx hxL
      exact ⟨b, by linarith, u, y, by linarith, hy, h, hB.mono le_rfl hκL⟩)
    (by
      intro b u y _ h
      obtain ⟨hae, hy, hdiss⟩ := hest h.1 hx hxA h.2.2.1 h.2.2.2
      obtain ⟨b', hb', v, z, hz, h', hB'⟩ := hloc b h.1.le y h.2.1 (hy.trans h_restart)
      have hreg := SegmentBound.piecewise h.1.le (by linarith)
        (hae.mono fun t ht => (ht.trans (mul_le_of_le_one_left (by positivity) (hg t))).trans h_sup)
        h.2.2.2.2.2.1 hdiss hB'
      exact ⟨b', hb', _, z, ⟨by linarith [h.1], hz, hP.glue h.1 (by linarith) h.2.2.1 h',
        hreg.mono le_rfl h_diss⟩, fun t ht => piecewise_eq_of_mem _ _ _ (mem_Iic.2 ht.2)⟩)
  have hbounds (T : ℝ) : ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y ∧ SegmentBound E e D δ κ 0 b u y ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 b), e (u t) ≤ g t * (C₁ * E x)) ∧ E y ≤ C₁ * E x ∧
      ∫⁻ t in Ioo 0 b, D (u t) ≤ C₂ * E x := by
    obtain ⟨b, hT, y, h⟩ := hu T
    exact ⟨b, hT, y, h.2.1, h.2.2.1, h.2.2.2, hest h.1 hx hxA h.2.2.1 h.2.2.2⟩
  refine ⟨u, fun T => ?_, ae_restrict_Ioi_of_forall_exists_le fun T => ?_,
    aemeasurable_restrict_Ioi_of_forall_exists_le fun T => ?_,
    setLIntegral_Ioi_le_of_forall_exists_le fun T => ?_⟩ <;>
  obtain ⟨b, hT, y, hy, h, hB, hae, hE, hD⟩ := hbounds T
  exacts [⟨b, hT, y, hy, h, hE⟩, ⟨b, hT, hae⟩, ⟨b, hT, hB.2.2.1⟩, ⟨b, hT, hD⟩]

/-- **Closed a priori estimate.** When the estimate holds without any smallness assumption
(`δ = κ = ⊤`), the only condition left is the restart condition `C₁ E x ≤ εL`. -/
theorem IsSegmentFamily.exists_global_of_closed_estimate (hP : IsSegmentFamily P)
    {εL εA : ℝ≥0∞} {C₁ C₂ : ℝ≥0} {g : ℝ → ℝ≥0∞} {τ : ℝ} (hτ : 0 < τ)
    (hloc : HasUniformLocalExistence E e D P I εL τ ⊤ ⊤)
    (hest : HasAprioriEstimate E e D P I εA ⊤ ⊤ C₁ C₂ g) (hg : ∀ t, g t ≤ 1)
    {x : X} (hx : x ∈ I) (hxL : E x ≤ εL) (hxA : E x ≤ εA) (h_restart : C₁ * E x ≤ εL) :
    ∃ u : ℝ → Y, (∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y ∧ E y ≤ C₁ * E x) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), e (u t) ≤ g t * (C₁ * E x)) ∧
      AEMeasurable (fun t => D (u t)) (volume.restrict (Ioi 0)) ∧
      ∫⁻ t in Ioi 0, D (u t) ≤ C₂ * E x :=
  hP.exists_global_of_bootstrap hτ hloc hest hg hx hxL hxA h_restart le_top le_top

/-- **Theorem C, packaged with an explicit threshold.** If the a priori estimate holds in the
regime `(δ, κ)` with `δ, κ, εA > 0`, and local existence with margin holds in the regime
`(δ, κ / 2)` with threshold `εL > 0`, then every admissible state with `E x ≤ ε`,
`ε = min (min εL εA) (min (εL / C₁) (min (δ / C₁) (κ / 2 / C₂)))`, starts a global trajectory
with the bounds of Theorem C. (In applications local existence with margin holds in every
regime, and `εL` is its threshold for `(δ, κ / 2)`.) -/
theorem IsSegmentFamily.exists_pos_forall_global_of_bootstrap (hP : IsSegmentFamily P)
    {εA δ κ : ℝ≥0∞} {C₁ C₂ : ℝ≥0} {g : ℝ → ℝ≥0∞}
    (hloc : ∃ εL > 0, ∃ τ > (0 : ℝ), HasUniformLocalExistence E e D P I εL τ δ (κ / 2))
    (hest : HasAprioriEstimate E e D P I εA δ κ C₁ C₂ g) (hεA : 0 < εA) (hδ : 0 < δ)
    (hκ : 0 < κ) (hg : ∀ t, g t ≤ 1) :
    ∃ ε > 0, ∀ x ∈ I, E x ≤ ε →
      ∃ u : ℝ → Y, (∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y ∧ E y ≤ C₁ * E x) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 0), e (u t) ≤ g t * (C₁ * E x)) ∧
        AEMeasurable (fun t => D (u t)) (volume.restrict (Ioi 0)) ∧
        ∫⁻ t in Ioi 0, D (u t) ≤ C₂ * E x := by
  have hκ2 : 0 < κ / 2 := ENNReal.half_pos hκ.ne'
  obtain ⟨εL, hεL, τ, hτ, hL⟩ := hloc
  refine ⟨min (min εL εA) (min (εL / C₁) (min (δ / C₁) (κ / 2 / C₂))),
    lt_min (lt_min hεL hεA) (lt_min (ENNReal.div_pos hεL.ne' ENNReal.coe_ne_top)
      (lt_min (ENNReal.div_pos hδ.ne' ENNReal.coe_ne_top)
        (ENNReal.div_pos hκ2.ne' ENNReal.coe_ne_top))), fun x hx hxε => ?_⟩
  have h₁ : E x ≤ min εL εA := hxε.trans (min_le_left _ _)
  have h₂ : E x ≤ εL / C₁ := hxε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : E x ≤ δ / C₁ :=
    hxε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₄ : E x ≤ κ / 2 / C₂ :=
    hxε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine hP.exists_global_of_bootstrap hτ hL hest hg hx (h₁.trans (min_le_left _ _))
    (h₁.trans (min_le_right _ _)) ?_ ?_ ?_
  · exact (mul_le_mul' le_rfl h₂).trans ENNReal.mul_div_le
  · exact (mul_le_mul' le_rfl h₃).trans ENNReal.mul_div_le
  · calc (C₂ : ℝ≥0∞) * E x + κ / 2 ≤ κ / 2 + κ / 2 := by
          gcongr
          exact (mul_le_mul' le_rfl h₄).trans ENNReal.mul_div_le
      _ = κ := ENNReal.add_halves κ

end PDEResLib
