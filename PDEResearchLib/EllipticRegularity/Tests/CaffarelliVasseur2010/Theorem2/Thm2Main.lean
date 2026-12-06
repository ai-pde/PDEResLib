import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2Holder

/-!
# Theorem 2, helpers: assembly

* `LocalEnergyDrift.congr` — the inequalities only see `θ(t)`, `v(t)` for `t ∈ (a, b]`;
* `thm2_main` — Theorem 2 for `M > 0`: cut `θ`, `v` off outside `[−1, 0]` (so that the bounds of
  the iteration hold at all times), run the iteration (`thm2_iteration`) at every point of
  `[−1/2, 0] × B_{1/2}`, and take the Hölder representative (`FrameData.holder`, `FrameData.ae_eq`).
-/

open MeasureTheory PDEResLib Set Filter Topology
open scoped ENNReal

open PDEResLib.Laplace (poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- The localized energy inequalities only involve `θ(t)` and `v(t)` for `t ∈ (a, b]`. -/
theorem LocalEnergyDrift.congr {θ θ' : ℝ → E → ℝ} {v v' : ℝ → E → E} {a b R : ℝ}
    (h : LocalEnergyDrift θ v a b R) (hθ : ∀ t ∈ Ioc a b, θ' t = θ t)
    (hv : ∀ t ∈ Ioc a b, v' t = v t) : LocalEnergyDrift θ' v' a b R := by
  intro k η hη hbox
  filter_upwards [h k η hη hbox, ae_restrict_mem measurableSet_Ioo] with t₁ ht₁ ht₁m t₂ h12 h2
  have hsub : Ioc t₁ t₂ ⊆ Ioc a b := Ioc_subset_Ioc ht₁m.1.le h2
  have eg : (∫⁻ t in Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (truncGradSq (η t) (poissonExtension (θ' t)) k p)) =
      ∫⁻ t in Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq (η t) (poissonExtension (θ t)) k p) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hθ t (hsub ht)]
  have ec : (∫⁻ t in Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (cutoffGradSq (η t) (poissonExtension (θ' t)) k p)) =
      ∫⁻ t in Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (η t) (poissonExtension (θ t)) k p) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hθ t (hsub ht)]
  have ed : (∫ t in Ioc t₁ t₂, ∫ x, η t (pt x 0) * deriv (fun s => η s (pt x 0)) t *
      max (θ' t x - k) 0 ^ 2) = ∫ t in Ioc t₁ t₂, ∫ x, η t (pt x 0) *
        deriv (fun s => η s (pt x 0)) t * max (θ t x - k) 0 ^ 2 :=
    setIntegral_congr_fun₀ measurableSet_Ioc.nullMeasurableSet fun t ht => by
      simp only [hθ t (hsub ht)]
  have edr : (∫ t in Ioc t₁ t₂, ∫ x, η t (pt x 0) * fderiv ℝ (η t) (pt x 0) (pt (v' t x) 0) *
      max (θ' t x - k) 0 ^ 2) = ∫ t in Ioc t₁ t₂, ∫ x, η t (pt x 0) *
        fderiv ℝ (η t) (pt x 0) (pt (v t x) 0) * max (θ t x - k) 0 ^ 2 :=
    setIntegral_congr_fun₀ measurableSet_Ioc.nullMeasurableSet fun t ht => by
      simp only [hθ t (hsub ht), hv t (hsub ht)]
  have hb1 : θ' t₁ = θ t₁ := hθ t₁ ⟨ht₁m.1, ht₁m.2.le⟩
  have hb2 : θ' t₂ = θ t₂ := hθ t₂ ⟨by linarith [ht₁m.1], h2⟩
  have := ht₁ t₂ h12 h2
  dsimp only at this ⊢
  rw [eg, ec, ed, edr, hb1, hb2]
  exact this

/-- The extension by `0` outside a set of times. -/
def cutTime (S : Set ℝ) {α β : Type*} [Zero β] (f : ℝ → α → β) : ℝ → α → β :=
  open Classical in fun t x => if t ∈ S then f t x else 0

theorem cutTime_of_mem {S : Set ℝ} {α β : Type*} [Zero β] (f : ℝ → α → β) {t : ℝ} (ht : t ∈ S) :
    cutTime S f t = f t := by funext x; simp [cutTime, ht]

theorem cutTime_of_notMem {S : Set ℝ} {α β : Type*} [Zero β] (f : ℝ → α → β) {t : ℝ}
    (ht : t ∉ S) : cutTime S f t = 0 := by funext x; simp [cutTime, ht]

theorem measurable_cutTime {S : Set ℝ} (hS : MeasurableSet S) {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Zero β] {f : ℝ → α → β} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (cutTime S f)) := by
  classical
  have : Function.uncurry (cutTime S f) = fun x => if x.1 ∈ S then Function.uncurry f x else 0 := by
    funext x; simp [cutTime, Function.uncurry]
  rw [this]
  exact Measurable.ite (measurable_fst hS) hf measurable_const

variable (N) in
/-- **Theorem 2 for `M > 0`.** -/
theorem thm2_main (hN : 2 ≤ N) (Cv : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (θ : ℝ → E → ℝ) (v : ℝ → E → E) (M : ℝ), 0 < M →
      Measurable (Function.uncurry θ) → Measurable (Function.uncurry v) →
      (∀ t, MemLp (θ t) 2) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 0, ∀ᵐ x, |θ t x| ≤ M) →
      (∀ t ∈ Set.Ioc (-1 : ℝ) 0, BMO.MemBMOOn (BMO.cube 0 1) (v t) ∧
        BMO.seminormOn (BMO.cube 0 1) (v t) + ‖⨍ x in BMO.cube 0 1, v t x‖ₑ ≤ ENNReal.ofReal Cv) →
      LocalEnergyDrift θ v (-1) 0 1 → LocalEnergyDrift (fun t x => -θ t x) v (-1) 0 1 →
      ∃ g : ℝ × E → ℝ,
        (∀ p ∈ Set.Icc (-1 / 2 : ℝ) 0 ×ˢ BMO.cube (0 : E) (1 / 2),
          ∀ q ∈ Set.Icc (-1 / 2 : ℝ) 0 ×ˢ BMO.cube (0 : E) (1 / 2),
            |g p - g q| ≤ C * M * dist p q ^ α) ∧
        ∀ t ∈ Set.Icc (-1 / 2 : ℝ) 0, ∀ᵐ x ∂(volume.restrict (BMO.cube (0 : E) (1 / 2))),
          θ t x = g (t, x) := by
  obtain ⟨ρ, γ, Λ, hρ, hρ1, hγ0, hγ1, hΛ, hiter⟩ := thm2_iteration N hN Cv
  have hρ2 : ρ ≤ 1 / 2 := by linarith
  refine ⟨holderα ρ γ, holderC ρ γ Λ, holderα_pos hρ (by linarith) hγ0 hγ1,
    holderC_pos ρ γ hρ hΛ, ?_⟩
  intro θ v M hM hθm hvm hθ2 hθb hv hd hd'
  -- cut off outside `[−1, 0]`
  set θc := cutTime (Icc (-1 : ℝ) 0) θ with hθc
  set vc := cutTime (Ioc (-1 : ℝ) 0) v with hvc
  have hθcm : Measurable (Function.uncurry θc) := measurable_cutTime measurableSet_Icc hθm
  have hvcm : Measurable (Function.uncurry vc) := measurable_cutTime measurableSet_Ioc hvm
  have hθc2 : ∀ t, MemLp (θc t) 2 := fun t => by
    by_cases ht : t ∈ Icc (-1 : ℝ) 0
    · rw [hθc, cutTime_of_mem θ ht]; exact hθ2 t
    · rw [hθc, cutTime_of_notMem θ ht]; exact MemLp.zero
  have hθcb : ∀ t, ∀ᵐ x, |θc t x| ≤ M := fun t => by
    by_cases ht : t ∈ Icc (-1 : ℝ) 0
    · rw [hθc, cutTime_of_mem θ ht]; exact hθb t ht
    · rw [hθc, cutTime_of_notMem θ ht]; exact ae_of_all _ fun x => by simp [hM.le]
  have hvc' : ∀ t, BMO.MemBMOOn (BMO.cube 0 1) (vc t) ∧
      BMO.seminormOn (BMO.cube 0 1) (vc t) + ‖⨍ x in BMO.cube 0 1, vc t x‖ₑ ≤
        ENNReal.ofReal Cv := fun t => by
    by_cases ht : t ∈ Ioc (-1 : ℝ) 0
    · rw [hvc, cutTime_of_mem v ht]; exact hv t ht
    · rw [hvc, cutTime_of_notMem v ht]
      refine ⟨BMO.memBMOOn_of_ae_norm_le aestronglyMeasurable_const (M := 0)
        (ae_of_all _ fun x => by simp), ?_⟩
      have h0 : BMO.seminormOn (BMO.cube (0 : E) 1) (0 : E → E) = 0 := BMO.seminormOn_const 0
      simp [h0]
  have hdc : LocalEnergyDrift θc vc (-1) 0 1 :=
    hd.congr (fun t ht => cutTime_of_mem θ (show t ∈ Icc (-1 : ℝ) 0 from ⟨ht.1.le, ht.2⟩))
      (fun t ht => cutTime_of_mem v ht)
  have hdc' : LocalEnergyDrift (fun t x => -θc t x) vc (-1) 0 1 :=
    hd'.congr (fun t ht => by
      funext x; rw [hθc, cutTime_of_mem θ (show t ∈ Icc (-1 : ℝ) 0 from ⟨ht.1.le, ht.2⟩)])
      (fun t ht => cutTime_of_mem v ht)
  have hit := hiter θc vc M hM hθcm hθc2 hθcb hvcm hvc' hdc hdc'
  -- the frames at every point
  have H : ∀ (p : ℝ × E) (k : ℕ), ∃ (X : ℝ → E) (A : ℝ), p ∈ holderDom N →
      (∀ s ∈ Icc (-1 : ℝ) 0, ‖X s - p.2‖ ≤ k * (1 / 8 * ρ ^ k) * Λ * |s|) ∧
      ∀ s ∈ Ioc (-1 : ℝ) 0, ∀ᵐ x ∂(volume.restrict (BMO.cube (X s) (1 / 8 * ρ ^ k))),
        A ≤ θc (p.1 + 1 / 8 * ρ ^ k * s) x ∧ θc (p.1 + 1 / 8 * ρ ^ k * s) x ≤ A + 2 * M * γ ^ k := by
    intro p k
    by_cases hp : p ∈ holderDom N
    · obtain ⟨X, A, h1, h2⟩ := hit p.1 hp.1 p.2 (mem_cube_zero_iff.1 hp.2) k
      exact ⟨X, A, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, 0, fun h => absurd h hp⟩
  choose X A hXA using H
  have hF : FrameData θc M ρ γ Λ X A :=
    ⟨fun p hp k => (hXA p k hp).1, fun p hp k => (hXA p k hp).2⟩
  have hθcb' : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, ∀ᵐ x, |θc t x| ≤ M := fun t _ => hθcb t
  refine ⟨frameRep A, fun p hp q hq => hF.holder hp hq hρ hρ2 hγ0 hγ1 hΛ hM.le hθcb',
    fun t ht => ?_⟩
  have h := hF.ae_eq hρ (by linarith) hγ0.le hγ1 ht
  have e : θc t = θ t := cutTime_of_mem θ (show t ∈ Icc (-1 : ℝ) 0 from ⟨by linarith [ht.1], ht.2⟩)
  rw [e] at h
  exact h

end CaffarelliVasseur2010
