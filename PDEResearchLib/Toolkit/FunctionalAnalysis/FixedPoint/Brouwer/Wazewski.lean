import PDEResearchLib.Toolkit.FunctionalAnalysis.FixedPoint.Brouwer.Ball

/-!
# Topological selection of unstable directions (Ważewski–Brouwer)

In finite-codimension stability arguments (e.g. for implosion profiles) the solution with initial
datum depending on a parameter `a ∈ B̄ ⊂ ℝᴺ` has unstable coordinates `κ(a, t) ∈ ℝᴺ`, the bootstrap
holds while `‖κ(a, t)‖ < 1`, `κ(a, 0) = a`, and the unstable dynamics is **strictly outgoing**:
when `κ` first reaches the sphere it leaves the closed ball immediately. Then some parameter keeps
`κ` inside the ball forever (`exists_forall_norm_lt_of_outgoing`).

Proof: otherwise the first exit time `T(a)` is finite for every `a`, continuous (lower
semicontinuous by compactness of `[0, τ]`, upper semicontinuous by strict exit), and `T = 0` on
the sphere, so `a ↦ κ(a, T(a))` is a continuous retraction of `B̄` onto `S`
(`not_exists_retraction`).
-/

open Set Metric
open Filter Topology

namespace FixedPoint.Brouwer

/-- **Ważewski–Brouwer selection.** -/
theorem exists_forall_norm_lt_of_outgoing {N : ℕ}
    (κ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ => κ p.1 p.2)
      (closedBall 0 1 ×ˢ Ici 0))
    (h0 : ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, κ a 0 = a)
    (hout : ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t : ℝ, 0 ≤ t →
      (∀ s ∈ Icc 0 t, ‖κ a s‖ ≤ 1) → ‖κ a t‖ = 1 →
        ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), 1 < ‖κ a s‖) :
    ∃ a ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t : ℝ, 0 ≤ t → ‖κ a t‖ < 1 := by
  by_contra H
  push Not at H
  set B := closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  -- the exit set and the first exit time
  let S : EuclideanSpace ℝ (Fin N) → Set ℝ := fun a => {t | 0 ≤ t ∧ 1 ≤ ‖κ a t‖}
  let T : EuclideanSpace ℝ (Fin N) → ℝ := fun a => sInf (S a)
  have hbdd : ∀ a, BddBelow (S a) := fun a => ⟨0, fun t ht => ht.1⟩
  have hne : ∀ a ∈ B, (S a).Nonempty := by
    intro a ha
    by_cases has : ‖a‖ < 1
    · exact H a (mem_ball_zero_iff.mpr has)
    · exact ⟨0, le_rfl, by rw [h0 a ha]; exact not_lt.mp has⟩
  have hcont1 : ∀ a ∈ B, ContinuousOn (fun t => ‖κ a t‖) (Ici 0) := fun a ha =>
    (hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨ha, ht⟩)).norm
  have hTmem : ∀ a ∈ B, T a ∈ S a := fun a ha =>
    ((hcont1 a ha).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).csInf_mem
      (hne a ha) (hbdd a)
  have hTle : ∀ a, ∀ t ∈ S a, T a ≤ t := fun a t ht => csInf_le (hbdd a) ht
  have hT0 : ∀ a ∈ B, 0 ≤ T a := fun a ha => (hTmem a ha).1
  have hupto : ∀ a ∈ B, ∀ s ∈ Icc 0 (T a), ‖κ a s‖ ≤ 1 := by
    intro a ha
    have hsub : Ico 0 (T a) ⊆ Ici 0 ∩ (fun t => ‖κ a t‖) ⁻¹' Iic 1 := by
      intro s hs
      refine ⟨hs.1, ?_⟩
      by_contra hc
      exact absurd (hTle a s ⟨hs.1, (not_le.mp hc).le⟩) (not_le.mpr hs.2)
    have hcl := closure_minimal hsub
      ((hcont1 a ha).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
    rcases (hT0 a ha).lt_or_eq with hpos | hzero
    · rw [closure_Ico hpos.ne] at hcl
      exact fun s hs => (hcl hs).2
    · intro s hs
      have hs0 : s = 0 := le_antisymm (hs.2.trans hzero.ge) hs.1
      rw [hs0, h0 a ha]
      exact mem_closedBall_zero_iff.mp ha
  have hnorm1 : ∀ a ∈ B, ‖κ a (T a)‖ = 1 := fun a ha =>
    le_antisymm (hupto a ha _ ⟨hT0 a ha, le_rfl⟩) (hTmem a ha).2
  have hsphere : ∀ a ∈ sphere (0 : EuclideanSpace ℝ (Fin N)) 1, T a = 0 := by
    intro a ha
    have haB : a ∈ B := sphere_subset_closedBall ha
    refine le_antisymm (hTle a 0 ⟨le_rfl, ?_⟩) (hT0 a haB)
    rw [h0 a haB, mem_sphere_zero_iff_norm.mp ha]
  -- continuity of the exit time
  have hTcont : ContinuousOn T B := by
    intro a ha
    have hB : ∀ᶠ x in 𝓝[B] a, x ∈ B := self_mem_nhdsWithin
    refine tendsto_order.2 ⟨fun τ hτ => ?_, fun σ hσ => ?_⟩
    · rcases lt_or_ge τ 0 with hneg | hτ0
      · filter_upwards [hB] with x hx using hneg.trans_le (hT0 x hx)
      obtain ⟨V, hVo, hV⟩ := continuousOn_iff'.mp hcont.norm (Iio 1) isOpen_Iio
      have htube : ∀ᶠ x in 𝓝 a, ∀ y ∈ Icc 0 τ, (x, y) ∈ V := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
        refine hVo.mem_nhds ?_
        have hmem : (a, y) ∈ (fun p : EuclideanSpace ℝ (Fin N) × ℝ => ‖κ p.1 p.2‖) ⁻¹' Iio 1
            ∩ (B ×ˢ Ici 0) := by
          refine ⟨?_, ha, hy.1⟩
          by_contra hc
          exact absurd (hTle a y ⟨hy.1, not_lt.mp hc⟩) (not_le.mpr (hy.2.trans_lt hτ))
        rw [hV] at hmem
        exact hmem.1
      filter_upwards [hB, htube.filter_mono nhdsWithin_le_nhds] with x hx hxV
      by_contra hle
      have hxD : (x, T x) ∈ V ∩ (B ×ˢ Ici 0) :=
        ⟨hxV (T x) ⟨hT0 x hx, not_lt.mp hle⟩, hx, hT0 x hx⟩
      rw [← hV] at hxD
      exact absurd (hTmem x hx).2 (not_le.mpr hxD.1)
    · obtain ⟨δ, hδ, hδout⟩ := hout a ha (T a) (hT0 a ha) (hupto a ha) (hnorm1 a ha)
      have hm : 0 < min δ (σ - T a) := lt_min hδ (sub_pos.mpr hσ)
      set s₀ := T a + min δ (σ - T a) / 2 with hs₀
      have hs₀pos : T a < s₀ := by linarith
      have hs₀δ : s₀ < T a + δ := by linarith [min_le_left δ (σ - T a)]
      have hs₀σ : s₀ < σ := by linarith [min_le_right δ (σ - T a)]
      have h1 : 1 < ‖κ a s₀‖ := hδout s₀ ⟨hs₀pos, hs₀δ⟩
      have hs₀0 : 0 ≤ s₀ := (hT0 a ha).trans hs₀pos.le
      have hc : ContinuousWithinAt (fun x => ‖κ x s₀‖) B a :=
        ((hcont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx => ⟨hx, hs₀0⟩)) a ha).norm
      filter_upwards [hc.eventually_const_lt h1] with x hx
      exact (hTle x s₀ ⟨hs₀0, hx.le⟩).trans_lt hs₀σ
  -- the retraction `a ↦ κ(a, T(a))`
  refine not_exists_retraction N ⟨fun a => κ a (T a), ?_, ?_, ?_⟩
  · exact hcont.comp (continuousOn_id.prodMk hTcont) (fun x hx => ⟨hx, hT0 x hx⟩)
  · exact fun a ha => mem_sphere_zero_iff_norm.mpr (hnorm1 a ha)
  · intro x hx
    simp only
    rw [hsphere x hx, h0 x (sphere_subset_closedBall hx)]

end FixedPoint.Brouwer
